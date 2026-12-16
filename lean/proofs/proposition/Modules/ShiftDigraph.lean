import Mathlib

open Matrix

abbrev ShiftVertex := ZMod 4 × ZMod 2 × ZMod 2

def shiftArc (u v : ShiftVertex) : Prop :=
  v.1 = u.1 + 1 ∧ v.2.1 = u.2.2

instance (u v : ShiftVertex) : Decidable (shiftArc u v) := by
  unfold shiftArc
  infer_instance

def shiftPerm (k : ZMod 4) (flip : ZMod 4 → ZMod 2) : Equiv.Perm ShiftVertex where
  toFun u := (u.1 + k, u.2.1 + flip u.1, u.2.2 + flip (u.1 + 1))
  invFun u := (u.1 - k, u.2.1 - flip (u.1 - k), u.2.2 - flip (u.1 - k + 1))
  left_inv u := by simp
  right_inv u := by simp

theorem shiftPerm_arc (k : ZMod 4) (flip : ZMod 4 → ZMod 2) (u v : ShiftVertex) :
    shiftArc (shiftPerm k flip u) (shiftPerm k flip v) ↔ shiftArc u v := by
  change (v.1 + k = (u.1 + k) + 1 ∧
    v.2.1 + flip v.1 = u.2.2 + flip (u.1 + 1)) ↔ _
  rw [add_right_comm u.1 k 1, add_right_cancel_iff]
  constructor
  · rintro ⟨h, ht⟩
    rw [h] at ht
    exact ⟨h, add_right_cancel ht⟩
  · rintro ⟨h, ht⟩
    exact ⟨h, by rw [h, ht]⟩

def pathFlip (a b c d : ZMod 2) (i : ZMod 4) : ZMod 2 :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else d

theorem shiftPerm_from_base (u v w : ShiftVertex) (huv : shiftArc u v)
    (hvw : shiftArc v w) :
    ∃ σ : Equiv.Perm ShiftVertex, (∀ x y, shiftArc (σ x) (σ y) ↔ shiftArc x y) ∧
      σ (0, 0, 0) = u ∧ σ (1, 0, 0) = v ∧ σ (2, 0, 0) = w := by
  obtain ⟨i,a,b⟩ := u
  obtain ⟨j,c,d⟩ := v
  obtain ⟨k,e,f⟩ := w
  change j = i + 1 ∧ c = b at huv
  change k = j + 1 ∧ e = d at hvw
  obtain ⟨rfl,rfl⟩ := huv
  obtain ⟨rfl,rfl⟩ := hvw
  refine ⟨shiftPerm i (pathFlip a c e f), shiftPerm_arc _ _, ?_⟩
  have h01 : (0 : ZMod 4) + 1 = 1 := by decide
  have h12 : (1 : ZMod 4) + 1 = 2 := by decide
  have h23 : (2 : ZMod 4) + 1 = 3 := by decide
  have h10 : (1 : ZMod 4) ≠ 0 := by decide
  have h20 : (2 : ZMod 4) ≠ 0 := by decide
  have h21 : (2 : ZMod 4) ≠ 1 := by decide
  have h30 : (3 : ZMod 4) ≠ 0 := by decide
  have h32 : (3 : ZMod 4) ≠ 2 := by decide
  simp [shiftPerm, pathFlip, h12, h23, add_comm 1 i, add_comm 2 i, add_assoc,
    h01, h10, h20, h21, h30, h32]

theorem shiftArc_transitive (x₀ x₁ x₂ y₀ y₁ y₂ : ShiftVertex)
    (h₀ : shiftArc x₀ x₁) (h₁ : shiftArc x₁ x₂)
    (h₂ : shiftArc y₀ y₁) (h₃ : shiftArc y₁ y₂) :
    ∃ σ : Equiv.Perm ShiftVertex, (∀ u v, shiftArc (σ u) (σ v) ↔ shiftArc u v) ∧
      σ x₀ = y₀ ∧ σ x₁ = y₁ ∧ σ x₂ = y₂ := by
  obtain ⟨α, ha, rfl, rfl, rfl⟩ := shiftPerm_from_base x₀ x₁ x₂ h₀ h₁
  obtain ⟨β, hb, rfl, rfl, rfl⟩ := shiftPerm_from_base y₀ y₁ y₂ h₂ h₃
  refine ⟨α.symm.trans β, ?_, by simp, by simp, by simp⟩
  intro u v
  simp only [Equiv.trans_apply, hb]
  rw [← ha (α.symm u) (α.symm v)]
  simp
