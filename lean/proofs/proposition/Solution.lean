import Target
import ShiftSpectrum

open Matrix

theorem wishpool_solution : wishpool_target_prop := by
  classical
  let e := Fintype.equivFin ShiftVertex
  let arc := fun u v => shiftArc (e.symm u) (e.symm v)
  refine ⟨Fintype.card ShiftVertex, arc, ?_, ?_, ?_, ?_⟩
  · intro v h
    have bad : ∀ i : ZMod 4, i ≠ i + 1 := by decide
    exact bad _ h.1
  · refine ⟨e (0,0,0), e (1,0,0), e (2,0,0), ?_⟩
    dsimp only [arc]
    simp only [Equiv.symm_apply_apply]
    decide
  · intro x₀ x₁ x₂ y₀ y₁ y₂ h₀ h₁ h₂ h₃
    obtain ⟨σ, hs, hx₀, hx₁, hx₂⟩ := shiftArc_transitive _ _ _ _ _ _ h₀ h₁ h₂ h₃
    refine ⟨e.symm.trans (σ.trans e), ?_, ?_, ?_, ?_⟩
    · intro u v
      simpa only [arc, Equiv.trans_apply, Equiv.symm_apply_apply] using hs (e.symm u) (e.symm v)
    · simpa only [Equiv.trans_apply, Equiv.apply_symm_apply] using congrArg e hx₀
    · simpa only [Equiv.trans_apply, Equiv.apply_symm_apply] using congrArg e hx₁
    · simpa only [Equiv.trans_apply, Equiv.apply_symm_apply] using congrArg e hx₂
  · rintro ⟨P,d,hP,hD⟩
    let A : Matrix (Fin (Fintype.card ShiftVertex)) (Fin (Fintype.card ShiftVertex)) ℂ :=
      fun u v => @ite ℂ (arc u v) (Classical.propDecidable (arc u v)) 1 0
    change A * P = P * diagonal d at hD
    have hentry (u v : ShiftVertex) : A (e u) (e v) = shiftMatrix u v := by
      by_cases h : shiftArc u v <;>
        simp [A, arc, shiftMatrix, shiftIntMatrix, h]
    have hact (v : ShiftVertex → ℂ) (u : ShiftVertex) :
        (A *ᵥ (v ∘ e.symm)) (e u) = (shiftMatrix *ᵥ v) u := by
      simp only [mulVec, dotProduct, Function.comp_apply]
      rw [← Equiv.sum_comp e]
      simp only [Equiv.symm_apply_apply, hentry]
    have hv (v : ShiftVertex → ℂ) :
        A *ᵥ (v ∘ e.symm) = (shiftMatrix *ᵥ v) ∘ e.symm := by
      funext w
      simpa only [Equiv.apply_symm_apply, Function.comp_apply] using hact v (e.symm w)
    have hz : A *ᵥ (A *ᵥ (shiftWitness ∘ e.symm)) = 0 := by
      rw [hv, hv, shift_good]
      rfl
    have hzero := Matrix.mulVec_zero_of_similar_diagonal hP hD (shiftWitness ∘ e.symm) hz
    rw [hv] at hzero
    apply shift_nonzero
    funext u
    simpa only [Function.comp_apply, Equiv.symm_apply_apply, Pi.zero_apply] using congrFun hzero (e u)
