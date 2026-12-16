import ShiftDigraph

open Matrix

def shiftIntMatrix : Matrix ShiftVertex ShiftVertex ℤ :=
  fun u v => if shiftArc u v then 1 else 0

def shiftIntWitness (u : ShiftVertex) : ℤ :=
  if u.1 = 1 then (if u.2.1 = 0 then 1 else -1) else 0

theorem shiftInt_good : ∀ u : ShiftVertex,
    (shiftIntMatrix *ᵥ (shiftIntMatrix *ᵥ shiftIntWitness)) u = 0 := by
  decide +kernel

theorem shiftInt_nonzero :
    (shiftIntMatrix *ᵥ shiftIntWitness) (0,0,0) = 2 := by
  decide +kernel

noncomputable def shiftMatrix : Matrix ShiftVertex ShiftVertex ℂ :=
  shiftIntMatrix.map (Int.castRingHom ℂ)

def shiftWitness (u : ShiftVertex) : ℂ :=
  (shiftIntWitness u : ℂ)

theorem shift_good : shiftMatrix *ᵥ (shiftMatrix *ᵥ shiftWitness) = 0 := by
  have hcast (v : ShiftVertex → ℤ) :
      shiftMatrix *ᵥ ((Int.castRingHom ℂ) ∘ v) =
        (Int.castRingHom ℂ) ∘ (shiftIntMatrix *ᵥ v) :=
    funext fun x => (RingHom.map_mulVec _ _ _ x).symm
  change shiftMatrix *ᵥ (shiftMatrix *ᵥ ((Int.castRingHom ℂ) ∘ shiftIntWitness)) = 0
  rw [hcast, hcast]
  funext u
  simp only [Function.comp_apply, shiftInt_good, map_zero, Pi.zero_apply]

theorem shift_nonzero : shiftMatrix *ᵥ shiftWitness ≠ 0 := by
  intro h
  have hc := (RingHom.map_mulVec (Int.castRingHom ℂ) shiftIntMatrix shiftIntWitness (0,0,0))
  change _ = (shiftMatrix *ᵥ shiftWitness) (0,0,0) at hc
  rw [shiftInt_nonzero, h] at hc
  norm_num at hc

theorem Matrix.mulVec_zero_of_similar_diagonal {ι : Type} [Fintype ι] [DecidableEq ι]
    {A P : Matrix ι ι ℂ} {d : ι → ℂ} (hP : IsUnit P) (h : A * P = P * diagonal d)
    (v : ι → ℂ) (hv : A *ᵥ (A *ᵥ v) = 0) : A *ᵥ v = 0 := by
  obtain ⟨p,rfl⟩ := hP
  let w := ((↑(p⁻¹) : Matrix ι ι ℂ) *ᵥ v)
  have hPw : (↑p : Matrix ι ι ℂ) *ᵥ w = v := by
    simp [w]
  have hcomm (x : ι → ℂ) : A *ᵥ ((↑p : Matrix ι ι ℂ) *ᵥ x) =
      (↑p : Matrix ι ι ℂ) *ᵥ (diagonal d *ᵥ x) := by
    rw [mulVec_mulVec, mulVec_mulVec, h]
  rw [← hPw, hcomm, hcomm] at hv
  have hD : diagonal d *ᵥ (diagonal d *ᵥ w) = 0 :=
    mulVec_injective_of_isUnit p.isUnit (hv.trans (mulVec_zero _).symm)
  have hd : diagonal d *ᵥ w = 0 := by
    funext i
    have hi := congrFun hD i
    simp only [mulVec_diagonal, Pi.zero_apply] at hi ⊢
    rcases mul_eq_zero.mp hi with hdi | hwi
    · rw [hdi, zero_mul]
    · exact hwi
  rw [← hPw, hcomm, hd, mulVec_zero]
