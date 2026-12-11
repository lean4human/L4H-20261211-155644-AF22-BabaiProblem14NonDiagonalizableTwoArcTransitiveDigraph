import Mathlib

def wishpool_target_prop : Prop :=
  ∃ (n : ℕ) (arc : Fin n → Fin n → Prop),
    let A : Matrix (Fin n) (Fin n) ℂ :=
      open Classical in fun u v => if arc u v then 1 else 0
    (∀ v, ¬ arc v v) ∧
      (∃ x y z, arc x y ∧ arc y z) ∧
      (∀ x₀ x₁ x₂ y₀ y₁ y₂,
        arc x₀ x₁ → arc x₁ x₂ → arc y₀ y₁ → arc y₁ y₂ →
        ∃ σ : Equiv.Perm (Fin n),
          (∀ u v, arc (σ u) (σ v) ↔ arc u v) ∧
            σ x₀ = y₀ ∧ σ x₁ = y₁ ∧ σ x₂ = y₂) ∧
      ¬ (∃ (P : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ),
        IsUnit P ∧ A * P = P * Matrix.diagonal d)
