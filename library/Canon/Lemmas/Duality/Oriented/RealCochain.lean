/-
Real cochains of rational ones.
-/
import Canon.Lemmas.Duality.RelativeRationalClasses

/-!
# Real cochains of rational ones
-/

open Set Module CategoryTheory Simplicial Opposite QuadraticMap QuadraticForm

noncomputable section

namespace AlgebraicTopology

section RealCochain

variable {X : Type} [TopologicalSpace X] {p q : ℕ}

/-- The real cochain of a sum. -/
theorem realCochain_add (φ ψ : singularCochain X ℚ q) :
    realCochain (φ + ψ) = realCochain φ + realCochain ψ := by
  funext σ
  simp [realCochain]

/-- The real cochain of a rational multiple. -/
theorem realCochain_smul (r : ℚ) (φ : singularCochain X ℚ q) :
    realCochain (r • φ) = (r : ℝ) • realCochain φ := by
  funext σ
  simp [realCochain]

/-- The cup product of real cochains of rational cochains. -/
theorem cochainCup_realCochain (φ : singularCochain X ℚ p) (ψ : singularCochain X ℚ q) :
    cochainCup (LinearMap.mul ℝ ℝ) p q (realCochain φ) (realCochain ψ) =
      realCochain (cochainCup (LinearMap.mul ℚ ℚ) p q φ ψ) := by
  funext σ
  simp [realCochain, cochainCup_apply]

end RealCochain

end AlgebraicTopology
