import Canon.AlgebraicGeometry.Spectral.Moduli.Deformation
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Tactic.NormNum.Basic

noncomputable section

namespace HT.Witnesses.AlgebraicGeometry.Spectral.Moduli.Deformation

/-- The Weierstrass curve `y² = x³ - x` over `ℚ`. -/
def congruentCurve : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩

/-- `y² = x³ - x` has discriminant `64 ≠ 0`, so it is an elliptic curve over `ℚ`. -/
theorem congruentCurve_Δ : congruentCurve.Δ = 64 := by
  simp only [congruentCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

end HT.Witnesses.AlgebraicGeometry.Spectral.Moduli.Deformation
