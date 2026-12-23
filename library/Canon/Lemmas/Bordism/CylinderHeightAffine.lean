/-
Affine functions of the height of a cylinder.
-/
import Canon.Lemmas.Bordism.CylinderHeight

/-!
# Affine functions of the height of a cylinder

For real numbers `a ≠ 0` and `b`, the function `a * t + b` of the height `t` of the cylinder
`[0, 1] × M` is smooth and has no critical point.
-/

open scoped ContDiff Manifold
open Set Manifold

namespace BordismB

variable {m : ℕ} (M : ClosedOrientedManifold m)

/-- The function `a * t + b` of the height `t` of a cylinder is smooth. -/
theorem contMDiff_mul_cylinderHeight_add (a b : ℝ) :
    ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ (fun x => a * cylinderHeight M x + b) := by
  have hg : ContDiff ℝ ∞ (fun t : ℝ => a * t + b) := by fun_prop
  exact hg.contMDiff.comp (contMDiff_cylinderHeight M)

/-- For `a ≠ 0` the function `a * t + b` of the height `t` of a cylinder has no critical
point. -/
theorem not_isCriticalPoint_mul_cylinderHeight_add {a : ℝ} (ha : a ≠ 0) (b : ℝ)
    (x : (cylinder M).carrier) :
    ¬ IsCriticalPoint (𝓡∂ (m + 1)) (fun x => a * cylinderHeight M x + b) x := fun h => by
  have hg : HasDerivAt (fun t : ℝ => a * t + b) a (cylinderHeight M x) := by
    simpa using ((hasDerivAt_id (cylinderHeight M x)).const_mul a).add_const b
  exact ha ((isCriticalPoint_comp_cylinderHeight_iff M x hg).1 h)

end BordismB
