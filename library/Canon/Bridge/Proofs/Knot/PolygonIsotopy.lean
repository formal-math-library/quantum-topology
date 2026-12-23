/-
Polygons of a box of ℝ³ that are ambient isotopic in the 3-sphere are PL isotopic in the box.
-/
import Canon.Bridge.Proofs.Knot.InscribedPaths
import Canon.Lemmas.Knot.PolygonBoxIsotopy

/-!
# Topological and piecewise linear isotopy of polygons

Two simple closed polygons of a box are rounded to smooth knots.  These are smoothly isotopic up
to direction, because their images in the sphere are ambient isotopic, and so the polygons are
piecewise linearly isotopic in the box.

## Main results

* `Knot.boxIsotopic_of_ambientIsotopic_stereoInv`: the statement.
-/

noncomputable section

open Set PiecewiseLinear
open scoped Manifold

namespace Knot

/-- Two simple closed polygons of a box of `ℝ³` whose images in the 3-sphere are ambient isotopic
are carried into each other by a piecewise linear isotopy supported in the box. -/
theorem boxIsotopic_of_ambientIsotopic_stereoInv {n₁ n₂ : ℕ} {R : ℝ}
    {v₁ : Fin (n₁ + 1) → Fin 3 → ℝ} {v₂ : Fin (n₂ + 1) → Fin 3 → ℝ}
    (hv₁ : InjOn (polygonPath v₁) (univ ×ˢ Ico (0 : ℝ) 1))
    (hv₂ : InjOn (polygonPath v₂) (univ ×ˢ Ico (0 : ℝ) 1)) (hR₁ : ‖v₁‖ < R) (hR₂ : ‖v₂‖ < R)
    (h : AmbientIsotopic
      (stereoInv '' (WithLp.toLp 2 '' (polygonPath v₁ '' (univ ×ˢ Ico (0 : ℝ) 1))))
      (stereoInv '' (WithLp.toLp 2 '' (polygonPath v₂ '' (univ ×ˢ Ico (0 : ℝ) 1))))) :
    BoxIsotopic R (polygonPath v₁ '' (univ ×ˢ Ico (0 : ℝ) 1))
      (polygonPath v₂ '' (univ ×ˢ Ico (0 : ℝ) 1)) :=
  boxIsotopic_of_isotopicB_or_reverse hv₁ hv₂ hR₁ hR₂
    (fun _ _ => Link.isotopicB_or_reverse_of_ambientIsotopic_carrier_toSphere) h

end Knot
