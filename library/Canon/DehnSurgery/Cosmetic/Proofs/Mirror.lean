/-
The mirror of a knot of the 3-sphere with its surgeries.
-/
import Canon.Lemmas.Knot.OpenBookUnknot
import Canon.Lemmas.Knot.SphereReflection
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.FurtherProofs.RationalSurgery.Knot.ClaspCurve

/-!
# The mirror of a knot with its surgeries

The reflection of the 3-sphere in a coordinate that vanishes on the standard unknot carries a
non-trivial knot to a non-trivial knot and a zero-framed tube to one whose conjugate is
zero-framed.  The surgery of slope `p / q` becomes that of slope `-p / q` with the orientation
reversed.

## Main results

* `FarFloer.Cosmetic.exists_mirror`
-/

open scoped Manifold ContDiff
open Metric
open FurtherProofs.RationalSurgery

noncomputable section

namespace FarFloer.Cosmetic

/-- The reflection of the 3-sphere keeps the standard unknot. -/
theorem mapDiffeo_reflectDiffeomorph_unknot :
    Knot.unknot.toSphere.mapDiffeo Braid.reflectDiffeomorph = Knot.unknot.toSphere := by
  ext i t k
  change Knot.reflectFour (Knot.unknot.toSphere i t : EuclideanSpace ℝ (Fin 4)) k = _
  rw [Knot.OpenBook.unknot_toSphere_apply, Knot.reflectFour_apply]
  fin_cases k <;> simp

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}

/-- **The mirror of a knot with a tube.**  An orientation-reversing diffeomorphism carries a
non-trivial knot with a zero-framed tube to a non-trivial knot whose conjugate tube is
zero-framed; by `Manifold3.IsOrientedDehnSurgery.mapDiffeo_conj` it turns the surgeries of slope
`p / q` into those of slope `-p / q` with the orientation reversed. -/
theorem exists_mirror (hK : ¬ K.IsotopicB Knot.unknot.toSphere) (hT : T.IsZeroFramed) :
    ∃ Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Manifold.sphereOrientation 3).Preserves (-Manifold.sphereOrientation 3) Φ ∧
        ¬ (K.mapDiffeo Φ).IsotopicB Knot.unknot.toSphere ∧
        (T.mapDiffeo Φ).conj.IsZeroFramed := by
  refine ⟨Braid.reflectDiffeomorph, Braid.reflectDiffeomorph_reverses, fun h => hK ?_,
    (Knot.Tube.isZeroFramed_conj_iff _).2 ((T.isZeroFramed_mapDiffeo_iff _).2 hT)⟩
  rw [← mapDiffeo_reflectDiffeomorph_unknot] at h
  simpa only [Knot.Link.mapDiffeo_mapDiffeo_symm] using h.mapDiffeo Braid.reflectDiffeomorph.symm

end FarFloer.Cosmetic

end
