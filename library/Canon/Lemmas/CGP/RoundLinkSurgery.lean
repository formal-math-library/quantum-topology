/-
The surgery on the round circle of the cube with its vertical framing gives `S¹ × S²`.
-/
import Canon.Lemmas.CGP.RoundLinkClass
import Canon.Lemmas.Kirby.SurgeryIsotopy
import Canon.Lemmas.Kirby.SurgeryUnknot
import Canon.Lemmas.Kirby.SurgeryUnique
import Canon.Lemmas.Knot.StandardCap.Ambient

/-!
# Surgery on the round circle

The round circle of the cube with its vertical framing is an unknot with framing `0`, so the surgery
on it gives `S¹ × S²`.

## Main results

* `CGP.nonempty_homeomorph_of_isSurgeryMap_roundLinkTube`
-/

universe u

open Metric
open scoped Manifold ContDiff

namespace CGP

/-- The round link is isotopic to the standard unknot of the 3-sphere. -/
theorem isotopicB_roundLink : roundLink.IsotopicB (Knot.unlink 1).toSphere := by
  obtain ⟨L, hL, h⟩ := Knot.VerticalTube.circle.exists_isotopic_translate !₂[1 / 2, 1 / 2, 1 / 2]
  obtain ⟨L', hL', h'⟩ := L.exists_isotopic_smul (c := 4) (by norm_num)
  have : L' = Knot.unlink 1 := by
    refine Knot.Link.ext fun i t => ?_
    rw [Fin.fin_one_eq_zero i, h', h]
    change (4 : ℝ) • (Knot.VerticalTube.circleCurve t - _) = Knot.unlinkCurve 0 t
    rw [Knot.VerticalTube.circleCurve_apply]
    ext j
    fin_cases j <;> simp [Knot.unlinkCurve]
  exact (hL.trans (this ▸ hL')).toSphere

/-- **The surgery on the round circle with its vertical framing gives `S¹ × S²`.** -/
theorem nonempty_homeomorph_of_isSurgeryMap_roundLinkTube {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hφ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) roundLinkTube 0 1 o φ) :
    Nonempty (M ≃ₜ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨h, g, h1, h2, h3⟩ :=
    Kirby.Trace.exists_homeomorph_boundary_of_isOrientedDehnSurgery hφ.isOrientedDehnSurgery
  have hs : Kirby.IsSurgery (⟨roundLink, fun _ => 0⟩ : Knot.IntFramedLink (𝓡 3) _ 1) M o :=
    ⟨inferInstance, roundLinkTube, fun i => by
      rw [Fin.fin_one_eq_zero i]
      exact sphereLinkingNumber_corePair_roundLinkTube, h, g, h1, h2, h3⟩
  refine (hs.of_isotopicB (L' := ⟨(Knot.unlink 1).toSphere, fun _ => 0⟩)
    ⟨Equiv.refl _, fun _ => false, isotopicB_roundLink, fun _ => rfl⟩).nonempty_homeomorph
    (Kirby.isSurgery_unlink_one_toSphere_zero
      (Surface.circleOrientation.prod (Manifold.sphereOrientation 2)))

end CGP
