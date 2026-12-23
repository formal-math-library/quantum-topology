/-
State sums of link exteriors from circle tubes.
-/
import Canon.Bridge.Proofs.Knot.Sphere
import Canon.Bridge.Proofs.TuraevViro.CircleTubeExterior
import Canon.Bridge.Proofs.TuraevViro.LinkExteriorStateSum
import Canon.Other.Proofs.Lemmas.Manifold.OrientedSphereThree
import Canon.Other.Proofs.FiniteType.HomologySphere.FramedSurgery
import Canon.Other.Proofs.Knot.Framed.Basic

/-!
# State sums of link exteriors from circle tubes

* `Knot.Tube.invariantSO3_eq_of_circleTubes`: the value on circle tubes is that on every exterior.
-/

noncomputable section

open Set Metric
open Canon (SphereThree)
open scoped Manifold ContDiff Real

namespace Knot.Tube

variable {n : ℕ}

/-- A value of all the state sums outside tubes about a spatial framed link is that of every
triangulation of every exterior of an isotopic link of the sphere. -/
theorem invariantSO3_eq_of_circleTubes {J : Link (𝓡 3) SphereThree n}
    {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : J.IsotopicB k.toSphere)
    {F : Canon.SpatialFramedLink} (hF : F.toLink = k.toPeriodOne) (T : Tube J)
    {t : Fin F.numComponents → Circle × ℂ → Canon.orientedSphereThree.carrier}
    (ht : Canon.IsFramedLinkTubes Canon.orientedSphereThree.orientation t)
    (hcore : ∀ j (u : ℝ), t j (Circle.exp (2 * π * u), 0) = Canon.toSphereThree (F.curve j u))
    {r : ℕ} (hr : 2 ≤ r) {A : ℂˣ} {x : ℂ}
    (hx : ∀ G : Canon.GluedTriangulation ↥(⋃ j, t j '' (univ ×ˢ ball (0 : ℂ) 1))ᶜ,
      G.so3TuraevViroSum r (A ^ 2) = x)
    (G : TuraevViro.GluedTetrahedra ↥T.exterior) : G.invariantSO3 r A = x := by
  obtain ⟨L₀, fr, hfr⟩ := F
  subst hF
  obtain ⟨e⟩ := Link.nonempty_homeomorph_circleTubes h T t (Equiv.refl _)
    (fun j => (ht.tube j).isLocalDiffeomorph) (fun j => (ht.tube j).isOpenEmbedding.injective)
    ht.disjoint fun i s => by
      have := hcore i (s / (2 * π))
      rw [mul_div_cancel₀ s (by positivity)] at this
      refine this.trans ?_
      rw [toSphereThree_eq_stereoInv, Link.toSphere_apply]
      show stereoInv (k i (2 * π * (s / (2 * π)))) = _
      rw [mul_div_cancel₀ s (by positivity)]
  exact T.invariantSO3_eq_of_forall_other e hr hx G

end Knot.Tube

end
