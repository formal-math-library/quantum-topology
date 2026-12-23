/-
Manifolds homeomorphic to results of surgery and manifolds presented by links in space.
-/
import Canon.Bordism.Basic
import Canon.Bridge.Proofs.Kirby.Equivalence
import Canon.Manifold.OrientedHomeomorphic

/-!
# Manifolds homeomorphic to results of surgery

For closed oriented manifolds over `ℝ³` that are orientation-preservingly homeomorphic to results
of surgery on framed links of the sphere, orientation-preserving homeomorphy is that of manifolds
presented by the corresponding framed links of period one.

## Main results

* `Export.exists_presentation_iff_homeomorphPreserves`
-/

noncomputable section

open scoped Manifold ContDiff
open Metric

namespace Export

/-- Two manifolds homeomorphic to results of surgery on framed links of the sphere are compared by
manifolds presented by corresponding framed links of period one. -/
theorem exists_presentation_iff_homeomorphPreserves
    (M M' : BordismB.ClosedOrientedManifold 3) {m n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hL : ∃ N : BordismB.ClosedOrientedManifold 3, Kirby.IsSurgery L N.carrier N.orientation ∧
      ∃ h : N.carrier ≃ₜ M.carrier, N.orientation.HomeomorphPreserves M.orientation h)
    (hL' : ∃ N : BordismB.ClosedOrientedManifold 3, Kirby.IsSurgery L' N.carrier N.orientation ∧
      ∃ h : N.carrier ≃ₜ M'.carrier, N.orientation.HomeomorphPreserves M'.orientation h) :
    ∃ (F G : Canon.SpatialFramedLink) (P P' : Canon.ClosedOrientedManifold 3),
      L.IsotopicB (Knot.IntFramedLink.ofPeriodOne F (Equiv.refl _)).toSphere ∧
      L'.IsotopicB (Knot.IntFramedLink.ofPeriodOne G (Equiv.refl _)).toSphere ∧
      F.IsSurgeryPresentation P.orientation ∧ G.IsSurgeryPresentation P'.orientation ∧
      ((∃ h : M.carrier ≃ₜ M'.carrier, M.orientation.HomeomorphPreserves M'.orientation h) ↔
        Canon.AreOrientedHomeomorphic P.orientation P'.orientation) := by
  obtain ⟨N, hN, g, hg⟩ := hL
  obtain ⟨N', hN', g', hg'⟩ := hL'
  obtain ⟨F, a, hF⟩ := Knot.IntFramedLink.exists_isotopicB_ofPeriodOne L
  obtain ⟨G, b, hG⟩ := Knot.IntFramedLink.exists_isotopicB_ofPeriodOne L'
  obtain ⟨P, hP⟩ := F.exists_isSurgeryPresentation
  obtain ⟨P', hP'⟩ := G.exists_isSurgeryPresentation
  have eP : Canon.AreOrientedHomeomorphic M.orientation.toOther P.orientation :=
    (show Canon.AreOrientedHomeomorphic N.orientation.toOther M.orientation.toOther from
      ⟨g, (N.orientation.homeomorphPreserves_toOther_iff _ g).2 hg⟩).symm.trans
      (hN.areOrientedHomeomorphic_of_isSurgeryPresentation hP hF)
  have eP' : Canon.AreOrientedHomeomorphic M'.orientation.toOther P'.orientation :=
    (show Canon.AreOrientedHomeomorphic N'.orientation.toOther M'.orientation.toOther from
      ⟨g', (N'.orientation.homeomorphPreserves_toOther_iff _ g').2 hg'⟩).symm.trans
      (hN'.areOrientedHomeomorphic_of_isSurgeryPresentation hP' hG)
  refine ⟨F, G, P, P', Kirby.isotopicB_numbering hF _, Kirby.isotopicB_numbering hG _, hP, hP',
    fun ⟨h, hh⟩ => eP.symm.trans (Canon.AreOrientedHomeomorphic.trans
      ⟨h, (M.orientation.homeomorphPreserves_toOther_iff _ h).2 hh⟩ eP'),
    fun h => ?_⟩
  obtain ⟨f, hf⟩ := eP.trans (h.trans eP'.symm)
  exact ⟨f, (M.orientation.homeomorphPreserves_toOther_iff _ f).1 hf⟩

end Export
