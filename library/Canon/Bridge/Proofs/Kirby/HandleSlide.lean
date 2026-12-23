import Canon.Bridge.Proofs.Kirby.BandedSlideMove
import Canon.Bridge.Proofs.Kirby.BlowUp
import Canon.Bridge.Proofs.Kirby.HandleSlideOriented

/-!
# A move in the sphere as a chain of moves of framed links of period one

A handle slide of the sphere is, up to isotopy, a band slide in space. With the first move this
turns every Kirby move in the sphere into a chain of moves of framed links of period one.

## Main results

* `Kirby.IsHandleSlide.isKirbyEquivalent`, `Kirby.IsMove.isKirbyEquivalent`.
-/

noncomputable section

open scoped Manifold
open Metric

namespace Kirby

variable {m n : ℕ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {F G : Canon.SpatialFramedLink} {a : Fin m ≃ Fin F.numComponents}
  {b : Fin n ≃ Fin G.numComponents}

/-- A handle slide in the sphere gives Kirby equivalent framed links of period one. -/
theorem IsHandleSlide.isKirbyEquivalent (h : IsHandleSlide L L')
    (hF : L.IsotopicB (Knot.IntFramedLink.ofPeriodOne F a).toSphere)
    (hG : L'.IsotopicB (Knot.IntFramedLink.ofPeriodOne G b).toSphere) :
    F.IsKirbyEquivalent G := by
  obtain ⟨e, i, j, hs⟩ := h
  obtain ⟨δ, A, B, a', b', -, hA, hAf, hB, hBf, w, φ, hAB, -⟩ :=
    hs.exists_isOrientedBandSlide
  have hLA : L.IsotopicB (Knot.IntFramedLink.ofPeriodOne A a').toSphere :=
    ⟨Equiv.refl _, Function.update (fun _ => false) i δ, hA, fun k => (hAf k).symm⟩
  have hLB : L'.IsotopicB (Knot.IntFramedLink.ofPeriodOne B b').toSphere :=
    Knot.IntFramedLink.isotopicB_of_toLink hB fun k => (hBf k).symm
  exact .trans _ A _
    (.rel _ _ (.inl ((Knot.IntFramedLink.isIsotopicUnoriented_iff_isotopicB_toSphere a a').2
      (hF.symm.trans hLA))))
    (.trans _ B _ (.rel _ _ (.inr (.inr (.inr ⟨A, B, A.isIsotopicUnoriented_refl,
      ⟨_, _, _, w, φ, hAB⟩, B.isIsotopicUnoriented_refl⟩))))
      (.rel _ _ (.inl ((Knot.IntFramedLink.isIsotopicUnoriented_iff_isotopicB_toSphere b' b).2
        (hLB.symm.trans hG)))))

/-- A move in the sphere gives Kirby equivalent framed links of period one. -/
theorem IsMove.isKirbyEquivalent (h : IsMove L L')
    (hF : L.IsotopicB (Knot.IntFramedLink.ofPeriodOne F a).toSphere)
    (hG : L'.IsotopicB (Knot.IntFramedLink.ofPeriodOne G b).toSphere) :
    F.IsKirbyEquivalent G := by
  rcases h with h | h
  · exact h.isKirbyEquivalent hF hG
  · exact h.isKirbyEquivalent hF hG

end Kirby

end
