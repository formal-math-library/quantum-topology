/-
The sweep-around property from the facts about loops that move one arc.
-/
import Canon.FoamCategories.SweepAround.Proofs.Assembly
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.Sweep

/-!
# The sweep-around property from loops that move one arc

With one map for each movie the functor of isotopies exists.  If it does not see the point at
infinity and forgets the loops of plane arcs in a ball, it sends the sweep-around loops, whose
arcs are unknotted, to the identity.

## Main results

* `FloerLinks.SweepAssembly.sweepAround_isKhRMap_id_of_loops`.
-/

open FoamCat Knot CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.SweepAssembly

/-- The whole statement from one map for each movie and the facts about loops. -/
theorem sweepAround_isKhRMap_id_of_loops {N : ℕ} (hM : Ball.HasOneMovieMap N ℤ)
    (hS : ∀ (hL : Ball.HasLinkMaps N ℤ) n, Lasagna.SphereBlind (Ball.linkFunctor hL n))
    (hB : ∀ (hL : Ball.HasLinkMaps N ℤ) n, SphereLoops.HasBallLoops (Ball.linkFunctor hL n))
    {n : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (c : EuclideanSpace ℝ (Fin 3))
    (R : ℝ) (f : Knot.Link.Isotopy L L) (hf : IsSweepAround c R f) :
    Nonempty (LinkPicture L) ∧
    (∀ P : LinkPicture L, Function.Bijective (LinkKhR.eval (N := N) (k := ℤ) P)) ∧
    (∃ S : Knot.LinkCobordism L L, S.IsTrackOf f) ∧
    ∀ S : Knot.LinkCobordism L L, S.IsTrackOf f →
      IsKhRMap N ℤ S (LinearMap.id : LinkKhR N ℤ L →ₗ[ℤ] LinkKhR N ℤ L) ∧
        ∀ g : LinkKhR N ℤ L →ₗ[ℤ] LinkKhR N ℤ L, IsKhRMap N ℤ S g → g = LinearMap.id :=
  sweepAround_isKhRMap_id_of_inputs hM
    (fun hL n _ c R f hf => SphereLoops.map_eq_id_of_isSweepAround (hS hL n) (hB hL n) c R f hf)
    L c R f hf

end FloerLinks.SweepAssembly

end
