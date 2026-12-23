/-
The sweep-around property from one map for each movie and the value of the loop.
-/
import Canon.FoamCategories.SweepAround
import Canon.Lemmas.FloerLinks.Ball.ChartLoop.Functor
import Canon.Lemmas.FloerLinks.Core.PictureAlgebra
import Canon.Lemmas.FloerLinks.MovieDegree.Movie
import Canon.Lemmas.FloerLinks.Picture.Existence

/-!
# The sweep-around property, assembled

With one map for each movie every cobordism of links of space has one map and the homology is
read bijectively at each picture.  So the sweep-around property is that the map of one track of
each loop is the identity.

## Main results

* `FloerLinks.SweepAssembly.sweepAround_isKhRMap_id_of_inputs`.
-/

open FoamCat Knot CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.SweepAssembly

/-- The whole statement, once movies have one map and the functor of isotopies sends sweep-around
loops to the identity. -/
theorem sweepAround_isKhRMap_id_of_inputs {N : ℕ} (hM : Ball.HasOneMovieMap N ℤ)
    (hloop : ∀ (hL : Ball.HasLinkMaps N ℤ) {n : ℕ}
      (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (c : EuclideanSpace ℝ (Fin 3)) (R : ℝ)
      (f : Knot.Link.Isotopy L L), IsSweepAround c R f →
        (Ball.linkFunctor hL n).map f = 𝟙 _)
    {n : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (c : EuclideanSpace ℝ (Fin 3))
    (R : ℝ) (f : Knot.Link.Isotopy L L) (hf : IsSweepAround c R f) :
    Nonempty (LinkPicture L) ∧
    (∀ P : LinkPicture L, Function.Bijective (LinkKhR.eval (N := N) (k := ℤ) P)) ∧
    (∃ S : Knot.LinkCobordism L L, S.IsTrackOf f) ∧
    ∀ S : Knot.LinkCobordism L L, S.IsTrackOf f →
      IsKhRMap N ℤ S (LinearMap.id : LinkKhR N ℤ L →ₗ[ℤ] LinkKhR N ℤ L) ∧
        ∀ g : LinkKhR N ℤ L →ₗ[ℤ] LinkKhR N ℤ L, IsKhRMap N ℤ S g → g = LinearMap.id := by
  have hD := Ball.hasMovieDegree N ℤ
  have hL : Ball.HasLinkMaps N ℤ :=
    Ball.hasLinkMaps (fun _ L => Picture.nonempty_linkPicture L) hM hD
  refine ⟨Picture.nonempty_linkPicture L, Ball.eval_bijective hM hD,
    ⟨f.track (Equiv.refl _) fun _ _ => rfl, f.isTrackOf_track _ _⟩, fun S hS => ?_⟩
  have hid : IsKhRMap N ℤ S (LinearMap.id : LinkKhR N ℤ L →ₗ[ℤ] LinkKhR N ℤ L) := by
    have h := Ball.isKhRMap_linkFunctor_map hL f hS
    rw [hloop hL L c R f hf] at h
    exact h
  obtain ⟨g₀, -, huniq⟩ := hL.existsUnique S
  exact ⟨hid, fun g hg => (huniq g hg).trans (huniq _ hid).symm⟩

end FloerLinks.SweepAssembly

end
