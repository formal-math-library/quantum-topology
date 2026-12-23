import Canon.ChainFactorization.HomeoRelBoundary.Glue
import Canon.ChainFactorization.HomeoRelBoundary.Sanity
import Canon.Lemmas.BlobComplex.CircleGluing
import Canon.Lemmas.ChainFactorization.IntervalHomeo

/-!
# Tests for the homeomorphism induced by a gluing

* It is the one element lying over the given one, so it respects the product and the identity.
* It is injective, and closes up the interval to the circle sending a bend to a homeomorphism that
  moves a point.
-/

noncomputable section

open Set Topology BlobComplex BlobComplex.ManifoldSanity
open ChainFactorization.HomeoRelBoundarySanity (exists_ne_id mul_apply)

namespace ChainFactorization.GlueSanity

/-- The glued element lies over the given one. -/
theorem glue_proj : ∀ {X W : Manifold 1} (g : Gluing X W) (f : homeoRelBoundary X) (x : X),
    homeoRelBoundary.glue g f (g.proj x) = g.proj (f x) :=
  fun g f x => homeoRelBoundary.glueFun_proj g f x

/-- Only the glued element lies over the given one. -/
theorem glue_unique : ∀ {X W : Manifold 1} (g : Gluing X W) (f : homeoRelBoundary X)
    (h : homeoRelBoundary W), (∀ x, h (g.proj x) = g.proj (f x)) →
      h = homeoRelBoundary.glue g f := fun g f h hh => homeoRelBoundary.ext fun w => by
  obtain ⟨x, rfl⟩ := g.proj_surjective w
  exact (hh x).trans (glue_proj g f x).symm

/-- Gluing respects composition and the identity. -/
theorem glue_mul : ∀ {X W : Manifold 1} (g : Gluing X W) (f f' : homeoRelBoundary X),
    homeoRelBoundary.glue g (f * f') = homeoRelBoundary.glue g f * homeoRelBoundary.glue g f' ∧
      homeoRelBoundary.glue g 1 = (1 : homeoRelBoundary W) := fun g f f' =>
  ⟨(glue_unique g _ _ fun x => by
      rw [mul_apply, glue_proj, glue_proj]
      rfl).symm, (glue_unique g _ _ fun _ => rfl).symm⟩

/-- An element is determined by what it becomes after gluing. -/
theorem glue_injective : ∀ {X W : Manifold 1} (g : Gluing X W),
    Function.Injective (homeoRelBoundary.glue g) := by
  intro X W g f f' h
  refine homeoRelBoundary.ext fun x => ?_
  have hp : g.proj (f x) = g.proj (f' x) := by rw [← glue_proj, h, glue_proj]
  by_cases hx : x ∈ X.boundarySet
  · exact (f.2 x hx).trans (f'.2 x hx).symm
  · rcases (g.proj_eq_iff _ _).1 hp with h | ⟨p, ⟨hp', -⟩ | ⟨hp', -⟩⟩
    · exact h
    all_goals
      have hb : f x ∈ X.boundarySet := by rw [hp']; exact Subtype.prop _
      have : f x = x := f.1.injective (f.2 _ hb)
      exact absurd (this ▸ hb) hx

/-- The bump of the interval becomes a homeomorphism of the circle that moves a point. -/
theorem glue_closeUp : ∃ (f : homeoRelBoundary interval) (w : circle),
    homeoRelBoundary.glue closeUp f w ≠ w := by
  obtain ⟨f, t, ht⟩ := exists_ne_id
  refine ⟨f, closeUp.proj t, fun h => ?_⟩
  have h1 : homeoRelBoundary.glue closeUp f = 1 := by
    by_contra
    exact ht (by
      rcases (closeUp.proj_eq_iff _ _).1 ((glue_proj closeUp f t).symm.trans h) with
        h' | ⟨p, ⟨hp', -⟩ | ⟨hp', -⟩⟩
      · exact h'
      all_goals
        have hb : f (t : interval) ∈ interval.boundarySet := by rw [hp']; exact Subtype.prop _
        exact f.1.injective (f.2 _ hb))
  exact ht (congrFun (congrArg DFunLike.coe
    (glue_injective closeUp (h1.trans (glue_mul closeUp 1 1).2.symm))) t)

end ChainFactorization.GlueSanity

end
