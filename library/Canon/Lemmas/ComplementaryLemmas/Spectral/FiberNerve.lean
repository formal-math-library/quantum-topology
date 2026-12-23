import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.FiberedCategory.Fiber
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# The nerve of a fibre of a functor

The nerve of the fibre category of a functor is the fibre of the map of nerves.

## Main results

* `ComplementaryLemmas.isPullback_fiberNerve`
-/

universe u

open CategoryTheory Limits Simplicial SSet Opposite

namespace ComplementaryLemmas

variable {𝒳 B : Type u} [Category.{u} 𝒳] [Category.{u} B] (P : 𝒳 ⥤ B) (b : B)

/-- A simplex of the constant map at an object is the constant chain at that object. -/
theorem const_nerve_app {K : SSet.{u}} {n : SimplexCategoryᵒᵖ} (x : K.obj n) :
    (const (nerveEquiv.symm b) : K ⟶ nerve B).app n x = (Functor.const _).obj b :=
  rfl

/-- The nerve of the fibre category of a functor is the fibre of the map of nerves. -/
theorem isPullback_fiberNerve : IsPullback
    (nerveMap (Functor.Fiber.fiberInclusion : Functor.Fiber P b ⥤ 𝒳))
    (stdSimplex.isTerminalObj₀.from _) (nerveMap P)
    (const (nerveEquiv.symm b) : Δ[0] ⟶ nerve B) := by
  refine IsPullback.of_forall_isPullback_app fun n => ?_
  rw [Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · ext x
    exact (Functor.assoc x _ _).trans
      (congrArg (x ⋙ ·) (Functor.Fiber.fiberInclusion_comp_eq_const (p := P) (S := b)))
  · rintro x y ⟨h, -⟩
    have key {F G : Fin (n.unop.len + 1) ⥤ 𝒳} (h : F = G)
        (hF : F ⋙ P = (Functor.const _).obj b) (hG : G ⋙ P = (Functor.const _).obj b) :
        Functor.Fiber.inducedFunctor hF = Functor.Fiber.inducedFunctor hG := by
      subst h
      rfl
    have hc (z : Fin (n.unop.len + 1) ⥤ Functor.Fiber P b) :
        (z ⋙ Functor.Fiber.fiberInclusion) ⋙ P = (Functor.const _).obj b :=
      congrArg (z ⋙ ·) (Functor.Fiber.fiberInclusion_comp_eq_const (p := P) (S := b))
    exact key h (hc x) (hc y)
  · intro s t h
    exact ⟨Functor.Fiber.inducedFunctor (F := s) h, rfl,
      yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩

end ComplementaryLemmas
