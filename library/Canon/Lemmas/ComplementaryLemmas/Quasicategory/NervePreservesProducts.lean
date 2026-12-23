import Canon.AlgebraicTopology.Quasicategory.ExactFunctor
import Canon.Lemmas.FurtherNotions.InfinityTests.FiniteCoproducts
import Canon.Lemmas.SSet.NerveOppositeCategory
import Mathlib.CategoryTheory.Limits.Preserves.Opposites

/-!
# The nerve of a functor that preserves finite products

## Main results

* `ComplementaryLemmas.preservesFiniteProducts_nerveMap`
-/

universe v u

open CategoryTheory Limits Simplicial SSet Opposite

namespace ComplementaryLemmas

variable {C D : Type (max u v)} [Category.{v} C] [Category.{v} D]

/-- **The nerve of a functor that preserves finite products preserves them.** -/
theorem preservesFiniteProducts_nerveMap (G : C ⥤ D) [PreservesFiniteProducts G] :
    SSet.PreservesFiniteProducts (nerveMap G) := by
  have h := (InfinityCat.preservesFiniteCoproducts_nerveMap_iff_limits G.op).2
    (preservesFiniteCoproducts_op G)
  have e : opFunctor.map (nerveMap G) =
      (nerveOppositeIso C).inv ≫ nerveMap G.op ≫ (nerveOppositeIso D).hom :=
    (Iso.eq_inv_comp _).2 rfl
  intro K _ _ p c hc
  rw [e]
  exact (mapsToColimit_of_isIso _ hc).comp fun c₁ h₁ ↦ (h K _ c₁ h₁).comp fun c₂ h₂ ↦
    mapsToColimit_of_isIso _ h₂

end ComplementaryLemmas
