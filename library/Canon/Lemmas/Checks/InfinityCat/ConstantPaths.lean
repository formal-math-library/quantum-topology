import Canon.Lemmas.AlgebraicTopology.KanRealization.PathFibration
import Canon.Lemmas.FurtherTheory.InfinityCat.EdgeValueClasses

/-!
# Arrows with constant paths

A point of a space of arrows of a simplicial space is an arrow with paths from the given objects to
its ends.  If the spaces are fibrant, so that the map of an arrow to its two ends is a Kan
fibration, the paths may be taken constant.

## Main results

* `Checks.ConstantPaths.exists_π₀_mk_point_eq_of_fibration`: each component of a space of arrows
  has an arrow with constant paths.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open HomotopicalAlgebra HigherCat
open scoped SSet.modelCategoryQuillen

namespace Checks.ConstantPaths

/-- **In a fibrant simplicial space every arrow with paths at its ends is equivalent to one with
constant paths.** -/
theorem exists_π₀_mk_point_eq_of_fibration (Z : SimplicialObject SSet.{u})
    [SSet.KanComplex (Z _⦋1⦌)] [SSet.KanComplex (Z _⦋0⦌)]
    (hZ : Fibration (lift (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)))
    {x y : (Z _⦋0⦌) _⦋0⦌} (l : (mapSpace Z x y) _⦋0⦌) :
    ∃ (g : (Z _⦋1⦌) _⦋0⦌) (hs : edgeSource Z g = x) (ht : edgeTarget Z g = y),
      SSet.π₀.mk l = SSet.π₀.mk (mapSpace.point Z g hs ht) := by
  refine FurtherTheory.exists_π₀_mk_point_eq Z (fun a p q hp hq => ?_) l
  rw [show intervalVertex 0 = (SSet.stdSimplex.{u}.δ (1 : Fin 2)) from
    SSet.stdSimplex.δ_one_eq_const.symm] at hp hq ⊢
  have := anodyneExtensions_stdSimplex_δ_one.{u} _ ((fibration_iff _).1 hZ)
  have sq : CommSq (SSet.const a) (SSet.stdSimplex.δ (1 : Fin 2)) (lift (Z.map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
      (lift p q) := ⟨by
    rw [comp_lift, comp_lift, SSet.const_comp, SSet.const_comp]
    exact congrArg₂ lift hp.symm hq.symm⟩
  refine ⟨sq.lift, sq.fac_left, ?_, ?_⟩
  · simpa using congrArg (· ≫ fst _ _) sq.fac_right
  · simpa using congrArg (· ≫ snd _ _) sq.fac_right

end Checks.ConstantPaths
