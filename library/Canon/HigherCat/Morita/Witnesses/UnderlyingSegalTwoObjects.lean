import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.Lemmas.HigherCat.UnderlyingSegalTwoComplete
import Canon.Lemmas.HigherCat.UnderlyingSegalZero

/-!
# Objects of the underlying 2-fold Segal space of a discrete 2-uple Segal space

Let `V` be a 2-uple Segal space with discrete levels that is complete in both directions.  Its
underlying 2-fold Segal space is complete, so that its objects are equivalent exactly when they
lie in one component of the space of objects; and the space of objects is weakly equivalent to
the discrete set of objects of `V`.

* `HigherCat.surjective_objMap_and_isEquivalentObj_iff_underlyingSegal_two_comp_discrete`:
  every object of `V` comes from an object of the underlying 2-fold Segal space, and two objects
  of the latter are equivalent exactly when they have the same image in `V`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

/-- The objects of the underlying 2-fold Segal space of a 2-uple Segal space `V` with discrete
levels that is complete in both directions are the objects of `V`, up to equivalence: the
natural map is surjective on objects, and two objects are equivalent exactly when it sends them
to the same object of `V`. -/
theorem surjective_objMap_and_isEquivalentObj_iff_underlyingSegal_two_comp_discrete
    (V : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ Type u) (hX : IsNUpleSegal (V ⋙ discrete))
    (hc : ∀ i, SatisfiesCSS (V ⋙ discrete) i) :
    Function.Surjective (objMap ((underlyingSegalCounit 2).app (V ⋙ discrete))) ∧
      ∀ x y : ((underlyingSegal 2).obj (V ⋙ discrete)).Obj,
        IsEquivalentObj ((underlyingSegal 2).obj (V ⋙ discrete)) x y ↔
          objMap ((underlyingSegalCounit 2).app (V ⋙ discrete)) x =
            objMap ((underlyingSegalCounit 2).app (V ⋙ discrete)) y := by
  have hU := isCompleteNFoldSegal_underlyingSegal_two_comp_discrete V hX hc
  have hb := (isWeakEquivalence_underlyingSegalCounit_app_zeroIndex 2 (V ⋙ discrete)
    fun k => discrete_kanComplex _).bijective_mapπ₀
  refine ⟨fun s => ?_, fun x y => (isEquivalentObj_iff_of_isCompleteNFoldSegal hU x y).trans
    ⟨fun h => ?_, fun h => hb.1 ?_⟩⟩
  · obtain ⟨c, hs⟩ := hb.2 (SSet.π₀.mk s)
    induction c with | _ x
    exact ⟨x, congrArg (π₀DiscreteEquiv _) hs⟩
  · exact congrArg (π₀DiscreteEquiv _) (congrArg (SSet.mapπ₀
      (((underlyingSegalCounit 2).app (V ⋙ discrete)).app (op (zeroIndex 2)))) h)
  · exact congrArg SSet.π₀.mk h

end HigherCat
