import Canon.Bridge.Proofs.InfinityCat.PrLLimits.Preimage
import Canon.Lemmas.InfinityCat.CommutativeModules.UnderlyingColimits
import Canon.Lemmas.InfinityCat.LeftModuleFamily.Conservative
import Canon.Lemmas.InfinityCat.Proofs.GeneratedTransformations

/-!
# Free modules generate the left modules in a presentable module

Let every object of the underlying infinity-category of a presentable module have a universal
arrow to the underlying object of left modules.  Then the left modules so obtained, the free
ones, generate the left modules over the set without points under pushouts and sequential
colimits, once these exist and the underlying object preserves the sequential ones.

See more: Lurie, *Higher algebra*, Proposition 4.7.3.14 and Corollary 4.2.3.3.

## Main results

* `InfinityCat.leftModuleFamily.generatesUnderColimits_free`
* `InfinityCat.small_of_mem_pushoutOrNatNerve`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- Pushouts and sequential colimits have small shapes. -/
theorem small_of_mem_pushoutOrNatNerve {K : SSet.{u}}
    (hK : K = (Λ[2, 0] : SSet.{u}) ∨ K = natNerve.{u}) (n : SimplexCategoryᵒᵖ) :
    Small.{w} (K.obj n) := by
  rcases hK with rfl | rfl
  exacts [inferInstance, small_natNerve n]

namespace leftModuleFamily

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  (A : (algebraObjects (associativeMonoidal q)) _⦋0⦌)

/-- **Free modules generate.** -/
theorem generatesUnderColimits_free (hM : IsPresentableCommutativeModule.{w} q s r)
    (F : (fibre s (NMarked.pt 0) : SSet.{u}) _⦋0⦌ →
      (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u}) _⦋0⦌)
    (hF : ∀ x, ∃ e : Edge x ((underlyingMap A).app _ (F x)),
      IsUniversalArrow (underlyingMap A) e)
    (hD : HasColimitsOfShape (Λ[2, 0] : SSet.{u})
      (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u}))
    (hDseq : HasColimitsOfShape natNerve.{u}
      (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u}))
    (hseq : PreservesColimitsOfShape natNerve.{u} (underlyingMap (q := q) (s := s) (r := r) A)) :
    GeneratesUnderColimits (fun K => K = (Λ[2, 0] : SSet.{u}) ∨ K = natNerve.{u})
      (Set.range F) := by
  have h : IsCommutativeModule q s r := hM.choose
  have := h.isCoCartesianFibration.1
  have := (isCoCartesianFibration_toBase A h).1
  have := quasicategory_fibre s (NMarked.pt 0)
  have := quasicategory_fibre (toBase q s r A) (NMarked.pt 0)
  exact generatesUnderColimits_of_universalArrows (isConservative_underlyingMap A h) F hF hD hDseq
    (hM.hasColimitsOfShape_fibre small_natNerve) hseq

end leftModuleFamily

end InfinityCat
