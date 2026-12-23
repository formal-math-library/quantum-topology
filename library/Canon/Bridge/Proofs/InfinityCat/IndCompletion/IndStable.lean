import Canon.Bridge.Proofs.InfinityCat.IndCompletion.IndObjects
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Limits
import Canon.Lemmas.InfinityCat.SolutionSet.InitialVertex
import Canon.Lemmas.InfinityCat.Stable.IndOfRightExact
import Canon.Lemmas.InfinityCat.Stable.RightExactStable
import Canon.Lemmas.InfinityCat.Stable.StablePushouts
import Canon.Lemmas.InfinityCat.Stable.SuspensionCriterion
import Canon.Lemmas.InfinityCat.Stable.SuspensionTarget

/-!
# Ind-categories of small stable ∞-categories

For a small stable ∞-category `C` the presheaves preserving finite limits are the opposite of the
right exact maps from `C` to the opposite of the spaces.  These have a zero object and cofibres,
taken vertex by vertex, and their suspension is invertible because that of `C` is.

See more: Lurie, *Higher algebra*, Proposition 1.1.3.6 and Corollary 1.4.2.27.

## Main results

* `InfinityCat.hasFiniteColimits_op_kanComplexNerve`: finite limits of spaces.
* `InfinityFoundations.suspension_rightExactFunctors_op_spaces`: zero and suspension.
* `InfinityFoundations.isStableCategory_indCategory`: the theorem.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Cardinal
open InfinityCat

universe w

namespace InfinityCat

/-- The spaces have finite limits. -/
theorem hasFiniteColimits_op_kanComplexNerve :
    SSet.HasFiniteColimits SSet.kanComplexNerve.{w}.op := fun K _ p => by
  have : SSet.Quasicategory SSet.kanComplexNerve.{w} := SSet.quasicategory_kanComplexNerve
  have hK : ∀ n, Small.{w} (K.obj n) := fun n => Countable.toSmall (K.obj n)
  obtain ⟨h, x, hp, hh⟩ := hasColimitsOfShape_op hasSmallLimits_kanComplexNerve hK p
  obtain ⟨c, hc, hx⟩ := SSet.exists_coconeCylinder_eq (p := p) h x hp hh.1
  exact ⟨c, IsColimitCocone.sset (by rwa [hc, hx])⟩

end InfinityCat

namespace InfinityFoundations

variable {C : SSet.{w + 1}}

/-- The right exact maps from a stable ∞-category to the opposite of the spaces have a zero
object, cofibres and an invertible suspension. -/
theorem suspension_rightExactFunctors_op_spaces (hC : SSet.IsStableCategory C) :
    ∃ (_ : SSet.Quasicategory
        (SSet.rightExactFunctors C SSet.kanComplexNerve.{w}.op : SSet.{w + 1})),
      (∃ v, SSet.IsZeroVertex
        (SSet.rightExactFunctors C SSet.kanComplexNerve.{w}.op : SSet.{w + 1}) v) ∧
      IsEquivalence
        ((SSet.suspensionDiagrams
            (SSet.rightExactFunctors C SSet.kanComplexNerve.{w}.op : SSet.{w + 1})).ι ≫
          SSet.evalAt (SSet.rightExactFunctors C SSet.kanComplexNerve.{w}.op : SSet.{w + 1})
            (SSet.unitSquareVertex 1 1)) := by
  have := hC.quasicategory
  have : SSet.Quasicategory SSet.kanComplexNerve.{w} := SSet.quasicategory_kanComplexNerve
  have : SSet.Quasicategory SSet.kanComplexNerve.{w}.op := SSet.JoyalHorn.quasicategory_op
  exact ⟨inferInstance,
    exists_isZeroVertex_rightExactFunctors hasFiniteColimits_op_kanComplexNerve hC.exists_zero,
    isEquivalence_suspensionLastCorner_rightExactFunctors hC
      (isEquivalence_suspensionLastCorner hC) hasFiniteColimits_op_kanComplexNerve⟩

variable [∀ n, Small.{w} (C.obj n)]

/-- **The Ind-category of a small stable ∞-category is stable.** -/
theorem isStableCategory_indCategory (hC : SSet.IsStableCategory C)
    {hκ : (ℵ₀ : Cardinal.{w}).IsRegular} :
    SSet.IsStableCategory (SSet.indCategory C ℵ₀ hκ : SSet.{w + 1}) := by
  have := hC.quasicategory
  have hC' : SSet.IsStableCategory C.op.op := isStableCategory_op (isStableCategory_op hC)
  have := hC'.quasicategory
  obtain ⟨hq, h₀, hS⟩ := suspension_rightExactFunctors_op_spaces.{w} hC'
  have : SSet.Quasicategory SSet.kanComplexNerve.{w} := SSet.quasicategory_kanComplexNerve
  have : SSet.Quasicategory SSet.kanComplexNerve.{w}.op := SSet.JoyalHorn.quasicategory_op
  exact isStableCategory_indCategory_of_rightExactFunctors
    (fun F => mem_indCategory_iff_isLeftExact (hasFiniteColimits_of_stable hC))
    (isStableCategory_of_suspension h₀
      (exists_cofiber_rightExactFunctors hasFiniteColimits_op_kanComplexNerve hC'.exists_zero) hS)

end InfinityFoundations
