import Canon.Bordism.Higher.CobordismHypothesis.Proofs
import Canon.CobordismLow.Powers.Proofs.Continuous
import Canon.CobordismProgram.Excision.Proofs.ConstantDuals

/-!
# Maps of framed bordisms into grouplike Γ-spaces

A coherent map from the framed bordisms to a grouplike special `Γ`-space, regarded as a constant
diagram, is determined by its value at the point: this is the cobordism hypothesis for targets
that are `∞`-groupoids.

## Main results

* `CobordismProgram.isWeakEquivalence_evalAt_point`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord CobordismLow

noncomputable section

namespace CobordismProgram

-- The instance that the statement of the hypothesis elaborates to.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

variable {D : SegalGamma ⥤ SSet.{0}}

/-- Coherent maps from the framed bordisms to a grouplike special `Γ`-space are their values at
the point. -/
theorem isWeakEquivalence_evalAt_point (hD : IsSegalSpecial D)
    (hG : ∀ x, IsInvertibleObj (constantTarget 1 D) x) (n : ℕ) :
    HigherCat.IsWeakEquivalence (coherentNat.evalAt (F := Functor.uncurry.obj (PBordFrGamma n n))
      (G := Functor.uncurry.obj (constantTarget n D)) (objectIndex n) (PBordFrGamma.point n)) := by
  have hC := isSymmetricMonoidalComplete_constantTarget hD n
  have hev := ((cobordism_hypothesis_framed_proved n _ hC).2 (hasDuals_constantTarget hD hG n)).2
  have hpt := Bridge.isWeakEquivalence_precomp
    (α := symmMonoidalFun.pointCell (PBordFrGamma n n))
    (G := Functor.uncurry.obj (constantTarget n D))
    (fun d => have := isIso_pointCell_app n (PBordFrGamma n n) d
      isWeakEquivalence_of_isIso _) fun d => hD.kan d.1
  refine hpt.of_comp_left ?_
  refine Eq.subst ?_ hev
  refine (symmMonoidalFun.evalObj_eq _ _).trans (Eq.trans ?_
    (coherentNat.precomp_evalAt (symmMonoidalFun.pointCell (PBordFrGamma n n)) (objectIndex n)
      (PBordFrGamma.point n)).symm)
  rfl

end CobordismProgram
