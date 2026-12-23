/-
The left identity pass as an invertible 2-morphism.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.PassTensorHom
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.PassTransformations

/-!
# The left identity pass is an invertible 2-morphism

The left identity pass respects tensor products of sectors, so it is an invertible 2-morphism when
the gap units are real and the presentations positive.

## Main results

* `FieldTheoryResults.ConformalNets.Choices.passL_isTwoIso`: the 2-morphism.
-/

noncomputable section

open ConformalNet VonNeumannAlgebra
open FieldTheoryResults.ConcreteTwoCategory (IsTwoIso)

namespace FieldTheoryResults.ConformalNets.Choices

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

variable (C : Choices) (b : C.op.VerticalBraiding)

/-- **The left identity pass is an invertible 2-morphism.** -/
theorem passL_isTwoIso (hab : C.leftFirst.IsPreserving ∧ C.leftSecond.IsPreserving)
    (hC : ∀ {A B N : FiniteNet} (D : Defect A B) (E : Defect B N),
      C.op.IsRealUnit B (C.leftGapUnit B) ∧
        C.op.IsPositive (C.leftGapUnit B) (C.presentation D E)) :
    IsTwoIso (C.operations C.middleSplitting b).passLSrc
      (C.operations C.middleSplitting b).passLTgt fun h => C.passLeft h :=
  C.passL_isTwoIso_of_tensor C.middleSplitting b fun x y m _ hm wF wk k hk =>
    C.passLeft_tensor hab hC x y m hm wF k wk hk

end FieldTheoryResults.ConformalNets.Choices

end
