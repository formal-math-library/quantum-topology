import Canon.Export.Higher.RightAnodyne
import Canon.Lemmas.InfinityCat.Descent.TerminalArrows
import Canon.Lemmas.InfinityCat.Limits.StronglyFinalOp
import Canon.Lemmas.InfinityCat.LocalObjects.OpHomotopyLifting
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.InitialTriples

/-!
# Final vertices of a quasicategory

The inclusion of a vertex in a quasicategory is right anodyne exactly when every boundary of a
simplex that ends in the vertex has a filler.  Both conditions are read in the opposite
quasicategory, where they say that the vertex is initial.

Original citation: Cisinski, Higher Categories and Homotopical Algebra, Theorem 4.3.11.
See more: Lurie, Kerodon, Corollaries 4.6.7.13, 4.6.7.24 (tags 02HK, 02J5).

## Main results

* `ComparisonTheorems.LimitOfDiagram.rightAnodyne_const_iff_isStronglyFinal`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat

namespace ComparisonTheorems.LimitOfDiagram

variable {K L C : SSet.{u}}

attribute [local instance] SSet.opFunctor_isEquivalence in
/-- A map is right anodyne exactly when its opposite is left anodyne. -/
theorem rightAnodyne_iff_leftAnodyne_op (i : K ⟶ L) :
    Export.rightAnodyne i ↔ SSet.leftAnodyne (opFunctor.map i) := by
  refine ⟨fun h X T q hq => (opEquivalence.toAdjunction.hasLiftingProperty_iff i q).2
    (h _ (isRightFibration_op hq)), fun h X T q hq => ⟨fun {a b} sq => ?_⟩⟩
  have := h _ (IsRightFibration.leftFibrations_opFunctor hq)
  have sq' : CommSq (opFunctor.map a) (opFunctor.map i) (opFunctor.map q) (opFunctor.map b) :=
    sq.map opFunctor
  refine ⟨⟨⟨opFunctor.preimage sq'.lift, opFunctor.map_injective ?_, opFunctor.map_injective ?_⟩⟩⟩
  · rw [Functor.map_comp, Functor.map_preimage, sq'.fac_left]
  · rw [Functor.map_comp, Functor.map_preimage, sq'.fac_right]

/-- **A vertex of a quasicategory is strongly final exactly when its inclusion is right
anodyne.** -/
theorem rightAnodyne_const_iff_isStronglyFinal [Quasicategory C] (x : C _⦋0⦌) :
    Export.rightAnodyne (SSet.const x : Δ[0] ⟶ C) ↔ IsStronglyFinal x := by
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  rw [rightAnodyne_iff_leftAnodyne_op, isStronglyFinal_iff_isStronglyInitial_op]
  have e : (stdSimplexOpIso 0).inv ≫ opFunctor.map (SSet.const x : Δ[0] ⟶ C) =
      SSet.yonedaEquiv.symm (opObjEquiv.symm x : C.op _⦋0⦌) := by
    refine (Equiv.eq_symm_apply _).2 ?_
    exact congrArg opObjEquiv.symm ((congrArg (fun φ : ⦋0⦌ ⟶ ⦋0⦌ => C.map φ.op x)
      (Subsingleton.elim _ (𝟙 _))).trans (Functor.map_id_apply C _ x))
  rw [← MorphismProperty.cancel_left_of_respectsIso SSet.leftAnodyne (stdSimplexOpIso 0).inv, e]
  exact ⟨isStronglyInitial_of_leftAnodyne, IsStronglyInitial.leftAnodyne⟩

end ComparisonTheorems.LimitOfDiagram
