import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferFormFrame

/-!
# Frames of top forms on basic opens

The coordinates of a chart restricted to a basic open give the same coordinate fields, hence the
same frame of top forms, on the opens inside it. So the identification of the left transfer
bimodule with the operators on functions does not change when the charts shrink to basic opens.

## Main results

* `ClassicalLanglands.formCoordEquiv_basicOpen`.
* `ClassicalLanglands.transferFormEquiv_basicOpen`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace DerivedGeometry

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {n : ℕ} {W : X.left.Opens} (hW : IsAffineOpen W) (c : CoordinateSystem k Γ(X.left, W) (Fin n))
  (g : Γ(X.left, W))

/-- The coordinate fields of a basic open are those of the chart. -/
theorem coordinateField_basicOpen {V : X.left.Opens} (hV : V ≤ X.left.basicOpen g) (i : Fin n) :
    coordinateField (hW.basicOpen g) (basicOpenCoordinates X hW g c) hV i =
      coordinateField hW c (hV.trans (X.left.basicOpen_le g)) i := by
  refine Subtype.ext ?_
  change restrictOperators X hV ((differentialFrameBasicOpen X hW g c).op i) =
    restrictOperators X (hV.trans (X.left.basicOpen_le g)) ((differentialFrameOn X hW c).op i)
  rw [← restrictOperators_op]
  rfl

variable [Smooth X.hom] (hn : W ≤ dimensionLocus X n)
  (hn' : X.left.basicOpen g ≤ dimensionLocus X n)

/-- The frame of top forms of a basic open is that of the chart. -/
theorem formCoordEquiv_basicOpen {V : X.left.Opens} (hV : V ≤ X.left.basicOpen g) :
    formCoordEquiv (hW.basicOpen g) (basicOpenCoordinates X hW g c) hn' hV =
      formCoordEquiv hW c hn (hV.trans (X.left.basicOpen_le g)) :=
  LinearEquiv.ext fun η => congrArg (η.eval n ⟨V, le_inf le_rfl (hV.trans hn')⟩)
    (funext (coordinateField_basicOpen hW c g hV))

variable {Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] (f : X ⟶ Y) {m : ℕ} {V : Y.left.Opens}
  (hV : IsAffineOpen V) (d : CoordinateSystem k Γ(Y.left, V) (Fin m)) (hm : V ≤ dimensionLocus Y m)
  (h : Γ(Y.left, V)) (hm' : Y.left.basicOpen h ≤ dimensionLocus Y m)

/-- **The left transfer bimodule in frames does not depend on shrinking the charts to basic
opens.** -/
theorem transferFormEquiv_basicOpen {U : X.left.Opens} (hU : U ≤ X.left.basicOpen g)
    (hUY : U ≤ f.left ⁻¹ᵁ Y.left.basicOpen h) (hU' : U ≤ W) (hUY' : U ≤ f.left ⁻¹ᵁ V)
    (φ : (formSetting f).operators U) :
    transferFormEquiv f (hW.basicOpen g) (basicOpenCoordinates X hW g c) hn' (hV.basicOpen h)
        (basicOpenCoordinates Y hV h d) hm' hU hUY φ =
      transferFormEquiv f hW c hn hV d hm hU' hUY' φ := by
  refine OperatorSetting.operators_ext fun p (a : Γ(Y.left, p.1.1)) => ?_
  refine (transferFormEquiv_apply f _ _ hn' _ _ hm' hU hUY φ p a).trans
    (Eq.trans ?_ (transferFormEquiv_apply f hW c hn hV d hm hU' hUY' φ p a).symm)
  rw [formCoordEquiv_basicOpen hW c g hn hn', formCoordEquiv_basicOpen hV d h hm hm']
  refine congrArg (formCoordEquiv hW c hn (p.2.1.trans hU')) ?_
  let q : OperatorIndex f.left.base U := OperatorSetting.shrink hUY' p
  let q' : OperatorIndex f.left.base U := OperatorSetting.shrink hUY p
  have hle : q'.1.1 ≤ q.1.1 := inf_le_inf_left _ (Y.left.basicOpen_le h)
  refine ((φ.2.1 q q' hle le_rfl _).trans (congrArg (φ.1 q') ?_)).symm
  exact (formCoordEquiv_symm_restrict hV d hm inf_le_right hle _).trans
    (congrArg (formCoordEquiv hV d hm (hle.trans inf_le_right)).symm
      (restrictSections_restrictSections Y inf_le_left hle a))

end ClassicalLanglands
