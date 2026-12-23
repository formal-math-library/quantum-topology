import Canon.Lemmas.ClassicalLanglands.DModule.PullbackOperator
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.OverInverseImage
import Canon.Lemmas.ClassicalLanglands.SixOperations.FibreChartExists
import Canon.Lemmas.ClassicalLanglands.SixOperations.RegularKoszulCoordinates
import Canon.Lemmas.ClassicalLanglands.SixOperations.RelativeDeRhamHom
import Canon.Lemmas.ClassicalLanglands.SixOperations.RelativeDeRhamInduced
import Canon.Lemmas.ClassicalLanglands.SixOperations.RelativeDeRhamInducedComplex
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferProjection

/-!
# The transfer bimodule of a smooth morphism is presented by the derivations along the fibres

On a chart adapted to a morphism of relative dimension `d`, the pullback of functions generates
`D_{X→Y}` and its annihilator is the left ideal of the derivations along the fibres. These commute,
are regular on the right and, on the germs of operators, on the left.

## Main results

* `SixOperations.exists_transfer_presentation`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands.SixOperations

open RightQuotient SheafRightQuotient RelativeDeRham

section Stalk

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) {U : Opens X}
  {d : ℕ} (a : Fin d → R.obj.obj (op U)) {x : X} (hx : x ∈ U)

/-- Regularity on small neighbourhoods gives regularity on the stalk of a sheaf. -/
theorem SheafRightQuotient.isStalkRegular_of_isLeftRegular (M : SheafOfModules.{u} R)
    (hM : ∀ W : Opens X, x ∈ W → ∃ (V : Opens X) (_ : V ≤ W) (hV : V ≤ U),
      x ∈ V ∧ IsLeftRegular (resElts R a hV) (M.val.obj (op V))) :
    IsStalkRegular R a hx M := by
  let e := (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit).app M
  let i := (DerivedTensor.moduleStalk R.obj x).mapIso ((SheafOfModules.forget R).mapIso e)
  exact (isStalkRegular_iff R a hx M).2 (((isStalkRegular_iff R a hx _).1
    (isStalkRegular_sheafification R a hx M.val hM)).of_retract i.inv_hom_id)

end Stalk

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} {f : X ⟶ Y}
  {d : ℕ} (c : FibreChart f d)

/-- The derivations along the fibres are regular on the germs of operators. -/
theorem FibreChart.isStalkRegular_ops {x : X.left} (hx : x ∈ c.source) :
    IsStalkRegular (differentialOperatorSheaf X) c.ops hx
      (SheafOfModules.unit (differentialOperatorSheaf X)) :=
  isStalkRegular_of_isLeftRegular _ _ hx _ fun W hxW => by
    obtain ⟨g, hgW, hxg⟩ := c.isAffineOpen_source.exists_basicOpen_le ⟨x, hxW⟩ hx
    refine ⟨X.left.basicOpen g, hgW, X.left.basicOpen_le g, hxg, ?_⟩
    have h : resElts (differentialOperatorSheaf X) c.ops (X.left.basicOpen_le g) =
        RightQuotient.ops (differentialFrameBasicOpen X c.isAffineOpen_source g c.sourceCoord)
          (Fin.natAdd c.dim) :=
      funext fun l => restrictOperators_op X c.isAffineOpen_source g c.sourceCoord _
    rw [h]
    exact isLeftRegular_op_self _ _ (Fin.natAdd_injective _ _)

/-- **The transfer bimodule on a chart.** The pullback of functions presents it by the derivations
along the fibres. -/
theorem FibreChart.isPresentedBy :
    IsPresentedBy (R' := inverseImageRing f.left.base (differentialOperatorSheaf Y).obj)
      ((transferBimodule f).overInverseImage (functionSetting_isSheaf f))
      (pullbackOperator f c.source) c.ops where
  killed l := transferLeftAction_op_pullbackOperator f c.isAffineOpen_source c.isAffineOpen_target
    c.source_le c.targetCoord c.sourceCoord finSumFinEquiv c.coord_castAdd l
  generates W hW t x hx := by
    obtain ⟨W', h, R, hxW', hR⟩ := exists_transferLeftAction_pullbackOperator_eq f
      c.isAffineOpen_source c.isAffineOpen_target c.source_le c.targetCoord c.sourceCoord
      finSumFinEquiv c.coord_castAdd hW t hx
    exact ⟨W', h, hxW', R, hR⟩
  relations W hW r hr x hx := by
    obtain ⟨W', h, hxW', hR⟩ := exists_restrictOperators_mem_span_op f c.isAffineOpen_source
      c.source_le c.targetCoord c.sourceCoord finSumFinEquiv c.coord_castAdd hW r hr hx
    refine ⟨W', h, hxW', Submodule.span_mono ?_ hR⟩
    rintro _ ⟨l, rfl⟩
    exact ⟨l, l.2, rfl⟩

variable (f d) [Smooth Y.hom] [SmoothOfRelativeDimension d f.left]

/-- **Presentations near every point.** -/
theorem exists_transfer_presentation (x : X.left) :
    ∃ (U : X.left.Opens) (hx : x ∈ U)
      (e : ((transferBimodule f).overInverseImage (functionSetting_isSheaf f)).carrier.obj (op U))
      (a : Fin d → (differentialOperatorSheaf X).obj.obj (op U)),
      IsPresentedBy (R' := inverseImageRing f.left.base (differentialOperatorSheaf Y).obj)
          ((transferBimodule f).overInverseImage (functionSetting_isSheaf f)) e a ∧
        (∀ i i', Commute (a i) (a i')) ∧
        IsLocallyRightRegular (differentialOperatorSheaf X) a ∧
        IsStalkRegular (differentialOperatorSheaf X) a hx
          (SheafOfModules.unit (differentialOperatorSheaf X)) := by
  obtain ⟨c, hx⟩ := exists_fibreChart f d x
  exact ⟨c.source, hx, pullbackOperator f c.source, c.ops, c.isPresentedBy, c.commute_ops,
    c.isLocallyRightRegular_ops, c.isStalkRegular_ops hx⟩

end ClassicalLanglands.SixOperations

end
