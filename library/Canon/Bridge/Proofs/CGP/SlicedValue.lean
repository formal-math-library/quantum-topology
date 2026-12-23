import Canon.Bridge.Proofs.CGP.SlicedFunctor
import Canon.Bridge.Proofs.CGP.Trace
import Canon.Bridge.Proofs.TensorCat.RibbonCategory
import Canon.Other.Proofs.QuantumInvariant.KirbyColouredValue

/-!
# Values of expressions coloured by weight modules

A renormalised value of a closed expression in elementary graphs coloured by weight modules is
the projective renormalised value of the translation of every sliced diagram of its class.

## Main definitions and results

* `CGP.Bridge.transfer r`: the correspondence of weight modules keeps twist and duals.
* `CGP.Bridge.isProjectiveRenormalizedValue_mapDiagram`.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open QuantumGroup UnrolledSl2

namespace CGP.Bridge

variable {r : ℕ} [r.AtLeastTwo]

variable (r) in
/-- The twist of the weight modules is a ribbon structure. -/
theorem isRibbon_twist : TensorCat.IsRibbon (WeightModuleB.twist r) :=
  (exists_isModifiedTrace r).choose_spec.1.1

variable (r) in
/-- The weight modules as a ribbon category of the other part of the library. -/
abbrev weightRibbon : Canon.RibbonCategory (WeightModuleB r) :=
  TensorCat.toOtherRibbonCategory (WeightModuleB.twist r) (isRibbon_twist r)

attribute [local instance] weightRibbon

variable (r) in
/-- The correspondence of weight modules keeps the twist and the duals. -/
def transfer : RibbonTransfer (toOtherModule r) where
  dual X := (dualComparison X).symm
  map_coevaluation X := otherHom_ext (LinearMap.ext fun z => by
    have hc := LinearMap.congr_fun (linearMap_coevaluation X) z
    refine Eq.trans ?_ hc.symm
    exact LinearMap.congr_fun (TensorProduct.map_id) ((η_ X Xᘁ).hom.1 z))
  map_evaluation X := otherHom_ext (TensorProduct.ext' fun φ x =>
    (LinearMap.congr_fun (linearMap_evaluation X) (φ ⊗ₜ x)).symm)
  map_twist X := map_twist X

/-- A renormalised value of a closed expression is the projective renormalised value of the
translated sliced diagrams of its class. -/
theorem isProjectiveRenormalizedValue_mapDiagram
    {t : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ}
    (ht : IsModifiedTrace r t)
    {E : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    {x : ℂ} (hx : RibbonDiagramB.IsRenormalizedValue (WeightModuleB.twist r)
      (isProjective (WeightModuleB r)) t E x)
    {d : Canon.ClosedRibbonGraphDiagram (WeightModuleB r)}
    (hd : Canon.SlicedTangle.DiagramCategory.homMk (X := 𝟙_ _) (Y := 𝟙_ _) d =
      RibbonDiagramB.OtherBridge.sliced E) :
    Canon.UnrolledWeightModule.IsProjectiveRenormalizedValue r ((transfer r).mapDiagram d) x := by
  refine ⟨Canon.UnrolledWeightModule.projectiveTrace r,
    Canon.UnrolledWeightModule.isModifiedTrace_projectiveTrace, fun α hα h => ?_, ?_⟩
  · exact Canon.UnrolledWeightModule.projectiveTrace_highestWeightModule hα _
  · have hx' := RibbonDiagramB.OtherBridge.isRenormalizedValue_of_sliced (WeightModuleB.twist r)
      (fun _ => rfl) hx hd
    exact (transfer r).isRenormalizedValue_mapDiagram
      (fun V hV => (projective_toOtherObj_iff V).2 hV)
      (fun V hV f => (trace_eq ht ⟨V, hV⟩ f _).symm) hx'

end CGP.Bridge
