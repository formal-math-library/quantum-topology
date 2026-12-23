/-
The symmetric monoidal 3-category of conformal nets: proof.
-/
import Canon.Lemmas.FurtherTheory.ConformalNets.NetsTransformations
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionDefectVacuum.IsDefect
import Canon.Lemmas.FieldTheoryResults.ConformalNets.OperationsExist
import Canon.Lemmas.FieldTheoryResults.Dicategory.Forget
import Canon.FieldTheoryResults.ConformalNets.ThreeCategory.Statements
import Canon.Lemmas.FurtherTheory.ConformalNets.NetsDicategory

/-!
# The symmetric monoidal 3-category of conformal nets: proof

The proof of `FieldTheoryResults.ConformalNets.exists_symmetricMonoidalDicategory`.

* `FieldTheoryResults.ConformalNets.exists_symmetricMonoidalDicategory_proved`
-/

namespace FieldTheoryResults.ConformalNets

open CategoryTheory ConformalNet

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- **The symmetric monoidal 3-category of conformal nets** (Bartels, Douglas and Henriques): for
some choices of operations, nets, defects and sectors with spatial tensor products form a
dicategory object in symmetric monoidal categories, whose underlying one in categories has them
and the intertwiners as its cells.

Route: that of BDH IV, sections 2 and 3, with the results cited there proved in the library. Objects
of cells: finite nets are closed under tensor products (`exists_finiteNet_tensor`, as a tensor
product of irreducible nets of finite μ-index has finite μ-index by
`ConformalNet.Net.TensorProduct.muIndex_ne_top`), sources and targets are fibrations
(`exists_lift_defect`, `exists_lift_sector`), and the tensor products are those of
`ConformalNets.hasNetTensorCells`. Structure functors: fusion of defects over a finite net gives a
defect (`isDefect_fusion`), so operations exist (`nonempty_operations_of_isDefect`), and vertical
composition is monoidal by `Operations.verticalBraiding`. Coherence cells: the unitors and
associator of Connes fusion (`Operations.exists_isTopUnit`, `Operations.exists_isBottomUnit`,
`Operations.exists_isAssociatorIso`), the associator of fused defects
(`Operations.compAssociator_natural`, `Operations.compAssociator_pentagon`), the `1 ⊠ 1` isomorphism
of two fused vacuum sectors with a vacuum sector (`exists_vacuumFusion`), which is natural
(`Operations.respectsVacuumMaps_of_isPositive`) and multiplicative
(`Operations.IsPositive.isHorizontalInterchange`), and the quasi-identities of gap units
(`quasiIdentity_intertwines`, `rightQuasiIdentity_intertwines`). The lettered lemmas of the source
are `Operations.IsPositive.associative` (L: the `1 ⊠ 1` isomorphism is associative),
`Supplements.quasi_vacuum` (M: the quasi-identity at a vacuum sector),
`IsTripleAssociator.apply_firstUnit` (X: the `1 ⊠ 1` isomorphism respects quasi-identities) and
`Choices.leftPass_eq_flip_swap_expansion` (Z: the pass from the flip and the swap), the last three
with their mirror images; Haag duality is used as `exists_entry_blackEnd` and
`FieldTheoryResults.ConformalNets.exists_upper_of_commute_lower`. The axioms of a dicategory object are
collected in `LawfulChoices.dicategory`, and that its cells are the maps of the source in
`FurtherTheory.ConformalNets.isNetsDicategory`, from
`FurtherTheory.ConformalNets.isRightDewhiskerMap_dewhiskerRight` and its companions for dewhiskers,
switch and whisker associators, and `Supplements.ConformalNets.hasIdentityCells` for the cells
made of identity sectors. Departures: the choices (`ConformalNets.exists_choices`) take a gap shift
that is a commutator of diffeomorphisms with the distinguished implementations of commutators
(`exists_isCommutatorImplementer`) and conversions of its two collapses, so neither Mather's theorem
nor a lift to the universal central extension is needed; the `1 ⊠ 1` isomorphism is fixed by
positivity for real gap units (`exists_real_gapUnits`); dewhiskers and switch are not built by the
corner trick but given by the canonical interchange (`ConformalNets.exists_isInterchange`, with
`Operations.IsInterchangeIso.eq_of_value` for uniqueness), which is fixed by maps of sectors into
vacuum sectors, and their compatibility with tensor products is proved on operators
(`Choices.dewhiskerRightIso_isTwoIso`, `Choices.dewhiskerLeftIso_isTwoIso`,
`Choices.switchCellIso_isTwoIso`); the swap is the element given by Haag duality
(`Choices.existsUnique_swapElement`), for all nets at once; the passage from a dicategory object to
a tricategory is not used, as the latter is given by its cells (`Dicategory.forget`,
`HasNetCells.hasNetMorphisms`). -/
theorem exists_symmetricMonoidalDicategory_proved :
    ∃ (T : SpatialTensor) (O : Operations) (C : Dicategory ConcreteTwoCategory.smc.{1, 0}),
      HasNetTensorCells T C.toCells ∧ IsNetsDicategory O C.toTransformations ∧
        ∃ C' : Dicategory ConcreteTwoCategory.cat.{1, 0},
          C'.toTransformations = C.toTransformations.forget ∧ HasNetMorphisms C'.toCells := by
  obtain ⟨O⟩ : Nonempty Operations :=
    nonempty_operations_of_isDefect fun {A B C} D E F hF => by
      obtain ⟨φ⟩ := hF
      have := D.separable BiInterval.standard
      have := E.separable BiInterval.standard
      exact isDefect_fusion A.isConformal B.isConformal C.isConformal B.isFinite φ D.isDefect
        E.isDefect
  obtain ⟨C, rfl, hl, hr⟩ := exists_choices O
  let L : LawfulChoices := ⟨C, hl, hr⟩
  have h := FurtherTheory.ConformalNets.isNetsDicategory L
  obtain ⟨S, hS⟩ := h.tensor
  exact ⟨S, C.op, L.dicategory, hS, h, L.dicategory.forget, rfl,
    HasNetCells.hasNetMorphisms h.operations.cells⟩

end FieldTheoryResults.ConformalNets
