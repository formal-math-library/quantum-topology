/-
Right modules as equivalences of bicategories.
-/
import Canon.Lemmas.DefectTQFT.Walls.FrobeniusTrace
import Canon.Lemmas.DefectTQFT.Walls.ModuleMorita.HomEquivalence
import Canon.Lemmas.DefectTQFT.Walls.ModuleMorita.Lift
import Canon.Lemmas.DefectTQFT.Walls.ModuleMorita.ModuleEquivalence
import Canon.Lemmas.DefectTQFT.Walls.ModuleMorita.Semisimple
import Canon.Lemmas.DefectTQFT.Walls.PhaseAlgebra
import Canon.Lemmas.DefectTQFT.Walls.TraceFrobenius
import Canon.Lemmas.TensorCat.UnitaryRestrict

/-!
# The pseudofunctors of right modules are biequivalences

In a fusion category over an algebraically closed field of characteristic zero:

* `DefectTQFT.Walls.nonempty_equivalence_iff_rightMod`: separable algebras are equivalent in the
  bicategory of algebras exactly when their categories of right modules are equivalent module
  categories.
* `DefectTQFT.Walls.semisimpleRightModules_isBiequivalence`: right modules restrict to a
  biequivalence from semisimple algebras to finite semisimple module categories.
* `DefectTQFT.Walls.frobeniusRightModules_isBiequivalence`: in a spherical fusion category they
  restrict to one from Δ-separable symmetric Frobenius algebras to module
  categories with a trace.
-/

universe w v u

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits MonoidalCategory MonObj
  ComonObj PivotalCategoryB
open TensorCat (RightMod IsSeparableAlgebra IsFusion)

attribute [local instance 2000] RightRigidCategory.rightDual

namespace DefectTQFT.Walls

open ModuleMorita

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory.{v} C] [MonoidalPreadditive C] [MonoidalLinear k C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- Separable algebras are equivalent by bimodules exactly when their categories of right modules
are equivalent module categories. -/
theorem nonempty_equivalence_iff_rightMod {A B : AlgebraBicat C}
    (hA : IsSeparableAlgebra A.toMon.X) (hB : IsSeparableAlgebra B.toMon.X) :
    Nonempty (Bicategory.Equivalence A B) ↔
      TensorCat.IsModuleEquivalent k C (RightMod A.toMon.X) (RightMod B.toMon.X) :=
  (nonempty_equivalence_map_iff (rightModules (k := k) (C := C))
    (rightModules_mapFunctor_isEquivalence k hA) (rightModules_mapFunctor_isEquivalence k hA)
    (rightModules_mapFunctor_isEquivalence k hB)
    (rightModules_mapFunctor_isEquivalence k hB)).symm.trans
    (nonempty_equivalence_iff_isModuleEquivalent _ _)

/-- The same between algebras given on their objects. -/
theorem nonempty_equivalence_of_iff_rightMod {X Y : C} [MonObj X] [MonObj Y]
    (hX : IsSeparableAlgebra X) (hY : IsSeparableAlgebra Y) :
    Nonempty (Bicategory.Equivalence (AlgebraBicat.of X) (AlgebraBicat.of Y)) ↔
      TensorCat.IsModuleEquivalent k C (RightMod X) (RightMod Y) :=
  nonempty_equivalence_iff_rightMod k (A := AlgebraBicat.of X) (B := AlgebraBicat.of Y) hX hY

variable [IsAlgClosed k] [CharZero k]

section Semisimple

variable [IsFusion k C]

/-- The module category of a semisimple algebra. -/
noncomputable abbrev semisimpleModuleCategory (A : SemisimpleAlgebra C) :
    SemisimpleModuleCategory.{w, v, max u v} k C :=
  have := A.isSemisimple
  have h := isSeparableAlgebra_of_isSemisimple k A.toAlgebraBicat.toMon.X
  { toLinearModuleCat := RightModules.category k A.toAlgebraBicat
    isFiniteAbelian := TensorCat.RightMod.isFiniteAbelian_of_isSeparableAlgebra k h
    isSemisimple := TensorCat.RightMod.isSemisimple_of_isSeparableAlgebra k h }

omit [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- Every finite semisimple module category is equivalent to the right modules of a semisimple
algebra. -/
theorem exists_semisimpleAlgebra_equivalence (M : SemisimpleModuleCategory.{w, v, max u v} k C) :
    ∃ A : SemisimpleAlgebra C, Nonempty (Bicategory.Equivalence
      (RightModules.category k A.toAlgebraBicat) M.toLinearModuleCat) := by
  have := M.isFiniteAbelian
  have := M.isSemisimple
  have := TensorCat.isModuleCategory_of_isSemisimple k C M.toLinearModuleCat.carrier
  obtain ⟨X, hX, hsep, hM⟩ :=
    exists_separableAlgebra_isModuleEquivalent k (C := C) (M := M.toLinearModuleCat.carrier)
  obtain ⟨e⟩ := (nonempty_equivalence_iff_isModuleEquivalent M.toLinearModuleCat
    (RightModules.category k (AlgebraBicat.of X))).2 hM
  exact ⟨⟨AlgebraBicat.of X, TensorCat.RightMod.isSemisimple_of_isSeparableAlgebra k hsep⟩,
    ⟨Bicategory.Equivalence.mkOfAdjointifyCounit e.counit.symm e.unit.symm⟩⟩

/-- Right modules restricted to semisimple algebras, with values in finite semisimple module
categories. -/
noncomputable def semisimpleRightModules :
    Pseudofunctor (SemisimpleAlgebraBicat C) (ModuleCategoryBicat.{w, v, max u v} k C) :=
  (liftInduced (rightModules (k := k) (C := C))
      (SemisimpleAlgebra.toAlgebraBicat : SemisimpleAlgebra C → AlgebraBicat C)).comp
    (reindex (g := SemisimpleModuleCategory.toLinearModuleCat)
      (semisimpleModuleCategory k (C := C))).toPseudofunctor

/-- Right modules restricted to semisimple algebras lie over right modules. -/
theorem semisimpleRightModules_comp_forget :
    (semisimpleRightModules k (C := C)).comp InducedBicategory.forget.toPseudofunctor =
      InducedBicategory.forget.toPseudofunctor.comp (rightModules (k := k) (C := C)) :=
  (comp_reindex_forget (g := SemisimpleModuleCategory.toLinearModuleCat) _).trans
    (liftInduced_comp_forget _ _)

/-- Right modules are a biequivalence from semisimple algebras to finite semisimple module
categories. -/
theorem semisimpleRightModules_isBiequivalence :
    (semisimpleRightModules k (C := C)).IsBiequivalence := by
  refine ⟨fun M => ?_, fun x y => ?_⟩
  · obtain ⟨A, hA⟩ := exists_semisimpleAlgebra_equivalence k M
    exact ⟨A, nonempty_equivalence_induced_iff.2 hA⟩
  · have hx := @isSeparableAlgebra_of_isSemisimple C _ _ k _ _ _ _ _ _ _ _
      (SemisimpleAlgebra.toAlgebraBicat x).toMon.X _ x.isSemisimple
    exact comp_mapFunctor_isEquivalence _ _
      (liftInduced_mapFunctor_isEquivalence _ _ (rightModules_mapFunctor_isEquivalence k hx))
      (reindex_mapFunctor_isEquivalence _ _ _)

end Semisimple

section Frobenius

variable [RightRigidCategory C] [PivotalCategoryB C] [TensorCat.IsSphericalFusion k C]

/-- The traced module category of a symmetric Frobenius algebra, the trace being chosen among
those that are the left trace of the underlying morphisms. -/
noncomputable abbrev tracedModuleCategory (F : SymmetricFrobeniusAlgebra C) :
    TracedModuleCategory.{w, v, max u v} k C :=
  have h := isSeparableAlgebra_of_comul_mul F.isDeltaSeparableSymmetric.comul_mul
  { toLinearModuleCat := RightModules.category k F.toAlgebraBicat
    isFiniteAbelian := TensorCat.RightMod.isFiniteAbelian_of_isSeparableAlgebra k h
    isSemisimple := TensorCat.RightMod.isSemisimple_of_isSeparableAlgebra k h
    moduleTrace := (exists_moduleTrace_rightMod k F.isDeltaSeparableSymmetric).choose }

omit [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- Every module category with a trace is equivalent to the right modules of a Δ-separable
symmetric Frobenius algebra. -/
theorem exists_symmetricFrobeniusAlgebra_equivalence
    (M : TracedModuleCategory.{w, v, max u v} k C) :
    ∃ F : SymmetricFrobeniusAlgebra C, Nonempty (Bicategory.Equivalence
      (RightModules.category k F.toAlgebraBicat) M.toLinearModuleCat) := by
  have := M.isFiniteAbelian
  have := M.isSemisimple
  have := TensorCat.isModuleCategory_of_isSemisimple k C M.toLinearModuleCat.carrier
  obtain ⟨X, hX, hds, hM⟩ := exists_frobenius_isModuleEquivalent k M.moduleTrace
  let F : SymmetricFrobeniusAlgebra C := ⟨X, hds⟩
  obtain ⟨e⟩ := (nonempty_equivalence_iff_isModuleEquivalent M.toLinearModuleCat
    (RightModules.category k F.toAlgebraBicat)).2 hM
  exact ⟨F, ⟨Bicategory.Equivalence.mkOfAdjointifyCounit e.counit.symm e.unit.symm⟩⟩

/-- Right modules restricted to Δ-separable symmetric Frobenius algebras, with values in
module categories with a trace. -/
noncomputable def frobeniusRightModules :
    Pseudofunctor (FrobeniusAlgebraBicat C) (TracedModuleCategoryBicat.{w, v, max u v} k C) :=
  (liftInduced (rightModules (k := k) (C := C))
      (SymmetricFrobeniusAlgebra.toAlgebraBicat :
        SymmetricFrobeniusAlgebra C → AlgebraBicat C)).comp
    (reindex (g := fun M : TracedModuleCategory.{w, v, max u v} k C => M.toLinearModuleCat)
      (tracedModuleCategory k (C := C))).toPseudofunctor

omit [IsAlgClosed k] [CharZero k] in
/-- Right modules restricted to Frobenius algebras lie over right modules. -/
theorem frobeniusRightModules_comp_forget :
    (frobeniusRightModules k (C := C)).comp InducedBicategory.forget.toPseudofunctor =
      InducedBicategory.forget.toPseudofunctor.comp (rightModules (k := k) (C := C)) :=
  (comp_reindex_forget
    (g := fun M : TracedModuleCategory.{w, v, max u v} k C => M.toLinearModuleCat) _).trans
    (liftInduced_comp_forget _ _)

/-- Right modules are a biequivalence from Δ-separable symmetric Frobenius algebras to
module categories with a trace. -/
theorem frobeniusRightModules_isBiequivalence :
    (frobeniusRightModules k (C := C)).IsBiequivalence := by
  refine ⟨fun M => ?_, fun x y => ?_⟩
  · obtain ⟨X, hX⟩ := exists_symmetricFrobeniusAlgebra_equivalence k M
    exact ⟨X, nonempty_equivalence_induced_iff.2 hX⟩
  · let X : SymmetricFrobeniusAlgebra C := x
    have hx : IsSeparableAlgebra X.toAlgebraBicat.toMon.X :=
      isSeparableAlgebra_of_comul_mul X.isDeltaSeparableSymmetric.comul_mul
    exact comp_mapFunctor_isEquivalence _ _
      (liftInduced_mapFunctor_isEquivalence _ _ (rightModules_mapFunctor_isEquivalence k hx))
      (reindex_mapFunctor_isEquivalence _ _ _)

end Frobenius

end DefectTQFT.Walls
