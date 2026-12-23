/-
Traced module categories and Frobenius algebras, up to equivalence.
-/
import Canon.Lemmas.Bicategory.SimpleClassCount
import Canon.Lemmas.DefectTQFT.Walls.ModuleMorita.Biequivalence

/-!
# Module categories with a trace and Frobenius algebras

In a spherical fusion category over an algebraically closed field of characteristic zero, module
categories with a trace up to equivalence are Δ-separable symmetric Frobenius
algebras up to equivalence by bimodules.

* `DefectTQFT.Walls.exists_tracedModuleCategory`: every algebra has its module category.
* `DefectTQFT.Walls.exists_symmetricFrobeniusAlgebra`: every module category has an algebra.
* `DefectTQFT.Walls.nonempty_equivalence_iff_tracedModuleCategory`: algebras are equivalent
  exactly when module categories equivalent to their right modules are.
-/

universe w v u

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits MonoidalCategory
open TensorCat (RightMod IsModuleEquivalent)

attribute [local instance 2000] RightRigidCategory.rightDual

namespace DefectTQFT.Walls

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory.{v} C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  [RightRigidCategory C] [PivotalCategoryB C] [TensorCat.IsSphericalFusion k C]

omit [IsAlgClosed k] [CharZero k] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The right modules over an algebra are equivalent to a module category with a trace. -/
theorem exists_tracedModuleCategory (F : SymmetricFrobeniusAlgebra C) :
    ∃ N : TracedModuleCategory.{w, v, max u v} k C,
      IsModuleEquivalent k C N.toLinearModuleCat.carrier (RightMod F.obj) :=
  ⟨tracedModuleCategory k F, (nonempty_equivalence_iff_isModuleEquivalent _
    (RightModules.category k F.toAlgebraBicat)).1 ⟨Bicategory.Equivalence.id _⟩⟩

omit [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- Every module category with a trace is equivalent to the right modules of an algebra. -/
theorem exists_symmetricFrobeniusAlgebra (N : TracedModuleCategory.{w, v, max u v} k C) :
    ∃ F : SymmetricFrobeniusAlgebra C,
      IsModuleEquivalent k C N.toLinearModuleCat.carrier (RightMod F.obj) := by
  obtain ⟨F, h⟩ := exists_symmetricFrobeniusAlgebra_equivalence k N
  exact ⟨F, (nonempty_equivalence_iff_isModuleEquivalent _
    (RightModules.category k F.toAlgebraBicat)).1 (nonempty_equivalence_symm h)⟩

omit [IsAlgClosed k] [CharZero k] [TensorCat.IsSphericalFusion k C] in
/-- Algebras are equivalent exactly when module categories equivalent to their right modules
are. -/
theorem nonempty_equivalence_iff_tracedModuleCategory {F F' : SymmetricFrobeniusAlgebra C}
    {N N' : TracedModuleCategory.{w, v, max u v} k C}
    (h : IsModuleEquivalent k C N.toLinearModuleCat.carrier (RightMod F.obj))
    (h' : IsModuleEquivalent k C N'.toLinearModuleCat.carrier (RightMod F'.obj)) :
    Nonempty (Bicategory.Equivalence F.toAlgebraBicat F'.toAlgebraBicat) ↔
      IsModuleEquivalent k C N.toLinearModuleCat.carrier N'.toLinearModuleCat.carrier := by
  have hF := isSeparableAlgebra_of_comul_mul F.isDeltaSeparableSymmetric.comul_mul
  have hF' := isSeparableAlgebra_of_comul_mul F'.isDeltaSeparableSymmetric.comul_mul
  have e := (nonempty_equivalence_iff_isModuleEquivalent N.toLinearModuleCat
    (RightModules.category k F.toAlgebraBicat)).2 h
  have e' := (nonempty_equivalence_iff_isModuleEquivalent N'.toLinearModuleCat
    (RightModules.category k F'.toAlgebraBicat)).2 h'
  rw [← nonempty_equivalence_iff_isModuleEquivalent N.toLinearModuleCat N'.toLinearModuleCat]
  refine (nonempty_equivalence_of_iff_rightMod k hF hF').trans
    ((nonempty_equivalence_iff_isModuleEquivalent (RightModules.category k F.toAlgebraBicat)
      (RightModules.category k F'.toAlgebraBicat)).symm.trans ⟨fun g => ?_, fun g => ?_⟩)
  · exact nonempty_equivalence_trans (nonempty_equivalence_trans e g)
      (nonempty_equivalence_symm e')
  · exact nonempty_equivalence_trans (nonempty_equivalence_trans (nonempty_equivalence_symm e) g)
      e'

end DefectTQFT.Walls
