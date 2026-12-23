import Canon.ClassicalLanglands.DModule.HolonomicComplexes
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.SingleHomology
import Canon.Lemmas.ClassicalLanglands.SixOperations.HolonomicClosure
import Canon.Lemmas.ClassicalLanglands.SixOperations.TensorPreservationExact
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# The derived tensor product of two modules

The tensor product over `k` of two D-modules in degree zero is the module `E` of pairs in degree
zero, so the cohomology of their derived tensor product over `O` is that of the bidifferential
operators tensored with the resolution of `E`. It vanishes in positive degrees; if it is holonomic
and vanishes in low degrees, the derived tensor product is a holonomic complex.

## Main results

* `ClassicalLanglands.isZero_externalTensor_single_X`
* `ClassicalLanglands.nonempty_homology_derivedTensorProduct_single_iso`
* `ClassicalLanglands.holonomicComplexes_derivedTensorProduct_single_of_homology`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  HomologicalComplex

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (M N : SheafOfModules.{u} (differentialOperatorSheaf X))

/-- The pair of two modules in degree zero. -/
abbrev singlePair :
    CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ ×
      CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ :=
  ((single _ (ComplexShape.up ℤ) 0).obj M, (single _ (ComplexShape.up ℤ) 0).obj N)

/-- The tensor product over `k` of two modules in degree zero is zero in other degrees. -/
theorem isZero_externalTensor_single_X {n : ℤ} (hn : n ≠ 0) :
    IsZero (((externalTensor X).obj (singlePair M N)).X n) := by
  refine (biModuleSheafify X).map_isZero (X := externalObj _ _ n) ((IsZero.iff_id_eq_zero _).2 ?_)
  ext U z
  refine DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (externalSections_ext
    (f := 𝟙 ((externalSections (singlePair M N).1 (singlePair M N).2 U.unop).X n)) (g := 0)
    fun p q h a b => ?_)) z
  have hz : ∀ (i : ℤ) (P : SheafOfModules.{u} (differentialOperatorSheaf X)), i ≠ 0 →
      IsZero ((linearComplex ((single _ (ComplexShape.up ℤ) 0).obj P) U.unop).X i) :=
    fun i P hi => (linearSections X U.unop).map_isZero
      (isZero_single_obj_X (ComplexShape.up ℤ) 0 P i hi)
  change externalTmul _ _ h a b = 0
  rcases eq_or_ne p 0 with hp | hp
  · have := ModuleCat.subsingleton_of_isZero (hz q N (by omega))
    rw [externalTmul, Subsingleton.elim (α := (linearComplex _ U.unop).X q) b 0]
    exact (congrArg _ (TensorProduct.tmul_zero _ _)).trans (map_zero _)
  · have := ModuleCat.subsingleton_of_isZero (hz p M hp)
    rw [externalTmul, Subsingleton.elim (α := (linearComplex _ U.unop).X p) a 0]
    exact (congrArg _ (TensorProduct.zero_tmul _ _)).trans (map_zero _)

/-- The module of pairs of two modules. -/
abbrev externalModuleOfPair : SheafOfModules.{u} (biOperatorSheaf X) :=
  ((externalTensor X).obj (singlePair M N)).X 0

/-- The tensor product over `k` of two modules in degree zero is the module of pairs in degree
zero. -/
def externalTensorSingleIso :
    (externalTensor X).obj (singlePair M N) ≅
      (single _ (ComplexShape.up ℤ) 0).obj (externalModuleOfPair M N) :=
  Hom.isoOfComponents
    (fun i => if h : i = 0 then
        XIsoOfEq _ h ≪≫ (singleObjXSelf (ComplexShape.up ℤ) 0 _).symm ≪≫ XIsoOfEq _ h.symm
      else (isZero_externalTensor_single_X M N h).iso
        (isZero_single_obj_X (ComplexShape.up ℤ) 0 _ i h))
    (fun i j hij => by
      rcases eq_or_ne i 0 with rfl | hi
      · exact (isZero_single_obj_X (ComplexShape.up ℤ) 0 _ j
          (by simp at hij; omega)).eq_of_tgt _ _
      · exact (isZero_externalTensor_single_X M N hi).eq_of_src _ _)

variable [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- The cohomology of the derived tensor product of two modules is that of the bidifferential
operators tensored with the resolution of the module of pairs. -/
theorem nonempty_homology_derivedTensorProduct_single_iso (i : ℤ) :
    Nonempty ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u} (differentialOperatorSheaf X)) i).obj ((derivedTensorProduct X).obj
        ((DerivedCategory.singleFunctor _ 0).obj M, (DerivedCategory.singleFunctor _ 0).obj N)) ≅
      ((RelativeBimodule.tensorResolution (biConstantsHom X) (bidifferentialBimodule X)).obj
        (externalModuleOfPair M N)).homology i) := by
  let := HasDerivedCategory.standard (SheafOfModules.{u} (biOperatorSheaf X))
  let T := RelativeBimodule.derivedTensor (biConstantsHom X) (bidifferentialBimodule X)
  let Q := DerivedCategory.Q (C := SheafOfModules.{u} (differentialOperatorSheaf X))
  let S := DerivedCategory.singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf X)) 0
  let e : (S.obj M, S.obj N) ≅ (Q.prod Q).obj (singlePair M N) :=
    Iso.prod ((DerivedCategory.singleFunctorIsoCompQ _ 0).app M)
      ((DerivedCategory.singleFunctorIsoCompQ _ 0).app N)
  exact ⟨(DerivedCategory.homologyFunctor _ i).mapIso
      ((derivedTensorProduct X).mapIso e ≪≫ derivedTensorProductFactors.app (singlePair M N) ≪≫
        T.mapIso (DerivedCategory.Q.mapIso (externalTensorSingleIso M N) ≪≫
          ((DerivedCategory.singleFunctorIsoCompQ _ 0).app (externalModuleOfPair M N)).symm)) ≪≫
    (RelativeBimodule.derivedTensorSingleHomology (biConstantsHom X) (bidifferentialBimodule X)
      i).app (externalModuleOfPair M N)⟩

omit [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- In positive degrees the resolution has no cohomology. -/
theorem isZero_homology_tensorResolution_externalModuleOfPair {i : ℤ} (hi : 0 < i) :
    IsZero (((RelativeBimodule.tensorResolution (biConstantsHom X) (bidifferentialBimodule X)).obj
      (externalModuleOfPair M N)).homology i) :=
  (exactAt_iff_isZero_homology _ _).1 (ExactAt.of_isZero
    ((bidifferentialBimodule X).sheafTensor.map_isZero (isZero_extend_X _ _ i
      fun n (hn : -(n : ℤ) = i) => by omega)))

/-- **The derived tensor product of two modules is a holonomic complex** once the cohomology of
the tensored resolution of their module of pairs is holonomic and vanishes in low degrees. -/
theorem holonomicComplexes_derivedTensorProduct_single_of_homology [CharZero k] [Smooth X.hom]
    (b : ℤ)
    (hlow : ∀ i, i < b → IsZero
      (((RelativeBimodule.tensorResolution (biConstantsHom X) (bidifferentialBimodule X)).obj
        (externalModuleOfPair M N)).homology i))
    (h : ∀ i, IsHolonomicDModule
      (((RelativeBimodule.tensorResolution (biConstantsHom X) (bidifferentialBimodule X)).obj
        (externalModuleOfPair M N)).homology i)) :
    holonomicComplexes X ((derivedTensorProduct X).obj
      ((DerivedCategory.singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf X)) 0).obj M,
          (DerivedCategory.singleFunctor
            (SheafOfModules.{u} (differentialOperatorSheaf X)) 0).obj N)) := by
  have e := fun i => (nonempty_homology_derivedTensorProduct_single_iso M N i).some
  refine ⟨⟨⟨b, ⟨?_⟩⟩, 0, ⟨?_⟩⟩,
    fun i => (IsHolonomicDModule (X := X)).prop_of_iso (e i).symm (h i)⟩
  · exact ((DerivedCategory.isGE_iff _ b).2 fun i hi => (hlow i hi).of_iso (e i)).ge
  · exact ((DerivedCategory.isLE_iff _ 0).2 fun i hi =>
      (isZero_homology_tensorResolution_externalModuleOfPair M N hi).of_iso (e i)).le

end ClassicalLanglands
