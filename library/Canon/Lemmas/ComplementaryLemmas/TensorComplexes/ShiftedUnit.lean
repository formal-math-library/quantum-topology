import Canon.Lemmas.ComplementaryLemmas.TensorComplexes.DerivedModules

/-!
# The shifts of the unit of the derived tensor product

In the derived category of a commutative ring `R` the object `R[m]` has the inverse `R[-m]` for the
derived tensor product, and for `m ≠ 0` it is not isomorphic to `R`.
-/

universe w u

open CategoryTheory Limits MonoidalCategory HomologicalComplex

noncomputable section

namespace ComplementaryLemmas.TensorComplexes

variable (R : Type u) [CommRing R]

/-- The ring in degree `-m`, as a K-flat complex. -/
def shiftedUnit (m : ℤ) : (kFlat R).FullSubcategory :=
  ⟨(HomologicalComplex.tensorUnit (ModuleCat.{u} R) (ComplexShape.up ℤ))⟦m⟧,
    CochainComplex.IsKFlat.tensorUnit.shift m⟩

/-- `R[m] ⊗ R[n] ≅ R[n + m]`. -/
def shiftedUnitTensor (m n : ℤ) : shiftedUnit R m ⊗ shiftedUnit R n ≅ shiftedUnit R (n + m) :=
  (kFlat R).isoMk (CochainComplex.mapBifunctorShift₁Iso _ _ (curriedTensor (ModuleCat.{u} R)) m ≪≫
    (shiftFunctor _ m).mapIso (HomologicalComplex.leftUnitor _) ≪≫
      ((shiftFunctorAdd _ n m).app _).symm)

/-- `R[0] ≅ R`. -/
def shiftedUnitZero : shiftedUnit R 0 ≅ 𝟙_ (kFlat R).FullSubcategory :=
  (kFlat R).isoMk ((shiftFunctorZero _ ℤ).app _)

variable [HasDerivedCategory.{w} (ModuleCat.{u} R)]

attribute [local instance] derivedMonoidal complexSymmetric kFlatQMonoidal

/-- `R[m]` has the inverse `R[-m]` for the derived tensor product. -/
def shiftedUnitInverse (m : ℤ) : (kFlatQ R).obj (shiftedUnit R m) ⊗
    (kFlatQ R).obj (shiftedUnit R (-m)) ≅ 𝟙_ (DerivedCategory (ModuleCat.{u} R)) :=
  Functor.Monoidal.μIso (kFlatQ R) _ _ ≪≫ (kFlatQ R).mapIso (shiftedUnitTensor R m (-m) ≪≫
    eqToIso (by rw [neg_add_cancel]) ≪≫ shiftedUnitZero R) ≪≫
      (Functor.Monoidal.εIso (kFlatQ R)).symm

/-- For `m ≠ 0` the shift `R[m]` is not isomorphic to `R`. -/
theorem isEmpty_shiftedUnit_iso [Nontrivial R] {m : ℤ} (hm : m ≠ 0) :
    IsEmpty ((kFlatQ R).obj (shiftedUnit R m) ≅ 𝟙_ (DerivedCategory (ModuleCat.{u} R))) := by
  refine ⟨fun e ↦ not_subsingleton R ?_⟩
  let i : (HomologicalComplex.tensorUnit (ModuleCat.{u} R) (ComplexShape.up ℤ)).homology m ≅
      (HomologicalComplex.tensorUnit (ModuleCat.{u} R) (ComplexShape.up ℤ)).homology 0 :=
    (((homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).shiftIso m 0 m
      (add_zero m)).app _).symm ≪≫
    ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) 0).app _).symm ≪≫
    (DerivedCategory.homologyFunctor (ModuleCat.{u} R) 0).mapIso
      (e ≪≫ Functor.Monoidal.εIso (kFlatQ R)) ≪≫
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) 0).app _
  have h : IsZero (𝟙_ (ModuleCat.{u} R)) :=
    ((isZero_single_obj_homology (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat.{u} R)) m hm).of_iso
      i.symm).of_iso (singleObjHomologySelfIso (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat.{u} R))).symm
  exact ModuleCat.isZero_iff_subsingleton.1 h

end ComplementaryLemmas.TensorComplexes
