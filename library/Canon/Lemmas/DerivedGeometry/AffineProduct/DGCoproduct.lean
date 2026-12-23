import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.Lemmas.DerivedGeometry.AffineProduct.TensorSemifree
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.AnimatedDG.TensorDesc
import Canon.Lemmas.InfinityCat.CoherentBinaryCoproduct

/-!
# The tensor product is a coproduct in dg algebras

A simplex of maps out of `R ⊗ S` is a pair of simplices of maps out of `R` and out of `S`, so in
the infinity-category of dg algebras the fibre product of the slices under `R` and under `S` has a
strongly initial vertex over `R ⊗ S`.

## Main results

* `DerivedGeometry.bijective_sComp_tensor`: the strict universal property.
* `DerivedGeometry.exists_isStronglyInitial_slices`: the coproduct.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory Limits
  CoherentNerve InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The tensor product of semifree algebras, as a semifree algebra. -/
noncomputable abbrev tensorSemifree (R S : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    {R : CommDGAlgCat.{u} k // IsSemifree R} :=
  ⟨CommDGAlgCat.tensor R.1 S.1, R.2.tensor S.2⟩

/-- A simplex of maps after a map of algebras is given by the composite into forms. -/
theorem underlyingMap_sComp_algebraMapHom {R T : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (φ : R.1 ⟶ T.1) (y : (semifreeAlgebras k).Obj) (d : SimplexCategoryᵒᵖ)
    (x : (SimplicialCategory.sHom (C := (semifreeAlgebras k).Obj) T y).obj d) :
    underlyingMap (sComp (constSimplex (algebraMapHom φ) d) x).1 = φ ≫ underlyingMap x.1 := by
  refine (Category.assoc (constants R.1 d) (formsMap φ d) (x.1.app d (𝟙 d))).symm.trans ?_
  exact (congrArg (· ≫ x.1.app d (𝟙 d)) (constIncl_formsMap φ d)).trans (Category.assoc _ _ _)

variable (R S : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- A simplex of maps out of the tensor product is a pair of simplices of maps out of the
factors. -/
theorem bijective_sComp_tensor (y : (semifreeAlgebras k).Obj) (d : SimplexCategoryᵒᵖ) :
    Function.Bijective fun x :
        (SimplicialCategory.sHom (C := (semifreeAlgebras k).Obj) (tensorSemifree R S) y).obj d =>
      (sComp (constSimplex (algebraMapHom (R := R) (S := tensorSemifree R S)
          (CommDGAlgCat.tensorLeft R.1 S.1)) d) x,
        sComp (constSimplex (algebraMapHom (R := S) (S := tensorSemifree R S)
          (CommDGAlgCat.tensorRight R.1 S.1)) d) x) := by
  have key : ∀ {A : {R : CommDGAlgCat.{u} k // IsSemifree R}}
      {a b : (mapsUnderForms A.1 y.1 : SSet.{u}).obj d},
      underlyingMap a.1 = underlyingMap b.1 → a = b := fun {A a b} h =>
    (mapsUnderFormsEquiv A.1 y.1 d).injective h
  refine ⟨fun x x' h => key (CommDGAlgCat.tensor_hom_ext ?_ ?_), fun s => ?_⟩
  · have := congrArg (fun s => underlyingMap s.1.1) h
    simpa only [underlyingMap_sComp_algebraMapHom] using this
  · have := congrArg (fun s => underlyingMap s.2.1) h
    simpa only [underlyingMap_sComp_algebraMapHom] using this
  · refine ⟨(mapsUnderFormsEquiv _ y.1 d).symm
      (CommDGAlgCat.tensorDesc (underlyingMap s.1.1) (underlyingMap s.2.1)), Prod.ext (key ?_) (key ?_)⟩
    · exact (underlyingMap_sComp_algebraMapHom _ y d _).trans
        ((congrArg (_ ≫ ·) (underlyingMap_simplexOfMap _)).trans
          (CommDGAlgCat.tensorLeft_tensorDesc _ _))
    · exact (underlyingMap_sComp_algebraMapHom _ y d _).trans
        ((congrArg (_ ≫ ·) (underlyingMap_simplexOfMap _)).trans
          (CommDGAlgCat.tensorRight_tensorDesc _ _))

/-- The fibre product of the slices of dg algebras under `R` and under `S` has a strongly
initial vertex over their tensor product. -/
theorem exists_isStronglyInitial_slices [Algebra ℚ k] :
    ∃ w : (pullback
        (altSlice.forget (SSet.const (algebraVertex R) : Δ[0] ⟶ DGAlgebra k))
        (altSlice.forget (SSet.const (algebraVertex S) : Δ[0] ⟶ DGAlgebra k))) _⦋0⦌,
      IsStronglyInitial w ∧
        (pullback.fst (altSlice.forget _) (altSlice.forget _) ≫ altSlice.forget _).app _ w =
          algebraVertex (tensorSemifree R S) :=
  have : SSet.Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) := quasicategory_dgAlgebra k
  exists_isStronglyInitial_binaryCoproduct
    (algebraMapHom (R := R) (S := tensorSemifree R S) (CommDGAlgCat.tensorLeft R.1 S.1))
    (algebraMapHom (R := S) (S := tensorSemifree R S) (CommDGAlgCat.tensorRight R.1 S.1))
    (bijective_sComp_tensor R S)

end DerivedGeometry
