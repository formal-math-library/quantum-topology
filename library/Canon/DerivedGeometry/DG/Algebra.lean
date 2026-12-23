import Canon.DerivedGeometry.DG.PolynomialForms
import Canon.DerivedGeometry.DG.TensorMaps
import Canon.InfinityCat.SimplicialSubcategory
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# The infinity-category of connective semifree commutative dg algebras

A commutative dg algebra is semifree when, forgetting the differential, it is free graded
commutative on generators of nonnegative degree; with such a differential it is a cofibrant
connective algebra.  Semifree algebras form a simplicial category: an `m`-simplex of maps from `R`
to `S` is a family of maps `R ⊗ Ω(Δⁿ) → S ⊗ Ω(Δⁿ)` under `Ω(Δⁿ)`, natural in the simplices
`Δⁿ → Δᵐ`, with `Ω` the polynomial forms.  Its homotopy coherent nerve is the model used here for
animated algebras over a `ℚ`-algebra.

## Main definitions

* `DerivedGeometry.IsSemifree R`;
* `DerivedGeometry.tensorForms R`: the simplicial algebra `R ⊗ Ω(Δ^•)`;
* `DerivedGeometry.semifreeAlgebras k`: the simplicial category of semifree algebras;
* `DerivedGeometry.DGAlgebra k`: its homotopy coherent nerve.
-/

universe u

open CategoryTheory Opposite Simplicial

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The monomial of a multi-exponent in a linearly ordered family of elements: the product of the
powers in increasing order. -/
noncomputable def orderedMonomial {A : Type u} [Monoid A] {ι : Type u} [LinearOrder ι]
    (x : ι → A) (e : ι →₀ ℕ) : A :=
  ((e.support.sort (· ≤ ·)).map fun i => x i ^ e i).prod

/-- A commutative dg algebra is *semifree* if, as a graded commutative algebra, it is free on
homogeneous generators of nonnegative degree: for some linearly ordered family of generators the
generators of odd degree square to zero and the monomials, in which such a generator occurs at
most once, form a basis.  The differential of a generator of degree `n` then only involves
generators of degree at most `n - 1`, and `R` is connective.

See more: standard textbooks
Convention: homological degrees, as in DGAlgCat; free is meant for strictly graded commutative algebras, in which odd elements square to zero, polynomial on even and exterior on odd generators; generators of negative degree are not allowed, so semifree here includes connective. -/
def IsSemifree (R : CommDGAlgCat.{u} k) : Prop :=
  ∃ (ι : Type u) (_ : LinearOrder ι) (x : ι → R.obj.carrier) (deg : ι → ℕ),
    (∀ i, x i ∈ R.obj.deg (deg i : ℤ)) ∧ (∀ i, Odd (deg i) → x i * x i = 0) ∧
      ∃ b : Module.Basis {e : ι →₀ ℕ // ∀ i, Odd (deg i) → e i ≤ 1} k R.obj.carrier,
        ∀ e, b e = orderedMonomial x e.1

variable (R S : CommDGAlgCat.{u} k)

/-- The simplicial commutative dg algebra `n ↦ R ⊗ Ω(Δⁿ)`. -/
noncomputable def tensorForms : SimplicialObject (CommDGAlgCat.{u} k) where
  obj a := CommDGAlgCat.tensor R ((polynomialForms k).obj a)
  map f := CommDGAlgCat.tensorMap (𝟙 R) ((polynomialForms k).map f)
  map_id a := by rw [(polynomialForms k).map_id, CommDGAlgCat.tensorMap_id]
  map_comp f g := by
    rw [(polynomialForms k).map_comp]
    conv_lhs => rw [show 𝟙 R = 𝟙 R ≫ 𝟙 R from (Category.id_comp _).symm]
    rw [CommDGAlgCat.tensorMap_comp]

/-- The forms, as constants in `R ⊗ Ω(Δ^•)`. -/
noncomputable def formsIncl : polynomialForms k ⟶ tensorForms R where
  app _ := CommDGAlgCat.tensorRight _ _
  naturality _ _ f := (CommDGAlgCat.tensorRight_tensorMap (𝟙 R) ((polynomialForms k).map f)).symm

/-- The constant simplicial algebra `R` in `R ⊗ Ω(Δ^•)`. -/
noncomputable def constIncl : (Functor.const SimplexCategoryᵒᵖ).obj R ⟶ tensorForms R where
  app _ := CommDGAlgCat.tensorLeft _ _
  naturality _ _ f := by
    simp only [Functor.const_obj_map]
    exact ((CommDGAlgCat.tensorLeft_tensorMap (𝟙 R) ((polynomialForms k).map f)).trans
      (Category.id_comp _)).symm

/-- The simplices of maps `R ⊗ Ω(Δ^•) → S ⊗ Ω(Δ^•)` all of whose components fix the forms. -/
def mapsUnderForms : (SimplicialCategory.sHom (tensorForms R) (tensorForms S)).Subcomplex where
  obj d := {φ | ∀ (n : SimplexCategoryᵒᵖ) (θ : d ⟶ n),
    (formsIncl R).app n ≫ φ.app n θ = (formsIncl S).app n}
  map f _ hφ n θ := hφ n (f ≫ θ)

variable (k)

/-- The simplicial category of semifree commutative dg algebras over `k`, as a simplicial
subcategory of the simplicial objects in commutative dg algebras: an algebra `R` stands for
`R ⊗ Ω(Δ^•)` and a map has to fix the forms. -/
noncomputable def semifreeAlgebras : InfinityCat.SimplicialSubcategory
    (SimplicialObject (CommDGAlgCat.{u} k)) {R : CommDGAlgCat.{u} k // IsSemifree R} where
  obj R := tensorForms R.1
  hom R S := mapsUnderForms R.1 S.1
  id_mem _ n _ := Category.comp_id _
  comp_mem {R S T d a b} ha hb n θ := by
    show _ ≫ a.app n θ ≫ b.app n θ = _
    rw [← Category.assoc, ha n θ]
    exact hb n θ

/-- The infinity-category of connective commutative dg algebras over `k`: the homotopy coherent
nerve of the simplicial category of semifree algebras, whose `m`-simplices of maps from `R` to
`S` are the maps of dg algebras `R → S ⊗ Ω(Δᵐ)`, written as families over the simplices of `Δᵐ`
fixing the forms.

See more: standard textbooks
Convention: the source's domain is a ground ring containing ℚ, where this is the infinity-category of connective commutative dg algebras; over other ground rings the same nerve is a default value, with nothing claimed about it. -/
noncomputable def DGAlgebra : SSet.{u + 1} :=
  SimplicialNerve (semifreeAlgebras k).Obj

end DerivedGeometry
