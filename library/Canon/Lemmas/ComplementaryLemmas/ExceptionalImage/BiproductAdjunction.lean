import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

/-!
# Finite sums of adjunctions

A finite sum of left adjoint functors is left adjoint to the sum of their right adjoints.

## Main definitions

* `ComplementaryLemmas.biproductFunctor`
* `ComplementaryLemmas.biproductAdjunction`
-/

open CategoryTheory Limits

noncomputable section

namespace ComplementaryLemmas

variable {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C] [HasZeroMorphisms D]
  {J : Type*} [HasBiproductsOfShape J C] [HasBiproductsOfShape J D]

/-- The sum of a finite family of functors. -/
def biproductFunctor (L : J → C ⥤ D) : C ⥤ D where
  obj c := ⨁ fun j ↦ (L j).obj c
  map f := biproduct.map fun j ↦ (L j).map f

variable {L : J → C ⥤ D} {G : J → D ⥤ C} (adj : ∀ j, L j ⊣ G j)

/-- Maps out of the sum of the values of left adjoint functors are maps into the sum of the values
of the right adjoints. -/
def biproductHomEquiv (c : C) (d : D) :
    ((⨁ fun j ↦ (L j).obj c) ⟶ d) ≃ (c ⟶ ⨁ fun j ↦ (G j).obj d) where
  toFun f := biproduct.lift fun j ↦
    (adj j).homEquiv c d (biproduct.ι (fun j ↦ (L j).obj c) j ≫ f)
  invFun g := biproduct.desc fun j ↦
    ((adj j).homEquiv c d).symm (g ≫ biproduct.π (fun j ↦ (G j).obj d) j)
  left_inv f := biproduct.hom_ext' _ _ fun j ↦ by simp
  right_inv g := biproduct.hom_ext _ _ fun j ↦ by simp

/-- The bijection is natural in the first variable. -/
theorem biproductHomEquiv_symm_comp {c' c : C} {d : D} (f : c' ⟶ c)
    (g : c ⟶ ⨁ fun j ↦ (G j).obj d) :
    (biproductHomEquiv adj c' d).symm (f ≫ g) =
      biproduct.map (fun j ↦ (L j).map f) ≫ (biproductHomEquiv adj c d).symm g :=
  biproduct.hom_ext' _ _ fun j ↦ by
    simp [biproductHomEquiv, Adjunction.homEquiv_naturality_left_symm]

/-- The bijection is natural in the second variable. -/
theorem biproductHomEquiv_comp {c : C} {d d' : D} (f : (⨁ fun j ↦ (L j).obj c) ⟶ d) (g : d ⟶ d') :
    biproductHomEquiv adj c d' (f ≫ g) =
      biproductHomEquiv adj c d f ≫ biproduct.map (fun j ↦ (G j).map g) :=
  biproduct.hom_ext _ _ fun j ↦ by
    simp [biproductHomEquiv, ← Adjunction.homEquiv_naturality_right]

/-- A finite sum of left adjoint functors is left adjoint to the sum of their right adjoints. -/
def biproductAdjunction : biproductFunctor L ⊣ biproductFunctor G :=
  .mkOfHomEquiv
    { homEquiv := biproductHomEquiv adj
      homEquiv_naturality_left_symm := biproductHomEquiv_symm_comp adj
      homEquiv_naturality_right := biproductHomEquiv_comp adj }

/-- The sum of a finite family of isomorphisms of functors. -/
def biproductFunctorIso {L L' : J → C ⥤ D} (e : ∀ j, L j ≅ L' j) :
    biproductFunctor L ≅ biproductFunctor L' :=
  NatIso.ofComponents (fun c ↦ biproduct.mapIso fun j ↦ (e j).app c) fun f ↦
    biproduct.hom_ext _ _ fun j ↦ by simp [biproductFunctor]

/-- A functor that preserves finite sums may be applied to the terms of a sum of functors. -/
def biproductFunctorCompIso {E : Type*} [Category* E] [HasZeroMorphisms E]
    [HasBiproductsOfShape J E] (L : J → C ⥤ D) (T : D ⥤ E) [T.PreservesZeroMorphisms]
    [PreservesBiproductsOfShape J T] :
    biproductFunctor L ⋙ T ≅ biproductFunctor fun j ↦ L j ⋙ T :=
  have h (c : C) (j : J) : (T.mapBiproduct fun j ↦ (L j).obj c).hom ≫
      biproduct.π (fun j ↦ T.obj ((L j).obj c)) j = T.map (biproduct.π _ j) := biproduct.lift_π _ j
  NatIso.ofComponents (fun c ↦ T.mapBiproduct fun j ↦ (L j).obj c) fun {c c'} f ↦
    biproduct.hom_ext _ _ fun j ↦ by
      have e₁ : T.map (biproduct.map fun j ↦ (L j).map f) ≫ T.map (biproduct.π _ j) =
          T.map (biproduct.π _ j) ≫ T.map ((L j).map f) := by
        rw [← T.map_comp, ← T.map_comp, biproduct.map_π]
      have e₂ : (biproduct.map fun j ↦ T.map ((L j).map f)) ≫ biproduct.π _ j =
          biproduct.π _ j ≫ T.map ((L j).map f) := biproduct.map_π _ _
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (h c' j)).trans (e₁.trans
        ((congrArg (· ≫ _) (h c j)).symm.trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) e₂).symm.trans (Category.assoc _ _ _).symm)))))

end ComplementaryLemmas
