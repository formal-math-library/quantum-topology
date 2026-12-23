/-
Finite biproducts of equivariant objects for an action of a group on a preadditive category.
-/
import Canon.CategoryTheory.Monoidal.Fusion.Equivariantization
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Biproducts of equivariant objects

Let `T` be an action of a group `G` on a preadditive category `C` by additive functors. If an
object `Y` of `C` is covered by finitely many equivariant objects `X j`, through morphisms
`ι j : (X j).obj ⟶ Y` and `π j : Y ⟶ (X j).obj` with `∑ j, π j ≫ ι j = 𝟙 Y` such that all the
composites `ι i ≫ π j` commute with the structure isomorphisms, then `Y` carries an equivariant
structure for which the `ι j` and the `π j` are morphisms of equivariant objects.

* `CategoryTheory.CategoryAction.EquivariantObject.ofSplit`: this equivariant object.
* `CategoryTheory.CategoryAction.Equivariantization.hasFiniteBiproducts`: the equivariantization
  has finite biproducts as soon as `C` has, and they are computed in `C`.
-/

universe w v u

namespace CategoryTheory.CategoryAction

open Limits

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [Preadditive C]
  {T : CategoryAction G C} [∀ g, (T.act g).Additive]

namespace EquivariantObject

section Split

variable {J : Type*} [Fintype J] (X : J → T.EquivariantObject) {Y : C}
  (ι : ∀ j, (X j).obj ⟶ Y) (π : ∀ j, Y ⟶ (X j).obj)

omit [Fintype J] [∀ g, (T.act g).Additive] [Preadditive C] in
/-- The translates of the morphisms `ι i ≫ π j` in terms of the structure isomorphisms. -/
theorem split_map_comp
    (hom : ∀ i j g, (T.act g).map (ι i ≫ π j) ≫ ((X j).iso g).hom = ((X i).iso g).hom ≫ ι i ≫ π j)
    (i j : J) (g : G) :
    (T.act g).map (ι i) ≫ (T.act g).map (π j) ≫ ((X j).iso g).hom =
      ((X i).iso g).hom ≫ ι i ≫ π j := by
  rw [← Functor.map_comp_assoc]
  exact hom i j g

omit [Fintype J] [∀ g, (T.act g).Additive] [Preadditive C] in
/-- The morphisms `ι i ≫ π j` conjugated by the structure isomorphisms. -/
theorem split_iso_comp
    (hom : ∀ i j g, (T.act g).map (ι i ≫ π j) ≫ ((X j).iso g).hom = ((X i).iso g).hom ≫ ι i ≫ π j)
    (i j : J) (g : G) :
    ((X i).iso g).hom ≫ ι i ≫ π j ≫ ((X j).iso g).inv =
      (T.act g).map (ι i) ≫ (T.act g).map (π j) := by
  rw [← cancel_mono ((X j).iso g).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (split_map_comp X ι π hom i j g).symm

omit [∀ g, (T.act g).Additive] in
/-- The double sum of the products of the idempotents `π j ≫ ι j` is the identity. -/
theorem split_sum_sum (total : ∑ j, π j ≫ ι j = 𝟙 Y) :
    ∑ i, ∑ j, (π i ≫ ι i) ≫ π j ≫ ι j = 𝟙 Y := by
  simp_rw [← Preadditive.comp_sum, total, Category.comp_id, total]

/-- The equivariant structure on an object covered by finitely many equivariant objects. -/
def ofSplit (total : ∑ j, π j ≫ ι j = 𝟙 Y)
    (hom : ∀ i j g,
      (T.act g).map (ι i ≫ π j) ≫ ((X j).iso g).hom = ((X i).iso g).hom ≫ ι i ≫ π j) :
    T.EquivariantObject where
  obj := Y
  iso g :=
    { hom := ∑ j, (T.act g).map (π j) ≫ ((X j).iso g).hom ≫ ι j
      inv := ∑ j, π j ≫ ((X j).iso g).inv ≫ (T.act g).map (ι j)
      hom_inv_id := by
        rw [Preadditive.sum_comp]
        simp_rw [Preadditive.comp_sum, Category.assoc]
        have h : ∀ i j, (T.act g).map (π i) ≫ ((X i).iso g).hom ≫ ι i ≫ π j ≫
            ((X j).iso g).inv ≫ (T.act g).map (ι j) =
              (T.act g).map ((π i ≫ ι i) ≫ π j ≫ ι j) := fun i j => by
          rw [reassoc_of% split_iso_comp X ι π hom i j g]
          simp only [Functor.map_comp, Category.assoc]
        simp_rw [h, ← Functor.map_sum, split_sum_sum X ι π total]
        exact (T.act g).map_id Y
      inv_hom_id := by
        rw [Preadditive.sum_comp]
        simp_rw [Preadditive.comp_sum, Category.assoc]
        have h : ∀ i j, π i ≫ ((X i).iso g).inv ≫ (T.act g).map (ι i) ≫ (T.act g).map (π j) ≫
            ((X j).iso g).hom ≫ ι j = (π i ≫ ι i) ≫ π j ≫ ι j := fun i j => by
          rw [reassoc_of% split_map_comp X ι π hom i j g]
          simp only [Iso.inv_hom_id_assoc, Category.assoc]
        simp_rw [h, split_sum_sum X ι π total] }
  iso_mul g h := by
    change (T.mulIso g h).hom.app Y ≫
        ∑ j, (T.act (g * h)).map (π j) ≫ ((X j).iso (g * h)).hom ≫ ι j =
      (T.act g).map (∑ j, (T.act h).map (π j) ≫ ((X j).iso h).hom ≫ ι j) ≫
        ∑ j, (T.act g).map (π j) ≫ ((X j).iso g).hom ≫ ι j
    rw [Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Preadditive.comp_sum]
    have h1 : ∀ i, (T.act g).map ((T.act h).map (π j) ≫ ((X j).iso h).hom ≫ ι j) ≫
        (T.act g).map (π i) ≫ ((X i).iso g).hom ≫ ι i =
        ((T.act g).map ((T.act h).map (π j)) ≫ (T.act g).map ((X j).iso h).hom ≫
          ((X j).iso g).hom ≫ ι j) ≫ π i ≫ ι i := fun i => by
      simp only [Functor.map_comp, Category.assoc]
      rw [reassoc_of% split_map_comp X ι π hom j i g]
    simp_rw [h1, ← Preadditive.comp_sum, total, Category.comp_id]
    have h2 := (T.mulIso g h).hom.naturality (π j)
    simp only [Functor.comp_map] at h2
    rw [← reassoc_of% (X j).iso_mul g h, reassoc_of% h2]

variable (total : ∑ j, π j ≫ ι j = 𝟙 Y)
  (hom : ∀ i j g, (T.act g).map (ι i ≫ π j) ≫ ((X j).iso g).hom = ((X i).iso g).hom ≫ ι i ≫ π j)

/-- The morphisms `ι j` are morphisms of equivariant objects to the glued object. -/
def ofSplitι (j : J) : EquivariantObject.Hom (X j) (ofSplit X ι π total hom) where
  hom := ι j
  comm g := by
    change (T.act g).map (ι j) ≫ ∑ i, (T.act g).map (π i) ≫ ((X i).iso g).hom ≫ ι i =
      ((X j).iso g).hom ≫ ι j
    rw [Preadditive.comp_sum]
    have h1 : ∀ i, (T.act g).map (ι j) ≫ (T.act g).map (π i) ≫ ((X i).iso g).hom ≫ ι i =
        (((X j).iso g).hom ≫ ι j) ≫ π i ≫ ι i := fun i => by
      rw [reassoc_of% split_map_comp X ι π hom j i g]
      simp only [Category.assoc]
    simp_rw [h1, ← Preadditive.comp_sum, total, Category.comp_id]

/-- The morphisms `π j` are morphisms of equivariant objects from the glued object. -/
def ofSplitπ (j : J) : EquivariantObject.Hom (ofSplit X ι π total hom) (X j) where
  hom := π j
  comm g := by
    change (T.act g).map (π j) ≫ ((X j).iso g).hom =
      (∑ i, (T.act g).map (π i) ≫ ((X i).iso g).hom ≫ ι i) ≫ π j
    rw [Preadditive.sum_comp]
    have h1 : ∀ i, ((T.act g).map (π i) ≫ ((X i).iso g).hom ≫ ι i) ≫ π j =
        (T.act g).map ((π i ≫ ι i) ≫ π j) ≫ ((X j).iso g).hom := fun i => by
      simp only [Functor.map_comp, Category.assoc]
      rw [split_map_comp X ι π hom i j g]
    simp_rw [h1, ← Preadditive.sum_comp, ← Functor.map_sum, ← Preadditive.sum_comp, total,
      Category.id_comp]

end Split

end EquivariantObject

namespace Equivariantization

open EquivariantObject

section Biproduct

variable {J : Type} [Fintype J] (X : J → T.Equivariantization) [HasBiproduct fun j => (X j).obj]

omit [Fintype J] in
/-- The components of the identity of a biproduct of underlying objects commute with the
structure isomorphisms. -/
theorem biproduct_ι_π_comm (i j : J) (g : G) :
    (T.act g).map (biproduct.ι (fun j => (X j).obj) i ≫ biproduct.π (fun j => (X j).obj) j) ≫
        ((X j).iso g).hom =
      ((X i).iso g).hom ≫ biproduct.ι (fun j => (X j).obj) i ≫
        biproduct.π (fun j => (X j).obj) j := by
  classical
  rw [biproduct.ι_π]
  split_ifs with h
  · subst h
    simp only [eqToHom_refl, Functor.map_id, Category.id_comp, Category.comp_id]
  · rw [Functor.map_zero, zero_comp, comp_zero]

/-- The biproduct of the underlying objects of a finite family of equivariant objects, as an
equivariant object. -/
noncomputable def biproductObj : T.Equivariantization :=
  ofSplit X (biproduct.ι fun j => (X j).obj) (biproduct.π fun j => (X j).obj) biproduct.total
    (biproduct_ι_π_comm X)

/-- The bicone of equivariant objects on the biproduct of the underlying objects. -/
noncomputable def biproductBicone : Bicone X where
  pt := biproductObj X
  π j := ofSplitπ X _ _ biproduct.total (biproduct_ι_π_comm X) j
  ι j := ofSplitι X _ _ biproduct.total (biproduct_ι_π_comm X) j
  ι_π j j' := by
    classical
    apply Equivariantization.hom_ext
    change biproduct.ι (fun j => (X j).obj) j ≫ biproduct.π (fun j => (X j).obj) j' = _
    rw [biproduct.ι_π]
    split_ifs with h
    · subst h
      rfl
    · rfl

end Biproduct

/-- The equivariantization has finite biproducts as soon as `C` has: the biproduct of the
underlying objects carries an equivariant structure for which the inclusions and the
projections are morphisms of equivariant objects. -/
theorem hasFiniteBiproducts [HasFiniteBiproducts C] : HasFiniteBiproducts T.Equivariantization :=
  ⟨fun _ => ⟨fun X => hasBiproduct_of_total (biproductBicone X) <|
    Equivariantization.hom_ext <| by
      have h := map_sum
        (AddMonoidHom.mk' (fun f : (biproductBicone X).pt ⟶ (biproductBicone X).pt => f.hom)
          fun _ _ => rfl)
        (fun j => (biproductBicone X).π j ≫ (biproductBicone X).ι j) Finset.univ
      exact h.trans biproduct.total⟩⟩

end Equivariantization

end CategoryTheory.CategoryAction
