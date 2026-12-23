import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Objects graded by a finite group, through their projections

For a preadditive category `V` and a finite group `G`, an object of `V` *graded by `G`* is
recorded here as an object `A` of `V` with a complete family of orthogonal idempotents
`p_g : A ⟶ A`, `g ∈ G` (the projections onto the homogeneous parts). Morphisms are the morphisms
of `V` that commute with the projections. For `V` the category of finite-dimensional vector
spaces this is the category `Vec_G` of finite-dimensional `G`-graded vector spaces.

This file holds the category, its additive and linear structure, the forgetful functor to `V`
and the finite direct sums.
-/

universe w v u

namespace CategoryTheory

open Limits

/-- An object of the preadditive category `V` graded by the finite type `G`: an object with
projections `proj g` that are pairwise orthogonal idempotents and sum to the identity. -/
structure GroupGradedObj (G : Type w) [Fintype G] [DecidableEq G] (V : Type u) [Category.{v} V]
    [Preadditive V] where
  /-- The underlying object. -/
  obj : V
  /-- The projection onto the part of degree `g`. -/
  proj : G → (obj ⟶ obj)
  proj_comp (g h : G) : proj g ≫ proj h = if g = h then proj g else 0
  sum_proj : ∑ g, proj g = 𝟙 obj

namespace GroupGradedObj

variable {G : Type w} [Fintype G] [DecidableEq G] {V : Type u} [Category.{v} V] [Preadditive V]

/-- A morphism of graded objects: a morphism of `V` that commutes with all projections. -/
structure Hom (X Y : GroupGradedObj G V) where
  /-- The underlying morphism of `V`. -/
  val : X.obj ⟶ Y.obj
  comm (g : G) : X.proj g ≫ val = val ≫ Y.proj g

instance : Category.{v} (GroupGradedObj G V) where
  Hom := Hom
  id X := ⟨𝟙 X.obj, fun g => by rw [Category.comp_id, Category.id_comp]⟩
  comp f g := ⟨f.val ≫ g.val, fun a => by
    rw [← Category.assoc, f.comm a, Category.assoc, g.comm a, Category.assoc]⟩

/-- Two morphisms of graded objects with the same underlying morphism are equal. -/
theorem hom_ext {X Y : GroupGradedObj G V} {f g : X ⟶ Y} (h : f.val = g.val) : f = g :=
  match f, g, h with
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- The morphism of graded objects given by a morphism of `V` that commutes with the
projections. -/
def homMk {X Y : GroupGradedObj G V} (f : X.obj ⟶ Y.obj)
    (h : ∀ g, X.proj g ≫ f = f ≫ Y.proj g) : X ⟶ Y := Hom.mk f h

instance : Preadditive (GroupGradedObj G V) where
  homGroup X Y :=
    letI : Zero (X ⟶ Y) := ⟨homMk 0 fun _ => by rw [Limits.comp_zero, Limits.zero_comp]⟩
    letI : Add (X ⟶ Y) := ⟨fun f g => homMk (f.val + g.val) fun a => by
      rw [Preadditive.comp_add, Preadditive.add_comp, f.comm a, g.comm a]⟩
    letI : Neg (X ⟶ Y) := ⟨fun f => homMk (-f.val) fun a => by
      rw [Preadditive.comp_neg, Preadditive.neg_comp, f.comm a]⟩
    letI : Sub (X ⟶ Y) := ⟨fun f g => homMk (f.val - g.val) fun a => by
      rw [Preadditive.comp_sub, Preadditive.sub_comp, f.comm a, g.comm a]⟩
    letI : SMul ℕ (X ⟶ Y) := ⟨fun n f => homMk (n • f.val) fun a => by
      rw [Preadditive.comp_nsmul, Preadditive.nsmul_comp, f.comm a]⟩
    letI : SMul ℤ (X ⟶ Y) := ⟨fun n f => homMk (n • f.val) fun a => by
      rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, f.comm a]⟩
    Function.Injective.addCommGroup (fun f : X ⟶ Y => f.val) (fun _ _ => hom_ext) rfl
      (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  add_comp _ _ _ _ _ _ := hom_ext (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := hom_ext (Preadditive.comp_add _ _ _ _ _ _)

@[simp]
theorem zero_val (X Y : GroupGradedObj G V) : Hom.val (0 : X ⟶ Y) = 0 := rfl

variable (G V) in
/-- The functor forgetting the grading. -/
abbrev forget : GroupGradedObj G V ⥤ V where
  obj X := X.obj
  map f := f.val

@[simp]
theorem forget_obj (X : GroupGradedObj G V) : (forget G V).obj X = X.obj := rfl

@[simp]
theorem forget_map {X Y : GroupGradedObj G V} (f : X ⟶ Y) : (forget G V).map f = f.val := rfl

instance : (forget G V).Faithful where
  map_injective h := hom_ext h

instance : (forget G V).Additive where

@[simp]
theorem sum_val {X Y : GroupGradedObj G V} {J : Type*} (s : Finset J) (f : J → (X ⟶ Y)) :
    (∑ j ∈ s, f j).val = ∑ j ∈ s, (f j).val :=
  (forget G V).map_sum f s

section Linear

variable {k : Type*} [Semiring k] [Linear k V]

instance : Linear k (GroupGradedObj G V) where
  homModule X Y :=
    letI : SMul k (X ⟶ Y) := ⟨fun c f => homMk (c • f.val) fun g => by
      rw [Linear.comp_smul, Linear.smul_comp, f.comm g]⟩
    Function.Injective.module k
      (⟨⟨fun f : X ⟶ Y => f.val, rfl⟩, fun _ _ => rfl⟩ : (X ⟶ Y) →+ (X.obj ⟶ Y.obj))
      (fun _ _ => hom_ext) (fun _ _ => rfl)
  smul_comp _ _ _ _ _ _ := hom_ext (Linear.smul_comp _ _ _ _ _ _)
  comp_smul _ _ _ _ _ _ := hom_ext (Linear.comp_smul _ _ _ _ _ _)

end Linear

/-- An isomorphism of graded objects from an isomorphism of `V` commuting with the
projections. -/
def isoMk {X Y : GroupGradedObj G V} (e : X.obj ≅ Y.obj)
    (h : ∀ g, X.proj g ≫ e.hom = e.hom ≫ Y.proj g) : X ≅ Y where
  hom := homMk e.hom h
  inv := homMk e.inv fun g => by
    rw [← cancel_epi e.hom, ← Category.assoc, ← h g, Category.assoc, e.hom_inv_id,
      Category.comp_id, e.hom_inv_id_assoc]
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

/-- A graded object is zero exactly when its underlying object is. -/
theorem isZero_iff_obj (X : GroupGradedObj G V) : IsZero X ↔ IsZero X.obj := by
  rw [IsZero.iff_id_eq_zero, IsZero.iff_id_eq_zero]
  exact ⟨fun h => congrArg Hom.val h, fun h => hom_ext h⟩

/-- A projection is idempotent. -/
theorem proj_comp_self (X : GroupGradedObj G V) (g : G) : X.proj g ≫ X.proj g = X.proj g := by
  rw [X.proj_comp, if_pos rfl]

/-- Distinct projections are orthogonal. -/
theorem proj_comp_of_ne (X : GroupGradedObj G V) {g h : G} (hgh : g ≠ h) :
    X.proj g ≫ X.proj h = 0 := by
  rw [X.proj_comp, if_neg hgh]

/-- If the projection of degree `g` is the identity, all the others vanish. -/
theorem proj_eq_zero_of_ne {X : GroupGradedObj G V} {g h : G} (hX : X.proj g = 𝟙 X.obj)
    (hgh : h ≠ g) : X.proj h = 0 := by
  rw [← Category.comp_id (X.proj h), ← hX, X.proj_comp_of_ne hgh]

/-- The object `A` of `V` placed in degree `g`. -/
abbrev single (g : G) (A : V) : GroupGradedObj G V where
  obj := A
  proj h := if h = g then 𝟙 A else 0
  proj_comp a b := by
    by_cases ha : a = g
    · by_cases hb : b = g
      · rw [if_pos ha, if_pos hb, if_pos (ha.trans hb.symm), Category.comp_id]
      · rw [if_pos ha, if_neg hb, if_neg fun h : a = b => hb (h ▸ ha), Limits.comp_zero]
    · rw [if_neg ha, Limits.zero_comp, ite_self]
  sum_proj := by rw [Finset.sum_ite_eq' Finset.univ g, if_pos (Finset.mem_univ g)]

theorem single_proj (g : G) (A : V) (h : G) :
    (single g A : GroupGradedObj G V).proj h = if h = g then 𝟙 A else 0 := rfl

@[simp]
theorem single_proj_self (g : G) (A : V) : (single g A : GroupGradedObj G V).proj g = 𝟙 A :=
  if_pos rfl

section Biproduct

variable [HasFiniteBiproducts V] {J : Type} [Fintype J] (f : J → GroupGradedObj G V)

/-- The direct sum of finitely many graded objects: the direct sum in `V`, with the direct sums
of the projections. -/
noncomputable abbrev biproductObj : GroupGradedObj G V where
  obj := ⨁ fun j => (f j).obj
  proj g := biproduct.map fun j => (f j).proj g
  proj_comp g h := by
    refine biproduct.hom_ext _ _ fun j => ?_
    rw [Category.assoc, biproduct.map_π, biproduct.map_π_assoc, (f j).proj_comp]
    by_cases hgh : g = h
    · rw [if_pos hgh, if_pos hgh, biproduct.map_π]
    · rw [if_neg hgh, if_neg hgh, Limits.comp_zero, Limits.zero_comp]
  sum_proj := by
    refine biproduct.hom_ext _ _ fun j => ?_
    rw [Preadditive.sum_comp]
    simp_rw [biproduct.map_π]
    rw [← Preadditive.comp_sum, (f j).sum_proj, Category.comp_id, Category.id_comp]

/-- The bicone of the direct sum of finitely many graded objects. -/
noncomputable abbrev biproductBicone : Bicone f where
  pt := biproductObj f
  π j := homMk (biproduct.π (fun j => (f j).obj) j) fun g =>
    biproduct.map_π (fun j => (f j).proj g) j
  ι j := homMk (biproduct.ι (fun j => (f j).obj) j) fun g =>
    (biproduct.ι_map (fun j => (f j).proj g) j).symm
  ι_π j j' := by
    refine hom_ext ?_
    by_cases h : j = j'
    · subst h
      rw [dif_pos rfl, eqToHom_refl]
      exact biproduct.ι_π_self (fun j => (f j).obj) j
    · rw [dif_neg h]
      exact biproduct.ι_π_ne (fun j => (f j).obj) h

/-- The bicone of the direct sum is a biproduct. -/
noncomputable def biproductBiconeIsBilimit : (biproductBicone f).IsBilimit :=
  isBilimitOfTotal _ (hom_ext (by
    rw [sum_val]
    show ∑ j, biproduct.π (fun j => (f j).obj) j ≫ biproduct.ι (fun j => (f j).obj) j = 𝟙 _
    exact biproduct.total (f := fun j => (f j).obj)))

end Biproduct

instance [HasFiniteBiproducts V] : HasFiniteBiproducts (GroupGradedObj G V) :=
  ⟨fun _ => ⟨fun f => ⟨⟨biproductBicone f, biproductBiconeIsBilimit f⟩⟩⟩⟩

end GroupGradedObj

end CategoryTheory
