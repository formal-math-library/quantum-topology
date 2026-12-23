import Canon.CategoryTheory.Bicategory.Linear.BicategoryLinear
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Idempotents.FunctorCategories
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Vector spaces and pairs of vector spaces

The bicategory with two objects, the rational vector spaces and the pairs of rational vector spaces,
and with the additive functors between them as 1-morphisms. The sum of a pair and the pair of a vector
space with itself are adjoint on both sides. The endomorphisms of the identity of the vector spaces are
the scalars, those of the identity of the pairs are not.
-/

noncomputable section

open CategoryTheory Limits

namespace ComplementaryLemmas.Morita

/-- Idempotents split in the category of additive functors if they do so in the target. -/
theorem isIdempotentComplete_additiveFunctor {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [IsIdempotentComplete D] : IsIdempotentComplete (C ⥤+ D) where
  idempotents_split F p hp := by
    obtain ⟨G, i, e, h₁, h₂⟩ := IsIdempotentComplete.idempotents_split F.1 p.hom
      (congrArg InducedCategory.Hom.hom hp)
    have key {X Y : C} (f : X ⟶ Y) : G.map f = i.app X ≫ F.1.map f ≫ e.app Y := by
      rw [e.naturality, ← Category.assoc, ← NatTrans.comp_app, h₁, NatTrans.id_app,
        Category.id_comp]
    have : G.Additive := ⟨fun {X Y f g} => by
      simp only [key, F.1.map_add, Preadditive.add_comp, Preadditive.comp_add]⟩
    exact ⟨.of G, ObjectProperty.homMk i, ObjectProperty.homMk e, ObjectProperty.hom_ext _ h₁,
      ObjectProperty.hom_ext _ h₂⟩

/-- The two objects. -/
inductive SpaceCount : Type
  | one
  | two

namespace SpaceCount

/-- One or two indices. -/
def Index : SpaceCount → Type
  | one => Unit
  | two => Bool

instance : ∀ x : SpaceCount, Fintype x.Index
  | one => inferInstanceAs (Fintype Unit)
  | two => inferInstanceAs (Fintype Bool)

instance : ∀ x : SpaceCount, DecidableEq x.Index
  | one => inferInstanceAs (DecidableEq Unit)
  | two => inferInstanceAs (DecidableEq Bool)

/-- The families of one or two rational vector spaces. -/
abbrev Spaces (x : SpaceCount) : Type 1 := Discrete x.Index ⥤ ModuleCat.{0} ℚ

instance : Bicategory SpaceCount where
  Hom x y := x.Spaces ⥤+ y.Spaces
  id x := .of (𝟭 x.Spaces)
  comp F G := .of (F.1 ⋙ G.1)
  homCategory x y := inferInstanceAs (Category (x.Spaces ⥤+ y.Spaces))
  whiskerLeft F _ _ f := ObjectProperty.homMk (Functor.whiskerLeft F.1 f.hom)
  whiskerRight f G := ObjectProperty.homMk (Functor.whiskerRight f.hom G.1)
  associator F G H := ObjectProperty.isoMk _ (Functor.associator F.1 G.1 H.1)
  leftUnitor F := ObjectProperty.isoMk _ (Functor.leftUnitor F.1)
  rightUnitor F := ObjectProperty.isoMk _ (Functor.rightUnitor F.1)
  whisker_exchange η θ := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun X =>
    (θ.hom.naturality (η.hom.app X)).symm))
  pentagon F G H K := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun X => by
    change K.1.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    simp))
  triangle F G := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun X => by
    change 𝟙 _ ≫ 𝟙 _ = G.1.map (𝟙 _)
    simp))

instance (x y : SpaceCount) : Preadditive (x ⟶ y) :=
  inferInstanceAs (Preadditive (x.Spaces ⥤+ y.Spaces))

instance (x y : SpaceCount) : Linear ℚ (x ⟶ y) :=
  inferInstanceAs (Linear ℚ (additiveFunctor x.Spaces y.Spaces).FullSubcategory)

instance : BicategoryLinear ℚ SpaceCount where
  whiskerLeft_add _ _ _ _ _ := rfl
  whiskerLeft_smul _ _ _ _ _ := rfl
  add_whiskerRight _ _ F := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ => F.1.map_add))
  smul_whiskerRight r _ F :=
    ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ => F.1.map_smul r _))

instance (x y : SpaceCount) : IsIdempotentComplete (x ⟶ y) :=
  isIdempotentComplete_additiveFunctor (C := x.Spaces) (D := y.Spaces)

/-- The sum of the members of a family, as a constant family. -/
def totalFunctor (x y : SpaceCount) : x.Spaces ⥤ y.Spaces where
  obj F := (Functor.const _).obj (ModuleCat.of ℚ (∀ i, F.obj ⟨i⟩))
  map f := (Functor.const _).map
    (ModuleCat.ofHom (LinearMap.pi fun i => (f.app ⟨i⟩).hom ∘ₗ LinearMap.proj i))

instance (x y : SpaceCount) : (totalFunctor x y).Additive where

/-- The sum of the members of a family, as a 1-morphism. -/
def total (x y : SpaceCount) : x ⟶ y :=
  AdditiveFunctor.of (totalFunctor x y)

/-- A vector space of a family as a summand of each sum. -/
def totalUnit (x y : SpaceCount) : 𝟙 x ⟶ total x y ≫ total y x :=
  ObjectProperty.homMk (X := 𝟙 x) (Y := total x y ≫ total y x)
    { app F := Discrete.natTrans fun i =>
        ModuleCat.ofHom (LinearMap.pi fun _ => LinearMap.single ℚ (fun i => F.obj ⟨i⟩) i.as)
      naturality F G f := by
        ext ⟨i⟩ m
        funext j k
        exact (Pi.apply_single (fun k => (f.app ⟨k⟩).hom) (fun _ => map_zero _) i m k).symm }

/-- A sum of sums, mapped to the sum of the summands with one index. -/
def totalCounit (x y : SpaceCount) : total y x ≫ total x y ⟶ 𝟙 y :=
  ObjectProperty.homMk (X := total y x ≫ total x y) (Y := 𝟙 y)
    { app F := Discrete.natTrans fun j => ModuleCat.ofHom
        { toFun (m : ∀ _ : x.Index, ∀ j, F.obj ⟨j⟩) := ∑ i, m i j.as
          map_add' _ _ := Finset.sum_add_distrib
          map_smul' c m := (Finset.smul_sum (r := c) (f := fun i => m i j.as)).symm }
      naturality F G f := by
        ext ⟨j⟩ m
        exact (map_sum (f.app ⟨j⟩).hom _ _).symm }

open Bicategory in
/-- The sums are adjoint to each other. -/
def totalAdj (x y : SpaceCount) : Bicategory.Adjunction (total x y) (total y x) where
  unit := totalUnit x y
  counit := totalCounit x y
  left_triangle := by
    have h : leftZigzag (totalUnit x y) (totalCounit x y) =
        totalUnit x y ▷ total x y ≫ (α_ _ _ _).hom ≫ total x y ◁ totalCounit x y := by
      simp only [leftZigzag]
      bicategory
    refine h.trans (ObjectProperty.hom_ext _ (NatTrans.ext (funext fun F => ?_)))
    ext ⟨j⟩ m
    exact Finset.univ_sum_single (M := fun i => F.obj ⟨i⟩) m
  right_triangle := by
    have h : rightZigzag (totalUnit x y) (totalCounit x y) =
        total y x ◁ totalUnit x y ≫ (α_ _ _ _).inv ≫ totalCounit x y ▷ total y x := by
      simp only [rightZigzag]
      bicategory
    refine h.trans (ObjectProperty.hom_ext _ (NatTrans.ext (funext fun F => ?_)))
    ext ⟨i⟩ m
    funext j
    refine (Finset.sum_eq_single (M := F.obj ⟨j⟩) i (fun i' _ hi => ?_) fun h => ?_).trans
      (congrFun (Pi.single_eq_same (M := fun _ => ∀ j, F.obj ⟨j⟩) i m) j)
    · exact congrFun (Pi.single_eq_of_ne (M := fun _ => ∀ j, F.obj ⟨j⟩) hi m) j
    · exact absurd (Finset.mem_univ i) h

/-- The composites of the units with the other counits count the indices. -/
theorem totalUnit_comp_totalCounit (x y : SpaceCount) :
    totalUnit x y ≫ totalCounit y x = (Fintype.card y.Index : ℚ) • 𝟙 (𝟙 x) := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun F => ?_))
  ext ⟨i⟩ m
  exact (Finset.sum_congr rfl fun _ _ => Pi.single_eq_same (M := fun i => F.obj ⟨i⟩) i m).trans
    ((Finset.sum_const (M := F.obj ⟨i⟩) m).trans (Nat.cast_smul_eq_nsmul ℚ _ _).symm)

instance (x : SpaceCount) : Nonempty x.Index := by
  cases x
  exacts [⟨()⟩, ⟨true⟩]

/-- These composites are invertible. -/
theorem isIso_totalUnit_comp_totalCounit (x y : SpaceCount) :
    IsIso (totalUnit x y ≫ totalCounit y x) := by
  have h : (Fintype.card y.Index : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [totalUnit_comp_totalCounit]
  exact ⟨(Fintype.card y.Index : ℚ)⁻¹ • 𝟙 _, by simp [smul_smul, h], by simp [smul_smul, h]⟩

/-- An endomorphism of the identity of the vector spaces is a scalar. -/
theorem exists_eq_smul_id (f : 𝟙 one ⟶ 𝟙 one) : ∃ c : ℚ, f = c • 𝟙 (𝟙 one) := by
  let R : one.Spaces := (Functor.const _).obj (ModuleCat.of ℚ ℚ)
  let c : ℚ := ((f.hom.app R).app ⟨()⟩).hom (1 : ℚ)
  refine ⟨c, ObjectProperty.hom_ext _ (NatTrans.ext (funext fun F => ?_))⟩
  ext ⟨i⟩ m
  let g : R ⟶ F := Discrete.natTrans fun i =>
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ (F.obj i) m)
  have h : ((f.hom.app F).app ⟨i⟩).hom ((1 : ℚ) • m) = c • (m : F.obj ⟨i⟩) :=
    congrArg (fun t => (t.app ⟨()⟩).hom (1 : ℚ)) (f.hom.naturality g)
  rw [one_smul] at h
  exact h

/-- The first member of a pair, as an endomorphism of the identity of the pairs. -/
def firstMember : 𝟙 two ⟶ 𝟙 two :=
  ObjectProperty.homMk (X := 𝟙 two) (Y := 𝟙 two)
    { app F := Discrete.natTrans fun i =>
        ModuleCat.ofHom (bif (i.as : Bool) then LinearMap.id else 0)
      naturality F G f := by
        ext ⟨i⟩ m
        cases i
        · exact (map_zero (f.app ⟨false⟩).hom).symm
        · rfl }

/-- The endomorphisms of the identity of the pairs are not all scalars. -/
theorem firstMember_ne_smul_id (c : ℚ) : firstMember ≠ c • 𝟙 (𝟙 two) := by
  intro h
  have h' (i : Bool) := congrArg (fun t =>
    (((t.hom.app ((Functor.const _).obj (ModuleCat.of ℚ ℚ))).app ⟨i⟩).hom (1 : ℚ) : ℚ)) h
  exact zero_ne_one (α := ℚ) ((h' false).trans (h' true).symm)

/-- The identities of the two objects have different spaces of endomorphisms. -/
theorem isEmpty_end_equiv : IsEmpty ((𝟙 one ⟶ 𝟙 one) ≃ₗ[ℚ] (𝟙 two ⟶ 𝟙 two)) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨a, ha⟩ := exists_eq_smul_id (e.symm firstMember)
  obtain ⟨b, hb⟩ := exists_eq_smul_id (e.symm (𝟙 (𝟙 two)))
  rw [e.symm_apply_eq, map_smul] at ha hb
  have hb0 : b ≠ 0 := by
    rintro rfl
    refine firstMember_ne_smul_id 0 ?_
    rw [zero_smul, ← Category.comp_id firstMember, hb, zero_smul, comp_zero]
  refine firstMember_ne_smul_id (a * b⁻¹) ?_
  rw [hb, smul_smul, mul_assoc, inv_mul_cancel₀ hb0, mul_one, ha]

end SpaceCount

end ComplementaryLemmas.Morita
