import Canon.CategoryTheory.Basic
import Canon.CategoryTheory.Enriched.Basic
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Mat

universe w v v₂ v₃ u u₁ u₂ u₃

open CategoryTheory Limits

namespace CategoryTheory

variable (C : Type u₁) [Category.{v} C] [Preadditive C]

class GradedPreadditive where
  homDeg (X Y : C) (s : ℤ) : AddSubgroup (X ⟶ Y)
  isInternal (X Y : C) : DirectSum.IsInternal (homDeg X Y)
  id_mem (X : C) : 𝟙 X ∈ homDeg X X 0
  comp_mem {X Y Z : C} {s t : ℤ} {f : X ⟶ Y} {g : Y ⟶ Z} :
    f ∈ homDeg X Y s → g ∈ homDeg Y Z t → f ≫ g ∈ homDeg X Z (s + t)

open GradedPreadditive

def GradedPreadditive.HasTranslation [GradedPreadditive C] : Prop :=
  ∀ (X : C) (m : ℤ), ∃ (Y : C) (e : X ≅ Y), e.hom ∈ homDeg X Y m

def GradedPreadditive.HasHomogeneousBiproducts [GradedPreadditive C] : Prop :=
  HasZeroObject C ∧ ∀ X Y : C, ∃ b : BinaryBicone X Y, Nonempty b.IsBilimit ∧
    (∃ s, b.fst ∈ homDeg b.pt X s) ∧ (∃ s, b.snd ∈ homDeg b.pt Y s) ∧
      (∃ s, b.inl ∈ homDeg X b.pt s) ∧ ∃ s, b.inr ∈ homDeg Y b.pt s

/-- A graded additive category: a graded preadditive category with a zero object in which any two
objects have a direct sum whose injections and projections are homogeneous, each of some degree,
which need not be `0`. The class carries the grading; `GradedPreadditive.HasHomogeneousBiproducts`
is the same condition on a given grading.

See more: lauda-categorification-quantum-sl2 p.25 -/
class GradedAdditive extends GradedPreadditive C where
  /-- There is a zero object. -/
  hasZeroObject : HasZeroObject C
  /-- Any two objects have a direct sum with homogeneous injections and projections. -/
  exists_bicone (X Y : C) : ∃ b : BinaryBicone X Y, Nonempty b.IsBilimit ∧
    (∃ s, b.fst ∈ homDeg b.pt X s) ∧ (∃ s, b.snd ∈ homDeg b.pt Y s) ∧
      (∃ s, b.inl ∈ homDeg X b.pt s) ∧ ∃ s, b.inr ∈ homDeg Y b.pt s

attribute [instance] GradedAdditive.hasZeroObject

variable {C} in
instance GradedAdditive.hasBinaryBiproducts [GradedAdditive C] : HasBinaryBiproducts C where
  has_binary_biproduct X Y :=
    have h := Classical.choose_spec (GradedAdditive.exists_bicone X Y)
    HasBinaryBiproduct.mk ⟨_, h.1.some⟩

variable {C} {D : Type u₂} [Category.{v₂} D] [Preadditive D]

class Functor.GradedAdditive [GradedPreadditive C] [GradedPreadditive D] (F : C ⥤ D) : Prop
    extends F.Additive where
  map_mem {X Y : C} {s : ℤ} {f : X ⟶ Y} :
    f ∈ homDeg X Y s → F.map f ∈ homDeg (F.obj X) (F.obj Y) s

instance Functor.GradedAdditive.id [GradedPreadditive C] : (𝟭 C).GradedAdditive where
  map_mem hf := hf

instance Functor.GradedAdditive.comp {E : Type u₃} [Category.{v₃} E] [Preadditive E]
    [GradedPreadditive C] [GradedPreadditive D] [GradedPreadditive E] (F : C ⥤ D) (G : D ⥤ E)
    [F.GradedAdditive] [G.GradedAdditive] : (F ⋙ G).GradedAdditive where
  map_mem hf := Functor.GradedAdditive.map_mem (F := G) (Functor.GradedAdditive.map_mem (F := F) hf)

instance Mat_.instLinear {R : Type w} [CommRing R] {C : Type u₃} [Category.{v₃} C]
    [Preadditive C] [Linear R C] : Linear R (Mat_ C) where
  homModule M N := inferInstanceAs (Module R (∀ i j, M.X i ⟶ N.X j))
  smul_comp M N K r f g := by
    ext i k
    change ∑ j, (r • f i j) ≫ g j k = r • ∑ j, f i j ≫ g j k
    simp only [Linear.smul_comp, Finset.smul_sum]
  comp_smul M N K f r g := by
    ext i k
    change ∑ j, f i j ≫ (r • g j k) = r • ∑ j, f i j ≫ g j k
    simp only [Linear.comp_smul, Finset.smul_sum]

structure AddCat where
  carrier : Type u
  [str : Category.{v} carrier]
  [preadditive : Preadditive carrier]
  [hasFiniteBiproducts : HasFiniteBiproducts carrier]

attribute [instance] AddCat.str AddCat.preadditive AddCat.hasFiniteBiproducts

instance : Category.{max u v} AddCat.{v, u} where
  Hom A B := {F : A.carrier ⥤ B.carrier // F.Additive}
  id A := ⟨𝟭 A.carrier, inferInstance⟩
  comp F G := ⟨F.1 ⋙ G.1, by have := F.2; have := G.2; infer_instance⟩
  id_comp F := Subtype.ext (Functor.id_comp F.1)
  comp_id F := Subtype.ext (Functor.comp_id F.1)
  assoc F G H := Subtype.ext (Functor.assoc F.1 G.1 H.1)

structure ModuleObject (R : Type w) [Ring R] (C : Type u₁) [Category.{v} C] [Preadditive C] where
  X : C
  act : R →+* End X

instance (R : Type w) [Ring R] : Category.{v} (ModuleObject R C) where
  Hom M N := {f : M.X ⟶ N.X // ∀ r, M.act r ≫ f = f ≫ N.act r}
  id M := ⟨𝟙 M.X, fun r => by rw [Category.comp_id, Category.id_comp]⟩
  comp f g := ⟨f.1 ≫ g.1, fun r => by
    rw [← Category.assoc, f.2, Category.assoc, g.2, Category.assoc]⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

end CategoryTheory
