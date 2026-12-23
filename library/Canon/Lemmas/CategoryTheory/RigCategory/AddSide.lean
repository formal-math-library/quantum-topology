import Canon.CategoryTheory.Monoidal.RigCategory
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# The additive side of a rig category

For a rig category structure `r` on `K` the type synonym `AddSide r` is `K` with the additive
symmetric monoidal structure `(⊕, 0)` of `r` as its monoidal structure.  The file restates some
of the conditions of a rig category with whiskerings, in the form in which they say that the
functors `X ⊗ -` are monoidal for the sum, and gives criteria for a natural transformation
between monoidal functors to be monoidal in terms of the inverse structure maps.
-/

universe v' u' v u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory

section Criteria

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D]

/-- A natural transformation between monoidal functors is monoidal as soon as it commutes with
the inverse structure maps `η` and `δ`. -/
theorem NatTrans.IsMonoidal.of_oplax {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] (τ : F ⟶ G)
    (hη : τ.app (𝟙_ C) ≫ η G = η F)
    (hδ : ∀ X Y : C, τ.app (X ⊗ Y) ≫ δ G X Y = δ F X Y ≫ (τ.app X ⊗ₘ τ.app Y)) :
    NatTrans.IsMonoidal τ where
  unit := by
    rw [← cancel_mono (η G), Category.assoc, hη, Functor.Monoidal.ε_η, Functor.Monoidal.ε_η]
  tensor X Y := by
    rw [← cancel_mono (δ G X Y), Category.assoc, hδ, Functor.Monoidal.μ_δ_assoc,
      Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]

/-- A monoidal functor between braided categories is braided as soon as its inverse product
constraint `δ` commutes with the braidings. -/
@[instance_reducible]
def Functor.Braided.ofOplax [BraidedCategory C] [BraidedCategory D] (F : C ⥤ D) [F.Monoidal]
    (h : ∀ X Y : C, F.map (β_ X Y).hom ≫ δ F Y X = δ F X Y ≫ (β_ (F.obj X) (F.obj Y)).hom) :
    F.Braided where
  braided X Y := by
    rw [← cancel_mono (δ F Y X), Category.assoc, h, Functor.Monoidal.μ_δ_assoc, Category.assoc,
      Functor.Monoidal.μ_δ, Category.comp_id]

end Criteria

namespace RigCategory

variable {K : Type u} [Category.{v} K] [mul : MonoidalCategory K] (r : RigCategory K)

/-- For the additive structure, a sum of a morphism and an identity is a whiskering. -/
theorem add_tensorHom_id {X Y : K} (f : X ⟶ Y) (Z : K) :
    r.add.tensorHom f (𝟙 Z) = r.add.whiskerRight f Z :=
  @MonoidalCategory.tensorHom_id K _ r.add _ _ f Z

/-- For the additive structure, a sum of an identity and a morphism is a whiskering. -/
theorem add_id_tensorHom (Z : K) {X Y : K} (f : X ⟶ Y) :
    r.add.tensorHom (𝟙 Z) f = r.add.whiskerLeft Z f :=
  @MonoidalCategory.id_tensorHom K _ r.add Z _ _ f

/-- For the additive structure, a sum of two identities is an identity. -/
theorem add_id_tensorHom_id (X Y : K) :
    r.add.tensorHom (𝟙 X) (𝟙 Y) = 𝟙 (r.add.tensorObj X Y) :=
  @MonoidalCategory.id_tensorHom_id K _ r.add X Y

/-- The left distributor is natural in its first argument. -/
theorem distribLeft_naturality_left {X X' : K} (f : X ⟶ X') (Y Z : K) :
    f ▷ r.add.tensorObj Y Z ≫ (r.distribLeft X' Y Z).hom =
      (r.distribLeft X Y Z).hom ≫ r.add.tensorHom (f ▷ Y) (f ▷ Z) := by
  have h := r.distribLeft_naturality f (𝟙 Y) (𝟙 Z)
  rw [add_id_tensorHom_id, MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_id,
    MonoidalCategory.tensorHom_id] at h
  exact h

/-- The left distributor is natural in its second argument. -/
theorem distribLeft_naturality_middle (X : K) {Y Y' : K} (f : Y ⟶ Y') (Z : K) :
    (r.distribLeft X Y Z).hom ≫ r.add.whiskerRight (X ◁ f) (X ⊗ Z) =
      X ◁ r.add.whiskerRight f Z ≫ (r.distribLeft X Y' Z).hom := by
  have h := r.distribLeft_naturality (𝟙 X) f (𝟙 Z)
  rw [MonoidalCategory.id_tensorHom, MonoidalCategory.id_tensorHom,
    MonoidalCategory.id_tensorHom, MonoidalCategory.whiskerLeft_id, add_tensorHom_id,
    add_tensorHom_id] at h
  exact h.symm

/-- The left distributor is natural in its third argument. -/
theorem distribLeft_naturality_right (X Y : K) {Z Z' : K} (f : Z ⟶ Z') :
    (r.distribLeft X Y Z).hom ≫ r.add.whiskerLeft (X ⊗ Y) (X ◁ f) =
      X ◁ r.add.whiskerLeft Y f ≫ (r.distribLeft X Y Z').hom := by
  have h := r.distribLeft_naturality (𝟙 X) (𝟙 Y) f
  rw [MonoidalCategory.id_tensorHom, MonoidalCategory.id_tensorHom,
    MonoidalCategory.id_tensorHom, MonoidalCategory.whiskerLeft_id, add_id_tensorHom,
    add_id_tensorHom] at h
  exact h.symm

/-- Condition (V) of a rig category, written with whiskerings. -/
theorem distribLeft_addAssociator_whisker (X Y Z W : K) :
    (r.distribLeft X (r.add.tensorObj Y Z) W).hom ≫
        r.add.whiskerRight (r.distribLeft X Y Z).hom (X ⊗ W) ≫
          (r.add.associator (X ⊗ Y) (X ⊗ Z) (X ⊗ W)).hom =
      X ◁ (r.add.associator Y Z W).hom ≫ (r.distribLeft X Y (r.add.tensorObj Z W)).hom ≫
        r.add.whiskerLeft (X ⊗ Y) (r.distribLeft X Z W).hom := by
  have h := r.distribLeft_addAssociator X Y Z W
  rw [add_tensorHom_id, add_id_tensorHom] at h
  exact h.symm

/-- Condition (XIX) of a rig category, solved for the inverse of the additive left unitor. -/
theorem leftUnitor_inv_eq_distribLeft (X Y : K) :
    (r.add.leftUnitor (X ⊗ Y)).inv =
      X ◁ (r.add.leftUnitor Y).inv ≫ (r.distribLeft X r.add.tensorUnit Y).hom ≫
        r.add.whiskerRight (r.annihRight X).hom (X ⊗ Y) := by
  have h := r.distribLeft_zero_add X Y
  rw [add_tensorHom_id] at h
  rw [← cancel_mono (r.add.leftUnitor (X ⊗ Y)).hom, Iso.inv_hom_id, Category.assoc,
    Category.assoc, h, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id]

/-- Condition (XXI) of a rig category, solved for the inverse of the additive right unitor. -/
theorem rightUnitor_inv_eq_distribLeft (X Y : K) :
    (r.add.rightUnitor (X ⊗ Y)).inv =
      X ◁ (r.add.rightUnitor Y).inv ≫ (r.distribLeft X Y r.add.tensorUnit).hom ≫
        r.add.whiskerLeft (X ⊗ Y) (r.annihRight X).hom := by
  have h := r.distribLeft_add_zero X Y
  rw [add_id_tensorHom] at h
  rw [← cancel_mono (r.add.rightUnitor (X ⊗ Y)).hom, Iso.inv_hom_id, Category.assoc,
    Category.assoc, h, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id]

/-- The right distributor is natural in its first two arguments. -/
theorem distribRight_naturality_left {X X' Y Y' : K} (f : X ⟶ X') (g : Y ⟶ Y') (Z : K) :
    r.add.tensorHom f g ▷ Z ≫ (r.distribRight X' Y' Z).hom =
      (r.distribRight X Y Z).hom ≫ r.add.tensorHom (f ▷ Z) (g ▷ Z) := by
  have h := r.distribRight_naturality f g (𝟙 Z)
  rw [MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_id,
    MonoidalCategory.tensorHom_id] at h
  exact h

/-- The right distributor is natural in its third argument. -/
theorem distribRight_naturality_right (X Y : K) {Z Z' : K} (f : Z ⟶ Z') :
    r.add.tensorObj X Y ◁ f ≫ (r.distribRight X Y Z').hom =
      (r.distribRight X Y Z).hom ≫ r.add.tensorHom (X ◁ f) (Y ◁ f) := by
  have h := r.distribRight_naturality (𝟙 X) (𝟙 Y) f
  rw [add_id_tensorHom_id, MonoidalCategory.id_tensorHom, MonoidalCategory.id_tensorHom,
    MonoidalCategory.id_tensorHom] at h
  exact h

/-- Condition (IV) of a rig category, written with whiskerings. -/
theorem distribRight_addAssociator_whisker (X Y Z W : K) :
    (r.distribRight (r.add.tensorObj X Y) Z W).hom ≫
        r.add.whiskerRight (r.distribRight X Y W).hom (Z ⊗ W) ≫
          (r.add.associator (X ⊗ W) (Y ⊗ W) (Z ⊗ W)).hom =
      (r.add.associator X Y Z).hom ▷ W ≫ (r.distribRight X (r.add.tensorObj Y Z) W).hom ≫
        r.add.whiskerLeft (X ⊗ W) (r.distribRight Y Z W).hom := by
  have h := r.distribRight_addAssociator X Y Z W
  rw [add_tensorHom_id, add_id_tensorHom] at h
  exact h.symm

/-- Condition (XX) of a rig category, written with a whiskering. -/
theorem distribRight_zero_add_whisker (X W : K) :
    (r.distribRight r.add.tensorUnit X W).hom ≫
        r.add.whiskerRight (r.annihLeft W).hom (X ⊗ W) ≫ (r.add.leftUnitor (X ⊗ W)).hom =
      (r.add.leftUnitor X).hom ▷ W := by
  have h := r.distribRight_zero_add W X
  rw [add_tensorHom_id] at h
  exact h

/-- Condition (XXII) of a rig category, written with a whiskering. -/
theorem distribRight_add_zero_whisker (X W : K) :
    (r.distribRight X r.add.tensorUnit W).hom ≫
        r.add.whiskerLeft (X ⊗ W) (r.annihLeft W).hom ≫ (r.add.rightUnitor (X ⊗ W)).hom =
      (r.add.rightUnitor X).hom ▷ W := by
  have h := r.distribRight_add_zero X W
  rw [add_id_tensorHom] at h
  exact h

/-- Condition (IX) of a rig category, with the exchange of the middle summands on the other
side. -/
theorem distribRight_distribLeft_tensorδ (a b c d : K) :
    (r.distribRight a b (r.add.tensorObj c d)).hom ≫
        r.add.tensorHom (r.distribLeft a c d).hom (r.distribLeft b c d).hom ≫
          @MonoidalCategory.tensorδ K _ r.add r.addSymm.toBraidedCategory
            (a ⊗ c) (b ⊗ c) (a ⊗ d) (b ⊗ d) =
      (r.distribLeft (r.add.tensorObj a b) c d).hom ≫
        r.add.tensorHom (r.distribRight a b c).hom (r.distribRight a b d).hom := by
  rw [← Category.assoc, ← r.distribLeft_distribRight a b c d, Category.assoc, Category.assoc,
    @MonoidalCategory.tensorμ_tensorδ K _ r.add r.addSymm.toBraidedCategory, Category.comp_id]

/-- Condition (XVI) of a rig category, solved for the left annihilator of a product. -/
theorem associator_annihLeft (X Y : K) :
    (α_ r.add.tensorUnit X Y).hom ≫ (r.annihLeft (X ⊗ Y)).hom =
      (r.annihLeft X).hom ▷ Y ≫ (r.annihLeft Y).hom := by
  rw [r.annihLeft_tensor X Y, Iso.hom_inv_id_assoc]

end RigCategory

variable {K : Type u} [Category.{v} K] [mul : MonoidalCategory K] (r : RigCategory K)

/-- The additive side of a rig category: the category `K` itself, with the additive symmetric
monoidal structure `(⊕, 0)` of the rig structure `r` as its monoidal structure. -/
def AddSide (_ : RigCategory K) : Type u := K

namespace AddSide

instance : Category.{v} (AddSide r) := inferInstanceAs (Category.{v} K)

instance : MonoidalCategory (AddSide r) := r.add

instance : SymmetricCategory (AddSide r) := r.addSymm

/-- The action of `K` on its additive side: `X` acts as `X ⊗ -`. -/
def act : K ⥤ AddSide r ⥤ AddSide r := curriedTensor K

/-- The functor `X ⊗ -` is oplax monoidal for the sum: its structure maps are the left
distributor `X ⊗ (Y ⊕ Z) ⟶ (X ⊗ Y) ⊕ (X ⊗ Z)` and the right annihilator `X ⊗ 0 ⟶ 0`. -/
instance actOplaxMonoidal (X : K) : ((act r).obj X).OplaxMonoidal where
  η := (r.annihRight X).hom
  δ Y Z := (r.distribLeft X Y Z).hom
  δ_natural_left f Z := r.distribLeft_naturality_middle X f Z
  δ_natural_right Y f := r.distribLeft_naturality_right X Y f
  oplax_associativity Y Z W := r.distribLeft_addAssociator_whisker X Y Z W
  oplax_left_unitality Y := r.leftUnitor_inv_eq_distribLeft X Y
  oplax_right_unitality Y := r.rightUnitor_inv_eq_distribLeft X Y

instance (X : K) : IsIso (η ((act r).obj X)) :=
  inferInstanceAs (IsIso (r.annihRight X).hom)

instance (X : K) (Y Z : AddSide r) : IsIso (δ ((act r).obj X) Y Z) :=
  inferInstanceAs (IsIso (r.distribLeft X Y Z).hom)

/-- The functor `X ⊗ -` is monoidal for the sum. -/
noncomputable instance actMonoidal (X : K) : ((act r).obj X).Monoidal :=
  Functor.Monoidal.ofOplaxMonoidal _

/-- The functor `X ⊗ -` is symmetric monoidal for the sum, by condition (I) of a rig
category. -/
noncomputable instance actBraided (X : K) : ((act r).obj X).Braided :=
  Functor.Braided.ofOplax _ fun Y Z => (r.distribLeft_addBraiding X Y Z).symm

end AddSide

end CategoryTheory
