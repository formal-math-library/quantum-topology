import Canon.CategoryTheory.Limits.CategoricalProduct
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.Order.Category.Preord
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for products of two objects

The universal property is checked against Mathlib's limit cones, on the cartesian product of
types, on meets in a partial order, and on categories without products.
-/

namespace CategoryTheory.CategoricalProduct

universe v u

open Limits

variable {C : Type u} [Category.{v} C] {A B : C}

/-- The morphism `⟨f, g⟩` to a product: the only one whose composites with the two projections
are `f` and `g`. -/
noncomputable def lift (P : CategoricalProduct A B) {T : C} (f : T ⟶ A) (g : T ⟶ B) : T ⟶ P.pt :=
  (P.existsUnique_lift f g).choose

/-- The first component of `⟨f, g⟩` is `f`. -/
theorem lift_fst (P : CategoricalProduct A B) {T : C} (f : T ⟶ A) (g : T ⟶ B) :
    P.lift f g ≫ P.fst = f :=
  (P.existsUnique_lift f g).choose_spec.1.1

/-- The second component of `⟨f, g⟩` is `g`. -/
theorem lift_snd (P : CategoricalProduct A B) {T : C} (f : T ⟶ A) (g : T ⟶ B) :
    P.lift f g ≫ P.snd = g :=
  (P.existsUnique_lift f g).choose_spec.1.2

/-- A morphism to a product is `⟨f, g⟩` as soon as its components are `f` and `g`: the choice
made in `lift` is forced. -/
theorem eq_lift (P : CategoricalProduct A B) {T : C} {f : T ⟶ A} {g : T ⟶ B} {h : T ⟶ P.pt}
    (hf : h ≫ P.fst = f) (hg : h ≫ P.snd = g) : h = P.lift f g :=
  (P.existsUnique_lift f g).choose_spec.2 h ⟨hf, hg⟩

/-- Two morphisms to a product with the same components are equal. -/
theorem hom_ext (P : CategoricalProduct A B) {T : C} {h k : T ⟶ P.pt}
    (h₁ : h ≫ P.fst = k ≫ P.fst) (h₂ : h ≫ P.snd = k ≫ P.snd) : h = k :=
  (P.eq_lift h₁ h₂).trans (P.eq_lift rfl rfl).symm

/-- A morphism to a product is the pairing of its two components. -/
theorem lift_comp_fst_snd (P : CategoricalProduct A B) {T : C} (h : T ⟶ P.pt) :
    P.lift (h ≫ P.fst) (h ≫ P.snd) = h :=
  (P.eq_lift rfl rfl).symm

/-- The pairing of the two projections is the identity. -/
theorem lift_fst_snd (P : CategoricalProduct A B) : P.lift P.fst P.snd = 𝟙 P.pt :=
  (P.eq_lift (Category.id_comp _) (Category.id_comp _)).symm

/-- Composition with a pairing: `k ≫ ⟨f, g⟩ = ⟨k ≫ f, k ≫ g⟩`. -/
theorem comp_lift (P : CategoricalProduct A B) {T T' : C} (k : T' ⟶ T) (f : T ⟶ A) (g : T ⟶ B) :
    k ≫ P.lift f g = P.lift (k ≫ f) (k ≫ g) :=
  P.eq_lift (by rw [Category.assoc, lift_fst]) (by rw [Category.assoc, lift_snd])

/-- The projections of a product form a limit cone in Mathlib's sense. -/
noncomputable def isLimit (P : CategoricalProduct A B) : IsLimit (BinaryFan.mk P.fst P.snd) :=
  BinaryFan.isLimitMk (fun s => P.lift s.fst s.snd) (fun _ => P.lift_fst _ _)
    (fun _ => P.lift_snd _ _) fun _ _ h₁ h₂ => P.eq_lift h₁ h₂

/-- A limit cone over two objects, in Mathlib's sense, is a product. -/
def ofIsLimit {c : BinaryFan A B} (hc : IsLimit c) : CategoricalProduct A B where
  pt := c.pt
  fst := c.fst
  snd := c.snd
  existsUnique_lift f g :=
    ⟨(BinaryFan.IsLimit.lift' hc f g).1, (BinaryFan.IsLimit.lift' hc f g).2,
      fun _ hh => BinaryFan.IsLimit.hom_ext hc
        (hh.1.trans (BinaryFan.IsLimit.lift' hc f g).2.1.symm)
        (hh.2.trans (BinaryFan.IsLimit.lift' hc f g).2.2.symm)⟩

/-- Passing from a limit cone to a product keeps the object and the projections. -/
theorem ofIsLimit_pt_fst_snd {c : BinaryFan A B} (hc : IsLimit c) :
    (ofIsLimit hc).pt = c.pt ∧ (ofIsLimit hc).fst = c.fst ∧ (ofIsLimit hc).snd = c.snd :=
  ⟨rfl, rfl, rfl⟩

/-- Two objects have a product exactly when they have one in Mathlib's sense. -/
theorem nonempty_iff_hasBinaryProduct :
    Nonempty (CategoricalProduct A B) ↔ HasBinaryProduct A B :=
  ⟨fun ⟨P⟩ => HasLimit.mk ⟨_, isLimit P⟩, fun _ => ⟨ofIsLimit (prodIsProd A B)⟩⟩

/-- The comparison morphism between two products of the same objects is invertible: a product is
unique up to an isomorphism that respects the projections. -/
noncomputable def ptIso (P Q : CategoricalProduct A B) : P.pt ≅ Q.pt where
  hom := Q.lift P.fst P.snd
  inv := P.lift Q.fst Q.snd
  hom_inv_id := P.hom_ext (by simp [lift_fst]) (by simp [lift_snd])
  inv_hom_id := Q.hom_ext (by simp [lift_fst]) (by simp [lift_snd])

/-- The comparison isomorphism respects the projections. -/
theorem ptIso_hom_fst_snd (P Q : CategoricalProduct A B) :
    (ptIso P Q).hom ≫ Q.fst = P.fst ∧ (ptIso P Q).hom ≫ Q.snd = P.snd :=
  ⟨lift_fst _ _ _, lift_snd _ _ _⟩

/-- Exchanging the projections gives a product of `B` and `A`. -/
noncomputable def swap (P : CategoricalProduct A B) : CategoricalProduct B A where
  pt := P.pt
  fst := P.snd
  snd := P.fst
  existsUnique_lift g f :=
    ⟨P.lift f g, ⟨P.lift_snd f g, P.lift_fst f g⟩, fun _ hh => P.eq_lift hh.2 hh.1⟩

/-- The swapped product has the same object. -/
theorem swap_pt (P : CategoricalProduct A B) : P.swap.pt = P.pt :=
  rfl

/-- The cartesian product of two types, with its two coordinate maps, is a product in the
category of types. -/
def typeProd (X Y : Type u) : CategoricalProduct X Y where
  pt := X × Y
  fst := TypeCat.ofHom (_root_.Prod.fst : X × Y → X)
  snd := TypeCat.ofHom (_root_.Prod.snd : X × Y → Y)
  existsUnique_lift {T} f g :=
    ⟨TypeCat.ofHom (fun t : T => ((f t, g t) : X × Y)), ⟨rfl, rfl⟩, fun h hh => by
      obtain ⟨rfl, rfl⟩ := hh
      rfl⟩

/-- In the category of types `⟨f, g⟩` sends `t` to the pair `(f t, g t)`. -/
theorem typeProd_lift_apply {X Y T : Type u} (f : T ⟶ X) (g : T ⟶ Y) (t : T) :
    ((typeProd X Y).lift f g t : X × Y) = (f t, g t) := by
  have h : (typeProd X Y).lift f g = TypeCat.ofHom (fun t : T => ((f t, g t) : X × Y)) :=
    ((typeProd X Y).eq_lift (h := TypeCat.ofHom fun t : T => ((f t, g t) : X × Y)) rfl rfl).symm
  rw [h]
  rfl

/-- The underlying type of a product of two types is in bijection with their cartesian
product. -/
noncomputable def typeEquivProd {X Y : Type u} (P : CategoricalProduct X Y) : P.pt ≃ X × Y :=
  (ptIso P (typeProd X Y)).toEquiv

/-- Every product of `Bool` with `Bool` in the category of types has four elements. -/
theorem card_pt_bool (P : CategoricalProduct Bool Bool) : Nat.card P.pt = 4 := by
  rw [Nat.card_congr (typeEquivProd P)]
  simp

/-- The type `Bool`, with the identity as both projections, is not a product of `Bool` with
itself: a product of these has four elements. -/
theorem bool_id_id_not_product :
    ¬ ∃ P : CategoricalProduct Bool Bool, Nonempty (P.pt ≃ Bool) := by
  rintro ⟨P, ⟨e⟩⟩
  have h := card_pt_bool P
  rw [Nat.card_congr e] at h
  simp at h

/-- In a partial order, seen as a category, the meet of two elements is their product. -/
def inf {α : Type u} [SemilatticeInf α] (a b : α) : CategoricalProduct a b where
  pt := a ⊓ b
  fst := homOfLE inf_le_left
  snd := homOfLE inf_le_right
  existsUnique_lift f g :=
    ⟨homOfLE (le_inf (leOfHom f) (leOfHom g)), ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
      fun _ _ => Subsingleton.elim _ _⟩

/-- In a partial order, seen as a category, a product of `a` and `b` is a greatest lower bound
of the two. -/
theorem isGLB_pt {α : Type u} [PartialOrder α] {a b : α} (P : CategoricalProduct a b) :
    IsGLB {a, b} P.pt := by
  refine ⟨?_, fun c hc => ?_⟩
  · rintro x (rfl | rfl)
    · exact leOfHom P.fst
    · exact leOfHom P.snd
  · exact leOfHom (P.lift (homOfLE (hc (Set.mem_insert _ _)))
      (homOfLE (hc (Set.mem_insert_of_mem _ rfl))))

/-- In the natural numbers ordered by `≤`, the product of `3` and `5` is `3`. -/
theorem pt_three_five (P : CategoricalProduct (3 : ℕ) 5) : P.pt = 3 := by
  have h := isGLB_pt P
  exact h.unique ⟨by rintro x (rfl | rfl) <;> simp, fun c hc => hc (Set.mem_insert _ _)⟩

/-- A category without products: in a discrete category two distinct objects have no
product, as nothing maps to both. -/
theorem isEmpty_discrete_of_ne {ι : Type u} {i j : ι} (h : i ≠ j) :
    IsEmpty (CategoricalProduct (Discrete.mk i) (Discrete.mk j)) :=
  ⟨fun P => h ((Discrete.eq_of_hom P.fst).symm.trans (Discrete.eq_of_hom P.snd))⟩

/-- A product of an object with itself need not be that object with two identity projections:
uniqueness of the factorisation fails for the type `Bool`. -/
theorem not_existsUnique_bool_id :
    ¬ ∀ (T : Type) (f g : T ⟶ Bool), ∃! h : T ⟶ Bool, h ≫ 𝟙 Bool = f ∧ h ≫ 𝟙 Bool = g := by
  intro H
  obtain ⟨h, ⟨h₁, h₂⟩, -⟩ := H Unit (TypeCat.ofHom fun _ => true) (TypeCat.ofHom fun _ => false)
  have := ConcreteCategory.congr_hom (h₁.symm.trans h₂) ()
  simp at this

end CategoryTheory.CategoricalProduct
