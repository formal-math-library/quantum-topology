import Canon.CategoryTheory.Bicategory.StrictHigher
import Canon.CategoryTheory.Bicategory.Pointed
import Mathlib.CategoryTheory.Bicategory.CatEnriched
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Algebra.Order.Group.Int
import Mathlib.CategoryTheory.Action
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.Product
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite

universe w v u

open CategoryTheory MonoidalCategory

namespace CategoryTheory

section InternalHom

/-- Degenerate case `n = 0` (strict 0-categories are sets): the function set `X → Y` with
evaluation is an internal hom in `Type`. -/
theorem isInternalHom_types_fun (X Y : Type) :
    IsInternalHom (X → Y) (TypeCat.ofHom fun p : (X → Y) × X => p.1 p.2) := by
  intro Z
  refine ⟨fun g g' h => ?_, fun f => ⟨TypeCat.ofHom fun z x => f (z, x), ?_⟩⟩
  · refine ConcreteCategory.hom_ext _ _ fun z => funext fun x => ?_
    exact congrArg (fun k : Z ⊗ X ⟶ Y => k (z, x)) h
  · exact ConcreteCategory.hom_ext _ _ fun p => rfl

/-- Non-instance: `Bool` with the evaluation that ignores the `X`-coordinate is not an internal
hom `Fun(Bool, Bool)` (the identity of `Bool`, as a map `PUnit × Bool → Bool`, does not factor). -/
theorem not_isInternalHom_types_ignoring :
    ¬ IsInternalHom (X := Bool) (Y := Bool) Bool (TypeCat.ofHom fun p : Bool × Bool => p.1) := by
  intro h
  obtain ⟨g, hg⟩ := (h PUnit).2 (TypeCat.ofHom fun p : PUnit × Bool => p.2)
  have h1 := congrArg (fun k : PUnit ⊗ Bool ⟶ Bool => k (PUnit.unit, true)) hg
  have h2 := congrArg (fun k : PUnit ⊗ Bool ⟶ Bool => k (PUnit.unit, false)) hg
  change g PUnit.unit = true at h1
  change g PUnit.unit = false at h2
  rw [h1] at h2
  exact Bool.noConfusion h2

/-- Non-instance: `(Bool → Bool) × Bool` with evaluation on the first factor is not an internal
hom `Fun(Bool, Bool)`: two different maps into it have the same composite with evaluation. -/
theorem not_isInternalHom_types_redundant :
    ¬ IsInternalHom (X := Bool) (Y := Bool) ((Bool → Bool) × Bool)
      (TypeCat.ofHom fun p : ((Bool → Bool) × Bool) × Bool => p.1.1 p.2) := by
  intro h
  have e := (h PUnit).1 (a₁ := TypeCat.ofHom fun _ => (_root_.id, true))
    (a₂ := TypeCat.ofHom fun _ => (_root_.id, false)) (ConcreteCategory.hom_ext _ _ fun _ => rfl)
  have e' := congrArg (fun k : PUnit ⟶ (Bool → Bool) × Bool => (k PUnit.unit).2) e
  change true = false at e'
  exact Bool.noConfusion e'

end InternalHom

section TwoGroupoid

/-- The delooping `BG` of a group (one object, the elements of `G` as 1-morphisms, only
identity 2-morphisms) is a 2-groupoid. -/
theorem isTwoGroupoid_locallyDiscrete_singleObj (G : Type) [Group G] :
    Bicategory.IsTwoGroupoid (LocallyDiscrete (SingleObj G)) :=
  ⟨fun a b => inferInstanceAs (IsGroupoid (Discrete (a.as ⟶ b.as))), fun f => ⟨⟨(f.as : G)⁻¹⟩,
    ⟨eqToIso (Discrete.ext (inv_mul_cancel (f.as : G)))⟩,
    ⟨eqToIso (Discrete.ext (mul_inv_cancel (f.as : G)))⟩⟩⟩

/-- A bicategory with (at most) one object and one 1-morphism between any two objects,
all of whose 2-morphisms are invertible, is a 2-groupoid. -/
theorem isTwoGroupoid_of_subsingleton (B : Type u) [Bicategory.{w, v} B] [Subsingleton B]
    [∀ a b : B, Subsingleton (a ⟶ b)] (h : Bicategory.IsLocallyGroupoid B) :
    Bicategory.IsTwoGroupoid B :=
  ⟨h, fun {a b} _ => ⟨(Subsingleton.elim a b ▸ 𝟙 a : b ⟶ a),
    ⟨eqToIso (Subsingleton.elim _ _)⟩, ⟨eqToIso (Subsingleton.elim _ _)⟩⟩⟩

/-- Non-instance: the delooping of the multiplicative monoid `ℕ` is not a 2-groupoid (its
2-morphisms are invertible, but the 1-morphism `0` has no inverse up to 2-isomorphism). -/
theorem not_isTwoGroupoid_locallyDiscrete_singleObj_nat :
    ¬ Bicategory.IsTwoGroupoid (LocallyDiscrete (SingleObj ℕ)) := by
  intro h
  let a : LocallyDiscrete (SingleObj ℕ) := ⟨Quiver.SingleObj.star ℕ⟩
  obtain ⟨g, ⟨i⟩, -⟩ := h.exists_weakInverse (⟨(0 : ℕ)⟩ : a ⟶ a)
  have h1 : ∃ n : ℕ, n * 0 = 1 := ⟨g.as, congrArg Discrete.as (LocallyDiscrete.eq_of_hom i.hom)⟩
  obtain ⟨n, hn⟩ := h1
  rw [Nat.mul_zero] at hn
  exact Nat.zero_ne_one hn

/-- The thin monoidal category `(ℤ, ≤, +, 0)`. -/
@[instance_reducible]
def intAddMonoidal : MonoidalCategory ℤ where
  tensorObj a b := a + b
  whiskerLeft a {_ _} f := homOfLE (Int.add_le_add_left (leOfHom f) a)
  whiskerRight f b := homOfLE (Int.add_le_add_right (leOfHom f) b)
  tensorHom f g := homOfLE (Int.add_le_add (leOfHom f) (leOfHom g))
  tensorUnit := 0
  associator a b c := eqToIso (Int.add_assoc a b c)
  leftUnitor a := eqToIso (Int.zero_add a)
  rightUnitor a := eqToIso (Int.add_zero a)
  tensorHom_def := by intros; exact Subsingleton.elim _ _
  id_tensorHom_id := by intros; exact Subsingleton.elim _ _
  tensorHom_comp_tensorHom := by intros; exact Subsingleton.elim _ _
  whiskerLeft_id := by intros; exact Subsingleton.elim _ _
  id_whiskerRight := by intros; exact Subsingleton.elim _ _
  associator_naturality := by intros; exact Subsingleton.elim _ _
  leftUnitor_naturality := by intros; exact Subsingleton.elim _ _
  rightUnitor_naturality := by intros; exact Subsingleton.elim _ _
  pentagon := by intros; exact Subsingleton.elim _ _
  triangle := by intros; exact Subsingleton.elim _ _

attribute [local instance] intAddMonoidal

/-- Non-instance: the one-object bicategory of `(ℤ, ≤, +)` is not a 2-groupoid: every 1-morphism
`n` is invertible (with inverse `-n`), but the 2-morphism `0 ≤ 1` is not invertible. -/
theorem not_isTwoGroupoid_monoidalSingleObj_int :
    ¬ Bicategory.IsTwoGroupoid (MonoidalSingleObj ℤ) := by
  intro h
  let a : MonoidalSingleObj ℤ := default
  have hZ : IsGroupoid ℤ := h.isLocallyGroupoid a a
  have h10 : (1 : ℤ) ≤ 0 := leOfHom (inv (homOfLE (show (0 : ℤ) ≤ 1 by decide)))
  omega

end TwoGroupoid

section InfinityCategory

/-- Helper cells: one 0-cell, the 1-cells are `ℕ`, a 2-cell is a pair (source, target) of
1-cells, and higher cells are trivial. -/
def magmaCell : ℕ → Type
  | 0 => PUnit
  | 1 => ℕ
  | _ + 2 => ℕ × ℕ

/-- Sources of `magmaCell`. -/
def magmaSrc : (l : ℕ) → magmaCell (l + 1) → magmaCell l
  | 0, _ => PUnit.unit
  | 1, x => _root_.Prod.fst (β := ℕ) x
  | _ + 2, x => x

/-- Targets of `magmaCell`. -/
def magmaTgt : (l : ℕ) → magmaCell (l + 1) → magmaCell l
  | 0, _ => PUnit.unit
  | 1, x => _root_.Prod.snd (α := ℕ) x
  | _ + 2, x => x

/-- Identities of `magmaCell`; the identity 1-cell is `0`. -/
def magmaId : (l : ℕ) → magmaCell l → magmaCell (l + 1)
  | 0, _ => (0 : ℕ)
  | 1, x => _root_.Prod.mk (α := ℕ) (β := ℕ) x x
  | _ + 2, x => x

/-- Composition of `magmaCell`; 1-cells compose by `f, g ↦ 2f + g`. -/
def magmaComp : (l : ℕ) → magmaCell (l + 1) → magmaCell (l + 1) → magmaCell (l + 1)
  | 0, f, g => Nat.add (Nat.mul 2 f) g
  | 1, f, g => (_root_.Prod.fst (β := ℕ) f, _root_.Prod.snd (α := ℕ) g)
  | _ + 2, _, g => g

/-- The ∞-category of `magmaCell`, whose composition of 1-cells is associative and
unital only up to 2-cells. -/
def magmaInfinityCategory : InfinityCategory.{0} where
  cell := magmaCell
  src := magmaSrc
  tgt := magmaTgt
  src_src l x := by rcases l with _ | _ | l <;> rfl
  tgt_tgt l x := by rcases l with _ | _ | l <;> rfl
  id := magmaId
  src_id l x := by rcases l with _ | _ | l <;> rfl
  tgt_id l x := by rcases l with _ | _ | l <;> rfl
  comp l f g _ := magmaComp l f g
  src_comp l f g h := by
    rcases l with _ | _ | l
    · rfl
    · rfl
    · exact h.symm
  tgt_comp l f g h := by rcases l with _ | _ | l <;> rfl
  id_comp l f := by
    rcases l with _ | _ | l
    · exact ⟨⟨(_, _), rfl, rfl⟩, ⟨(_, _), rfl, rfl⟩⟩
    all_goals exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩
  comp_id l f := by
    rcases l with _ | _ | l
    · exact ⟨⟨(_, _), rfl, rfl⟩, ⟨(_, _), rfl, rfl⟩⟩
    all_goals exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩
  assoc l f g k _ _ := by
    rcases l with _ | _ | l
    · exact ⟨⟨(_, _), rfl, rfl⟩, ⟨(_, _), rfl, rfl⟩⟩
    all_goals exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

/-- Non-instance of strictness: there is an ∞-category in which composition of 1-cells is not
strictly associative (so the notion is not that of a strict ω-category). -/
theorem InfinityCategory.exists_comp_not_assoc :
    ∃ (X : InfinityCategory.{0}) (f g k : X.cell 1) (hfg : X.tgt 0 f = X.src 0 g)
      (hgk : X.tgt 0 g = X.src 0 k),
      X.comp 0 (X.comp 0 f g hfg) k ((X.tgt_comp 0 f g hfg).trans hgk) ≠
        X.comp 0 f (X.comp 0 g k hgk) (hfg.trans (X.src_comp 0 g k hgk).symm) :=
  ⟨magmaInfinityCategory, (1 : ℕ), (0 : ℕ), (0 : ℕ), rfl, rfl, fun h => by
    have h' : (4 : ℕ) = 2 := h
    omega⟩

/-- Characterisation (globularity): the 0-source of a 3-cell does not depend on the path taken
through its boundary (via its 2-source and 1-source, or via its 2-target and 1-target). -/
theorem InfinityCategory.src_src_src_eq_src_tgt_tgt (X : InfinityCategory.{0}) (d : X.cell 3) :
    X.src 0 (X.src 1 (X.src 2 d)) = X.src 0 (X.tgt 1 (X.tgt 2 d)) := by
  rw [X.src_src 0 (X.src 2 d), X.tgt_tgt 1 d]

/-- Exclusion by the left unit witness: if every `(l+2)`-cell has equal source and target
(discrete higher cells), composing with an identity on the left is strictly the identity. -/
theorem InfinityCategory.id_comp_eq_of_discrete (X : InfinityCategory.{u}) (l : ℕ)
    (hd : ∀ c : X.cell (l + 2), X.src (l + 1) c = X.tgt (l + 1) c) (f : X.cell (l + 1)) :
    X.comp l (X.id l (X.src l f)) f (X.tgt_id l _) = f := by
  obtain ⟨c, hs, ht⟩ := (X.id_comp l f).1
  rw [← hs, ← ht, hd]

/-- Exclusion by the right unit witness: with discrete higher cells, composing with an identity on
the right is strictly the identity. -/
theorem InfinityCategory.comp_id_eq_of_discrete (X : InfinityCategory.{u}) (l : ℕ)
    (hd : ∀ c : X.cell (l + 2), X.src (l + 1) c = X.tgt (l + 1) c) (f : X.cell (l + 1)) :
    X.comp l f (X.id l (X.tgt l f)) (X.src_id l _).symm = f := by
  obtain ⟨c, hs, ht⟩ := (X.comp_id l f).1
  rw [← hs, ← ht, hd]

/-- Exclusion by the associativity witness: with discrete higher cells, composition is strictly
associative. (So, for instance, the `2f + g` magma of `magmaCell` with identity-only 2-cells
carries no `InfinityCategory` structure.) -/
theorem InfinityCategory.comp_assoc_of_discrete (X : InfinityCategory.{u}) (l : ℕ)
    (hd : ∀ c : X.cell (l + 2), X.src (l + 1) c = X.tgt (l + 1) c) (f g k : X.cell (l + 1))
    (hfg : X.tgt l f = X.src l g) (hgk : X.tgt l g = X.src l k) :
    X.comp l (X.comp l f g hfg) k ((X.tgt_comp l f g hfg).trans hgk) =
      X.comp l f (X.comp l g k hgk) (hfg.trans (X.src_comp l g k hgk).symm) := by
  obtain ⟨c, hs, ht⟩ := (X.assoc l f g k hfg hgk).1
  rw [← hs, ← ht, hd]

/-- Degenerate case: the empty ∞-category, with no cells in any dimension, is admitted. -/
theorem InfinityCategory.exists_isEmpty_cell :
    ∃ X : InfinityCategory.{u}, ∀ l, IsEmpty (X.cell l) :=
  ⟨{ cell := fun _ => PEmpty
     src := fun _ x => x.elim
     tgt := fun _ x => x.elim
     src_src := fun _ x => x.elim
     tgt_tgt := fun _ x => x.elim
     id := fun _ x => x.elim
     src_id := fun _ x => x.elim
     tgt_id := fun _ x => x.elim
     comp := fun _ f _ _ => f.elim
     src_comp := fun _ f _ _ => f.elim
     tgt_comp := fun _ f _ _ => f.elim
     id_comp := fun _ f => f.elim
     comp_id := fun _ f => f.elim
     assoc := fun _ f _ _ _ _ => f.elim }, fun _ => inferInstanceAs (IsEmpty PEmpty)⟩

namespace InfinityCategory

section OfCategory

variable (C : Type u) [Category.{u} C]

/-- Helper cells of a category: its objects, its morphisms (as a sigma type) in dimension 1, and
a copy of the morphisms (each its own identity cell) in every higher dimension. -/
def categoryCell : ℕ → Type u
  | 0 => C
  | _ + 1 => Σ a b : C, a ⟶ b

variable {C}

/-- Sources of `categoryCell`. -/
def categorySrc : (l : ℕ) → categoryCell C (l + 1) → categoryCell C l
  | 0, f => f.1
  | _ + 1, x => x

/-- Targets of `categoryCell`. -/
def categoryTgt : (l : ℕ) → categoryCell C (l + 1) → categoryCell C l
  | 0, f => f.2.1
  | _ + 1, x => x

/-- Identities of `categoryCell`. -/
def categoryId : (l : ℕ) → categoryCell C l → categoryCell C (l + 1)
  | 0, a => (⟨a, a, 𝟙 (show C from a)⟩ : Σ a b : C, a ⟶ b)
  | _ + 1, x => x

/-- Composition of `categoryCell`; 1-cells compose in `C`. -/
def categoryComp : (l : ℕ) → (f g : categoryCell C (l + 1)) → categoryTgt l f = categorySrc l g →
    categoryCell C (l + 1)
  | 0, f, g, h => ⟨f.1, g.2.1, f.2.2 ≫ eqToHom h ≫ g.2.2⟩
  | _ + 1, f, _, _ => f

variable (C) in
/-- The ∞-category of a category, with identity cells in every dimension `≥ 2`. -/
def ofCategory : InfinityCategory.{u} where
  cell := categoryCell C
  src := categorySrc
  tgt := categoryTgt
  src_src l x := by rcases l with _ | l <;> rfl
  tgt_tgt l x := by rcases l with _ | l <;> rfl
  id := categoryId
  src_id l x := by rcases l with _ | l <;> rfl
  tgt_id l x := by rcases l with _ | l <;> rfl
  comp := categoryComp
  src_comp l f g h := by rcases l with _ | l <;> rfl
  tgt_comp l f g h := by
    rcases l with _ | l
    · rfl
    · exact h
  id_comp l f := by
    rcases l with _ | l
    · obtain ⟨a, b, f⟩ := f
      have e : categoryComp 0 (categoryId 0 a) ⟨a, b, f⟩ rfl = ⟨a, b, f⟩ := by
        change (⟨a, b, 𝟙 a ≫ eqToHom rfl ≫ f⟩ : Σ a b : C, a ⟶ b) = ⟨a, b, f⟩
        rw [eqToHom_refl, Category.id_comp, Category.id_comp]
      exact ⟨⟨⟨a, b, f⟩, e.symm, rfl⟩, ⟨⟨a, b, f⟩, rfl, e.symm⟩⟩
    · exact ⟨⟨f, rfl, rfl⟩, ⟨f, rfl, rfl⟩⟩
  comp_id l f := by
    rcases l with _ | l
    · obtain ⟨a, b, f⟩ := f
      have e : categoryComp 0 ⟨a, b, f⟩ (categoryId 0 b) rfl = ⟨a, b, f⟩ := by
        change (⟨a, b, f ≫ eqToHom rfl ≫ 𝟙 b⟩ : Σ a b : C, a ⟶ b) = ⟨a, b, f⟩
        rw [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact ⟨⟨⟨a, b, f⟩, e.symm, rfl⟩, ⟨⟨a, b, f⟩, rfl, e.symm⟩⟩
    · exact ⟨⟨f, rfl, rfl⟩, ⟨f, rfl, rfl⟩⟩
  assoc l f g k hfg hgk := by
    rcases l with _ | l
    · obtain ⟨a, b, f⟩ := f
      obtain ⟨b', c, g⟩ := g
      obtain ⟨c', d, k⟩ := k
      change b = b' at hfg
      change c = c' at hgk
      subst hfg hgk
      have e : categoryComp 0 (categoryComp 0 ⟨a, b, f⟩ ⟨b, c, g⟩ rfl) ⟨c, d, k⟩ rfl =
          categoryComp 0 ⟨a, b, f⟩ (categoryComp 0 ⟨b, c, g⟩ ⟨c, d, k⟩ rfl) rfl := by
        change (⟨a, d, (f ≫ eqToHom rfl ≫ g) ≫ eqToHom rfl ≫ k⟩ : Σ a b : C, a ⟶ b) =
          ⟨a, d, f ≫ eqToHom rfl ≫ g ≫ eqToHom rfl ≫ k⟩
        rw [Category.assoc, Category.assoc]
      exact ⟨⟨_, rfl, e⟩, ⟨_, rfl, e.symm⟩⟩
    · exact ⟨⟨f, rfl, rfl⟩, ⟨f, rfl, rfl⟩⟩

/-- Characterisation: every category `C` is an ∞-category (identity cells in every dimension
`≥ 2`) whose 0-cells are its objects, whose 1-cells are its morphisms, and whose composition of
1-cells is composition in `C`. -/
theorem ofCategory_comp {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    (ofCategory C).comp 0 (show (ofCategory C).cell 1 from ⟨a, b, f⟩)
      (show (ofCategory C).cell 1 from ⟨b, c, g⟩) rfl =
      show (ofCategory C).cell 1 from ⟨a, c, f ≫ g⟩ := by
  change (⟨a, c, f ≫ eqToHom rfl ≫ g⟩ : Σ a b : C, a ⟶ b) = ⟨a, c, f ≫ g⟩
  rw [eqToHom_refl, Category.id_comp]

end OfCategory

end InfinityCategory

end InfinityCategory

namespace StrictHigherSanity

/-- `ℤ/2` as a multiplicative group. -/
abbrev ZTwo : Type := Multiplicative (ZMod 2)

/-- The translation groupoid of `ℤ/2` acting on itself (Mathlib's action groupoid): two
objects, the elements of `ℤ/2`, and exactly one arrow between any two of them. -/
abbrev Transl : Type := ActionCategory ZTwo ZTwo

/-- The translation groupoid has two objects. -/
theorem card_transl : Nat.card Transl = 2 :=
  (Nat.card_congr (ActionCategory.objEquiv ZTwo ZTwo)).symm.trans
    (by rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card])

/-- The translation groupoid has a 1-morphism between two distinct objects. -/
theorem transl_exists_hom_ne : ∃ (p q : Transl) (_ : p ⟶ q), p ≠ q :=
  ⟨_, _, ActionCategory.homOfPair (1 : ZTwo) (Multiplicative.ofAdd (1 : ZMod 2)), fun h =>
    absurd (congrArg (fun k : Transl => Multiplicative.toAdd k.back) h) (by decide)⟩

/-- The locally discrete bicategory of a groupoid is a 2-groupoid: its 2-morphisms are
identities and every 1-morphism `f` has the strict inverse `f⁻¹`. -/
theorem isTwoGroupoid_locallyDiscrete (C : Type u) [Groupoid.{v} C] :
    Bicategory.IsTwoGroupoid (LocallyDiscrete C) :=
  ⟨fun a b => inferInstanceAs (IsGroupoid (Discrete (a.as ⟶ b.as))), fun f =>
    ⟨⟨Groupoid.inv f.as⟩, ⟨eqToIso (Discrete.ext (Groupoid.comp_inv f.as))⟩,
      ⟨eqToIso (Discrete.ext (Groupoid.inv_comp f.as))⟩⟩⟩

/-- Model (Schommer-Pries §2, the sentence defining 2-groupoids after Example 2.4): the
translation groupoid of `ℤ/2` on itself as a locally discrete 2-groupoid — two objects, a
1-morphism between any two of them, only identity 2-morphisms (equivalent to the full
sub-2-groupoid of the fundamental 2-groupoid `Π≤2 [0,1]` on the two endpoints). -/
theorem isTwoGroupoid_transl : Bicategory.IsTwoGroupoid (LocallyDiscrete Transl) :=
  isTwoGroupoid_locallyDiscrete Transl

/-- Model (Schommer-Pries §3.3): the translation groupoid of `ℤ/2` regarded as an ∞-category
with identity cells in every dimension `≥ 2` — two 0-cells, a 1-cell between any two of them,
every 1-cell an isomorphism of the groupoid (an ∞-groupoid, Preliminary Definition 3.1). -/
def infinityCategory_transl : InfinityCategory.{0} := InfinityCategory.ofCategory Transl

/-- The 0-cells of `infinityCategory_transl` are the two objects of the groupoid. -/
theorem card_cell_zero_transl : Nat.card (infinityCategory_transl.cell 0) = 2 := card_transl

/-- Model (Schommer-Pries §2, the sentence defining 2-groupoids after Example 2.4): the delooping
`B(ℤ/2)` as a locally discrete 2-groupoid — one object, the two elements of `ℤ/2` as 1-morphisms
(the non-identity one is its own weak inverse), only identity 2-morphisms. Unlike the translation
groupoid, it is not equivalent to a point (its automorphism group of the object is `ℤ/2`).
Catalogue: qt-def-2-groupoid. -/
theorem isTwoGroupoid_deloop : Bicategory.IsTwoGroupoid (LocallyDiscrete (SingleObj ZTwo)) :=
  isTwoGroupoid_locallyDiscrete_singleObj ZTwo

/-- The 1-morphism of `B(ℤ/2)` given by the generator of `ℤ/2` is not the identity
1-morphism, so `isTwoGroupoid_deloop` has a non-identity weakly invertible 1-morphism. -/
theorem deloop_gen_ne_id (a : LocallyDiscrete (SingleObj ZTwo)) :
    (⟨Multiplicative.ofAdd (1 : ZMod 2)⟩ : a ⟶ a) ≠ 𝟙 a := fun h =>
  absurd (congrArg (fun k : a ⟶ a => Multiplicative.toAdd (k.as : ZTwo)) h)
    (by change ¬ (1 : ZMod 2) = 0; decide)

/-- Model (Schommer-Pries §3.3): the delooping `B(ℤ/2)` regarded as an ∞-category with identity
cells in every dimension `≥ 2` — one 0-cell and the two elements of `ℤ/2` as 1-cells, composed by
the group law (the non-identity 1-cell composes with itself to the identity).
Catalogue: qt-def-category. -/
def infinityCatDeloop : InfinityCategory.{0} := InfinityCategory.ofCategory (SingleObj ZTwo)

/-- In `infinityCatDeloop` the 1-cell of the generator of `ℤ/2` is not the identity
1-cell of the 0-cell. -/
theorem infinityCatDeloop_gen_ne_id :
    (show infinityCatDeloop.cell 1 from
      ⟨SingleObj.star ZTwo, SingleObj.star ZTwo, Multiplicative.ofAdd (1 : ZMod 2)⟩) ≠
      infinityCatDeloop.id 0 (SingleObj.star ZTwo) := fun h =>
  absurd (congrArg (fun x : Σ a b : SingleObj ZTwo, a ⟶ b => Multiplicative.toAdd (x.2.2 : ZTwo))
    h) (by decide)

section Aliases

universe w₁ v₁ u₁ w₂ v₂ u₂

/-- Agreement (Schommer-Pries, Remark 2.9; thesis p. 250): for bicategories with distinguished
objects `p_A`, `p_B` (`Bicategory.Pointed`), a homomorphism `G : A → B` underlies a
`PointedPseudofunctor` exactly when `G(p_A) = p_B`.
Catalogue: qt-def-pointed-bicategory. -/
theorem pointed_agreement {A : Type u₁} [Bicategory.{w₁, v₁} A] [Bicategory.Pointed A]
    {B : Type u₂} [Bicategory.{w₂, v₂} B] [Bicategory.Pointed B] (G : Pseudofunctor A B) :
    (∃ F : PointedPseudofunctor A B, F.toPseudofunctor = G) ↔
      G.obj (Bicategory.Pointed.pt : A) = (Bicategory.Pointed.pt : B) :=
  ⟨fun ⟨F, hF⟩ => by subst hF; exact F.map_pt, fun h => ⟨⟨G, h⟩, rfl⟩⟩

/-- Agreement (Schommer-Pries, thesis p. 251): a transformation `σ : F → G` of pointed
homomorphisms underlies a `PointedPseudofunctor.PointedTrans` exactly when its component at `p_A`
is the identity 1-morphism `I_{p_B}` (transported along `F(p_A) = p_B = G(p_A)`).
Catalogue: qt-def-pointed-bicategory. -/
theorem pointedTrans_agreement {A : Type u₁} [Bicategory.{w₁, v₁} A] [Bicategory.Pointed A]
    {B : Type u₂} [Bicategory.{w₂, v₂} B] [Bicategory.Pointed B]
    {F G : PointedPseudofunctor A B}
    (σ : Pseudofunctor.StrongTrans F.toPseudofunctor G.toPseudofunctor) :
    (∃ τ : PointedPseudofunctor.PointedTrans F G, τ.toStrongTrans = σ) ↔
      σ.app (Bicategory.Pointed.pt : A) = eqToHom (F.map_pt.trans G.map_pt.symm) :=
  ⟨fun ⟨τ, hτ⟩ => by subst hτ; exact τ.app_pt, fun h => ⟨⟨σ, h⟩, rfl⟩⟩

/-- Agreement (Schommer-Pries, Definition 1.1): a category enriched in strict 0-categories (sets,
`Type v`) is exactly an ordinary category, and a category enriched in `Cat` (strict 1-categories)
composes along the cartesian product of its hom-categories, as the inductive step prescribes.
Catalogue: qt-def-strict-n-category. -/
theorem enrichedCategory_agreement (C : Type u) :
    (Nonempty (EnrichedCategory (Type v) C) ↔ Nonempty (Category.{v} C)) ∧
      ∀ [EnrichedCategory Cat.{v, v} C] (a b c : C),
        (a ⟶[Cat] b) ⊗ (b ⟶[Cat] c) = Cat.of ((a ⟶[Cat] b) × (b ⟶[Cat] c)) :=
  ⟨(enrichedCategoryTypeEquivCategory C).nonempty_congr, fun _ _ _ => rfl⟩

/-- Agreement (Schommer-Pries §1, Definition 1.1 at `n = 2`): in the strict 2-category
`CatEnriched C` of a `Cat`-enriched category, the 1-morphisms `a ⟶ b` are the objects of the hom
category `hom(a, b) = a ⟶[Cat] b`, and the 2-morphisms `f ⟶ g` are its morphisms.
Catalogue: qt-not-1-morphism-and-2-morphism-terminology-for-a-strict-2-categor. -/
theorem catEnriched_agreement {C : Type u} [EnrichedCategory Cat.{v, v} C]
    (a b : CatEnriched C) :
    (a ⟶ b) = ↑(a ⟶[Cat] b) ∧
      ∀ f g : a ⟶ b,
        (f ⟶ g) = ((show ↑(a ⟶[Cat] b) from f) ⟶ (show ↑(a ⟶[Cat] b) from g)) :=
  ⟨rfl, fun _ _ => rfl⟩

end Aliases

end StrictHigherSanity

end CategoryTheory

namespace CategoryTheory

/-- Non-instance, with the thin monoidal category `(ℤ, ≤, +, 0)` built in the statement (no helper
declaration): its one-object bicategory is not a 2-groupoid, because the 2-morphism `0 ≤ 1` is not
invertible (every 1-morphism `n` does have the weak inverse `-n`). -/
theorem not_isTwoGroupoid_monoidalSingleObj_int_le :
    ¬ (letI : MonoidalCategory ℤ :=
        { tensorObj := fun a b => a + b
          whiskerLeft := fun a {_ _} f => homOfLE (Int.add_le_add_left (leOfHom f) a)
          whiskerRight := fun f b => homOfLE (Int.add_le_add_right (leOfHom f) b)
          tensorHom := fun f g => homOfLE (Int.add_le_add (leOfHom f) (leOfHom g))
          tensorUnit := 0
          associator := fun a b c => eqToIso (Int.add_assoc a b c)
          leftUnitor := fun a => eqToIso (Int.zero_add a)
          rightUnitor := fun a => eqToIso (Int.add_zero a)
          tensorHom_def := by intros; exact Subsingleton.elim _ _
          id_tensorHom_id := by intros; exact Subsingleton.elim _ _
          tensorHom_comp_tensorHom := by intros; exact Subsingleton.elim _ _
          whiskerLeft_id := by intros; exact Subsingleton.elim _ _
          id_whiskerRight := by intros; exact Subsingleton.elim _ _
          associator_naturality := by intros; exact Subsingleton.elim _ _
          leftUnitor_naturality := by intros; exact Subsingleton.elim _ _
          rightUnitor_naturality := by intros; exact Subsingleton.elim _ _
          pentagon := by intros; exact Subsingleton.elim _ _
          triangle := by intros; exact Subsingleton.elim _ _ }
      Bicategory.IsTwoGroupoid (MonoidalSingleObj ℤ)) := by
  intro h
  have hZ : IsGroupoid ℤ := h.isLocallyGroupoid default default
  have h10 : (1 : ℤ) ≤ 0 := leOfHom (inv (homOfLE (show (0 : ℤ) ≤ 1 by decide)))
  omega

/-- Exclusion (globularity of targets): in an ∞-category, a 2-cell out of the identity 1-cell of a
0-cell `a` ends at a 1-cell whose target is again `a`. -/
theorem InfinityCategory.not_exists_cell_two_from_id_tgt_ne :
    ¬ ∃ (X : InfinityCategory.{0}) (a : X.cell 0) (x : X.cell 2),
      X.src 1 x = X.id 0 a ∧ X.tgt 0 (X.tgt 1 x) ≠ a := by
  rintro ⟨X, a, x, hs, ht⟩
  exact ht ((X.tgt_tgt 0 x).symm.trans (congrArg (X.tgt 0) hs |>.trans (X.tgt_id 0 a)))

/-- Exclusion (a pointed homomorphism sends the basepoint to the basepoint): on `Discrete Bool`,
as a locally discrete bicategory, pointed at `false` as source and at `true` as target, the
identity homomorphism underlies no `PointedPseudofunctor`.
Catalogue: qt-def-pointed-bicategory. -/
theorem not_exists_pointedPseudofunctor_id_false_true :
    ¬ ∃ F : @PointedPseudofunctor (LocallyDiscrete (Discrete Bool)) _ ⟨⟨⟨false⟩⟩⟩
        (LocallyDiscrete (Discrete Bool)) _ ⟨⟨⟨true⟩⟩⟩,
      @PointedPseudofunctor.toPseudofunctor (LocallyDiscrete (Discrete Bool)) _ ⟨⟨⟨false⟩⟩⟩
        (LocallyDiscrete (Discrete Bool)) _ ⟨⟨⟨true⟩⟩⟩ F =
        Pseudofunctor.id (LocallyDiscrete (Discrete Bool)) := by
  rintro ⟨⟨G, hpt⟩, hF⟩
  have e : G = Pseudofunctor.id (LocallyDiscrete (Discrete Bool)) := hF
  subst e
  have h' : false = true := congrArg (fun x : LocallyDiscrete (Discrete Bool) => x.as.as) hpt
  exact Bool.false_ne_true h'

/-- Exclusion (a pointed transformation is the identity 1-morphism at the basepoint): on the
delooping `B(ℤ/2)` of `ℤ/2`, as a locally discrete bicategory pointed at its one object, no pointed
transformation from the identity pointed homomorphism to itself has as its component at the
basepoint the 1-morphism of the generator of `ℤ/2`.
Catalogue: qt-def-pointed-bicategory. -/
theorem not_exists_pointedTrans_deloop_app_gen :
    (letI : Bicategory.Pointed (LocallyDiscrete (SingleObj (Multiplicative (ZMod 2)))) :=
      ⟨⟨SingleObj.star _⟩⟩
    ¬ ∃ σ : PointedPseudofunctor.PointedTrans
        (⟨Pseudofunctor.id _, rfl⟩ :
          PointedPseudofunctor (LocallyDiscrete (SingleObj (Multiplicative (ZMod 2))))
            (LocallyDiscrete (SingleObj (Multiplicative (ZMod 2)))))
        ⟨Pseudofunctor.id _, rfl⟩,
      σ.app ⟨SingleObj.star _⟩ =
        (⟨Multiplicative.ofAdd (1 : ZMod 2)⟩ :
          (⟨SingleObj.star _⟩ : LocallyDiscrete (SingleObj (Multiplicative (ZMod 2)))) ⟶
            ⟨SingleObj.star _⟩)) := by
  rintro ⟨⟨σ, hpt⟩, h⟩
  have h3 := h.symm.trans hpt
  rw [eqToHom_refl] at h3
  have h' : (1 : ZMod 2) = 0 :=
    congrArg (fun k : (⟨SingleObj.star _⟩ : LocallyDiscrete (SingleObj (Multiplicative (ZMod 2))))
      ⟶ ⟨SingleObj.star _⟩ => Multiplicative.toAdd k.as) h3
  exact absurd h' (by decide)

/-- Exclusion (the 2-morphisms of a strict 2-category are the morphisms of its hom-categories, not
merely equalities or isomorphisms of 1-morphisms): there is a `Cat`-enriched category, one object
whose hom-category is `Bool` ordered by `false ≤ true` and composed by `⊔`, in whose strict
2-category `CatEnriched` two different 1-morphisms are joined by a 2-morphism that is not
invertible.
Catalogue: qt-not-1-morphism-and-2-morphism-terminology-for-a-strict-2-categor. -/
theorem exists_catEnriched_two_morphism_not_isIso :
    ∃ E : EnrichedCategory Cat.{0, 0} PUnit.{1},
      letI := E
      ∃ (a b : CatEnriched PUnit.{1}) (f g : a ⟶ b) (η : f ⟶ g), f ≠ g ∧ ¬ IsIso η := by
  refine ⟨{ Hom := fun _ _ => Cat.of Bool
            id := fun _ => { toFunctor := (Functor.const _).obj false }
            comp := fun _ _ _ =>
              { toFunctor :=
                { obj := fun p : Bool × Bool => (p.1 ⊔ p.2 : Bool)
                  map := fun f => @homOfLE Bool _ _ _
                    (sup_le_sup (@leOfHom Bool _ _ _ f.1) (@leOfHom Bool _ _ _ f.2)) } }
            id_comp := fun _ _ => Cat.Hom.ext (Functor.ext (fun x => by cases x <;> rfl)
              (fun _ _ _ => rfl))
            comp_id := fun _ _ => Cat.Hom.ext (Functor.ext (fun x => by cases x <;> rfl)
              (fun _ _ _ => rfl))
            assoc := fun _ _ _ _ => Cat.Hom.ext (Functor.ext
              (fun x => by rcases x with ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> rfl)
              (fun _ _ _ => rfl)) },
    PUnit.unit, PUnit.unit, (false : Bool), (true : Bool),
    @homOfLE Bool _ false true (by decide), Bool.false_ne_true, fun h => ?_⟩
  obtain ⟨⟨k, -, -⟩⟩ := h
  exact absurd (@leOfHom Bool _ true false k) (by decide)

/-- Characterisation (horizontal composition of 2-morphisms): in the strict 2-category
`CatEnriched C` of a `Cat`-enriched category, whiskering `η : f ⟶ f'` by `g` and then `f'` by
`θ : g ⟶ g'` gives the image of the pair `(η, θ)` under the composition functor
`hom(a, b) × hom(b, c) ⥤ hom(a, c)`.
Catalogue: qt-not-1-morphism-and-2-morphism-terminology-for-a-strict-2-categor. -/
theorem catEnriched_whisker_comp_eq_eComp_map {C : Type u} [EnrichedCategory Cat.{v, v} C]
    {a b c : CatEnriched C} {f f' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f') (θ : g ⟶ g') :
    Bicategory.whiskerRight η g ≫ Bicategory.whiskerLeft f' θ =
      (eComp Cat a b c).toFunctor.map (η, θ) := by
  change CatEnriched.hComp η (𝟙 g) ≫ CatEnriched.hComp (𝟙 f') θ = _
  rw [CatEnriched.hComp_comp, Category.comp_id, Category.id_comp]
  rfl

end CategoryTheory

namespace CategoryTheory

namespace StrictHigherSanity

/-- 2-groups are the one-object 2-groupoids: the one-object bicategory of a monoidal category `C`
(1-morphisms the objects of `C`, composed by `⊗`; 2-morphisms the morphisms of `C`) is a
2-groupoid exactly when `C` is a groupoid in which every object has an inverse for `⊗` up to
isomorphism. No equality `X ⊗ Y = 𝟙_ C` is asked. -/
theorem isTwoGroupoid_monoidalSingleObj_iff (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    Bicategory.IsTwoGroupoid (MonoidalSingleObj C) ↔
      IsGroupoid C ∧ ∀ X : C, ∃ Y : C, Nonempty (X ⊗ Y ≅ 𝟙_ C) ∧ Nonempty (Y ⊗ X ≅ 𝟙_ C) :=
  ⟨fun h => ⟨h.isLocallyGroupoid (MonoidalSingleObj.star C) (MonoidalSingleObj.star C),
    fun X => h.exists_weakInverse (a := MonoidalSingleObj.star C)
      (b := MonoidalSingleObj.star C) X⟩,
    fun h => ⟨fun _ _ => h.1, fun f => h.2 f⟩⟩

/-- A product of two 2-groupoids (Mathlib's cartesian product of bicategories) is a 2-groupoid:
2-morphisms are inverted and 1-morphisms weakly inverted componentwise. -/
theorem isTwoGroupoid_prod {B : Type*} [Bicategory B] {C : Type*} [Bicategory C]
    (hB : Bicategory.IsTwoGroupoid B) (hC : Bicategory.IsTwoGroupoid C) :
    Bicategory.IsTwoGroupoid (B × C) := by
  refine ⟨fun X Y => ⟨fun θ => ?_⟩, fun f => ?_⟩
  · have := hB.isLocallyGroupoid X.1 Y.1
    have := hC.isLocallyGroupoid X.2 Y.2
    exact ⟨(inv θ.1, inv θ.2), Prod.ext (IsIso.hom_inv_id θ.1) (IsIso.hom_inv_id θ.2),
      Prod.ext (IsIso.inv_hom_id θ.1) (IsIso.inv_hom_id θ.2)⟩
  · obtain ⟨g₁, ⟨i₁⟩, ⟨j₁⟩⟩ := hB.exists_weakInverse f.1
    obtain ⟨g₂, ⟨i₂⟩, ⟨j₂⟩⟩ := hC.exists_weakInverse f.2
    exact ⟨(g₁, g₂), ⟨Iso.prod i₁ i₂⟩, ⟨Iso.prod j₁ j₂⟩⟩

/-- The objects of a 2-group with non-identity 2-morphisms: the natural numbers. -/
structure Line where
  /-- The underlying natural number. -/
  n : ℕ

/-- Every hom-set of `Line` is `ℤ/2`; identities are `0` and composition is the sum. -/
instance instCategoryLine : Category.{0} Line where
  Hom _ _ := ZMod 2
  id _ := (0 : ZMod 2)
  comp f g := ((f : ZMod 2) + (g : ZMod 2) : ZMod 2)
  id_comp f := zero_add (f : ZMod 2)
  comp_id f := add_zero (f : ZMod 2)
  assoc f g h := add_assoc (f : ZMod 2) (g : ZMod 2) (h : ZMod 2)

/-- The isomorphism between any two objects of `Line` given by `0` in both directions. -/
def isoOfZero (X Y : Line) : X ≅ Y :=
  ⟨(0 : ZMod 2), (0 : ZMod 2), rfl, rfl⟩

/-- The monoidal structure of `Line`: objects are added in `ℕ`, morphisms in `ℤ/2`; the
associator and the unitors are `0`. -/
instance instMonoidalCategoryLine : MonoidalCategory Line where
  tensorObj X Y := ⟨X.n + Y.n⟩
  whiskerLeft _ {_ _} f := (f : ZMod 2)
  whiskerRight f _ := (f : ZMod 2)
  tensorHom f g := @HAdd.hAdd (ZMod 2) (ZMod 2) (ZMod 2) _ f g
  tensorUnit := ⟨0⟩
  associator _ _ _ := isoOfZero _ _
  leftUnitor _ := isoOfZero _ _
  rightUnitor _ := isoOfZero _ _
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := rfl
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    (by decide : ∀ a b c d : ZMod 2, a + b + (c + d) = a + c + (b + d)) f₁ f₂ g₁ g₂
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f₁ f₂ f₃ :=
    (by decide : ∀ a b c : ZMod 2, a + b + c + 0 = 0 + (a + (b + c))) f₁ f₂ f₃
  leftUnitor_naturality f := (by decide : ∀ a : ZMod 2, a + 0 = 0 + a) f
  rightUnitor_naturality f := (by decide : ∀ a : ZMod 2, a + 0 = 0 + a) f
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

/-- Every morphism of `Line` is invertible, with inverse its negative in `ℤ/2`. -/
theorem isGroupoid_line : IsGroupoid Line :=
  ⟨fun f => ⟨@Neg.neg (ZMod 2) _ f, (by decide : ∀ a : ZMod 2, a + -a = 0) f,
    (by decide : ∀ a : ZMod 2, -a + a = 0) f⟩⟩

/-- The one-object bicategory of `Line`: one object, the natural numbers as 1-morphisms, any two
of them 2-isomorphic, and `ℤ/2` as the 2-automorphisms of each 1-morphism. -/
abbrev LineModel : Type := MonoidalSingleObj Line

/-- The object of `LineModel`. -/
abbrev star : LineModel := MonoidalSingleObj.star Line

/-- Instance with non-identity 2-morphisms: `LineModel` is a 2-groupoid. Each 1-morphism has the
weak inverse `𝟙`, as any two objects of `Line` are isomorphic. -/
theorem isTwoGroupoid_lineModel : Bicategory.IsTwoGroupoid LineModel :=
  (isTwoGroupoid_monoidalSingleObj_iff Line).2 ⟨isGroupoid_line, fun X =>
    ⟨⟨0⟩, ⟨isoOfZero (X ⊗ ⟨0⟩) (𝟙_ Line)⟩, ⟨isoOfZero (⟨0⟩ ⊗ X) (𝟙_ Line)⟩⟩⟩

/-- `LineModel` is not locally discrete: its identity 1-morphism has exactly two
2-automorphisms. -/
theorem card_twoCell_id_lineModel : Nat.card (𝟙 star ⟶ 𝟙 star) = 2 :=
  (Nat.card_eq_fintype_card (α := ZMod 2)).trans (ZMod.card 2)

/-- In `LineModel` two different 1-morphisms are 2-isomorphic: there, being 2-isomorphic is not
equality. -/
theorem exists_iso_ne_lineModel : ∃ f g : star ⟶ star, Nonempty (f ≅ g) ∧ f ≠ g :=
  ⟨(⟨0⟩ : Line), (⟨1⟩ : Line), ⟨isoOfZero _ _⟩, fun h => Nat.zero_ne_one (congrArg Line.n h)⟩

/-- The 1-morphism `1` of `LineModel` is weakly invertible and has no strict inverse: no `g` has
`1 ≫ g = 𝟙`, since `1 ≫ g` is the natural number `1 + g`. So a definition asking for strict
inverses would reject this 2-groupoid. -/
theorem exists_weakInverse_not_strict_lineModel :
    ∃ f : star ⟶ star, (∃ g : star ⟶ star, Nonempty (f ≫ g ≅ 𝟙 star) ∧
      Nonempty (g ≫ f ≅ 𝟙 star)) ∧ ∀ g : star ⟶ star, f ≫ g ≠ 𝟙 star :=
  ⟨(⟨1⟩ : Line), isTwoGroupoid_lineModel.exists_weakInverse _, fun g h => by
    have h' : 1 + Line.n g = 0 := congrArg Line.n h
    omega⟩

/-- The product of the locally discrete 2-groupoid of `Transl` with `LineModel`: two objects,
1-morphisms between them, and non-identity 2-morphisms. -/
abbrev TwoObjModel : Type := LocallyDiscrete Transl × LineModel

/-- Instance with two objects and non-identity 2-morphisms: `TwoObjModel` is a 2-groupoid. -/
theorem isTwoGroupoid_twoObjModel : Bicategory.IsTwoGroupoid TwoObjModel :=
  isTwoGroupoid_prod isTwoGroupoid_transl isTwoGroupoid_lineModel

/-- The object of `TwoObjModel` at the element `0` of `ℤ/2`. -/
def objZero : TwoObjModel :=
  (⟨((Multiplicative.ofAdd (0 : ZMod 2) : ZTwo) : Transl)⟩, star)

/-- The object of `TwoObjModel` at the element `1` of `ℤ/2`. -/
def objOne : TwoObjModel :=
  (⟨((Multiplicative.ofAdd (1 : ZMod 2) : ZTwo) : Transl)⟩, star)

/-- The two objects `objZero` and `objOne` of `TwoObjModel` are different. -/
theorem objZero_ne_objOne : objZero ≠ objOne := fun h =>
  (by decide : (0 : ZMod 2) ≠ 1)
    (congrArg (fun p : TwoObjModel => Multiplicative.toAdd (ActionCategory.back p.1.as)) h)

/-- There is a 1-morphism from `objZero` to `objOne`: translation by the generator of `ℤ/2`,
paired with the identity 1-morphism of `star`. -/
theorem nonempty_hom_objZero_objOne : Nonempty (objZero ⟶ objOne) :=
  ⟨(⟨⟨Multiplicative.ofAdd (1 : ZMod 2), rfl⟩⟩, 𝟙 star)⟩

/-- At the object `objZero` of `TwoObjModel`, the identity 1-morphism has a 2-automorphism that is
not the identity 2-morphism. -/
theorem exists_twoCell_ne_id_twoObjModel : ∃ θ : 𝟙 objZero ⟶ 𝟙 objZero, θ ≠ 𝟙 (𝟙 objZero) :=
  ⟨(𝟙 (𝟙 objZero.1), (1 : ZMod 2)), fun h =>
    (by decide : (1 : ZMod 2) ≠ 0)
      (congrArg (fun θ : 𝟙 objZero ⟶ 𝟙 objZero => (θ.2 : ZMod 2)) h)⟩

end StrictHigherSanity

end CategoryTheory
