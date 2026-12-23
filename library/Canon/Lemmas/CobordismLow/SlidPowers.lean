import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Powers which slide off a 1-morphism

Let `e : P ⟶ o` be a 1-morphism with a left adjoint. A family of endomorphisms of `P` indexed by
pairs of integers, multiplying coherently, whose diagonal slides off `e`, gives circles at `o`
indexed by the integers, with rotations, products and a unit. A right adjoint of `e` isomorphic to
the left adjoint followed by the square of the first generator adds pairs and a counit, with the
snake and Frobenius laws. All of this is pasting in a bicategory.

## Main definitions

* `CobordismLow.SlidPowers`: the family.
* `CobordismLow.SlidPowers.circle`, `rotate`, `mul`, `one`, `counit`, `pair`: the operations.

## Main results

* `CobordismLow.SlidPowers.eq_turn`: the mate of a slide is determined by the unit.
* `CobordismLow.SlidPowers.rotate_rotate`, `rotate_mul`, `mul_assoc`, `one_mul`.
* `CobordismLow.SlidPowers.frobenius`, `snake`.
* `CobordismLow.SlidPowers.mul_comm`: if actions on the two sides commute, merging is commutative
  up to a rotation.
-/

universe w v u

open CategoryTheory Bicategory

namespace CobordismLow

variable {B : Type u} [Bicategory.{w, v} B] {o P : B}

/-- Endomorphisms indexed by pairs of integers which multiply coherently and whose diagonal slides
off a 1-morphism. -/
structure SlidPowers (ev : P ⟶ o) where
  /-- The endomorphisms. -/
  pow : ℤ × ℤ → (P ⟶ P)
  /-- They multiply. -/
  add {a b c : ℤ × ℤ} (h : a + b = c) : pow a ≫ pow b ≅ pow c
  /-- The comparisons are associative. -/
  add_assoc {a b c ab bc s : ℤ × ℤ} (h₁ : a + b = ab) (h₂ : ab + c = s) (h₃ : b + c = bc)
    (h₄ : a + bc = s) :
    (add h₁).hom ▷ pow c ≫ (add h₂).hom =
      (α_ _ _ _).hom ≫ pow a ◁ (add h₃).hom ≫ (add h₄).hom
  /-- The index zero gives the identity. -/
  zero : pow 0 ≅ 𝟙 P
  /-- The index zero is neutral in front. -/
  zero_add (a : ℤ × ℤ) : (add (zero_add a)).hom = zero.hom ▷ pow a ≫ (λ_ _).hom
  /-- The index zero is neutral behind. -/
  add_zero (a : ℤ × ℤ) : (add (add_zero a)).hom = pow a ◁ zero.hom ≫ (ρ_ _).hom
  /-- The diagonal slides off. -/
  slide (k : ℤ) : pow (k, k) ≫ ev ≅ ev
  /-- The slides are multiplicative. -/
  slide_add {k l m : ℤ} (h : (k, k) + (l, l) = (m, m)) :
    (add h).hom ▷ ev ≫ (slide m).hom =
      (α_ _ _ _).hom ≫ pow (k, k) ◁ (slide l).hom ≫ (slide k).hom

namespace SlidPowers

variable {ev : P ⟶ o} (S : SlidPowers ev)

/-! ### The comparisons -/

/-- Two members of the family commute. -/
def swap (a b : ℤ × ℤ) : S.pow a ≫ S.pow b ≅ S.pow b ≫ S.pow a :=
  S.add rfl ≪≫ (S.add (add_comm b a)).symm

/-- The exchange followed by multiplication is multiplication. -/
@[reassoc]
theorem swap_add {a b c : ℤ × ℤ} (h : a + b = c) (h' : b + a = c) :
    (S.swap a b).hom ≫ (S.add h').hom = (S.add h).hom := by
  subst h
  simp [swap]

/-- Associativity with the product formed on the right first. -/
@[reassoc]
theorem add_assoc' {a b c ab bc s : ℤ × ℤ} (h₁ : a + b = ab) (h₂ : ab + c = s) (h₃ : b + c = bc)
    (h₄ : a + bc = s) :
    S.pow a ◁ (S.add h₃).hom ≫ (S.add h₄).hom =
      (α_ _ _ _).inv ≫ (S.add h₁).hom ▷ S.pow c ≫ (S.add h₂).hom := by
  rw [S.add_assoc h₁ h₂ h₃ h₄, Iso.inv_hom_id_assoc]

/-- The exchange with a product on the left. -/
theorem swap_add_left {a b c ab : ℤ × ℤ} (h : a + b = ab) :
    (α_ _ _ _).hom ≫ S.pow a ◁ (S.swap b c).hom ≫ (α_ _ _ _).inv ≫ (S.swap a c).hom ▷ S.pow b ≫
        (α_ _ _ _).hom ≫ S.pow c ◁ (S.add h).hom =
      (S.add h).hom ▷ S.pow c ≫ (S.swap ab c).hom := by
  subst h
  rw [← cancel_mono (S.add (show c + (a + b) = a + b + c from add_comm _ _)).hom]
  simp only [Category.assoc]
  rw [S.swap_add (rfl : a + b + c = _), S.add_assoc' (rfl : c + a = _) (by abel) rfl _,
    Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, S.swap_add (add_comm a c),
    ← S.add_assoc' _ (by abel) (rfl : c + b = _) (by abel), ← whiskerLeft_comp_assoc,
    S.swap_add (add_comm b c), S.add_assoc rfl rfl (add_comm b c) (by abel)]

/-- The exchange with a product on the right. -/
theorem swap_add_right {a b c bc : ℤ × ℤ} (h : b + c = bc) :
    (α_ _ _ _).inv ≫ (S.swap a b).hom ▷ S.pow c ≫ (α_ _ _ _).hom ≫ S.pow b ◁ (S.swap a c).hom ≫
        (α_ _ _ _).inv ≫ (S.add h).hom ▷ S.pow a =
      S.pow a ◁ (S.add h).hom ≫ (S.swap a bc).hom := by
  subst h
  rw [← cancel_mono (S.add (show b + c + a = a + (b + c) from add_comm _ _)).hom]
  simp only [Category.assoc]
  rw [S.swap_add (rfl : a + (b + c) = _), S.add_assoc _ _ (rfl : c + a = _) (by abel),
    Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, S.swap_add (add_comm a c),
    ← S.add_assoc (rfl : b + a = _) (by abel) _ _, ← comp_whiskerRight_assoc,
    S.swap_add (add_comm a b), S.add_assoc' (add_comm a b) (by abel) rfl rfl]

/-- The birth of two opposite members. -/
def splitZero {a b : ℤ × ℤ} (h : a + b = 0) : 𝟙 P ⟶ S.pow a ≫ S.pow b :=
  S.zero.inv ≫ (S.add h).inv

/-- A birth of two opposite members passes a third one. -/
theorem splitZero_pass {c a b a' b' : ℤ × ℤ} (h : a + b = 0) (h' : a' + b' = 0) (ha : c + a = a')
    (hb : b' + c = b) :
    (ρ_ (S.pow c)).inv ≫ S.pow c ◁ S.splitZero h ≫ (α_ _ _ _).inv ≫ (S.add ha).hom ▷ S.pow b =
      (λ_ (S.pow c)).inv ≫ S.splitZero h' ▷ S.pow c ≫ (α_ _ _ _).hom ≫
        S.pow a' ◁ (S.add hb).hom := by
  have hab : a' + b = c := by rw [← ha, _root_.add_assoc, h, _root_.add_zero]
  rw [← cancel_mono (S.add hab).hom]
  simp only [splitZero, Category.assoc]
  rw [← S.add_assoc' ha hab h (_root_.add_zero c), ← whiskerLeft_comp_assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, ← S.add_assoc h' (_root_.zero_add c) hb hab,
    ← comp_whiskerRight_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, S.zero_add,
    S.add_zero]
  simp

/-- The slide at zero is the unitor. -/
theorem slide_zero : (S.slide 0).hom = S.zero.hom ▷ ev ≫ (λ_ ev).hom := by
  have h := S.slide_add (k := 0) (l := 0) (m := 0) (_root_.zero_add 0)
  rw [show (S.add (_root_.zero_add ((0 : ℤ), (0 : ℤ)))).hom = _ from S.zero_add _] at h
  refine (cancel_epi (S.pow (0, 0) ◁ (S.slide 0).hom)).1 ?_
  rw [← cancel_epi (α_ (S.pow (0, 0)) (S.pow (0, 0)) ev).hom]
  refine h.symm.trans ?_
  calc _ = (α_ _ _ _).hom ≫ (S.zero.hom ▷ (S.pow (0, 0) ≫ ev) ≫ 𝟙 P ◁ (S.slide 0).hom) ≫
        (λ_ ev).hom := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-! ### Turning the adjoint -/

variable {L : o ⟶ P} (adj : L ⊣ ev)

/-- The mate of a slide on the left adjoint. -/
def turn (k : ℤ) : L ⟶ L ≫ S.pow (k, k) :=
  𝟙 L ⊗≫ adj.unit ▷ L ⊗≫ L ◁ (S.slide k).inv ▷ L ⊗≫ (L ≫ S.pow (k, k)) ◁ adj.counit ⊗≫
    𝟙 (L ≫ S.pow (k, k))

/-- The turned slide passes the counit as the slide. -/
theorem counit_turn (k : ℤ) :
    𝟙 (ev ≫ L) ⊗≫ ev ◁ S.turn adj k ⊗≫ adj.counit ▷ S.pow (k, k) ⊗≫ 𝟙 (S.pow (k, k)) =
      𝟙 (ev ≫ L) ⊗≫ (S.slide k).inv ▷ L ⊗≫ S.pow (k, k) ◁ adj.counit ⊗≫ 𝟙 (S.pow (k, k)) := by
  calc _ = 𝟙 (ev ≫ L) ⊗≫ ev ◁ adj.unit ▷ L ⊗≫ (ev ≫ L) ◁ ((S.slide k).inv ▷ L) ⊗≫
        ((ev ≫ L) ◁ (S.pow (k, k) ◁ adj.counit) ≫ adj.counit ▷ (S.pow (k, k) ≫ 𝟙 P)) ⊗≫
          𝟙 (S.pow (k, k)) := by dsimp [turn]; bicategory
    _ = 𝟙 (ev ≫ L) ⊗≫ ev ◁ adj.unit ▷ L ⊗≫ ((ev ≫ L) ◁ ((S.slide k).inv ▷ L) ≫
        adj.counit ▷ ((S.pow (k, k) ≫ ev) ≫ L)) ⊗≫ S.pow (k, k) ◁ adj.counit ⊗≫
          𝟙 (S.pow (k, k)) := by rw [whisker_exchange]; bicategory
    _ = 𝟙 (ev ≫ L) ⊗≫ (rightZigzag adj.unit adj.counit) ▷ L ⊗≫ (S.slide k).inv ▷ L ⊗≫
        S.pow (k, k) ◁ adj.counit ⊗≫ 𝟙 (S.pow (k, k)) := by
        rw [whisker_exchange]; dsimp [rightZigzag]; bicategory
    _ = _ := by rw [adj.right_triangle]; bicategory

/-- The unit is fixed by turning and sliding back. -/
theorem unit_turn (k : ℤ) :
    adj.unit ≫ S.turn adj k ▷ ev ⊗≫ L ◁ (S.slide k).hom = adj.unit := by
  calc _ = 𝟙 _ ⊗≫ (𝟙 o ◁ adj.unit ≫ adj.unit ▷ (L ≫ ev)) ⊗≫ L ◁ (S.slide k).inv ▷ (L ≫ ev) ⊗≫
        (L ≫ S.pow (k, k)) ◁ adj.counit ▷ ev ⊗≫ L ◁ (S.slide k).hom := by
          dsimp [turn]; bicategory
    _ = adj.unit ⊗≫ (L ◁ (ev ◁ adj.unit ≫ (S.slide k).inv ▷ (L ≫ ev))) ⊗≫
        (L ≫ S.pow (k, k)) ◁ adj.counit ▷ ev ⊗≫ L ◁ (S.slide k).hom := by
          rw [whisker_exchange]; bicategory
    _ = adj.unit ⊗≫ L ◁ (S.slide k).inv ⊗≫
        (L ≫ S.pow (k, k)) ◁ rightZigzag adj.unit adj.counit ⊗≫ L ◁ (S.slide k).hom := by
          rw [whisker_exchange]; dsimp [rightZigzag]; bicategory
    _ = adj.unit ⊗≫ L ◁ ((S.slide k).inv ≫ (S.slide k).hom) := by
          rw [adj.right_triangle]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- The mate of a slide is the only 2-morphism which fixes the unit. -/
theorem eq_turn {k : ℤ} (b : L ⟶ L ≫ S.pow (k, k))
    (hb : adj.unit ≫ b ▷ ev ⊗≫ L ◁ (S.slide k).hom = adj.unit) : b = S.turn adj k := by
  symm
  calc S.turn adj k
      = 𝟙 L ⊗≫ (adj.unit ≫ b ▷ ev ⊗≫ L ◁ (S.slide k).hom) ▷ L ⊗≫ L ◁ (S.slide k).inv ▷ L ⊗≫
        (L ≫ S.pow (k, k)) ◁ adj.counit ⊗≫ 𝟙 (L ≫ S.pow (k, k)) := by rw [hb]; rfl
    _ = 𝟙 L ⊗≫ adj.unit ▷ L ⊗≫ b ▷ (ev ≫ L) ⊗≫
        L ◁ ((S.slide k).hom ≫ (S.slide k).inv) ▷ L ⊗≫
        (L ≫ S.pow (k, k)) ◁ adj.counit ⊗≫ 𝟙 (L ≫ S.pow (k, k)) := by bicategory
    _ = 𝟙 L ⊗≫ adj.unit ▷ L ⊗≫ (b ▷ (ev ≫ L) ≫ (L ≫ S.pow (k, k)) ◁ adj.counit) ⊗≫
        𝟙 (L ≫ S.pow (k, k)) := by rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 L ⊗≫ leftZigzag adj.unit adj.counit ⊗≫ b := by
          rw [← whisker_exchange]; dsimp [leftZigzag]; bicategory
    _ = b := by rw [adj.left_triangle]; bicategory

/-- Turns compose. -/
theorem turn_add {k l m : ℤ} (h : (l, l) + (k, k) = (m, m)) :
    S.turn adj k ≫ S.turn adj l ▷ S.pow (k, k) ≫ (α_ _ _ _).hom ≫ L ◁ (S.add h).hom =
      S.turn adj m := by
  apply S.eq_turn adj
  calc _ = adj.unit ⊗≫ S.turn adj k ▷ ev ⊗≫ S.turn adj l ▷ S.pow (k, k) ▷ ev ⊗≫
        L ◁ ((S.add h).hom ▷ ev ≫ (S.slide m).hom) := by bicategory
    _ = adj.unit ⊗≫ S.turn adj k ▷ ev ⊗≫ (S.turn adj l ▷ (S.pow (k, k) ≫ ev) ≫
        (L ≫ S.pow (l, l)) ◁ (S.slide k).hom) ⊗≫ L ◁ (S.slide l).hom := by
          rw [S.slide_add h]; bicategory
    _ = (adj.unit ≫ S.turn adj k ▷ ev ⊗≫ L ◁ (S.slide k).hom) ≫ S.turn adj l ▷ ev ⊗≫
        L ◁ (S.slide l).hom := by rw [← whisker_exchange]; bicategory
    _ = _ := by rw [S.unit_turn, S.unit_turn]

/-- The turn by zero steps is the unitor. -/
theorem turn_zero : S.turn adj 0 = (ρ_ L).inv ≫ L ◁ S.zero.inv := by
  symm
  apply S.eq_turn adj
  rw [slide_zero]
  calc _ = adj.unit ⊗≫ L ◁ (S.zero.inv ≫ S.zero.hom) ▷ ev ⊗≫ 𝟙 (L ≫ ev) := by bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-! ### The operations on circles -/

/-- The circle of a given degree. -/
abbrev circle (_ : L ⊣ ev) (n : ℤ) : o ⟶ o :=
  (L ≫ S.pow (n, 0)) ≫ ev

/-- The rotation of a circle by a number of steps. -/
def rotate (k n : ℤ) : S.circle adj n ⟶ S.circle adj n :=
  S.turn adj k ▷ S.pow (n, 0) ▷ ev ⊗≫ L ◁ (S.swap (k, k) (n, 0)).hom ▷ ev ⊗≫
    (L ≫ S.pow (n, 0)) ◁ (S.slide k).hom

/-- Rotations add. -/
theorem rotate_rotate (k l n : ℤ) :
    S.rotate adj k n ≫ S.rotate adj l n = S.rotate adj (l + k) n := by
  have h : ((l, l) : ℤ × ℤ) + (k, k) = (l + k, l + k) := rfl
  calc _ = S.turn adj k ▷ S.pow (n, 0) ▷ ev ⊗≫ L ◁ (S.swap (k, k) (n, 0)).hom ▷ ev ⊗≫
        ((L ≫ S.pow (n, 0)) ◁ (S.slide k).hom ≫ S.turn adj l ▷ S.pow (n, 0) ▷ ev) ⊗≫
        L ◁ (S.swap (l, l) (n, 0)).hom ▷ ev ⊗≫ (L ≫ S.pow (n, 0)) ◁ (S.slide l).hom := by
          dsimp [rotate]; bicategory
    _ = S.turn adj k ▷ S.pow (n, 0) ▷ ev ⊗≫
        (L ◁ (S.swap (k, k) (n, 0)).hom ≫ S.turn adj l ▷ (S.pow (n, 0) ≫ S.pow (k, k))) ▷ ev ⊗≫
        L ◁ ((S.pow (l, l) ≫ S.pow (n, 0)) ◁ (S.slide k).hom ≫
          (S.swap (l, l) (n, 0)).hom ▷ ev) ⊗≫ (L ≫ S.pow (n, 0)) ◁ (S.slide l).hom := by
          rw [whisker_exchange]; bicategory
    _ = S.turn adj k ▷ S.pow (n, 0) ▷ ev ⊗≫ S.turn adj l ▷ (S.pow (k, k) ≫ S.pow (n, 0)) ▷ ev ⊗≫
        L ◁ ((α_ _ _ _).hom ≫ S.pow (l, l) ◁ (S.swap (k, k) (n, 0)).hom ≫ (α_ _ _ _).inv ≫
          (S.swap (l, l) (n, 0)).hom ▷ S.pow (k, k) ≫ (α_ _ _ _).hom) ▷ ev ⊗≫
        (L ≫ S.pow (n, 0)) ◁ ((α_ (S.pow (l, l)) (S.pow (k, k)) ev).hom ≫
          S.pow (l, l) ◁ (S.slide k).hom ≫ (S.slide l).hom) := by
          rw [whisker_exchange, whisker_exchange]; bicategory
    _ = S.turn adj k ▷ S.pow (n, 0) ▷ ev ⊗≫ S.turn adj l ▷ (S.pow (k, k) ≫ S.pow (n, 0)) ▷ ev ⊗≫
        L ◁ ((α_ _ _ _).hom ≫ S.pow (l, l) ◁ (S.swap (k, k) (n, 0)).hom ≫ (α_ _ _ _).inv ≫
          (S.swap (l, l) (n, 0)).hom ▷ S.pow (k, k) ≫ (α_ _ _ _).hom ≫
            S.pow (n, 0) ◁ (S.add h).hom) ▷ ev ⊗≫
        (L ≫ S.pow (n, 0)) ◁ (S.slide (l + k)).hom := by
          rw [← S.slide_add h]; bicategory
    _ = (S.turn adj k ≫ S.turn adj l ▷ S.pow (k, k) ≫ (α_ _ _ _).hom ≫
          L ◁ (S.add h).hom) ▷ S.pow (n, 0) ▷ ev ⊗≫
        L ◁ (S.swap (l + k, l + k) (n, 0)).hom ▷ ev ⊗≫
        (L ≫ S.pow (n, 0)) ◁ (S.slide (l + k)).hom := by
          rw [S.swap_add_left h]; bicategory
    _ = _ := by rw [S.turn_add adj h]; rfl

/-- No rotation is the identity. -/
theorem rotate_zero (n : ℤ) : S.rotate adj 0 n = 𝟙 (S.circle adj n) := by
  have e : (S.swap 0 (n, 0)).hom =
      S.zero.hom ▷ S.pow (n, 0) ≫ (λ_ _).hom ≫ (ρ_ _).inv ≫ S.pow (n, 0) ◁ S.zero.inv := by
    rw [← cancel_mono (S.add (_root_.add_zero ((n, 0) : ℤ × ℤ))).hom,
      S.swap_add (_root_.zero_add _), S.zero_add, S.add_zero]
    simp
  unfold rotate
  rw [turn_zero, slide_zero, show (S.swap ((0 : ℤ), (0 : ℤ)) (n, 0)).hom = _ from e]
  calc _ = 𝟙 _ ⊗≫ L ◁ (S.zero.inv ≫ S.zero.hom) ▷ S.pow (n, 0) ▷ ev ⊗≫
        (L ≫ S.pow (n, 0)) ◁ (S.zero.inv ≫ S.zero.hom) ▷ ev ⊗≫ 𝟙 (S.circle adj n) := by bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- The action of a circle on the 1-morphism. -/
def act (n : ℤ) : ev ≫ S.circle adj n ⟶ S.pow (n, 0) ≫ ev :=
  𝟙 _ ⊗≫ adj.counit ▷ (S.pow (n, 0) ≫ ev) ⊗≫ 𝟙 (S.pow (n, 0) ≫ ev)

/-- The action commutes with rotations. -/
theorem rotate_act (k n : ℤ) :
    ev ◁ S.rotate adj k n ≫ S.act adj n =
      (S.slide k).inv ▷ S.circle adj n ⊗≫ S.pow (k, k) ◁ S.act adj n ⊗≫
        (S.swap (k, k) (n, 0)).hom ▷ ev ⊗≫ S.pow (n, 0) ◁ (S.slide k).hom := by
  calc _ = 𝟙 _ ⊗≫ ev ◁ S.turn adj k ▷ (S.pow (n, 0) ≫ ev) ⊗≫
        ((ev ≫ L) ◁ ((S.swap (k, k) (n, 0)).hom ▷ ev ⊗≫ S.pow (n, 0) ◁ (S.slide k).hom) ≫
          adj.counit ▷ (S.pow (n, 0) ≫ ev)) ⊗≫ 𝟙 (S.pow (n, 0) ≫ ev) := by
          dsimp [rotate, act]; bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 (ev ≫ L) ⊗≫ ev ◁ S.turn adj k ⊗≫ adj.counit ▷ S.pow (k, k) ⊗≫
          𝟙 (S.pow (k, k))) ▷ (S.pow (n, 0) ≫ ev) ⊗≫
        (S.swap (k, k) (n, 0)).hom ▷ ev ⊗≫ S.pow (n, 0) ◁ (S.slide k).hom := by
          rw [whisker_exchange]; bicategory
    _ = _ := by rw [S.counit_turn]; dsimp [act]; bicategory

/-- Merging of two circles. -/
def mul {p q s : ℤ} (h : p + q = s) : S.circle adj p ≫ S.circle adj q ⟶ S.circle adj s :=
  𝟙 _ ⊗≫ (L ≫ S.pow (p, 0)) ◁ S.act adj q ⊗≫
    L ◁ (S.add (show ((p, 0) : ℤ × ℤ) + (q, 0) = (s, 0) by simp [h])).hom ▷ ev ⊗≫
      𝟙 (S.circle adj s)

/-- Rotating both circles rotates the merged one. -/
theorem rotate_mul {p q s : ℤ} (h : p + q = s) (k : ℤ) :
    S.rotate adj k p ▷ S.circle adj q ≫ S.circle adj p ◁ S.rotate adj k q ≫ S.mul adj h =
      S.mul adj h ≫ S.rotate adj k s := by
  have hs : ((p, 0) : ℤ × ℤ) + (q, 0) = (s, 0) := by simp [h]
  calc _ = S.rotate adj k p ▷ S.circle adj q ⊗≫
        (L ≫ S.pow (p, 0)) ◁ (ev ◁ S.rotate adj k q ≫ S.act adj q) ⊗≫
        L ◁ (S.add hs).hom ▷ ev ⊗≫ 𝟙 (S.circle adj s) := by dsimp [mul]; bicategory
    _ = 𝟙 _ ⊗≫ S.turn adj k ▷ S.pow (p, 0) ▷ (ev ≫ S.circle adj q) ⊗≫
        L ◁ (S.swap (k, k) (p, 0)).hom ▷ (ev ≫ S.circle adj q) ⊗≫
        (L ≫ S.pow (p, 0)) ◁ ((S.slide k).hom ≫ (S.slide k).inv) ▷ S.circle adj q ⊗≫
        (L ≫ S.pow (p, 0)) ◁ (S.pow (k, k) ◁ S.act adj q ⊗≫
          (S.swap (k, k) (q, 0)).hom ▷ ev ⊗≫ S.pow (q, 0) ◁ (S.slide k).hom) ⊗≫
        L ◁ (S.add hs).hom ▷ ev ⊗≫ 𝟙 (S.circle adj s) := by
          rw [S.rotate_act]; dsimp [rotate]; bicategory
    _ = 𝟙 _ ⊗≫ S.turn adj k ▷ S.pow (p, 0) ▷ (ev ≫ S.circle adj q) ⊗≫
        L ◁ ((S.swap (k, k) (p, 0)).hom ▷ (ev ≫ S.circle adj q) ≫
          (S.pow (p, 0) ≫ S.pow (k, k)) ◁ S.act adj q) ⊗≫
        (L ≫ S.pow (p, 0)) ◁ (S.swap (k, k) (q, 0)).hom ▷ ev ⊗≫
        L ◁ ((S.pow (p, 0) ≫ S.pow (q, 0)) ◁ (S.slide k).hom ≫ (S.add hs).hom ▷ ev) ⊗≫
        𝟙 (S.circle adj s) := by rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ (S.turn adj k ▷ (S.pow (p, 0) ≫ ev ≫ S.circle adj q) ≫
          (L ≫ S.pow (k, k)) ◁ (S.pow (p, 0) ◁ S.act adj q)) ⊗≫
        L ◁ ((α_ _ _ _).inv ≫ (S.swap (k, k) (p, 0)).hom ▷ S.pow (q, 0) ≫ (α_ _ _ _).hom ≫
          S.pow (p, 0) ◁ (S.swap (k, k) (q, 0)).hom ≫ (α_ _ _ _).inv ≫
            (S.add hs).hom ▷ S.pow (k, k)) ▷ ev ⊗≫
        (L ≫ S.pow (s, 0)) ◁ (S.slide k).hom := by
          rw [← whisker_exchange (S.swap (k, k) (p, 0)).hom, whisker_exchange (S.add hs).hom]
          bicategory
    _ = 𝟙 _ ⊗≫ (L ≫ S.pow (p, 0)) ◁ S.act adj q ⊗≫
        (S.turn adj k ▷ (S.pow (p, 0) ≫ S.pow (q, 0)) ≫
          (L ≫ S.pow (k, k)) ◁ (S.add hs).hom) ▷ ev ⊗≫
        L ◁ (S.swap (k, k) (s, 0)).hom ▷ ev ⊗≫
        (L ≫ S.pow (s, 0)) ◁ (S.slide k).hom := by
          rw [← whisker_exchange (S.turn adj k), S.swap_add_right hs]; bicategory
    _ = _ := by rw [← whisker_exchange]; dsimp [mul, rotate]; bicategory

/-- Merging is associative. -/
theorem mul_assoc {p q r pq qr s : ℤ} (h₁ : p + q = pq) (h₂ : pq + r = s) (h₃ : q + r = qr)
    (h₄ : p + qr = s) :
    S.mul adj h₁ ▷ S.circle adj r ≫ S.mul adj h₂ =
      (α_ _ _ _).hom ≫ S.circle adj p ◁ S.mul adj h₃ ≫ S.mul adj h₄ := by
  have e₁ : ((p, 0) : ℤ × ℤ) + (q, 0) = (pq, 0) := by simp [h₁]
  have e₂ : ((pq, 0) : ℤ × ℤ) + (r, 0) = (s, 0) := by simp [h₂]
  have e₃ : ((q, 0) : ℤ × ℤ) + (r, 0) = (qr, 0) := by simp [h₃]
  have e₄ : ((p, 0) : ℤ × ℤ) + (qr, 0) = (s, 0) := by simp [h₄]
  calc _ = 𝟙 _ ⊗≫ (L ≫ S.pow (p, 0)) ◁ S.act adj q ▷ S.circle adj r ⊗≫
        L ◁ ((S.add e₁).hom ▷ (ev ≫ S.circle adj r) ≫ S.pow (pq, 0) ◁ S.act adj r) ⊗≫
        L ◁ (S.add e₂).hom ▷ ev ⊗≫ 𝟙 (S.circle adj s) := by dsimp [mul]; bicategory
    _ = 𝟙 _ ⊗≫ (L ≫ S.pow (p, 0)) ◁ S.act adj q ▷ S.circle adj r ⊗≫
        (L ≫ S.pow (p, 0) ≫ S.pow (q, 0)) ◁ S.act adj r ⊗≫
        L ◁ ((S.add e₁).hom ▷ S.pow (r, 0) ≫ (S.add e₂).hom) ▷ ev ⊗≫ 𝟙 (S.circle adj s) := by
          rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (L ≫ S.pow (p, 0)) ◁ (adj.counit ▷ (S.pow (q, 0) ≫ ev ≫ S.circle adj r) ≫
          𝟙 P ◁ (S.pow (q, 0) ◁ S.act adj r ⊗≫ (S.add e₃).hom ▷ ev)) ⊗≫
        L ◁ (S.add e₄).hom ▷ ev ⊗≫ 𝟙 (S.circle adj s) := by
          rw [S.add_assoc e₁ e₂ e₃ e₄]; dsimp [act]; bicategory
    _ = _ := by rw [← whisker_exchange]; dsimp [mul, act]; bicategory

/-- The unit of the adjunction as a circle of degree zero. -/
def one : 𝟙 o ⟶ S.circle adj 0 :=
  adj.unit ≫ ((ρ_ L).inv ≫ L ◁ S.zero.inv) ▷ ev

/-- Capping a merged disc does nothing. -/
theorem one_mul (q : ℤ) :
    (λ_ (S.circle adj q)).inv ≫ S.one adj ▷ S.circle adj q ≫ S.mul adj (_root_.zero_add q) =
      𝟙 (S.circle adj q) := by
  have e : (0 : ℤ × ℤ) + (q, 0) = (q, 0) := _root_.zero_add _
  calc _ = 𝟙 _ ⊗≫ adj.unit ▷ S.circle adj q ⊗≫
        L ◁ (S.zero.inv ▷ (ev ≫ S.circle adj q) ≫ S.pow 0 ◁ S.act adj q) ⊗≫
        L ◁ (S.add e).hom ▷ ev ⊗≫ 𝟙 _ := by dsimp [one, mul]; bicategory
    _ = 𝟙 _ ⊗≫ adj.unit ▷ S.circle adj q ⊗≫ L ◁ S.act adj q ⊗≫
        L ◁ (S.zero.inv ▷ S.pow (q, 0) ≫ (S.add e).hom) ▷ ev ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ leftZigzag adj.unit adj.counit ▷ (S.pow (q, 0) ≫ ev) ⊗≫ 𝟙 _ := by
          rw [show (S.add e).hom = _ from S.zero_add _, inv_hom_whiskerRight_assoc]
          dsimp [act, leftZigzag]; bicategory
    _ = _ := by rw [adj.left_triangle]; bicategory

/-! ### Pairs -/

variable {R : o ⟶ P} (adj' : ev ⊣ R) (e : L ≫ S.pow (2, 0) ≅ R)

/-- The death of a circle of degree two. -/
def counit : S.circle adj 2 ⟶ 𝟙 o :=
  e.hom ▷ ev ≫ adj'.counit

/-- The birth of two arcs between two members of the family. -/
def saddle {p q : ℤ} (h : p + q = 2) : 𝟙 P ⟶ S.pow (p, 0) ≫ ev ≫ L ≫ S.pow (q, 0) :=
  S.splitZero (show ((p, 0) : ℤ × ℤ) + (-p, 0) = 0 by simp) ⊗≫
    S.pow (p, 0) ◁ (adj'.unit ≫ ev ◁ e.inv) ▷ S.pow (-p, 0) ⊗≫
      (S.pow (p, 0) ≫ ev ≫ L) ◁
        (S.add (show ((2, 0) : ℤ × ℤ) + (-p, 0) = (q, 0) by simp; omega)).hom ⊗≫ 𝟙 _

/-- The birth of a pair of circles. -/
def pair {p q : ℤ} (h : p + q = 2) : 𝟙 o ⟶ S.circle adj p ≫ S.circle adj q :=
  adj.unit ⊗≫ L ◁ S.saddle adj' e h ▷ ev ⊗≫ 𝟙 _

/-- A saddle passes a member of the family. -/
theorem saddle_pass {s p q p' q' : ℤ} (h : p + q = 2) (h' : p' + q' = 2)
    (hl : ((s, 0) : ℤ × ℤ) + (p, 0) = (p', 0)) (hr : ((q', 0) : ℤ × ℤ) + (s, 0) = (q, 0)) :
    𝟙 (S.pow (s, 0)) ⊗≫ S.pow (s, 0) ◁ S.saddle adj' e h ⊗≫
        (S.add hl).hom ▷ (ev ≫ L ≫ S.pow (q, 0)) =
      𝟙 (S.pow (s, 0)) ⊗≫ S.saddle adj' e h' ▷ S.pow (s, 0) ⊗≫
        (S.pow (p', 0) ≫ ev ≫ L) ◁ (S.add hr).hom ⊗≫
          𝟙 (S.pow (p', 0) ≫ ev ≫ L ≫ S.pow (q, 0)) := by
  have hp : ((p, 0) : ℤ × ℤ) + (-p, 0) = 0 := by simp
  have hp' : ((p', 0) : ℤ × ℤ) + (-p', 0) = 0 := by simp
  have h₂ : ((2, 0) : ℤ × ℤ) + (-p, 0) = (q, 0) := by simp; omega
  have h₂' : ((2, 0) : ℤ × ℤ) + (-p', 0) = (q', 0) := by simp; omega
  have hb : ((-p', 0) : ℤ × ℤ) + (s, 0) = (-p, 0) := by simp at hl ⊢; omega
  let σ : 𝟙 P ⟶ ev ≫ L ≫ S.pow (2, 0) := adj'.unit ≫ ev ◁ e.inv
  calc _ = 𝟙 _ ⊗≫ S.pow (s, 0) ◁ S.splitZero hp ⊗≫
        ((S.pow (s, 0) ≫ S.pow (p, 0)) ◁ (σ ▷ S.pow (-p, 0) ⊗≫
          (ev ≫ L) ◁ (S.add h₂).hom) ≫ (S.add hl).hom ▷ _) ⊗≫
          𝟙 (S.pow (p', 0) ≫ ev ≫ L ≫ S.pow (q, 0)) := by
          dsimp [saddle, σ]; bicategory
    _ = 𝟙 _ ⊗≫ ((ρ_ (S.pow (s, 0))).inv ≫ S.pow (s, 0) ◁ S.splitZero hp ≫ (α_ _ _ _).inv ≫
          (S.add hl).hom ▷ S.pow (-p, 0)) ⊗≫
        S.pow (p', 0) ◁ (σ ▷ S.pow (-p, 0) ⊗≫ (ev ≫ L) ◁ (S.add h₂).hom) ⊗≫
          𝟙 (S.pow (p', 0) ≫ ev ≫ L ≫ S.pow (q, 0)) := by
          rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ S.splitZero hp' ▷ S.pow (s, 0) ⊗≫
        S.pow (p', 0) ◁ (𝟙 P ◁ (S.add hb).hom ≫ σ ▷ S.pow (-p, 0)) ⊗≫
        (S.pow (p', 0) ≫ ev ≫ L) ◁ (S.add h₂).hom ⊗≫
          𝟙 (S.pow (p', 0) ≫ ev ≫ L ≫ S.pow (q, 0)) := by
          rw [S.splitZero_pass hp hp' hl hb]; bicategory
    _ = 𝟙 _ ⊗≫ S.splitZero hp' ▷ S.pow (s, 0) ⊗≫
        S.pow (p', 0) ◁ σ ▷ (S.pow (-p', 0) ≫ S.pow (s, 0)) ⊗≫
        (S.pow (p', 0) ≫ ev ≫ L) ◁ ((α_ _ _ _).hom ≫ S.pow (2, 0) ◁ (S.add hb).hom ≫
          (S.add h₂).hom) ⊗≫ 𝟙 (S.pow (p', 0) ≫ ev ≫ L ≫ S.pow (q, 0)) := by
          rw [whisker_exchange]; bicategory
    _ = _ := by rw [← S.add_assoc h₂' hr hb h₂]; dsimp [saddle, σ]; bicategory

/-- A pair merged with a circle on its left. -/
theorem pair_mul {s p q p' : ℤ} (h : p + q = 2) (hl : s + p = p')
    (hl' : ((s, 0) : ℤ × ℤ) + (p, 0) = (p', 0)) :
    (ρ_ (S.circle adj s)).inv ≫ S.circle adj s ◁ S.pair adj adj' e h ≫ (α_ _ _ _).inv ≫
        S.mul adj hl ▷ S.circle adj q =
      𝟙 _ ⊗≫ L ◁ (𝟙 (S.pow (s, 0)) ⊗≫ S.pow (s, 0) ◁ S.saddle adj' e h ⊗≫
        (S.add hl').hom ▷ (ev ≫ L ≫ S.pow (q, 0))) ▷ ev ⊗≫
          𝟙 (S.circle adj p' ≫ S.circle adj q) := by
  calc _ = 𝟙 _ ⊗≫ (L ≫ S.pow (s, 0)) ◁ (ev ◁ adj.unit ⊗≫
          ((ev ≫ L) ◁ S.saddle adj' e h ≫ adj.counit ▷ _) ▷ ev) ⊗≫
        L ◁ (S.add hl').hom ▷ (ev ≫ L ≫ S.pow (q, 0)) ▷ ev ⊗≫
          𝟙 (S.circle adj p' ≫ S.circle adj q) := by
          dsimp [pair, mul, act]; bicategory
    _ = 𝟙 _ ⊗≫ (L ≫ S.pow (s, 0)) ◁ (rightZigzag adj.unit adj.counit ⊗≫
          S.saddle adj' e h ▷ ev) ⊗≫
        L ◁ (S.add hl').hom ▷ (ev ≫ L ≫ S.pow (q, 0)) ▷ ev ⊗≫
          𝟙 (S.circle adj p' ≫ S.circle adj q) := by
          rw [whisker_exchange]; dsimp [rightZigzag]; bicategory
    _ = _ := by rw [adj.right_triangle]; bicategory

/-- A pair merged with a circle on its right. -/
theorem pair_mul' {s q p' q' : ℤ} (h : p' + q' = 2) (hr : q' + s = q)
    (hr' : ((q', 0) : ℤ × ℤ) + (s, 0) = (q, 0)) :
    (λ_ (S.circle adj s)).inv ≫ S.pair adj adj' e h ▷ S.circle adj s ≫ (α_ _ _ _).hom ≫
        S.circle adj p' ◁ S.mul adj hr =
      𝟙 _ ⊗≫ L ◁ (𝟙 (S.pow (s, 0)) ⊗≫ S.saddle adj' e h ▷ S.pow (s, 0) ⊗≫
        (S.pow (p', 0) ≫ ev ≫ L) ◁ (S.add hr').hom ⊗≫
          𝟙 (S.pow (p', 0) ≫ ev ≫ L ≫ S.pow (q, 0))) ▷ ev ⊗≫
          𝟙 (S.circle adj p' ≫ S.circle adj q) := by
  calc _ = 𝟙 _ ⊗≫ adj.unit ▷ S.circle adj s ⊗≫
        L ◁ (S.saddle adj' e h ▷ (ev ≫ S.circle adj s) ≫
          (S.pow (p', 0) ≫ ev ≫ L ≫ S.pow (q', 0)) ◁ S.act adj s) ⊗≫
        (L ≫ S.pow (p', 0) ≫ ev ≫ L) ◁ (S.add hr').hom ▷ ev ⊗≫
          𝟙 (S.circle adj p' ≫ S.circle adj q) := by
          dsimp [pair, mul]; bicategory
    _ = 𝟙 _ ⊗≫ leftZigzag adj.unit adj.counit ▷ (S.pow (s, 0) ≫ ev) ⊗≫
        L ◁ S.saddle adj' e h ▷ (S.pow (s, 0) ≫ ev) ⊗≫
        (L ≫ S.pow (p', 0) ≫ ev ≫ L) ◁ (S.add hr').hom ▷ ev ⊗≫
          𝟙 (S.circle adj p' ≫ S.circle adj q) := by
          rw [← whisker_exchange]; dsimp [leftZigzag, act]; bicategory
    _ = _ := by rw [adj.left_triangle]; bicategory

/-- A circle may be merged with either end of a pair. -/
theorem frobenius {s p q p' q' : ℤ} (h : p + q = 2) (h' : p' + q' = 2) (hl : s + p = p')
    (hr : q' + s = q) :
    (ρ_ (S.circle adj s)).inv ≫ S.circle adj s ◁ S.pair adj adj' e h ≫ (α_ _ _ _).inv ≫
        S.mul adj hl ▷ S.circle adj q =
      (λ_ (S.circle adj s)).inv ≫ S.pair adj adj' e h' ▷ S.circle adj s ≫ (α_ _ _ _).hom ≫
        S.circle adj p' ◁ S.mul adj hr := by
  have hl' : ((s, 0) : ℤ × ℤ) + (p, 0) = (p', 0) := by simp [hl]
  have hr' : ((q', 0) : ℤ × ℤ) + (s, 0) = (q, 0) := by simp [hr]
  rw [S.pair_mul adj adj' e h hl hl', S.pair_mul' adj adj' e h' hr hr',
    S.saddle_pass adj' e h h' hl' hr']

/-- A pair followed by a merge and a cap is a straight cylinder. -/
theorem snake {p q : ℤ} (h : p + q = 2) (h' : q + p = 2) :
    (ρ_ (S.circle adj q)).inv ≫ S.circle adj q ◁ S.pair adj adj' e h ≫ (α_ _ _ _).inv ≫
        (S.mul adj h' ≫ S.counit adj adj' e) ▷ S.circle adj q ≫ (λ_ (S.circle adj q)).hom =
      𝟙 (S.circle adj q) := by
  have hl : ((q, 0) : ℤ × ℤ) + (p, 0) = (2, 0) := by simp [h']
  have hr : ((0, 0) : ℤ × ℤ) + (q, 0) = (q, 0) := _root_.zero_add _
  have h₂ : ((2, 0) : ℤ × ℤ) + (-2, 0) = (0, 0) := by simp
  have h₀ : ((2, 0) : ℤ × ℤ) + (-2, 0) = 0 := by simp
  rw [comp_whiskerRight_assoc, reassoc_of% (S.pair_mul adj adj' e h h' hl),
    S.saddle_pass adj' e h (show (2 : ℤ) + 0 = 2 from rfl) hl hr]
  calc _ = 𝟙 _ ⊗≫ L ◁ S.splitZero h₀ ▷ (S.pow (q, 0) ≫ ev) ⊗≫
        (L ≫ S.pow (2, 0)) ◁ adj'.unit ▷ (S.pow (-2, 0) ≫ S.pow (q, 0) ≫ ev) ⊗≫
        ((L ≫ S.pow (2, 0) ≫ ev) ◁ (e.inv ▷ (S.pow (-2, 0) ≫ S.pow (q, 0) ≫ ev) ⊗≫
          L ◁ ((S.add h₂).hom ▷ S.pow (q, 0) ≫ (S.add hr).hom) ▷ ev ⊗≫ 𝟙 (S.circle adj q)) ≫
        ((L ≫ S.pow (2, 0) ≫ ev) ◁ 𝟙 (S.circle adj q))) ⊗≫
          (e.hom ▷ ev ≫ adj'.counit) ▷ S.circle adj q ⊗≫ 𝟙 (S.circle adj q) := by
          dsimp [saddle, counit]; bicategory
    _ = 𝟙 _ ⊗≫ L ◁ S.splitZero h₀ ▷ (S.pow (q, 0) ≫ ev) ⊗≫
        (L ≫ S.pow (2, 0)) ◁ adj'.unit ▷ (S.pow (-2, 0) ≫ S.pow (q, 0) ≫ ev) ⊗≫
        ((L ≫ S.pow (2, 0) ≫ ev) ◁ (e.inv ▷ (S.pow (-2, 0) ≫ S.pow (q, 0) ≫ ev) ⊗≫
          L ◁ ((S.add h₂).hom ▷ S.pow (q, 0) ≫ (S.add hr).hom) ▷ ev ⊗≫ 𝟙 (S.circle adj q)) ≫
          (𝟙 _ ⊗≫ (e.hom ▷ ev ≫ adj'.counit) ⊗≫ 𝟙 (𝟙 o)) ▷ S.circle adj q) ⊗≫
            𝟙 (S.circle adj q) := by
          bicategory
    _ = 𝟙 _ ⊗≫ L ◁ S.splitZero h₀ ▷ (S.pow (q, 0) ≫ ev) ⊗≫
        ((L ≫ S.pow (2, 0)) ◁ adj'.unit ≫ e.hom ▷ (ev ≫ R)) ▷
          (S.pow (-2, 0) ≫ S.pow (q, 0) ≫ ev) ⊗≫
        adj'.counit ▷ (R ≫ S.pow (-2, 0) ≫ S.pow (q, 0) ≫ ev) ⊗≫
        e.inv ▷ (S.pow (-2, 0) ≫ S.pow (q, 0) ≫ ev) ⊗≫
          L ◁ ((S.add h₂).hom ▷ S.pow (q, 0) ≫ (S.add hr).hom) ▷ ev ⊗≫
            𝟙 (S.circle adj q) := by rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ L ◁ S.splitZero h₀ ▷ (S.pow (q, 0) ≫ ev) ⊗≫
        e.hom ▷ (S.pow (-2, 0) ≫ S.pow (q, 0) ≫ ev) ⊗≫
        rightZigzag adj'.unit adj'.counit ▷ (S.pow (-2, 0) ≫ S.pow (q, 0) ≫ ev) ⊗≫
        e.inv ▷ (S.pow (-2, 0) ≫ S.pow (q, 0) ≫ ev) ⊗≫
          L ◁ ((S.add h₂).hom ▷ S.pow (q, 0) ≫ (S.add hr).hom) ▷ ev ⊗≫
            𝟙 (S.circle adj q) := by rw [whisker_exchange]; dsimp [rightZigzag]; bicategory
    _ = 𝟙 _ ⊗≫ L ◁ S.splitZero h₀ ▷ (S.pow (q, 0) ≫ ev) ⊗≫
        (e.hom ≫ e.inv) ▷ (S.pow (-2, 0) ≫ S.pow (q, 0) ≫ ev) ⊗≫
          L ◁ ((S.add h₂).hom ▷ S.pow (q, 0) ≫ (S.add hr).hom) ▷ ev ⊗≫
            𝟙 (S.circle adj q) := by rw [adj'.right_triangle]; bicategory
    _ = 𝟙 _ ⊗≫ L ◁ ((S.splitZero h₀ ≫ (S.add h₀).hom ≫ S.zero.hom) ▷ S.pow (q, 0)) ▷ ev ⊗≫
            𝟙 (S.circle adj q) := by
          rw [Iso.hom_inv_id, show (S.add hr).hom = _ from S.zero_add _,
            show (S.add h₂).hom = (S.add h₀).hom from rfl]
          bicategory
    _ = _ := by
          rw [show S.splitZero h₀ ≫ (S.add h₀).hom ≫ S.zero.hom = 𝟙 (𝟙 P) by simp [splitZero]]
          bicategory

/-! ### Commutativity -/

omit adj in
/-- Moving a slide back and multiplying undoes moving it forward. -/
theorem slide_inv_add_slide {p q k s : ℤ} (hs : p + q = s)
    (h₁ : ((q, 0) : ℤ × ℤ) + (k, k) = (0, k)) (h₂ : ((p, 0) : ℤ × ℤ) + (0, k) = (p, k))
    (h₃ : ((s, 0) : ℤ × ℤ) + (k, k) = (p, k)) :
    S.pow (p, 0) ◁ S.pow (q, 0) ◁ (S.slide k).inv ⊗≫
        S.pow (p, 0) ◁ (S.add h₁).hom ▷ ev ⊗≫ ((S.add h₂).hom ≫ (S.add h₃).inv) ▷ ev ⊗≫
          S.pow (s, 0) ◁ (S.slide k).hom =
      (α_ _ _ _).inv ≫
        (S.add (show ((p, 0) : ℤ × ℤ) + (q, 0) = (s, 0) by simp [hs])).hom ▷ ev := by
  have e : ((p, 0) : ℤ × ℤ) + (q, 0) = (s, 0) := by simp [hs]
  calc _ = 𝟙 _ ⊗≫ S.pow (p, 0) ◁ S.pow (q, 0) ◁ (S.slide k).inv ⊗≫
        ((S.pow (p, 0) ◁ (S.add h₁).hom ≫ (S.add h₂).hom) ≫ (S.add h₃).inv) ▷ ev ⊗≫
          S.pow (s, 0) ◁ (S.slide k).hom := by bicategory
    _ = 𝟙 _ ⊗≫ ((S.pow (p, 0) ≫ S.pow (q, 0)) ◁ (S.slide k).inv ≫
          (S.add e).hom ▷ (S.pow (k, k) ≫ ev)) ⊗≫
          ((S.add h₃).hom ≫ (S.add h₃).inv) ▷ ev ⊗≫ S.pow (s, 0) ◁ (S.slide k).hom := by
          rw [S.add_assoc' e h₃ h₁ h₂]; bicategory
    _ = 𝟙 _ ⊗≫ (S.add e).hom ▷ ev ⊗≫ S.pow (s, 0) ◁ ((S.slide k).inv ≫ (S.slide k).hom) := by
          rw [whisker_exchange, Iso.hom_inv_id]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- When actions on the two sides of the 1-morphism commute up to exchanges `β`, merging is
commutative up to exchanging the circles and rotating. -/
theorem mul_comm (β : ∀ u v : o ⟶ o, u ≫ v ≅ v ≫ u)
    (hβ : ∀ {p n : ℤ} {u v : o ⟶ o} (f : ev ≫ u ⟶ S.pow (p, 0) ≫ ev)
      (g : ev ≫ v ⟶ S.pow (0, n) ≫ ev),
        𝟙 (ev ≫ u ≫ v) ⊗≫ f ▷ v ⊗≫ S.pow (p, 0) ◁ g ⊗≫ (S.swap (p, 0) (0, n)).hom ▷ ev ⊗≫
            𝟙 (S.pow (0, n) ≫ S.pow (p, 0) ≫ ev) =
          ev ◁ (β u v).hom ⊗≫ g ▷ u ⊗≫ S.pow (0, n) ◁ f ⊗≫
            𝟙 (S.pow (0, n) ≫ S.pow (p, 0) ≫ ev))
    {p q s : ℤ} (h : p + q = s) (h' : q + p = s) :
    S.mul adj h = (β (S.circle adj p) (S.circle adj q)).hom ≫
      S.circle adj q ◁ S.rotate adj (-q) p ≫ S.mul adj h' := by
  have h₁ : ((q, 0) : ℤ × ℤ) + (-q, -q) = (0, -q) := by simp
  have h₂ : ((p, 0) : ℤ × ℤ) + (0, -q) = (p, -q) := by simp
  have h₂' : ((0, -q) : ℤ × ℤ) + (p, 0) = (p, -q) := by simp
  have h₃ : ((s, 0) : ℤ × ℤ) + (-q, -q) = (p, -q) := by simp; omega
  have e : ((p, 0) : ℤ × ℤ) + (q, 0) = (s, 0) := by simp [h]
  have e' : ((q, 0) : ℤ × ℤ) + (p, 0) = (s, 0) := by simp [h']
  let g : ev ≫ S.circle adj q ⟶ S.pow (0, -q) ≫ ev :=
    S.act adj q ⊗≫ S.pow (q, 0) ◁ (S.slide (-q)).inv ⊗≫ (S.add h₁).hom ▷ ev
  let T : S.pow (0, -q) ≫ S.pow (p, 0) ≫ ev ⟶ S.pow (s, 0) ≫ ev :=
    𝟙 _ ⊗≫ ((S.add h₂').hom ≫ (S.add h₃).inv) ▷ ev ⊗≫ S.pow (s, 0) ◁ (S.slide (-q)).hom
  have left : S.mul adj h = 𝟙 _ ⊗≫ adj.unit ▷ (S.circle adj p ≫ S.circle adj q) ⊗≫
      L ◁ (𝟙 (ev ≫ S.circle adj p ≫ S.circle adj q) ⊗≫ S.act adj p ▷ S.circle adj q ⊗≫
        S.pow (p, 0) ◁ g ⊗≫ (S.swap (p, 0) (0, -q)).hom ▷ ev ⊗≫
          𝟙 (S.pow (0, -q) ≫ S.pow (p, 0) ≫ ev)) ⊗≫ L ◁ T ⊗≫ 𝟙 (S.circle adj s) := by
    symm
    calc _ = 𝟙 _ ⊗≫
          leftZigzag adj.unit adj.counit ▷ (S.pow (p, 0) ≫ ev ≫ S.circle adj q) ⊗≫
          L ◁ (S.pow (p, 0) ◁ g ⊗≫
            ((S.swap (p, 0) (0, -q)).hom ≫ (S.add h₂').hom) ▷ ev ⊗≫ (S.add h₃).inv ▷ ev ⊗≫
              S.pow (s, 0) ◁ (S.slide (-q)).hom) ⊗≫ 𝟙 (S.circle adj s) := by
            dsimp [act, T, leftZigzag]; bicategory
      _ = 𝟙 _ ⊗≫ (L ≫ S.pow (p, 0)) ◁ S.act adj q ⊗≫
          L ◁ (S.pow (p, 0) ◁ S.pow (q, 0) ◁ (S.slide (-q)).inv ⊗≫
            S.pow (p, 0) ◁ (S.add h₁).hom ▷ ev ⊗≫ ((S.add h₂).hom ≫ (S.add h₃).inv) ▷ ev ⊗≫
              S.pow (s, 0) ◁ (S.slide (-q)).hom) ⊗≫ 𝟙 (S.circle adj s) := by
            rw [adj.left_triangle, S.swap_add h₂ h₂']; dsimp [g]; bicategory
      _ = _ := by rw [S.slide_inv_add_slide h h₁ h₂ h₃]; dsimp [mul]; bicategory
  rw [left, hβ (S.act adj p) g]
  calc _ = 𝟙 _ ⊗≫ (adj.unit ▷ (S.circle adj p ≫ S.circle adj q) ≫
          (L ≫ ev) ◁ (β (S.circle adj p) (S.circle adj q)).hom) ⊗≫
        L ◁ (g ▷ S.circle adj p ⊗≫ S.pow (0, -q) ◁ S.act adj p) ⊗≫ L ◁ T ⊗≫
          𝟙 (S.circle adj s) := by bicategory
    _ = (β (S.circle adj p) (S.circle adj q)).hom ⊗≫
        adj.unit ▷ (S.circle adj q ≫ S.circle adj p) ⊗≫
        L ◁ (S.act adj q ▷ S.circle adj p ⊗≫
          S.pow (q, 0) ◁ (S.slide (-q)).inv ▷ S.circle adj p ⊗≫
          ((S.add h₁).hom ▷ (ev ≫ S.circle adj p) ≫ S.pow (0, -q) ◁ S.act adj p)) ⊗≫
        L ◁ T ⊗≫ 𝟙 (S.circle adj s) := by
          rw [← whisker_exchange]; dsimp [g]; bicategory
    _ = (β (S.circle adj p) (S.circle adj q)).hom ⊗≫
        leftZigzag adj.unit adj.counit ▷ (S.pow (q, 0) ≫ ev ≫ S.circle adj p) ⊗≫
        (L ≫ S.pow (q, 0)) ◁ ((S.slide (-q)).inv ▷ S.circle adj p ⊗≫
          S.pow (-q, -q) ◁ S.act adj p) ⊗≫
        L ◁ ((S.add h₁).hom ▷ S.pow (p, 0) ≫ (S.add h₂').hom ≫ (S.add h₃).inv) ▷ ev ⊗≫
        (L ≫ S.pow (s, 0)) ◁ (S.slide (-q)).hom ⊗≫ 𝟙 (S.circle adj s) := by
          rw [← whisker_exchange]; dsimp [T, act, leftZigzag]; bicategory
    _ = (β (S.circle adj p) (S.circle adj q)).hom ⊗≫
        (L ≫ S.pow (q, 0)) ◁ ((S.slide (-q)).inv ▷ S.circle adj p ⊗≫
          S.pow (-q, -q) ◁ S.act adj p ⊗≫ (S.swap (-q, -q) (p, 0)).hom ▷ ev) ⊗≫
        L ◁ (((S.add e').hom ▷ S.pow (-q, -q) ≫ (S.add h₃).hom) ≫ (S.add h₃).inv) ▷ ev ⊗≫
        (L ≫ S.pow (s, 0)) ◁ (S.slide (-q)).hom ⊗≫ 𝟙 (S.circle adj s) := by
          rw [adj.left_triangle, ← Category.assoc ((S.add h₁).hom ▷ _),
            S.add_assoc h₁ h₂' (_root_.add_comm (-q, -q) (p, 0)) (by simp),
            S.add_assoc e' h₃ rfl (by simp), ← S.swap_add (_root_.add_comm (-q, -q) (p, 0)) rfl]
          bicategory
    _ = (β (S.circle adj p) (S.circle adj q)).hom ⊗≫
        (L ≫ S.pow (q, 0)) ◁ ((S.slide (-q)).inv ▷ S.circle adj p ⊗≫
          S.pow (-q, -q) ◁ S.act adj p ⊗≫ (S.swap (-q, -q) (p, 0)).hom ▷ ev) ⊗≫
        L ◁ ((S.add e').hom ▷ (S.pow (-q, -q) ≫ ev) ≫ S.pow (s, 0) ◁ (S.slide (-q)).hom) ⊗≫
          𝟙 (S.circle adj s) := by
          rw [Category.assoc ((S.add e').hom ▷ _), Iso.hom_inv_id]; bicategory
    _ = (β (S.circle adj p) (S.circle adj q)).hom ⊗≫
        (L ≫ S.pow (q, 0)) ◁ ((S.slide (-q)).inv ▷ S.circle adj p ⊗≫
          S.pow (-q, -q) ◁ S.act adj p ⊗≫ (S.swap (-q, -q) (p, 0)).hom ▷ ev ⊗≫
            S.pow (p, 0) ◁ (S.slide (-q)).hom) ⊗≫
        L ◁ (S.add e').hom ▷ ev ⊗≫ 𝟙 (S.circle adj s) := by
          rw [← whisker_exchange]; bicategory
    _ = _ := by rw [← S.rotate_act]; dsimp [mul]; bicategory

end SlidPowers

end CobordismLow
