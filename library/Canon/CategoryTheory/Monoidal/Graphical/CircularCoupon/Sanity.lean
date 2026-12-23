/-
Tests of `CategoryTheory.MonoidalCategory.CircularCoupon`.
-/
import Canon.CategoryTheory.Monoidal.Graphical.CircularCoupon
import Canon.Lemmas.CategoryTheory.OrderedGroupCat
import Canon.Lemmas.CategoryTheory.TwistedLine
import Mathlib.Algebra.Order.Group.Int
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.GroupTheory.Perm.Basic

/-!
# Tests for circular coupons

* Circular coupons are the lists of objects together with an element of the multiplicity space
  of the list; rectangular coupons are the pairs of lists with a morphism between the products.
* The coevaluation of a pair of dual objects is the label of a circular coupon with two strands.
* The rectangular coupons that circular coupons stand for are those with no strand at the
  bottom, each for one circular coupon, with as many strands at the top as the disk has.
* In the category of an ordered abelian group, where there is a morphism `a ⟶ b` exactly when
  `a ≤ b`, there is a circular coupon with the strands `a, b` exactly when `0 ≤ a + b`: this
  fixes the direction of the label.
* In the discrete category of a monoid there is a circular coupon with the strands `a, b, c`
  exactly when `a b c = 1`, and a rectangular coupon from the strands `a, b` to the strand `c`
  exactly when `a b = c`; for the symmetric group on three letters this depends on the order of
  the strands.
* In the pivotal category of the lines graded by a group, a category of the source's kind, a
  circular coupon with the strands of degrees `a, b, c` can have a nonzero label exactly when
  `a b c = 1`, and a rectangular coupon from the strands of degrees `a, b` to the strand of
  degree `c` exactly when `a b = c`.
* In diagrams built from strands, rectangular coupons and circular coupons by putting diagrams
  side by side and on top of each other, replacing every circular coupon by its rectangular
  coupon changes no morphism.
-/

namespace CategoryTheory.MonoidalCategory.CircularCouponSanity

open CategoryTheory MonoidalCategory

universe v u

/-! ### Coupons and their labels -/

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Link, giving the notion of the source back. A circular coupon is the same as a list of
objects `V₁, …, Vₙ` together with an element of the multiplicity space `⟨V₁, …, Vₙ⟩`. -/
theorem circularCoupon_bijective :
    Function.Bijective fun c : CircularCoupon C =>
      (⟨c.strands, c.label⟩ : (l : List C) × MultiplicitySpace l) :=
  ⟨fun c c' h => by cases c; cases c'; cases h; rfl, fun p => ⟨⟨p.1, p.2⟩, rfl⟩⟩

/-- Link. A rectangular coupon is the same as two lists of objects together with a morphism
from the product of the first list to the product of the second. -/
theorem rectangularCoupon_bijective :
    Function.Bijective fun r : RectangularCoupon C =>
      (⟨r.bottom, r.top, r.label⟩ : (b : List C) × (t : List C) × (tensorList b ⟶ tensorList t)) :=
  ⟨fun r r' h => by cases r; cases r'; cases h; rfl, fun p => ⟨⟨p.1, p.2.1, p.2.2⟩, rfl⟩⟩

/-- Value. A morphism `f : X ⟶ Y` is the label of a rectangular coupon with the strand `X` at
its bottom and the strand `Y` at its top, and a circular coupon with the single strand `Y` is
labelled by a morphism `𝟙 ⟶ Y`. -/
theorem coupon_single (X Y : C) (f : X ⟶ Y) (g : 𝟙_ C ⟶ Y) :
    (RectangularCoupon.mk [X] [Y] f).label = f ∧ (CircularCoupon.mk [Y] g).label = g :=
  ⟨rfl, rfl⟩

/-- Instance. The coevaluation `𝟙 ⟶ X ⊗ Y` of a pair of dual objects is the label of a circular
coupon with the two strands `X, Y`; it stands for the rectangular coupon with this label, no
strand at the bottom and the strands `X, Y` at the top. -/
theorem toRectangularCoupon_coevaluation (X Y : C) [ExactPairing X Y] :
    (CircularCoupon.mk [X, Y] (η_ X Y)).toRectangularCoupon = ⟨[], [X, Y], η_ X Y⟩ :=
  rfl

/-- Value. The rectangular coupon of a circular coupon has no strand at its bottom. -/
theorem length_bottom_toRectangularCoupon (c : CircularCoupon C) :
    c.toRectangularCoupon.bottom.length = 0 :=
  rfl

/-- Value. The rectangular coupon of a circular coupon with `n` strands has `n` strands at its
top. -/
theorem length_top_toRectangularCoupon (c : CircularCoupon C) :
    c.toRectangularCoupon.top.length = c.strands.length :=
  rfl

/-- Property. Distinct circular coupons stand for distinct rectangular coupons. -/
theorem toRectangularCoupon_injective :
    Function.Injective (CircularCoupon.toRectangularCoupon (C := C)) := by
  rintro ⟨l, φ⟩ ⟨l', φ'⟩ h
  cases h
  rfl

/-- Property. The rectangular coupons that circular coupons stand for are exactly those with no
strand at the bottom. -/
theorem range_toRectangularCoupon :
    Set.range (CircularCoupon.toRectangularCoupon (C := C)) = {r | r.bottom = []} := by
  ext r
  constructor
  · rintro ⟨c, rfl⟩
    rfl
  · rintro h
    obtain ⟨b, t, f⟩ := r
    cases h
    exact ⟨⟨t, f⟩, rfl⟩

end General

/-! ### The direction of the label -/

section Direction

variable {G : Type u} [AddCommGroup G] [PartialOrder G] [IsOrderedAddMonoid G]

/-- The direction of the label of a rectangular coupon. In the category of an ordered abelian
group there is a rectangular coupon with the strand `a` at its bottom and the strand `b` at its
top exactly when `a ≤ b`. -/
theorem exists_rectangularCoupon_iff (a b : G) :
    (∃ r : RectangularCoupon (OrderedGroupCat G), r.bottom = [⟨a⟩] ∧ r.top = [⟨b⟩]) ↔ a ≤ b := by
  constructor
  · rintro ⟨⟨_, _, f⟩, rfl, rfl⟩
    exact OrderedGroupCat.le_of_hom f
  · exact fun h => ⟨⟨[⟨a⟩], [⟨b⟩], OrderedGroupCat.homOfLE h⟩, rfl, rfl⟩

/-- The direction of the label of a circular coupon. In the category of an ordered abelian
group there is a circular coupon with the strands `a, b` exactly when `0 ≤ a + b`. -/
theorem exists_circularCoupon_iff (a b : G) :
    (∃ c : CircularCoupon (OrderedGroupCat G), c.strands = [⟨a⟩, ⟨b⟩]) ↔ 0 ≤ a + b := by
  constructor
  · rintro ⟨⟨_, f⟩, rfl⟩
    exact OrderedGroupCat.le_of_hom f
  · exact fun h => ⟨⟨[⟨a⟩, ⟨b⟩], OrderedGroupCat.homOfLE h⟩, rfl⟩

/-- Non-instance. Over the ordered group of the integers there is no circular coupon with the
single strand `-1`: there is no morphism from the unit object `0` to `-1`. -/
theorem not_exists_circularCoupon_neg_one :
    ¬ ∃ c : CircularCoupon (OrderedGroupCat ℤ), c.strands = [⟨-1⟩] := by
  rintro ⟨⟨_, f⟩, rfl⟩
  exact absurd (OrderedGroupCat.le_of_hom f) (by decide)

end Direction

/-! ### The order of the strands -/

section Order

variable {M : Type u} [Monoid M]

/-- The order of the strands of a circular coupon. In the discrete category of a monoid, where
the only morphisms are the identities, there is a circular coupon with the strands `a, b, c`
exactly when `a b c = 1`. -/
theorem exists_circularCoupon_discrete_iff (a b c : M) :
    (∃ d : CircularCoupon (Discrete M), d.strands = [⟨a⟩, ⟨b⟩, ⟨c⟩]) ↔ a * b * c = 1 := by
  constructor
  · rintro ⟨⟨_, φ⟩, rfl⟩
    rw [mul_assoc]
    exact (Discrete.eq_of_hom φ).symm
  · intro h
    have e : (1 : M) = a * (b * c) := by rw [← mul_assoc, h]
    exact ⟨⟨[⟨a⟩, ⟨b⟩, ⟨c⟩], Discrete.eqToHom e⟩, rfl⟩

/-- The order of the strands at the bottom of a rectangular coupon. In the discrete category of
a monoid there is a rectangular coupon with the strands `a, b` at its bottom and the strand `c`
at its top exactly when `a b = c`. -/
theorem exists_rectangularCoupon_discrete_iff (a b c : M) :
    (∃ r : RectangularCoupon (Discrete M), r.bottom = [⟨a⟩, ⟨b⟩] ∧ r.top = [⟨c⟩]) ↔
      a * b = c := by
  constructor
  · rintro ⟨⟨_, _, f⟩, rfl, rfl⟩
    exact Discrete.eq_of_hom f
  · intro h
    exact ⟨⟨[⟨a⟩, ⟨b⟩], [⟨c⟩], Discrete.eqToHom h⟩, rfl, rfl⟩

/-- Non-instance: the order of the strands matters. In the discrete category of the symmetric
group on three letters, with the transpositions `s = (0 1)` and `t = (1 2)`, there is a circular
coupon with the strands `s, t, (s t)⁻¹` and none with the strands `t, s, (s t)⁻¹`. -/
theorem exists_circularCoupon_perm :
    (∃ d : CircularCoupon (Discrete (Equiv.Perm (Fin 3))), d.strands =
        [⟨Equiv.swap 0 1⟩, ⟨Equiv.swap 1 2⟩, ⟨(Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹⟩]) ∧
      ¬ ∃ d : CircularCoupon (Discrete (Equiv.Perm (Fin 3))), d.strands =
        [⟨Equiv.swap 1 2⟩, ⟨Equiv.swap 0 1⟩, ⟨(Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹⟩] := by
  rw [exists_circularCoupon_discrete_iff, exists_circularCoupon_discrete_iff]
  exact ⟨mul_inv_cancel _, by decide⟩

end Order

/-! ### Lines graded by a group -/

section GradedLines

variable {k : Type} [Field k] {G : Type} [Group G] {χ : G →* kˣ}

/-- Instance of the source's kind. In the pivotal category of the lines graded by a group `G`,
there is a circular coupon with the strands of degrees `a, b, c` and a nonzero label exactly
when `a b c = 1`. -/
theorem exists_label_ne_zero_iff (a b c : G) :
    (∃ d : CircularCoupon (TwistedLine k G χ), d.strands = [⟨a⟩, ⟨b⟩, ⟨c⟩] ∧ d.label ≠ 0) ↔
      a * b * c = 1 := by
  constructor
  · rintro ⟨⟨_, φ⟩, rfl, hφ⟩
    by_contra h
    refine hφ (TwistedLine.hom_ext (TwistedLine.scalar_eq_zero φ fun e => h ?_))
    rw [mul_assoc]
    exact e.symm
  · intro h
    have e : (1 : G) = a * (b * c) := by rw [← mul_assoc, h]
    exact ⟨⟨[⟨a⟩, ⟨b⟩, ⟨c⟩], TwistedLine.ofEq e 1⟩, rfl,
      fun h0 => one_ne_zero (α := k) (congrArg TwistedLine.scalar h0)⟩

/-- Instance of the source's kind. In the lines graded by a group `G`, there is a rectangular
coupon with the strands of degrees `a, b` at its bottom, the strand of degree `c` at its top and
a nonzero label exactly when `a b = c`. -/
theorem exists_rectangular_label_ne_zero_iff (a b c : G) :
    (∃ r : RectangularCoupon (TwistedLine k G χ),
        r.bottom = [⟨a⟩, ⟨b⟩] ∧ r.top = [⟨c⟩] ∧ r.label ≠ 0) ↔ a * b = c := by
  constructor
  · rintro ⟨⟨_, _, f⟩, rfl, rfl, hf⟩
    by_contra h
    exact hf (TwistedLine.hom_ext (TwistedLine.scalar_eq_zero f h))
  · intro h
    exact ⟨⟨[⟨a⟩, ⟨b⟩], [⟨c⟩], TwistedLine.ofEq h 1⟩, rfl, rfl,
      fun h0 => one_ne_zero (α := k) (congrArg TwistedLine.scalar h0)⟩

/-- Instance. In the lines graded by a group, the circular coupon with the strands of degrees
`g⁻¹, g` labelled by the coevaluation has the label of scalar `1`. -/
theorem scalar_label_coevaluation (X : TwistedLine k G χ) :
    TwistedLine.scalar (CircularCoupon.mk [ᘁX, X] (η_ (ᘁX) X)).label = 1 :=
  rfl

end GradedLines

/-! ### Diagrams with circular coupons -/

section Diagrams

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

variable (C) in
/-- Diagrams of the calculus enlarged by circular coupons, read from the bottom to the top:
parallel strands, a rectangular coupon, a circular coupon, two diagrams side by side, and a
diagram on top of another one. -/
inductive Diagram : List C → List C → Type max u v
  | strands (l : List C) : Diagram l l
  | rectangular (r : RectangularCoupon C) : Diagram r.bottom r.top
  | circular (c : CircularCoupon C) : Diagram [] c.strands
  | beside {l m l' m' : List C} : Diagram l m → Diagram l' m' → Diagram (l ++ l') (m ++ m')
  | stack {l m n : List C} : Diagram l m → Diagram m n → Diagram l n

/-- The morphism of a diagram: the identity for strands, the label for a coupon of either kind,
the tensor product for diagrams side by side and the composite for stacked diagrams. -/
def Diagram.hom : {l m : List C} → Diagram C l m → (tensorList l ⟶ tensorList m)
  | _, _, .strands _ => 𝟙 _
  | _, _, .rectangular r => r.label
  | _, _, .circular c => c.label
  | _, _, .beside d e =>
      (tensorListAppendIso _ _).hom ≫ (d.hom ⊗ₘ e.hom) ≫ (tensorListAppendIso _ _).inv
  | _, _, .stack d e => d.hom ≫ e.hom

/-- The diagrams of the original calculus: those without circular coupons. -/
def Diagram.IsRectangular : {l m : List C} → Diagram C l m → Prop
  | _, _, .strands _ => True
  | _, _, .rectangular _ => True
  | _, _, .circular _ => False
  | _, _, .beside d e => d.IsRectangular ∧ e.IsRectangular
  | _, _, .stack d e => d.IsRectangular ∧ e.IsRectangular

/-- The diagram in which every circular coupon is replaced by the rectangular coupon that it
stands for. -/
def Diagram.replace : {l m : List C} → Diagram C l m → Diagram C l m
  | _, _, .strands l => .strands l
  | _, _, .rectangular r => .rectangular r
  | _, _, .circular c => .rectangular c.toRectangularCoupon
  | _, _, .beside d e => .beside d.replace e.replace
  | _, _, .stack d e => .stack d.replace e.replace

/-- Property. Replacing the circular coupons of a diagram by their rectangular coupons gives a
diagram of the original calculus. -/
theorem isRectangular_replace {l m : List C} (d : Diagram C l m) : d.replace.IsRectangular := by
  induction d with
  | strands l => trivial
  | rectangular r => trivial
  | circular c => trivial
  | beside d e hd he => exact ⟨hd, he⟩
  | stack d e hd he => exact ⟨hd, he⟩

/-- Property: the enlarged calculus defines the same morphisms. Replacing the circular coupons
of a diagram by their rectangular coupons does not change the morphism of the diagram. -/
theorem hom_replace {l m : List C} (d : Diagram C l m) : d.replace.hom = d.hom := by
  induction d with
  | strands l => rfl
  | rectangular r => rfl
  | circular c => rfl
  | beside d e hd he => simp only [Diagram.replace, Diagram.hom, hd, he]
  | stack d e hd he => simp only [Diagram.replace, Diagram.hom, hd, he]

/-- Value. A circular coupon labelled `φ` under a rectangular coupon labelled `f` is the
composite `φ ≫ f`; the diagram is not one of the original calculus. -/
theorem hom_stack_circular (c : CircularCoupon C) (t : List C)
    (f : tensorList c.strands ⟶ tensorList t) :
    (Diagram.stack (.circular c) (.rectangular ⟨c.strands, t, f⟩)).hom = c.label ≫ f ∧
      ¬ (Diagram.stack (.circular c) (.rectangular ⟨c.strands, t, f⟩)).IsRectangular :=
  ⟨rfl, fun h => h.1⟩

end Diagrams

end CategoryTheory.MonoidalCategory.CircularCouponSanity
