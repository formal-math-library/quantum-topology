import Canon.CategoryTheory.Monoidal.YangBaxterEquation
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.Simple

/-!
# Tests for the Yang–Baxter equation

The braiding of a braided monoidal category satisfies the equation, and so do the inverse
crossings and the scalar multiples of a solution (a phase on the one-dimensional space); the
equation may be read with the triple products bracketed to the left; set-theoretic crossings on
the two-element set that do and do not satisfy it, for one and for two labels.
-/

namespace CategoryTheory.MonoidalCategory

universe w v u

open Category

section Properties

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {ι : Type w}

/-- The equation for the objects of a family is inherited by every family of labels chosen among
them: from all objects to the simple objects, for instance. -/
theorem YangBaxterEquation.comp {X : ι → C} {R : ∀ i j, X i ⊗ X j ⟶ X j ⊗ X i}
    (h : YangBaxterEquation X R) {κ : Type*} (f : κ → ι) :
    YangBaxterEquation (fun k => X (f k)) fun k l => R (f k) (f l) :=
  fun a b c => h (f a) (f b) (f c)

/-- The source's case, the labels being the simple objects of the category: the equation for
the crossings of simple objects is the equation for all simple objects `a`, `b` and `c`. -/
theorem yangBaxterEquation_simple_iff [Limits.HasZeroMorphisms C]
    (R : ∀ x y : C, x ⊗ y ⟶ y ⊗ x) :
    YangBaxterEquation (fun s : {x : C // Simple x} => s.1) (fun s t => R s.1 t.1) ↔
      ∀ a b c : C, Simple a → Simple b → Simple c →
        (α_ a b c).inv ≫ R a b ▷ c ≫ (α_ b a c).hom ≫ b ◁ R a c ≫ (α_ b c a).inv ≫ R b c ▷ a ≫
            (α_ c b a).hom =
          a ◁ R b c ≫ (α_ a c b).inv ≫ R a c ▷ b ≫ (α_ c a b).hom ≫ c ◁ R a b :=
  ⟨fun h a b c ha hb hc => h ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩, fun h a b c => h _ _ _ a.2 b.2 c.2⟩

/-- The same equation with both triple products bracketed to the left: the placement of the
brackets does not matter. -/
theorem yangBaxterEquation_iff_left (X : ι → C) (R : ∀ i j, X i ⊗ X j ⟶ X j ⊗ X i) :
    YangBaxterEquation X R ↔ ∀ a b c : ι,
      R a b ▷ X c ≫ (α_ (X b) (X a) (X c)).hom ≫ X b ◁ R a c ≫ (α_ (X b) (X c) (X a)).inv ≫
          R b c ▷ X a =
        (α_ (X a) (X b) (X c)).hom ≫ X a ◁ R b c ≫ (α_ (X a) (X c) (X b)).inv ≫ R a c ▷ X b ≫
          (α_ (X c) (X a) (X b)).hom ≫ X c ◁ R a b ≫ (α_ (X c) (X b) (X a)).inv := by
  refine forall₃_congr fun a b c => ?_
  rw [← cancel_epi (α_ (X a) (X b) (X c)).hom, ← cancel_mono (α_ (X c) (X b) (X a)).inv]
  simp only [assoc, Iso.hom_inv_id, Iso.hom_inv_id_assoc, comp_id]

/-- If invertible crossings satisfy the equation, so do the inverse crossings
`(R j i)⁻¹ : X i ⊗ X j ⟶ X j ⊗ X i`: a line may pass over or under a crossing. -/
theorem YangBaxterEquation.inv {X : ι → C} {R : ∀ i j, X i ⊗ X j ⟶ X j ⊗ X i}
    [∀ i j, IsIso (R i j)] (h : YangBaxterEquation X R) :
    YangBaxterEquation X fun i j => CategoryTheory.inv (R j i) := by
  intro a b c
  have e := IsIso.inv_eq_inv.2 (h c b a)
  simp only [IsIso.inv_comp, IsIso.Iso.inv_hom, IsIso.Iso.inv_inv, inv_whiskerRight,
    inv_whiskerLeft, assoc] at e
  exact e

end Properties

section Braided

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- Example: the braiding of a braided monoidal category satisfies the Yang–Baxter equation, all
objects being labels. -/
theorem yangBaxterEquation_braiding :
    YangBaxterEquation (fun x : C => x) fun x y => (β_ x y).hom :=
  fun a b c => BraidedCategory.yang_baxter a b c

/-- Example: the inverse braiding `(β_ y x)⁻¹ : x ⊗ y ⟶ y ⊗ x`, the other crossing of two
lines, satisfies the equation as well. -/
theorem yangBaxterEquation_braiding_inv :
    YangBaxterEquation (fun x : C => x) fun x y => (β_ y x).inv := by
  simpa only [IsIso.Iso.inv_hom] using (yangBaxterEquation_braiding C).inv

end Braided

section Linear

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {ι : Type w} {k : Type*}
  [CommSemiring k] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- In a linear monoidal category the scalar multiples of a solution are solutions: each side
has three crossings. -/
theorem YangBaxterEquation.smul {X : ι → C} {R : ∀ i j, X i ⊗ X j ⟶ X j ⊗ X i}
    (h : YangBaxterEquation X R) (q : k) : YangBaxterEquation X fun i j => q • R i j := by
  intro a b c
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul, smul_smul]
  rw [h a b c]

/-- Example: complex vector spaces with the one label `ℂ`, whose crossing is the exchange of
the two factors multiplied by the phase `i`. -/
theorem yangBaxterEquation_phase :
    YangBaxterEquation (fun _ : Unit => ModuleCat.of ℂ ℂ) fun _ _ =>
      Complex.I • (β_ (ModuleCat.of ℂ ℂ) (ModuleCat.of ℂ ℂ)).hom :=
  ((yangBaxterEquation_braiding (ModuleCat ℂ)).comp fun _ : Unit => ModuleCat.of ℂ ℂ).smul
    Complex.I

end Linear

section SetTheoretic

/-- One label, carrying the two-element set. -/
abbrev oneLabel : Unit → Type := fun _ => Bool

/-- The exchange `(x, y) ↦ (y, x)`. -/
def exchange (i j : Unit) : oneLabel i ⊗ oneLabel j ⟶ oneLabel j ⊗ oneLabel i :=
  ↾fun p : Bool × Bool => (p.2, p.1)

/-- The crossing `(x, y) ↦ (¬ y, x)`. -/
def twisted (i j : Unit) : oneLabel i ⊗ oneLabel j ⟶ oneLabel j ⊗ oneLabel i :=
  ↾fun p : Bool × Bool => (!p.2, p.1)

/-- The crossing `(x, y) ↦ (x + y, y)`, with addition modulo `2`. -/
def addLeft (i j : Unit) : oneLabel i ⊗ oneLabel j ⟶ oneLabel j ⊗ oneLabel i :=
  ↾fun p : Bool × Bool => (xor p.1 p.2, p.2)

/-- Two labels, each carrying the two-element set. -/
abbrev twoLabels : Bool → Type := fun _ => Bool

/-- Crossings for two labels: the exchange for equal labels, `(x, y) ↦ (x + y, y)` for
different labels. -/
def mixed (i j : Bool) : twoLabels i ⊗ twoLabels j ⟶ twoLabels j ⊗ twoLabels i :=
  ↾fun p : Bool × Bool => if i = j then (p.2, p.1) else (xor p.1 p.2, p.2)

/-- Example: the exchange of the factors of a product of sets. -/
theorem yangBaxterEquation_exchange : YangBaxterEquation oneLabel exchange := by
  intro a b c
  apply ConcreteCategory.hom_ext
  rintro ⟨x, y, z⟩
  rfl

/-- Example: `(x, y) ↦ (¬ y, x)` satisfies the equation, both sides sending `(x, y, z)` to
`(z, ¬ y, x)`; it is not the braiding of the category of sets. -/
theorem yangBaxterEquation_twisted : YangBaxterEquation oneLabel twisted := by
  intro a b c
  apply ConcreteCategory.hom_ext
  rintro ⟨x, y, z⟩
  rfl

/-- Non-example: `(x, y) ↦ (x + y, y)` fails the equation: the two sides send `(0, 1, 0)` to
`(0, 1, 0)` and to `(1, 1, 0)`. -/
theorem not_yangBaxterEquation_addLeft : ¬ YangBaxterEquation oneLabel addLeft := by
  intro h
  have e : ((false, true, false) : Bool × Bool × Bool) = (true, true, false) :=
    congrArg (fun f => (ConcreteCategory.hom f) (false, true, false)) (h () () ())
  exact absurd e (by decide)

/-- Each of the two labels alone satisfies the equation with the crossings `mixed`. -/
theorem yangBaxterEquation_mixed_single (a : Bool) :
    YangBaxterEquation (fun _ : Unit => twoLabels a) fun _ _ => mixed a a := by
  intro _ _ _
  apply ConcreteCategory.hom_ext
  rintro ⟨x, y, z⟩
  simp [mixed]
  rfl

/-- Non-example: the two labels together fail the equation, at the labels `a = c ≠ b`: triples
of different labels matter. -/
theorem not_yangBaxterEquation_mixed : ¬ YangBaxterEquation twoLabels mixed := by
  intro h
  have e : ((true, false, false) : Bool × Bool × Bool) = (false, true, false) :=
    congrArg (fun f => (ConcreteCategory.hom f) (true, false, false)) (h true false true)
  exact absurd e (by decide)

end SetTheoretic

end CategoryTheory.MonoidalCategory
