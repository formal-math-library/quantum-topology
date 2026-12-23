/-
Torsors on quotients from relations.
-/
import Mathlib.Algebra.Torsor.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Logic.Relation

/-!
# Torsors on quotients from relations

* `AddTorsor.exists_vadd_quot_iff`: a family of relations indexed by a group that is total,
  additive, transitive and free, and is the relation `r` at zero, makes the quotient by `r` a
  torsor.
-/

namespace AddTorsor

variable {A X : Type*} [AddCommGroup A] {r : X → X → Prop}

/-- Relations `P a` indexed by an additive group, every `P a` defined everywhere, additive in `a`,
connecting any two points and free, and equal to `r` at `0`, make the quotient by `r` a torsor in
which `a` carries the class of `x` to that of `y` exactly when `P a x y`. -/
theorem exists_vadd_quot_iff [Nonempty X] (P : A → X → X → Prop)
    (total : ∀ a x, ∃ y, P a x y)
    (add : ∀ ⦃a b x y z⦄, P a x y → P b y z → P (a + b) x z)
    (connect : ∀ x y, ∃ a, P a x y) (free : ∀ ⦃a x⦄, P a x x → a = 0)
    (zero : ∀ x y, P 0 x y ↔ r x y) :
    ∃ T : AddTorsor A (Quot r),
      ∀ (a : A) (x y : X), T.vadd a (Quot.mk r x) = Quot.mk r y ↔ P a x y := by
  classical
  have eq_of_loop : ∀ ⦃a b x y⦄, P a x y → P b y x → b = -a := fun a b x y h h' =>
    eq_neg_of_add_eq_zero_right (free (add h h'))
  have symm : ∀ ⦃a x y⦄, P a x y → P (-a) y x := fun a x y h => by
    obtain ⟨b, hb⟩ := connect y x
    rwa [← eq_of_loop h hb]
  have unique : ∀ ⦃a x y y'⦄, P a x y → P a x y' → r y y' := fun a x y y' h h' =>
    (zero y y').1 (by simpa using add (symm h) h')
  have hr : Equivalence r := by
    refine ⟨fun x => ?_, fun {x y} h => ?_, fun {x y z} h h' => ?_⟩
    · obtain ⟨a, ha⟩ := connect x x
      exact (zero x x).1 (by rwa [free ha] at ha)
    · exact (zero y x).1 (by simpa using symm ((zero x y).2 h))
    · exact (zero x z).1 (by simpa using add ((zero x y).2 h) ((zero y z).2 h'))
  choose t ht using total
  let v : A → Quot r → Quot r := fun a => Quot.lift (fun x => Quot.mk r (t a x)) fun x x' h =>
    Quot.sound (unique (ht a x) (by simpa using add ((zero x x').2 h) (ht a x')))
  have hv : ∀ (a : A) (x y : X), v a (Quot.mk r x) = Quot.mk r y ↔ P a x y := fun a x y =>
    ⟨fun h => by
      simpa using add (ht a x) ((zero _ _).2 (hr.eqvGen_iff.1 (Quot.eqvGen_exact h))),
      fun h => Quot.sound (unique (ht a x) h)⟩
  have := ‹Nonempty X›.map (Quot.mk r)
  refine ⟨
    { vadd := v
      add_vadd := ?add_vadd
      zero_vadd := ?zero_vadd
      vsub := Quot.lift₂ (fun x y => (connect y x).choose) ?right ?left
      nonempty := this
      vsub_vadd' := ?vsub_vadd
      vadd_vsub' := ?vadd_vsub }, hv⟩
  case zero_vadd =>
    rintro ⟨x⟩
    exact (hv 0 x x).2 ((zero x x).2 (hr.refl x))
  case add_vadd =>
    rintro a b ⟨x⟩
    refine (hv (a + b) x _).2 ?_
    simpa [add_comm] using add (ht b x) (ht a (t b x))
  case right =>
    intro x y y' h
    have h₁ := add (add (symm (connect y x).choose_spec) ((zero y y').2 h))
      (connect y' x).choose_spec
    linear_combination (norm := abel) -free h₁
  case left =>
    intro x x' y h
    have h₁ := add (add ((connect y x).choose_spec) ((zero x x').2 h))
      (symm (connect y x').choose_spec)
    linear_combination (norm := abel) free h₁
  case vsub_vadd =>
    rintro ⟨x⟩ ⟨y⟩
    exact (hv _ y x).2 (connect y x).choose_spec
  case vadd_vsub =>
    rintro a ⟨x⟩
    change (connect x (t a x)).choose = a
    have h := free (add (connect x (t a x)).choose_spec (symm (ht a x)))
    linear_combination (norm := abel) h

end AddTorsor
