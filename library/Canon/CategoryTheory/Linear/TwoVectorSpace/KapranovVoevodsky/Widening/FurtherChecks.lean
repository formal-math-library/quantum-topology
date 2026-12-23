import Mathlib.Algebra.Ring.Ext
import Mathlib.Logic.Equiv.Defs

namespace KapranovVoevodskyFurtherChecks

universe u

/-- A commutative rig in Baez–Dolan's sense (an additive and a multiplicative commutative monoid
with `a · (b + c) = a · b + a · c`) that also satisfies the absorption law `0 · a = 0` is a
`CommSemiring`, with the given `+` and `·` (the right distributive law and `a · 0 = 0` follow by
commutativity).
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §8, p.29,
  prose.
Catalogue: qt-def-commutative-semiring. -/
abbrev commSemiringOfRig {R : Type u} [A : AddCommMonoid R] [M : CommMonoid R]
    (hd : ∀ a b c : R, a * (b + c) = a * b + a * c) (h0 : ∀ a : R, 0 * a = 0) :
    CommSemiring R :=
  { A, M with
    left_distrib := hd
    right_distrib := fun a b c => by rw [mul_comm (a + b) c, hd, mul_comm c a, mul_comm c b]
    zero_mul := h0
    mul_zero := fun a => (mul_comm a 0).trans (h0 a) }

/-- Agreement: the additive monoid of `commSemiringOfRig` is the given one, definitionally.
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §8, p.29,
  prose.
Catalogue: qt-def-commutative-semiring. -/
theorem toAddCommMonoid_commSemiringOfRig {R : Type u} [A : AddCommMonoid R] [M : CommMonoid R]
    (hd : ∀ a b c : R, a * (b + c) = a * b + a * c) (h0 : ∀ a : R, 0 * a = 0) :
    (commSemiringOfRig hd h0).toAddCommMonoid = A :=
  rfl

/-- Agreement: the multiplicative monoid of `commSemiringOfRig` is the given one, definitionally.
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §8, p.29,
  prose.
Catalogue: qt-def-commutative-semiring. -/
theorem toCommMonoid_commSemiringOfRig {R : Type u} [A : AddCommMonoid R] [M : CommMonoid R]
    (hd : ∀ a b c : R, a * (b + c) = a * b + a * c) (h0 : ∀ a : R, 0 * a = 0) :
    (commSemiringOfRig hd h0).toCommMonoid = M :=
  rfl

/-- Agreement: every `CommSemiring` is `commSemiringOfRig` of its own two monoids, with its own
distributive and absorption laws.
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §8, p.29,
  prose.
Catalogue: qt-def-commutative-semiring. -/
theorem commSemiringOfRig_self {R : Type u} [S : CommSemiring R] :
    commSemiringOfRig (R := R) mul_add zero_mul = S :=
  CommSemiring.ext rfl rfl

/-- Agreement, both directions: on a type `R`, the source's commutative rigs that also absorb —
an additive and a multiplicative commutative monoid with `a · (b + c) = a · b + a · c` and
`0 · a = 0` — are exactly the `CommSemiring` structures on `R`, the two monoids kept as they are.
Width: Mathlib's notion is the narrower one; the absorption law is the extra clause
(`orRig_distrib_not_absorbing`).
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §8, p.29,
  prose.
Catalogue: qt-def-commutative-semiring. -/
def rigEquiv (R : Type u) :
    {p : AddCommMonoid R × CommMonoid R //
      letI := p.1; letI := p.2
      (∀ a b c : R, a * (b + c) = a * b + a * c) ∧ ∀ a : R, 0 * a = 0} ≃ CommSemiring R where
  toFun p := @commSemiringOfRig R p.1.1 p.1.2 p.2.1 p.2.2
  invFun S := ⟨(S.toAddCommMonoid, S.toCommMonoid), mul_add, zero_mul⟩
  left_inv _ := rfl
  right_inv _ := CommSemiring.ext rfl rfl

/-- `({0,1}, max)` as a commutative monoid, written additively: `Bool` with `||`, identity
`false` (a model for `orRig_distrib_not_absorbing`, not an instance).
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §8, p.29,
  prose.
Catalogue: qt-def-commutative-semiring. -/
abbrev orAddCommMonoid : AddCommMonoid Bool where
  add := (· || ·)
  zero := false
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  nsmul n a := !(n == 0) && a
  nsmul_zero _ := rfl
  nsmul_succ n a := by cases a <;> cases n <;> rfl

/-- `({0,1}, max)` as a commutative monoid, written multiplicatively: `Bool` with `||`, identity
`false` (a model for `orRig_distrib_not_absorbing`, not an instance).
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §8, p.29,
  prose.
Catalogue: qt-def-commutative-semiring. -/
abbrev orCommMonoid : CommMonoid Bool where
  mul := (· || ·)
  one := false
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl

/-- The absorption law is a further clause: `({0,1}, max, max)` (`Bool` with `||` for both `+`
and `·`) is two commutative monoids with `a · (b + c) = a · b + a · c`, so a commutative rig in
the source's sense, yet `0 · 1 = 1 ≠ 0` (here `1` is the element `true`; the unit of `·` is
`false = 0`).
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §8, p.29,
  prose.
Catalogue: qt-def-commutative-semiring. -/
theorem orRig_distrib_not_absorbing :
    letI := orAddCommMonoid; letI := orCommMonoid
    (∀ a b c : Bool, a * (b + c) = a * b + a * c) ∧ (0 : Bool) * true = true ∧ true ≠ 0 :=
  ⟨fun a b c => by cases a <;> cases b <;> cases c <;> rfl, rfl,
    fun h => Bool.noConfusion (h : true = false)⟩

/-- No `CommSemiring` on `Bool` has the two monoids of `({0,1}, max, max)`: the commutative rig
of `orRig_distrib_not_absorbing` lies outside the image of `rigEquiv`.
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §8, p.29,
  prose.
Catalogue: qt-def-commutative-semiring. -/
theorem not_exists_commSemiring_orRig :
    ¬ ∃ S : CommSemiring Bool,
      ((rigEquiv Bool).symm S).1 = (orAddCommMonoid, orCommMonoid) := by
  rintro ⟨S, hS⟩
  have h := ((rigEquiv Bool).symm S).2.2 true
  rw [hS] at h
  exact Bool.noConfusion (h : true = false)

end KapranovVoevodskyFurtherChecks
