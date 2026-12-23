import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

namespace Subalgebra

variable {F A : Type*} [Field F] [Ring A] [Algebra F A]

/-- A conditional expectation of a finite-dimensional algebra `A` onto a subalgebra `B`
containing the unit of `A`: an `F`-linear map `E : A → B` with `E(b a b') = b E(a) b'` for all
`a ∈ A` and `b, b' ∈ B`. Nothing else is asked: `E(1) = 1` is not assumed.
See more: Müger, From subfactors to categories and topology II, Lemma 3.14 (hypothesis),
pdf p. 16.
Catalogue: qt-def-conditional-expectation. -/
structure IsConditionalExpectation [FiniteDimensional F A] (B : Subalgebra F A)
    (E : A →ₗ[F] B) : Prop where
  /-- The bimodule law `E(b a b') = b E(a) b'` for `a ∈ A` and `b, b' ∈ B`. -/
  map_mul_mul : ∀ (a : A) (b b' : B), E (b * a * b') = b * E a * b'

namespace IsConditionalExpectation

variable [FiniteDimensional F A] {B : Subalgebra F A} {E : A →ₗ[F] B}

/-- A conditional expectation is left `B`-linear: `E(b a) = b E(a)` (the law with `b' = 1`).
See more: Müger, From subfactors to categories and topology II, Lemma 3.14 (hypothesis),
pdf p. 16.

Catalogue: qt-def-conditional-expectation. -/
theorem map_mul_left (hE : B.IsConditionalExpectation E) (b : B) (a : A) :
    E (b * a) = b * E a := by
  simpa using hE.map_mul_mul a b 1

/-- A conditional expectation is right `B`-linear: `E(a b) = E(a) b` (the law with `b = 1`).
See more: Müger, From subfactors to categories and topology II, Lemma 3.14 (hypothesis),
pdf p. 16.

Catalogue: qt-def-conditional-expectation. -/
theorem map_mul_right (hE : B.IsConditionalExpectation E) (a : A) (b : B) :
    E (a * b) = E a * b := by
  simpa using hE.map_mul_mul a 1 b

/-- On `B` a conditional expectation is multiplication by `E(1)`: `E(b) = b E(1)`.
See more: Müger, From subfactors to categories and topology II, Lemma 3.14 (hypothesis),
pdf p. 16.

Catalogue: qt-def-conditional-expectation. -/
theorem map_coe (hE : B.IsConditionalExpectation E) (b : B) : E b = b * E 1 := by
  simpa using hE.map_mul_left b 1

/-- The zero map is a conditional expectation (a degenerate one).
See more: Müger, From subfactors to categories and topology II, Lemma 3.14 (hypothesis),
pdf p. 16.

Catalogue: qt-def-conditional-expectation. -/
theorem zero : B.IsConditionalExpectation (0 : A →ₗ[F] B) :=
  ⟨fun _ _ _ => by simp⟩

/-- The sum of two conditional expectations onto `B` is one.
See more: Müger, From subfactors to categories and topology II, Lemma 3.14 (hypothesis),
pdf p. 16.

Catalogue: qt-def-conditional-expectation. -/
theorem add {E' : A →ₗ[F] B} (hE : B.IsConditionalExpectation E)
    (hE' : B.IsConditionalExpectation E') : B.IsConditionalExpectation (E + E') :=
  ⟨fun a b b' => by
    simp only [LinearMap.add_apply, hE.map_mul_mul, hE'.map_mul_mul, mul_add, add_mul]⟩

/-- A scalar multiple `c • E` of a conditional expectation is one.
See more: Müger, From subfactors to categories and topology II, Lemma 3.14 (hypothesis),
pdf p. 16.

Catalogue: qt-def-conditional-expectation. -/
theorem smul (hE : B.IsConditionalExpectation E) (c : F) :
    B.IsConditionalExpectation (c • E) :=
  ⟨fun a b b' => by
    simp only [LinearMap.smul_apply, hE.map_mul_mul, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc]⟩

end IsConditionalExpectation

end Subalgebra
