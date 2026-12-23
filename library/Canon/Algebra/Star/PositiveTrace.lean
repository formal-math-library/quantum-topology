import Mathlib.Analysis.Complex.Order

open scoped ComplexOrder ComplexConjugate

namespace LinearMap

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- A linear functional `l : A → ℂ` on a `*`-algebra `A` over `ℂ` is a *positive trace* if it is
a trace (`l (a * b) = l (b * a)`), is Hermitian (`l (star a) = conj (l a)`), and is positive
definite (`0 < l (a * star a)` for every `a ≠ 0`, the inequality taken in `ℂ`'s star order, so
`l (a * star a)` is a positive real number).

`IsPositiveTrace` takes no `StarModule ℂ A`; the fields force it (`starModule_of_fields`). The
binder `[StarModule ℂ A]` of the `variable` line is not a parameter of the structure, so the
structure is wider than the printed `*`-algebra: anti-linearity of `star` is not assumed, and it
follows from the existence of a positive trace.

The conjugation in the Hermitian condition and the hypothesis `a ≠ 0` are as in DGNO, p. 99.

See more: Etingof–Gelaki–Nikshych–Ostrik, *Tensor categories*, Definition 3.7.1.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, *On braided fusion categories I*, §F.1, unnumbered.
Catalogue: qt-def-positive-trace. -/
structure IsPositiveTrace (l : A →ₗ[ℂ] ℂ) : Prop where
  /-- The trace property `l (a b) = l (b a)`. -/
  map_mul_comm : ∀ a b : A, l (a * b) = l (b * a)
  /-- The Hermitian property `l (a*) = conj (l a)`. -/
  map_star : ∀ a : A, l (star a) = conj (l a)
  /-- Positive definiteness: `l (a a*)` is a positive real number for every nonzero `a`. -/
  pos : ∀ a : A, a ≠ 0 → 0 < l (a * star a)

end LinearMap
