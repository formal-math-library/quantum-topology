import Canon.RingTheory.Ideal.Elementary
import Canon.Algebra.Algebra.Elementary
import Canon.Algebra.Polynomial.Arithmetic
import Canon.RingTheory.Polynomial.QuotientAlgebra
import Mathlib.LinearAlgebra.Complex.Module

noncomputable section

open Polynomial

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- **The multiplicity `m_x(g)` of `x` as a root of `g`.** For `g ∈ R[X]` and `x ∈ R`, the
largest `m` with `(X − x)^m ∣ g`, which is the unique `m` with `g = (X − x)^m q` and
`q(x) ≠ 0`; by convention `m_x(0) = ∞` (`⊤`). Over the zero ring every polynomial is zero and
`m_x = ∞`. `x` is a root of `g` iff `m_x(g) > 0`.
See more: shoup-computational-intro, §7.2.3, unnumbered (prose following Exercise 7.18).
Catalogue: nt-def-multiplicity-of-a-root-of-a-polynomial. -/
def rootEMultiplicity (x : R) (g : R[X]) : ℕ∞ :=
  emultiplicity (X - C x) g

/-- **Simple root.** `x` is a simple root of `g` if `m_x(g) = 1`.
See more: shoup-computational-intro, §7.2.3, unnumbered (prose following Exercise 7.18).
Catalogue: nt-def-multiplicity-of-a-root-of-a-polynomial. -/
def IsSimpleRoot (g : R[X]) (x : R) : Prop :=
  rootEMultiplicity x g = 1

/-- **Multiple root.** `x` is a multiple root of `g` if `m_x(g) > 1`; with `m_x(0) = ∞`, every
`x` is a multiple root of the zero polynomial.
See more: shoup-computational-intro, §7.2.3, unnumbered (prose following Exercise 7.18).
Catalogue: nt-def-multiplicity-of-a-root-of-a-polynomial. -/
def IsMultipleRoot (g : R[X]) (x : R) : Prop :=
  1 < rootEMultiplicity x g

end Polynomial

namespace Complex

/-- **The complex numbers as the quotient ring `ℝ[X]/(X² + 1)`.** Shoup's definition of `ℂ`:
the root adjunction `AdjoinRoot (X² + 1)` over `ℝ`, as an `ℝ`-algebra. Mathlib's `ℂ` (pairs
of reals) stays the library's complex numbers; `QuotientModel.equivComplex` compares the two.
See more: shoup-computational-intro, Example 7.56.
Catalogue: nt-def-construction-of-the-complex-numbers-as-a-quotient-ring. -/
abbrev QuotientModel : Type := AdjoinRoot (X ^ 2 + 1 : ℝ[X])

namespace QuotientModel

/-- **The imaginary unit `i := [X]_{X²+1}`** of `ℝ[X]/(X² + 1)`.
See more: shoup-computational-intro, Example 7.56.
Catalogue: nt-def-construction-of-the-complex-numbers-as-a-quotient-ring. -/
def I : QuotientModel :=
  AdjoinRoot.root _

/-- **`ℝ[X]/(X² + 1) ≅ ℂ`.** The `ℝ`-algebra isomorphism from Shoup's quotient model to
Mathlib's `ℂ` induced by `g ↦ g(I)`, with inverse `a + b I ↦ a + b [X]`; it sends
`i = [X]` to `Complex.I`.
See more: shoup-computational-intro, Example 7.56.
Catalogue: nt-def-construction-of-the-complex-numbers-as-a-quotient-ring. -/
def equivComplex : QuotientModel ≃ₐ[ℝ] ℂ :=
  AlgEquiv.ofAlgHom
    (AdjoinRoot.liftAlgHom _ (Algebra.ofId ℝ ℂ) Complex.I (by simp))
    (Complex.liftAux (AdjoinRoot.root _) (by
      have h := AdjoinRoot.eval₂_root (X ^ 2 + 1 : ℝ[X])
      simp only [eval₂_add, eval₂_X_pow, eval₂_one] at h
      rw [← sq]
      exact eq_neg_of_add_eq_zero_left h))
    (Complex.algHom_ext (by simp))
    (AdjoinRoot.algHom_ext (by simp))

/-- **Complex conjugation** on `ℂ = ℝ[X]/(X² + 1)`: the ring automorphism induced, through
the first isomorphism theorem, by the evaluation `g ↦ g(−i)` (which kills `X² + 1`); it
sends `a + bi` to `a − bi` and is its own inverse. It is `ℝ`-linear, so it is recorded as an
`ℝ`-algebra automorphism; `conj.toRingEquiv` is the ring automorphism of the source.
See more: shoup-computational-intro, Example 7.57.
Catalogue: nt-def-complex-conjugation-2. -/
def conj : QuotientModel ≃ₐ[ℝ] QuotientModel :=
  have h : (X ^ 2 + 1 : ℝ[X]).eval₂ (Algebra.ofId ℝ QuotientModel)
      (-AdjoinRoot.root (X ^ 2 + 1 : ℝ[X])) = 0 := by
    have h0 := AdjoinRoot.eval₂_root (X ^ 2 + 1 : ℝ[X])
    simp only [eval₂_add, eval₂_X_pow, eval₂_one] at h0 ⊢
    rwa [neg_sq]
  AlgEquiv.ofAlgHom (AdjoinRoot.liftAlgHom _ (Algebra.ofId ℝ _) _ h)
    (AdjoinRoot.liftAlgHom _ (Algebra.ofId ℝ _) _ h)
    (AdjoinRoot.algHom_ext (by simp)) (AdjoinRoot.algHom_ext (by simp))

end QuotientModel

end Complex
