/-
The normalization scalars `k(a)` of a label set: square roots of the quantum dimensions divided
by the total quantum order.
-/
import Mathlib.Analysis.Complex.Basic

/-!
# Normalization scalars

Let `L` be a label set, with the quantum dimension `dim_q(a)` of every label `a`, and let `X` be
the total quantum order.  The normalization scalars are nonzero complex numbers `k(a)`, one for
each label, with `k(a) ^ 2 = dim_q(a) / X`.  Each `k(a)` is one of two square roots, and the
choice is made for every label on its own; the structure below records one such choice.

## Main definitions

* `NormalizationScalars qdim X`: a choice of normalization scalars `k(a)` for the quantum
  dimensions `qdim` and the total quantum order `X`.
-/

/-- A choice of normalization scalars for a label set `L` with the quantum dimensions
`qdim a = dim_q(a)` of its labels and the total quantum order `X`: for every label `a` a nonzero
complex number `k(a)` whose square is `s(a) = dim_q(a) / X`.  Each `k(a)` is one of the two square
roots of `s(a)`, chosen for each label separately.

See more: standard textbooks
Convention: the label set is any type, as its involution and its trivial label play no part in the choice; `X` and the quantum dimensions are any complex numbers, and a choice exists exactly when no `dim_q(a) / X` vanishes, as the source assumes. -/
structure NormalizationScalars {L : Type*} (qdim : L → ℂ) (X : ℂ) where
  /-- The scalar `k(a)` chosen for the label `a`. -/
  k : L → ℂˣ
  /-- The square of `k(a)` is `dim_q(a) / X`. -/
  k_sq : ∀ a, (k a : ℂ) ^ 2 = qdim a / X
