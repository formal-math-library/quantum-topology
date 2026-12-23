import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Topology.Algebra.InfiniteSum.Defs

section AbsoluteConvergence

variable {ι E : Type*} [SeminormedAddCommGroup E]

/-- A series `Σ f i` with terms in a seminormed additive commutative group is *absolutely
convergent* (absolutely summable) if the series of norms `Σ ‖f i‖` converges, that is, the family
`fun i => ‖f i‖` of non-negative reals is summable. For real terms the norm is the absolute value
and this is the source's condition that `Σ |x_i|` converges (a series of non-negative reals
converges if and only if it is summable). The definition asserts nothing about the convergence of
`Σ f i` itself, which follows in a complete space.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, Appendix, A6,
unnumbered (p. 564).
Catalogue: nt-def-absolute-convergence. -/
def AbsolutelySummable (f : ι → E) : Prop :=
  Summable fun i => ‖f i‖

/-- A series is absolutely convergent if and only if the family of norms of its terms is summable:
the form in which Mathlib's lemmas take the hypothesis.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, Appendix, A6,
unnumbered (p. 564).
Catalogue: nt-def-absolute-convergence. -/
@[simp] theorem absolutelySummable_iff {f : ι → E} :
    AbsolutelySummable f ↔ Summable fun i => ‖f i‖ :=
  Iff.rfl

/-- For a series of real numbers, absolute convergence is the summability of the absolute values
of the terms, the source's `Σ |x_i|` (the norm on `ℝ` is the absolute value, `Real.norm_eq_abs`).

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, Appendix, A6,
unnumbered (p. 564).
Catalogue: nt-def-absolute-convergence. -/
theorem absolutelySummable_iff_summable_abs {f : ι → ℝ} :
    AbsolutelySummable f ↔ Summable fun i => |f i| :=
  Iff.rfl

end AbsoluteConvergence
