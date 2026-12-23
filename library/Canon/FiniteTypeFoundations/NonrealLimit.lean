/-
Limits at a flattening from flattenings of non-real shape.
-/
import Canon.RingTheory.KTheory.FlattenedBloch
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Limits from flattenings of non-real shape

The flattenings `(z; p, q)` form a cover of `ℂ ∖ {0, 1}` in which nearness is nearness of the two
log-parameters. A function on it has a limit at a flattening from those of non-real shape, which is
how a formula given off the real line extends to real shapes.

## Main definitions

* `FiniteTypeFoundations.IsLimitFromNonreal f F L`: `L` is the limit of `f` at `F` from flattenings
  of non-real shape.
-/

noncomputable section

open Filter
open scoped Topology

namespace FiniteTypeFoundations

/-- The point `L` is the limit of the function `f` of flattenings at `F` from the flattenings of
non-real shape: such flattenings occur with the pair `(w₀, w₁)` of log-parameters arbitrarily near
that of `F`, and `f` tends to `L` as the pair of one of them tends to that of `F`.

See more: standard textbooks
Convention: the limit within the set of non-real shapes, in the cover topologised by its two log-parameters; it may be taken at any flattening. -/
def IsLimitFromNonreal {X : Type*} [TopologicalSpace X] (f : FlattenedBloch.Flattening → X)
    (F : FlattenedBloch.Flattening) (L : X) : Prop :=
  ((𝓝 (F.logParam 0, F.logParam 1)).comap
      fun G : FlattenedBloch.Flattening => (G.logParam 0, G.logParam 1)) ⊓
    𝓟 {G | G.z.1.im ≠ 0} ≠ ⊥ ∧
  Tendsto f
    (((𝓝 (F.logParam 0, F.logParam 1)).comap
        fun G : FlattenedBloch.Flattening => (G.logParam 0, G.logParam 1)) ⊓
      𝓟 {G | G.z.1.im ≠ 0})
    (𝓝 L)

end FiniteTypeFoundations

end
