/-
Link homotopy.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Link homotopy

Two links are link-homotopic when one can be deformed to the other while different components
stay disjoint; a component may pass through itself.

## Main definition

* `Knot.LinkHomotopic γ γ'`: the relation, for families of closed curves in a space.
-/

namespace Knot

/-- Two ordered families `γ`, `γ'` of `m` closed curves in a space `M`, each a map `ℝ → M` of
period `2π`, are *link-homotopic* if there is a continuous family of maps of `m` circles into `M`
that starts at `γ`, ends at `γ'`, and at every time takes different circles to disjoint sets.  A
circle may meet itself at any time.  Components keep their numbers, and they keep their
directions up to homotopy since the parameters of the circles are carried along.

See more: meilhan-linking-number-milnor p.3
Convention: components are numbered; the relation is by continuous homotopies with disjoint components, Milnor's original form of the source's isotopies and self-crossing changes; the ends keep their parametrizations, an orientation-preserving change of parameter being itself such a homotopy; `M` is any space. -/
def LinkHomotopic {M : Type*} [TopologicalSpace M] {m : ℕ} (γ γ' : Fin m → ℝ → M) : Prop :=
  ∃ F : Fin m → ℝ × ℝ → M, (∀ i, Continuous (F i)) ∧
    (∀ i u t, F i (u, t + 2 * Real.pi) = F i (u, t)) ∧
    (∀ i t, F i (0, t) = γ i t) ∧ (∀ i t, F i (1, t) = γ' i t) ∧
    ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i j, i ≠ j → ∀ s t, F i (u, s) ≠ F j (u, t)

end Knot
