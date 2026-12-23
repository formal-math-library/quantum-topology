import Mathlib.Combinatorics.Young.YoungDiagram

/-!
# Wenzl's `(k, ℓ)`-diagrams

The Young diagrams that label the simple modules of the Hecke algebras at a primitive `ℓ`-th root
of unity reduced by the Markov trace of parameter `k`.

## Main definition

* `YoungDiagram.IsWenzlDiagram k ℓ μ`: the diagram `μ` has at most `k` rows, and the first of
  these rows exceeds the `k`-th by at most `ℓ - k`.
-/

namespace YoungDiagram

/-- A Young diagram `μ` is a `(k, ℓ)`-diagram when it has at most `k` nonempty rows and
`μ₁ - μ_k ≤ ℓ - k`, where `μ_k = 0` if `μ` has fewer than `k` rows.

Convention: rows are numbered from `0`, so `μ_k` is `μ.rowLen (k - 1)`; `μ₁ - μ_k ≤ ℓ - k` is written `μ₁ + k ≤ μ_k + ℓ`, with no truncated subtraction; the intended range is `1 ≤ k ≤ ℓ`.

See more: andersen-ueno-rt-from-cft p.16; entries p.12943 -/
def IsWenzlDiagram (k ℓ : ℕ) (μ : YoungDiagram) : Prop :=
  μ.colLen 0 ≤ k ∧ μ.rowLen 0 + k ≤ μ.rowLen (k - 1) + ℓ

end YoungDiagram
