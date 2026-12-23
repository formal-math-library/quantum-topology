import Canon.Braid.Box
import Canon.Braid.Geometric
import Canon.Knot.Basic
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# The moves of Goussarov and Habiro

The move `M_n` replaces, inside a ball, a Brunnian tangle `B_n` with `n + 2` strands by the
trivial tangle `T_n`. The tangle `B_n` is taken to be the braid of an iterated commutator of the
clasps of neighbouring strands.

## Main definitions

* `Knot.IsGoussarovMove.brunnianWord n`: a word on `n + 2` strands for the tangle `B_n`.
* `Knot.IsGoussarovMove.IsReplacement B T₁ T₂ k₁ k₂`: the knot `k₁` is the knot `k₂` with the part
  `T₂` inside the region `B` replaced by `T₁`.
* `Knot.IsGoussarovMove.InPosition n k₁ k₂`: the knots `k₁` and `k₂` are in position for the move
  `M_n`.
* `Knot.IsGoussarovMove n K₁ K₂`: the move `M_n` takes the knot `K₁` to the knot `K₂`.
-/

open scoped Manifold

namespace Knot

namespace IsGoussarovMove

/-- A word on `n + 2` strands for the Brunnian tangle `B_n`, an iterated commutator of clasps.
The clasp of the strands `i` and `i + 1` is the square of the generator `σ i`. The word for
`n = 0` is the clasp `σ 0 ^ 2` of two strands; the word for `n + 1` is the commutator
`c * a * c⁻¹ * a⁻¹`, where `c` is the word for `n` on the first `n + 2` strands and `a` is the
clasp `σ (n + 1) ^ 2` of the last two strands. So the words are `σ 0 ^ 2`, then
`[σ 0 ^ 2, σ 1 ^ 2]`, then `[[σ 0 ^ 2, σ 1 ^ 2], σ 2 ^ 2]`, and so on. -/
def brunnianWord : (n : ℕ) → List (Fin (n + 2 - 1) × Bool)
  | 0 => [(⟨0, by omega⟩, true), (⟨0, by omega⟩, true)]
  | n + 1 =>
    let c : List (Fin (n + 1 + 2 - 1) × Bool) :=
      (brunnianWord n).map fun a => (⟨a.1.val, by have := a.1.isLt; omega⟩, a.2)
    let a : List (Fin (n + 1 + 2 - 1) × Bool) :=
      [(⟨n + 1, by omega⟩, true), (⟨n + 1, by omega⟩, true)]
    c ++ a ++ FreeGroup.invRev c ++ FreeGroup.invRev a

/-- The knot `k₁` is the knot `k₂` with its part inside the region `B` replaced: `k₁` meets `B`
exactly in the set `T₁`, `k₂` meets `B` exactly in the set `T₂`, and the two knots are at the same
point at every parameter at which one of them is outside `B`. -/
def IsReplacement (B T₁ T₂ : Set (EuclideanSpace ℝ (Fin 3)))
    (k₁ k₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) : Prop :=
  k₁.carrier ∩ B = T₁ ∧ k₂.carrier ∩ B = T₂ ∧
    ∀ t : ℝ, k₁ 0 t ∉ B ∨ k₂ 0 t ∉ B → k₁ 0 t = k₂ 0 t

/-- The knots `k₁` and `k₂` are in position for the move `M_n`: `k₁` meets the box of the
geometric braids on `n + 2` strands exactly in the tangle `B_n`, the geometric braid of the word
`brunnianWord n`, and `k₂` is `k₁` with this tangle replaced by the trivial tangle `T_n`, the
geometric braid of the empty word, `n + 2` vertical segments. -/
def InPosition (n : ℕ)
    (k₁ k₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) : Prop :=
  IsReplacement (Braid.braidBox (n + 2)) (Braid.geometricBraid (brunnianWord n))
    (Braid.geometricBraid ([] : List (Fin (n + 2 - 1) × Bool))) k₁ k₂

end IsGoussarovMove

/-- The move `M_n` of Goussarov and Habiro takes the knot `K₁` to the knot `K₂`: up to isotopy,
`K₁` meets a ball in the Brunnian tangle `B_n` with `n + 2` strands, and `K₂` is `K₁` with this
tangle replaced by the trivial tangle `T_n`. Precisely, there are knots `k₁` and `k₂`, isotopic to
`K₁` and `K₂`, such that `k₁` meets the box of the geometric braids on `n + 2` strands exactly in
`B_n`, `k₂` meets the same box exactly in `T_n`, and `k₁` and `k₂` are at the same point at every
parameter at which one of them is outside the box. Here `B_n` is the geometric braid of the word
`IsGoussarovMove.brunnianWord n`: the clasp of two strands for `n = 0`, the commutator of the two
clasps of three strands for `n = 1`, and in general an iterated commutator of clasps; and `T_n` is
the geometric braid of the empty word, `n + 2` vertical segments.

See more: cdm-vassiliev-book p.418
Convention: the source draws B_n; here B_n is the pure braid of the iterated commutator of the clasps of neighbouring strands, in a standard box to which the isotopy carries the ball of the source; the relation reads from B_n to T_n, and exchanging its two arguments gives the inverse move. -/
def IsGoussarovMove (n : ℕ)
    (K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) : Prop :=
  ∃ k₁ k₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
    k₁.IsotopicB K₁ ∧ k₂.IsotopicB K₂ ∧ IsGoussarovMove.InPosition n k₁ k₂

end Knot
