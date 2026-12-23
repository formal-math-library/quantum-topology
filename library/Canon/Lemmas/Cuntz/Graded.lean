import Canon.Lemmas.Cuntz.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Data.Complex.Basic

/-!
# Weights for a Cuntz family: graded pieces, cuts and the KMS functional (definitions)

A weight `w : ι → ℕ` on the alphabet gives every word the sum of the weights of its letters and
every element `v_μ (v_ν)⋆` the degree `weight w μ - weight w ν`. This file holds the definitions
that the later files share; they are made for any family `v : ι → B` in a complex star-algebra,
and `Cuntz.Alg.graded` is the case of the generators of the Cuntz algebra.

## Main definitions

* `Cuntz.weight w μ`: the weight of a word.
* `Cuntz.graded v w k`: the span of the elements `v_μ (v_ν)⋆` of degree `k`.
* `Cuntz.cut w m`: the words of weight at least `m` all of whose proper prefixes have weight less
  than `m`; a finite maximal set of pairwise incomparable words when all weights are positive.
* `Cuntz.level v w a b m`: the span of the elements `v_μ (v_ν)⋆` of degree `a - b` with `μ` in the
  cut at `m + a` and `ν` in the cut at `m + b`; finite-dimensional pieces that exhaust
  `Cuntz.graded v w (a - b)`.
* `Cuntz.Alg.kms w q`: the linear functional on the Cuntz algebra with
  `s_μ s_ν⋆ ↦ δ_{μν} q ^ weight w μ`, which exists when `∑ i, q ^ w i = 1`.
-/

namespace Cuntz

universe u

variable {ι : Type u}

/-- The weight of a word: the sum of the weights of its letters. -/
def weight (w : ι → ℕ) (μ : List ι) : ℕ := (μ.map w).sum

/-- The empty word has weight zero. -/
@[simp]
theorem weight_nil (w : ι → ℕ) : weight w [] = 0 := rfl

/-- The weight of `i :: μ` is `w i` plus the weight of `μ`. -/
@[simp]
theorem weight_cons (w : ι → ℕ) (i : ι) (μ : List ι) : weight w (i :: μ) = w i + weight w μ := by
  simp [weight]

/-- The weight of a concatenation of words is the sum of their weights. -/
theorem weight_append (w : ι → ℕ) (μ ν : List ι) :
    weight w (μ ++ ν) = weight w μ + weight w ν := by
  simp [weight]

/-- The cut at weight `m`: the words of weight at least `m` all of whose proper prefixes have
weight less than `m`. -/
def cut (w : ι → ℕ) (m : ℕ) : Set (List ι) :=
  {μ | m ≤ weight w μ ∧ ∀ ν, ν <+: μ → ν ≠ μ → weight w ν < m}

section Family

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B]

/-- The part of degree `k` for the family `v` and the weight `w`: the span of the elements
`v_μ (v_ν)⋆` with `weight w μ - weight w ν = k`. -/
def graded (v : ι → B) (w : ι → ℕ) (k : ℤ) : Submodule ℂ B :=
  Submodule.span ℂ (wordUnit v '' {p : List ι × List ι | (weight w p.1 : ℤ) - weight w p.2 = k})

/-- The span of the elements `v_μ (v_ν)⋆` of degree `a - b` with `μ` in the cut at `m + a` and `ν`
in the cut at `m + b`. -/
def level (v : ι → B) (w : ι → ℕ) (a b m : ℕ) : Submodule ℂ B :=
  Submodule.span ℂ (wordUnit v '' {p : List ι × List ι | p.1 ∈ cut w (m + a) ∧
    p.2 ∈ cut w (m + b) ∧ (weight w p.1 : ℤ) - weight w p.2 = (a : ℤ) - b})

end Family

/-- The part of degree `k` of the Cuntz algebra for the weight `w`. -/
noncomputable abbrev Alg.graded (w : ι → ℕ) (k : ℤ) : Submodule ℂ (Alg ι) :=
  Cuntz.graded Alg.s w k

open Classical in
/-- The linear functional on the Cuntz algebra with the values `δ_{μν} q ^ weight w μ` on the normal
forms `s_μ s_ν⋆`. It exists when `∑ i, q ^ w i = 1`; otherwise the value is zero. -/
noncomputable def Alg.kms (w : ι → ℕ) (q : ℝ) : Alg ι →ₗ[ℂ] ℂ :=
  if h : ∃ F : Alg ι →ₗ[ℂ] ℂ, ∀ p : List ι × List ι,
      F (Alg.nf p) = if p.1 = p.2 then (q : ℂ) ^ weight w p.1 else 0 then h.choose else 0

end Cuntz
