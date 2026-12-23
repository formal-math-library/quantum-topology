import Canon.Cluster.RationalFeed
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Int.Cast.Field
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Feed cluster transformations

A feed `(I, ε, d)` of Fock and Goncharov is mutated in the direction of an index `k`: the index
set and the multipliers are kept and the exchange matrix changes by the mutation rule. A
relabelling of feeds is a bijection of the index sets that carries one exchange matrix and one
family of multipliers to the other. A feed cluster transformation is a finite sequence of
elementary mutations and relabellings.

## Main definitions

* `Cluster.RationalFeed.ClusterTransformation f f'`: the feed cluster transformations from the
  feed `f` to the feed `f'`.
* `Cluster.RationalFeed.ClusterTransformation.mutation f k`: the elementary mutation of the feed
  `f` in the direction `k`, a step of a feed cluster transformation.
* `Cluster.RationalFeed.ClusterTransformation.IsRelabelling σ f f'`: the bijection `σ` is a
  relabelling of the feed `f` to the feed `f'`, the other kind of step.
-/

namespace Cluster.RationalFeed

universe u

namespace ClusterTransformation

/-- For integers `a` and `b` the integer `|a| * b + a * |b|` is even. -/
theorem two_dvd_abs_mul_add (a b : ℤ) : 2 ∣ |a| * b + a * |b| := by
  rcases abs_cases a with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rcases abs_cases b with ⟨hb, _⟩ | ⟨hb, _⟩ <;>
    rw [ha, hb]
  · exact ⟨a * b, by ring⟩
  · exact ⟨0, by ring⟩
  · exact ⟨0, by ring⟩
  · exact ⟨-(a * b), by ring⟩

variable {I : Type*}

open Classical in
/-- The exchange matrix `ε'` of the elementary mutation in the direction `k` of an integer
matrix `ε`: `ε' i j = -ε i j` if `i = k` or `j = k`, and
`ε' i j = ε i j + (|ε i k| * ε k j + ε i k * |ε k j|) / 2` otherwise. The division is exact. -/
noncomputable def mutationMatrix (ε : Matrix I I ℤ) (k : I) : Matrix I I ℤ :=
  Matrix.of fun i j =>
    if i = k ∨ j = k then -ε i j else ε i j + (|ε i k| * ε k j + ε i k * |ε k j|) / 2

variable [Finite I]

/-- With the denominators cleared, the multipliers of a feed make its exchange matrix
skew-symmetric: `d i * ε i j = -(d j * ε j i)`. -/
theorem d_mul_ε_eq_neg (f : RationalFeed I) (i j : I) :
    f.d i * (f.ε i j : ℚ) = -(f.d j * (f.ε j i : ℚ)) := by
  have hi := (f.d_pos i).ne'
  have hj := (f.d_pos j).ne'
  have h := f.skew i j
  field_simp at h
  linear_combination h

/-- With the denominators cleared, `d i * |ε i j| = d j * |ε j i|` in a feed. -/
theorem d_mul_abs_ε (f : RationalFeed I) (i j : I) :
    f.d i * |(f.ε i j : ℚ)| = f.d j * |(f.ε j i : ℚ)| := by
  have h := congrArg abs (d_mul_ε_eq_neg f i j)
  rwa [abs_mul, abs_neg, abs_mul, abs_of_pos (f.d_pos i), abs_of_pos (f.d_pos j)] at h

/-- The mutated exchange matrix of a feed, divided by the multipliers, is skew-symmetric. -/
theorem mutationMatrix_skew (f : RationalFeed I) (k i j : I) :
    (mutationMatrix f.ε k i j : ℚ) / f.d j = -((mutationMatrix f.ε k j i : ℚ) / f.d i) := by
  have hi := (f.d_pos i).ne'
  have hj := (f.d_pos j).ne'
  have h := d_mul_ε_eq_neg f i j
  simp only [mutationMatrix, Matrix.of_apply]
  by_cases hc : i = k ∨ j = k
  · rw [if_pos hc, if_pos (Or.symm hc), Int.cast_neg, Int.cast_neg]
    field_simp
    linear_combination -h
  · rw [if_neg hc, if_neg fun hc' => hc (Or.symm hc'), Int.cast_add, Int.cast_add,
      Int.cast_div (two_dvd_abs_mul_add _ _) (by norm_num),
      Int.cast_div (two_dvd_abs_mul_add _ _) (by norm_num)]
    push_cast
    have h1 := d_mul_abs_ε f i k
    have h2 := d_mul_ε_eq_neg f k j
    have h3 := d_mul_abs_ε f k j
    have h4 := d_mul_ε_eq_neg f i k
    field_simp
    linear_combination 2 * h + (f.ε k j : ℚ) * h1 + |(f.ε k j : ℚ)| * h4 +
      |(f.ε k i : ℚ)| * h2 - (f.ε k i : ℚ) * h3

/-- The elementary mutation `μ_k` of a feed `(I, ε, d)` in the direction `k`: the feed
`(I, ε', d)` with the same index set and the same multipliers, where `ε' i j = -ε i j` if
`i = k` or `j = k`, and `ε' i j = ε i j + (|ε i k| * ε k j + ε i k * |ε k j|) / 2` for every
other pair `(i, j)`. -/
noncomputable def mutation (f : RationalFeed I) (k : I) : RationalFeed I where
  ε := mutationMatrix f.ε k
  d := f.d
  d_pos := f.d_pos
  skew := mutationMatrix_skew f k

/-- The bijection `σ : I → I'` is a relabelling of the feed `(I, ε, d)` to the feed
`(I', ε', d')`: `ε' (σ i) (σ j) = ε i j` and `d' (σ i) = d i` for all `i` and `j` in `I`. -/
def IsRelabelling {I' : Type*} [Finite I'] (σ : I ≃ I') (f : RationalFeed I)
    (f' : RationalFeed I') : Prop :=
  (∀ i j, f'.ε (σ i) (σ j) = f.ε i j) ∧ ∀ i, f'.d (σ i) = f.d i

end ClusterTransformation

/-- The feed cluster transformations `c : f → f'` from a feed `f` to a feed `f'`: the finite
sequences of steps that begin at `f` and end at `f'`, every step being an elementary mutation
or a relabelling. The elementary mutation in the direction `k` leads from a feed `(I, ε, d)` to
the feed `(I, ε', d)`, where `ε' i j = -ε i j` if `i = k` or `j = k` and
`ε' i j = ε i j + (|ε i k| * ε k j + ε i k * |ε k j|) / 2` otherwise; a relabelling leads from
`(I, ε, d)` to `(I', ε', d')` along a bijection `σ : I → I'` with `ε' (σ i) (σ j) = ε i j` and
`d' (σ i) = d i`. A sequence is the empty sequence at `f`, or a sequence from `f` to a feed `g`
followed by the elementary mutation of `g` in a direction `k`, or a sequence from `f` to a feed
`g` followed by a relabelling of `g` to a feed `g'`.

See more: fock-goncharov-quantum-dilogarithm p.4
See more: fock-goncharov-quantum-dilogarithm p.12
See more: fock-goncharov-quantum-dilogarithm p.13
Convention: the feeds are those of `Cluster.RationalFeed`, whose condition that `ε i j / d j` is skew-symmetric says that `d i * ε i j` is; the index sets of the feeds of a sequence are finite types in one universe; a relabelling step records its bijection. -/
inductive ClusterTransformation {I : Type u} [Finite I] (f : RationalFeed I) :
    {I' : Type u} → [Finite I'] → RationalFeed I' → Type (u + 1)
  /-- The empty sequence of steps at the feed `f`. -/
  | nil : ClusterTransformation f f
  /-- A sequence of steps followed by the elementary mutation in the direction `k`. -/
  | mutate {J : Type u} [Finite J] {g : RationalFeed J} (c : ClusterTransformation f g)
      (k : J) : ClusterTransformation f (ClusterTransformation.mutation g k)
  /-- A sequence of steps followed by a relabelling. -/
  | relabel {J J' : Type u} [Finite J] [Finite J'] {g : RationalFeed J}
      {g' : RationalFeed J'} (c : ClusterTransformation f g) (σ : J ≃ J')
      (h : ClusterTransformation.IsRelabelling σ g g') : ClusterTransformation f g'

end Cluster.RationalFeed
