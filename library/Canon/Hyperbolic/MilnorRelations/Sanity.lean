import Canon.Hyperbolic.MilnorRelations
import Canon.Lemmas.Hyperbolic.Lobachevsky
import Mathlib.Tactic.Module

/-!
# Tests for Milnor's conjecture on the relations between the values of the Lobachevsky function

The evaluation map is computed on the symbols `[q]`; the formal relations are true relations
between the values of the Lobachevsky function, so that the conjecture says that their span is
the whole kernel of the evaluation; the symbols `[0]` and `[1/2]` and the combination
`[1/6] - (3/2) [1/3]` lie in this span, and the symbol `[1/3]` does not lie in it, because
`Λ(π/3)` is not zero.
-/

namespace Hyperbolic.MilnorRelationsSanity

open Real Hyperbolic Finsupp

/-! ### The evaluation -/

/-- The evaluation sends the symbol `[q]` with the coefficient `c` to `c Λ(πq)`. -/
theorem eval_single (q c : ℚ) :
    MilnorConjectureA.eval (single q c) = c * lobachevsky (π * q) := by
  simp [MilnorConjectureA.eval, Rat.smul_def]

/-- The evaluation of `x = ∑ x_q [q]` is the real number `∑ x_q Λ(πq)`. -/
theorem eval_apply (x : ℚ →₀ ℚ) :
    MilnorConjectureA.eval x = x.sum fun q c => (c : ℝ) * lobachevsky (π * q) := by
  simp [MilnorConjectureA.eval, linearCombination_apply, Rat.smul_def]

/-- `Λ(π/3)` is positive. -/
theorem lobachevsky_pi_div_three_pos : 0 < lobachevsky (π / 3) :=
  lt_trans (by norm_num) lobachevsky_pi_div_three_bounds.1

/-- The symbol `[1/2]` evaluates to `Λ(π/2) = 0`. -/
theorem eval_single_half : MilnorConjectureA.eval (single (1 / 2) 1) = 0 := by
  rw [eval_single, Rat.cast_one, one_mul]
  have h : π * ((1 / 2 : ℚ) : ℝ) = π / 2 := by
    push_cast
    ring
  rw [h, lobachevsky_pi_div_two]

/-- The symbol `[1/3]` evaluates to `Λ(π/3)`, which is not zero. -/
theorem eval_single_third_ne_zero : MilnorConjectureA.eval (single (1 / 3) 1) ≠ 0 := by
  rw [eval_single, Rat.cast_one, one_mul]
  have h : π * ((1 / 3 : ℚ) : ℝ) = π / 3 := by
    push_cast
    ring
  rw [h]
  exact lobachevsky_pi_div_three_pos.ne'

/-! ### The formal relations are relations -/

/-- Every formal relation evaluates to zero: the Lobachevsky function has period `π`, it is
odd, and it satisfies the multiplication formula for every integer `n ≠ 0`. -/
theorem relations_subset_ker :
    MilnorConjectureA.relations ⊆ LinearMap.ker MilnorConjectureA.eval := by
  rintro x ((⟨q, rfl⟩ | ⟨q, rfl⟩) | ⟨n, q, hn, rfl⟩)
  · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, eval_single]
    push_cast
    rw [mul_add, mul_one, lobachevsky_add_pi, sub_self]
  · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_add, eval_single]
    push_cast
    rw [mul_neg, lobachevsky_neg, one_mul, one_mul, neg_add_cancel]
  · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, map_sum, eval_single,
      Rat.smul_def]
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · have h1 : π * ((m : ℝ) * (q : ℝ)) = m * (π * q) := by ring
      have h2 : ∀ j : ℕ, π * ((q : ℝ) + j / m) = π * q + j * π / m := fun j => by ring
      simp only [Int.natAbs_natCast]
      push_cast
      simp only [h1, h2, one_mul]
      rw [lobachevsky_nat_mul, sub_self]
    · have h1 : π * (-(m : ℝ) * (q : ℝ)) = m * (-(π * q)) := by ring
      have h2 : ∀ j : ℕ, π * ((q : ℝ) + j / -(m : ℝ)) = -(-(π * q) + j * π / m) :=
        fun j => by ring
      simp only [Int.natAbs_neg, Int.natAbs_natCast]
      push_cast
      simp only [h1, h2, lobachevsky_neg, Finset.sum_neg_distrib, one_mul]
      rw [lobachevsky_nat_mul]
      ring

/-- The span of the formal relations lies in the kernel of the evaluation. -/
theorem span_relations_le_ker :
    Submodule.span ℚ MilnorConjectureA.relations ≤ LinearMap.ker MilnorConjectureA.eval :=
  Submodule.span_le.2 relations_subset_ker

/-! ### The conjecture -/

/-- The conjecture, the case `N = 0`, says what the source says: if a formal combination
`x = ∑ x_q [q]` with rational coefficients is such that `∑ x_q Λ(πq) = 0`, then it lies in the span
of the formal relations. -/
theorem milnorConjectureA_zero_iff :
    MilnorConjectureA 0 ↔ ∀ x : ℚ →₀ ℚ, (x.sum fun q c => (c : ℝ) * lobachevsky (π * q)) = 0 →
      x ∈ Submodule.span ℚ MilnorConjectureA.relations := by
  simp [MilnorConjectureA, eval_apply]

/-- The conjecture holds exactly when its case for the denominator `N` holds for every `N ≥ 1`: the
rational numbers of a formal combination have a common denominator. -/
theorem milnorConjectureA_zero_iff_forall :
    MilnorConjectureA 0 ↔ ∀ N : ℕ, 0 < N → MilnorConjectureA N := by
  refine ⟨fun h N _ x _ => h x fun _ _ => dvd_zero _, fun h x _ => ?_⟩
  exact h (∏ q ∈ x.support, q.den) (Finset.prod_pos fun q _ => q.pos) x
    fun q hq => Finset.dvd_prod_of_mem _ hq

/-- The conjecture says that the span of the formal relations is the whole kernel of the
evaluation: the other inclusion always holds. -/
theorem milnorConjectureA_iff_ker_eq :
    MilnorConjectureA 0 ↔
      LinearMap.ker MilnorConjectureA.eval = Submodule.span ℚ MilnorConjectureA.relations :=
  ⟨fun h => le_antisymm (fun x hx => h x (fun _ _ => dvd_zero _) hx) span_relations_le_ker,
    fun h _ _ hx => h.le hx⟩

/-! ### Members of the span of the formal relations -/

/-- The symbol `[0]` is in the span of the formal relations, by oddness. -/
theorem single_zero_mem_span :
    single 0 1 ∈ Submodule.span ℚ MilnorConjectureA.relations := by
  have h : single (-0 : ℚ) (1 : ℚ) + single 0 1 ∈
      Submodule.span ℚ MilnorConjectureA.relations :=
    Submodule.subset_span (Or.inl (Or.inr ⟨0, rfl⟩))
  have h2 := Submodule.smul_mem _ (1 / 2 : ℚ) h
  convert h2 using 1
  rw [neg_zero, ← single_add, smul_single]
  norm_num

/-- The symbol `[1/2]` is in the span of the formal relations, by oddness and periodicity. -/
theorem single_half_mem_span :
    single (1 / 2) 1 ∈ Submodule.span ℚ MilnorConjectureA.relations := by
  have h1 : single (-(1 / 2) + 1 : ℚ) (1 : ℚ) - single (-(1 / 2)) 1 ∈
      Submodule.span ℚ MilnorConjectureA.relations :=
    Submodule.subset_span (Or.inl (Or.inl ⟨-(1 / 2), rfl⟩))
  have h2 : single (-(1 / 2) : ℚ) (1 : ℚ) + single (1 / 2) 1 ∈
      Submodule.span ℚ MilnorConjectureA.relations :=
    Submodule.subset_span (Or.inl (Or.inr ⟨1 / 2, rfl⟩))
  have h3 := Submodule.smul_mem _ (1 / 2 : ℚ) (Submodule.add_mem _ h1 h2)
  convert h3 using 1
  have e : (-(1 / 2) + 1 : ℚ) = 1 / 2 := by norm_num
  rw [e]
  module

/-- The combination `[1/6] - (3/2) [1/3]` is in the span of the formal relations: it follows
from the multiplication formula for `n = 2` with oddness and periodicity, and it stands for the
identity `Λ(π/6) = (3/2) Λ(π/3)`. -/
theorem single_sixth_sub_mem_span :
    single (1 / 6) 1 - (3 / 2 : ℚ) • single (1 / 3) 1 ∈
      Submodule.span ℚ MilnorConjectureA.relations := by
  have h1 : single (((2 : ℤ) : ℚ) * (1 / 6)) (1 : ℚ) -
      ((2 : ℤ) : ℚ) • ∑ j ∈ Finset.range (2 : ℤ).natAbs,
        single (1 / 6 + (j : ℚ) / ((2 : ℤ) : ℚ)) (1 : ℚ) ∈
      Submodule.span ℚ MilnorConjectureA.relations :=
    Submodule.subset_span (Or.inr ⟨2, 1 / 6, by norm_num, rfl⟩)
  have h2 : single (-(1 / 3) + 1 : ℚ) (1 : ℚ) - single (-(1 / 3)) 1 ∈
      Submodule.span ℚ MilnorConjectureA.relations :=
    Submodule.subset_span (Or.inl (Or.inl ⟨-(1 / 3), rfl⟩))
  have h3 : single (-(1 / 3) : ℚ) (1 : ℚ) + single (1 / 3) 1 ∈
      Submodule.span ℚ MilnorConjectureA.relations :=
    Submodule.subset_span (Or.inl (Or.inr ⟨1 / 3, rfl⟩))
  have h4 := Submodule.sub_mem _ (Submodule.smul_mem _ (-(1 / 2) : ℚ) h1)
    (Submodule.add_mem _ h2 h3)
  convert h4 using 1
  have e1 : (((2 : ℤ) : ℚ) * (1 / 6)) = 1 / 3 := by norm_num
  have e2 : (-(1 / 3) + 1 : ℚ) = 2 / 3 := by norm_num
  have e3 : (1 / 6 + ((1 : ℕ) : ℚ) / ((2 : ℤ) : ℚ) : ℚ) = 2 / 3 := by norm_num
  have e4 : (1 / 6 + ((0 : ℕ) : ℚ) / ((2 : ℤ) : ℚ) : ℚ) = 1 / 6 := by norm_num
  have e5 : (2 : ℤ).natAbs = 2 := rfl
  rw [e5, Finset.sum_range_succ, Finset.sum_range_one, e1, e2, e3, e4]
  push_cast
  module

/-- The symbol `[1/3]` is not in the span of the formal relations, because `Λ(π/3)` is not
zero: the formal relations do not span all formal combinations. -/
theorem single_third_notMem_span :
    single (1 / 3) 1 ∉ Submodule.span ℚ MilnorConjectureA.relations := fun h =>
  eval_single_third_ne_zero (span_relations_le_ker h)

/-- By the conjecture a symbol `[q]` with `Λ(πq) = 0` lies in the span of the formal
relations, as `[0]` and `[1/2]` do. -/
theorem single_mem_span_of_milnorConjectureA (h : MilnorConjectureA 0) {q : ℚ}
    (hq : lobachevsky (π * q) = 0) :
    single q 1 ∈ Submodule.span ℚ MilnorConjectureA.relations :=
  h _ (fun _ _ => dvd_zero _) (by rw [eval_single, hq, mul_zero])

end Hyperbolic.MilnorRelationsSanity
