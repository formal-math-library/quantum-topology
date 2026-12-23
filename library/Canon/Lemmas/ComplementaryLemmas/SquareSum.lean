/-
The sum of the squares of the values of a complex function.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Sets.Opens

/-!
# Sums of squares

The squares of the absolute values of a complex function have a sum, which may be infinite.  On a
discrete space this is the energy of a function for the counting measure.

## Main definitions

* `ComplementaryLemmas.squareSum`: the sum.
-/

noncomputable section

open TopologicalSpace
open scoped ENNReal

namespace ComplementaryLemmas

variable {α β : Type*}

/-- The sum of the squares of the absolute values of a function. -/
def squareSum (f : α → ℂ) : ℝ≥0∞ := ∑' x, (‖f x‖₊ : ℝ≥0∞) ^ 2

theorem squareSum_eq_zero {f : α → ℂ} : squareSum f = 0 ↔ f = 0 := by
  simp [squareSum, funext_iff]

theorem squareSum_lt_top [Finite α] (f : α → ℂ) : squareSum f < ⊤ := by
  have := Fintype.ofFinite α
  rw [squareSum, tsum_fintype]
  exact ENNReal.sum_lt_top.2 fun x _ => ENNReal.pow_lt_top ENNReal.coe_lt_top

theorem squareSum_add_le (f g : α → ℂ) :
    squareSum (f + g) ≤ 2 * (squareSum f + squareSum g) := by
  rw [squareSum, squareSum, squareSum, ← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  have h (a b : ℂ) : (‖a + b‖₊ : NNReal) ^ 2 ≤ 2 * (‖a‖₊ ^ 2 + ‖b‖₊ ^ 2) :=
    (pow_le_pow_left₀ (by simp) (nnnorm_add_le a b) 2).trans add_sq_le
  exact_mod_cast h (f x) (g x)

theorem squareSum_smul (c : ℂ) (f : α → ℂ) :
    squareSum (c • f) = (‖c‖₊ : ℝ≥0∞) ^ 2 * squareSum f := by
  rw [squareSum, squareSum, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun x => by simp [mul_pow]

theorem squareSum_comp_le {g : β → α} (hg : Function.Injective g) (f : α → ℂ) :
    squareSum (f ∘ g) ≤ squareSum f :=
  ENNReal.tsum_comp_le_tsum_of_injective hg fun x => (‖f x‖₊ : ℝ≥0∞) ^ 2

/-- The sum over a disjoint union of open sets is the sum of the sums. -/
theorem squareSum_iSup {X : Type*} [TopologicalSpace X] (V : ℕ → Opens X)
    (hV : Pairwise fun m n => Disjoint (V m) (V n)) (f : ↥(⨆ n, V n) → ℂ) :
    squareSum f = ∑' n, squareSum fun x : V n => f ⟨x.1, le_iSup V n x.2⟩ := by
  have h : Function.Bijective fun x : Σ n, V n => (⟨x.2.1, le_iSup V x.1 x.2.2⟩ : ↥(⨆ n, V n)) := by
    constructor
    · rintro ⟨m, x, hx⟩ ⟨n, y, hy⟩ h
      obtain rfl : x = y := congrArg Subtype.val h
      obtain rfl : m = n := by
        by_contra hmn
        exact (hV hmn).le_bot ⟨hx, hy⟩
      rfl
    · rintro ⟨x, hx⟩
      obtain ⟨n, hn⟩ := Opens.mem_iSup.1 hx
      exact ⟨⟨n, x, hn⟩, rfl⟩
  rw [squareSum, ← (Equiv.ofBijective _ h).tsum_eq, ENNReal.tsum_sigma']
  rfl

end ComplementaryLemmas
