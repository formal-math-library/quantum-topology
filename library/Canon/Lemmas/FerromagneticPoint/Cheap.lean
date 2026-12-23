/-
Classes that a noisy observation cannot exclude.
-/
import Canon.Lemmas.FerromagneticPoint.Smoothing

/-!
# Classes that a noisy observation cannot exclude

A point of `G` is observed with an error of law `ω`.  The class `g` is cheap if its likelihood is
comparable with that of the class `0`, except for a small probability.

## Main definitions

* `ComparisonTheorems.RandomBond.IsCheap`: the observation does not exclude the class `g`.
-/

open Finset
open scoped Classical

namespace ComparisonTheorems.RandomBond

variable {A G : Type*} [AddCommGroup A] [AddCommGroup G] [Fintype A] [Fintype G]

/-- The class `g` is at least `κ` times as likely as the class `0`, except for a probability of at
most `ε`. -/
def IsCheap (ω : A → ℝ) (d : G →+ A) (g : A) (κ ε : ℝ) : Prop :=
  ∑ a with likelihood ω d (a + g) < κ * likelihood ω d a, ω a ≤ ε

variable {ω : A → ℝ} {d : G →+ A} {g : A} {κ κ' ε ε' : ℝ}

omit [Fintype A] in
/-- Likelihoods are not negative. -/
theorem likelihood_nonneg (hω : ∀ a, 0 ≤ ω a) (t : A) : 0 ≤ likelihood ω d t :=
  sum_nonneg fun _ _ => hω _

/-- Weaker bounds. -/
theorem IsCheap.mono (h : IsCheap ω d g κ ε) (hω : ∀ a, 0 ≤ ω a) (hκ : κ' ≤ κ) (hε : ε ≤ ε') :
    IsCheap ω d g κ' ε' :=
  (sum_le_sum_of_subset_of_nonneg (fun a ha => mem_filter.2 ⟨mem_univ _,
    (mem_filter.1 ha).2.trans_le (mul_le_mul_of_nonneg_right hκ (likelihood_nonneg hω a))⟩)
      fun a _ _ => hω a).trans (h.trans hε)

end ComparisonTheorems.RandomBond
