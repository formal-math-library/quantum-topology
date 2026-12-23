/-
Asymptotic expansions to all orders of sequences of numbers.
-/
import Canon.ColoredJones.NonperturbativeRecursion
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Expansions to all orders

The expansions `f N ∼ a N ∑_χ S N χ (h N)^χ` of `ColoredJones.HasAllOrderExpansion` are the
asymptotic expansions of Poincaré, with coefficients that may depend on `N`: the error of every
partial sum is small against its last term.  A series with fixed coefficients is determined by the
sequence.

Original citation: Erdélyi, Asymptotic expansions.
See more: Wikipedia, Asymptotic expansion.

## Main results

* `ColoredJones.hasAllOrderExpansion_iff_isLittleO`
* `ColoredJones.HasAllOrderExpansion.series_eq`
-/

open Asymptotics Filter Topology

namespace ColoredJones

variable {f a h : ℕ → ℂ} {S : ℕ → PowerSeries ℂ}

/-- The error of a partial sum is the next term and the error of the next partial sum. -/
theorem error_eq_add (M N : ℕ) :
    f N - a N * ∑ χ ∈ Finset.range (M + 1), PowerSeries.coeff χ (S N) * h N ^ χ =
      (f N - a N * ∑ χ ∈ Finset.range (M + 1 + 1), PowerSeries.coeff χ (S N) * h N ^ χ) +
        PowerSeries.coeff (M + 1) (S N) * (a N * h N ^ (M + 1)) := by
  rw [Finset.sum_range_succ _ (M + 1)]
  ring

/-- The bounds of an expansion to all orders, in the notation of Landau. -/
theorem hasAllOrderExpansion_iff_isBigO :
    HasAllOrderExpansion f a h S ↔ Tendsto h atTop (𝓝 0) ∧
      (∀ χ, (fun N => PowerSeries.coeff χ (S N)) =O[atTop] fun _ => (1 : ℂ)) ∧
      ∀ M, (fun N => f N - a N *
          ∑ χ ∈ Finset.range (M + 1), PowerSeries.coeff χ (S N) * h N ^ χ) =O[atTop]
        fun N => a N * h N ^ (M + 1) := by
  simp only [HasAllOrderExpansion, isBigO_iff, norm_one, mul_one, norm_mul, norm_pow, mul_assoc]

/-- **Expansions to all orders are Poincaré's asymptotic expansions.**  The numbers `f N` have the
expansion `f N ∼ a N ∑_χ S N χ (h N)^χ` to all orders exactly if `h N` goes to `0`, the coefficients
are bounded, and for every `M` the difference from the sum up to `χ = M` is small against
`a N (h N)^M`. -/
theorem hasAllOrderExpansion_iff_isLittleO :
    HasAllOrderExpansion f a h S ↔ Tendsto h atTop (𝓝 0) ∧
      (∀ χ, (fun N => PowerSeries.coeff χ (S N)) =O[atTop] fun _ => (1 : ℂ)) ∧
      ∀ M, (fun N => f N - a N *
          ∑ χ ∈ Finset.range (M + 1), PowerSeries.coeff χ (S N) * h N ^ χ) =o[atTop]
        fun N => a N * h N ^ M := by
  refine hasAllOrderExpansion_iff_isBigO.trans (and_congr_right fun hh => and_congr_right fun hS =>
    ⟨fun H M => ?_, fun H M => ?_⟩)
  · refine (H M).trans_isLittleO ?_
    have h1 : h =o[atTop] fun _ => (1 : ℂ) := (isLittleO_one_iff ℂ).2 hh
    simpa [pow_succ, mul_assoc] using (isBigO_refl (fun N => a N * h N ^ M) atTop).mul_isLittleO h1
  · have h1 := (hS (M + 1)).mul (isBigO_refl (fun N => a N * h N ^ (M + 1)) atTop)
    simp only [one_mul] at h1
    exact ((H (M + 1)).isBigO.add h1).congr_left fun N => (error_eq_add M N).symm

/-- **The series of an expansion to all orders is unique** if its coefficients do not depend on `N`
and `a N` and `h N` are both different from `0` for infinitely many `N`. -/
theorem HasAllOrderExpansion.series_eq {s t : PowerSeries ℂ}
    (hs : HasAllOrderExpansion f a h fun _ => s) (ht : HasAllOrderExpansion f a h fun _ => t)
    (h0 : ∃ᶠ N in atTop, a N ≠ 0 ∧ h N ≠ 0) : s = t := by
  obtain ⟨-, -, hs⟩ := hasAllOrderExpansion_iff_isLittleO.1 hs
  obtain ⟨-, -, ht⟩ := hasAllOrderExpansion_iff_isLittleO.1 ht
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hd := ((ht n).sub (hs n)).congr_left
      (f₂ := fun N => (PowerSeries.coeff n s - PowerSeries.coeff n t) * (a N * h N ^ n)) fun N => by
        have e : ∑ χ ∈ Finset.range n, PowerSeries.coeff χ s * h N ^ χ =
            ∑ χ ∈ Finset.range n, PowerSeries.coeff χ t * h N ^ χ :=
          Finset.sum_congr rfl fun χ hχ => by rw [ih χ (Finset.mem_range.1 hχ)]
        rw [Finset.sum_range_succ, Finset.sum_range_succ, e]
        ring
    by_contra hne
    have hz := (isLittleO_const_mul_left_iff (sub_ne_zero.2 hne)).1 hd
    exact isLittleO_irrefl (h0.mono fun N h => mul_ne_zero h.1 (pow_ne_zero n h.2)) hz

end ColoredJones
