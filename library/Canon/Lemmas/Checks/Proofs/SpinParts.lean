/-
The parts of the Kirby colour on a sublink that is not characteristic.
-/
import Canon.Bridge.Proofs.SpinModular.SU2.SpinStructures

/-!
# Sublinks that are not characteristic

At a level divisible by four the spin structures of a surgered 3-manifold are the characteristic
sublinks of the framed link.  The other sublinks contribute nothing: colour a sublink by the odd
part of the Kirby colour and the remaining components by the even part; the bracket is zero unless
the sublink is characteristic.  So the sum of the spin parts is the sum over all colourings.

## Main results

* `Checks.SpinParts.eq_zero_of_not_characteristic`
-/

open Metric
open scoped Manifold ContDiff

noncomputable section

namespace Checks.SpinParts

/-- The sign of a sum is the product of the signs. -/
theorem negOnePow_sum {ι : Type*} (C : Finset ι) (l : ι → ℤ) :
    (∑ j ∈ C, l j).negOnePow = ∏ j ∈ C, (l j).negOnePow := by
  classical
  induction C using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, Int.negOnePow_add, ih]

/-- Signs given by a set of indices, raised to integer powers. -/
theorem prod_sign_zpow {m : ℕ} (C : Finset (Fin m)) (l : Fin m → ℤ) :
    ∏ j, (if j ∈ C then (-1 : ℤˣ) else 1) ^ l j = (∑ j ∈ C, l j).negOnePow := by
  have h : ∀ j, (if j ∈ C then (-1 : ℤˣ) else 1) ^ l j = if j ∈ C then (l j).negOnePow else 1 :=
    fun j => by split <;> simp [Int.negOnePow_def]
  rw [Finset.prod_congr rfl fun j _ => h j, Finset.prod_ite_mem, Finset.univ_inter, negOnePow_sum]

/-- **Sublinks that are not characteristic contribute nothing.**  Let `4 ∣ r` and let `L` be a
framed link of the 3-sphere with linking matrix `l`.  If the set `C` of components does not satisfy
`∑_{j ∈ C} l_ij ≡ l_ii` modulo `2` for all `i`, then the bracket of `L` with the components in `C`
coloured by the odd part of the Kirby colour and the others by the even part is zero. -/
theorem eq_zero_of_not_characteristic {r : ℕ} (hr : 0 < r) (h4 : 4 ∣ r) {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {C : Finset (Fin m)} (hC : ¬ ∀ i, ∑ j ∈ C, L.toLink.linkingMatrix L.framing i j ≡
      L.toLink.linkingMatrix L.framing i i [ZMOD 2]) {F : ℂ}
    (hF : WRT.IsParityColouredValue r (WRT.wittenRoot r) L (fun i => if i ∈ C then -1 else 1) F) :
    F = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  have hk : k % 4 = 2 := by omega
  have h := WRT.normalised_parityColouredValue_eq_zero hk hF fun h => hC fun i => by
    have h1 := h i
    rw [prod_sign_zpow, ← Int.negOnePow_def, Int.negOnePow_eq_iff] at h1
    exact (Int.modEq_iff_dvd.2 h1.two_dvd).symm
  refine (mul_eq_zero.1 h).resolve_left (mul_ne_zero (zpow_ne_zero _ ?_) (zpow_ne_zero _ ?_))
  · exact Complex.ofReal_ne_zero.2 (Canon.Sl2Level.levelNorm_pos k).ne'
  · exact norm_ne_zero_iff.1 (by rw [WRT.norm_levelPhase_add_two]; norm_num)

end Checks.SpinParts
