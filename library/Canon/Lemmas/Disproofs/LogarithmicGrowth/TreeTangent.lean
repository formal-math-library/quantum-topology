/-
The value of the tree of rings at a root of unity as a sum of tangents.
-/
import Canon.Lemmas.Disproofs.LogarithmicGrowth.GaussSum
import Canon.Lemmas.Disproofs.LogarithmicGrowth.TreeSum

/-!
# The tree of rings at a root of unity

At a number `ζ` whose square `q` is a primitive root of unity of the order `2 r`, the value of the
tree of rings with the Kirby colour is a sum of the numbers `(1 - q ^ c) / (1 + q ^ c)`.

## Main results

* `Disproofs.treeSum_eq`
-/

namespace Disproofs

open Finset

variable {K : Type*} [Field K] {r : ℕ}

section Leaf

variable {q : K} (hr : 2 ≤ r) (hq : IsPrimitiveRoot q (2 * r))

include hr hq

/-- The scalar of a leaf as a quadratic sum. -/
theorem mul_sum_leaf (W : ℤ → ℕ → K)
    (hW : ∀ n k, (q ^ n - q ^ (-n)) * W n k = q ^ (n * (k + 1)) - q ^ (-(n * (k + 1)))) (b : ℤ) :
    (q ^ (1 : ℤ) - q ^ (-1 : ℤ)) * (q ^ b - q ^ (-b)) *
        ∑ j ∈ range (4 * r), W 1 j * q ^ (((j : ℤ) + 1) * (j + 1) - 1) * W b j = kinkSum q r b := by
  have h0 := hq.ne_zero (by omega : 2 * r ≠ 0)
  have hper : Function.Periodic (fun d : ℤ => (q ^ d - q ^ (-d)) * (q ^ (b * d) - q ^ (-(b * d))) *
      q ^ (d * d - 1)) ((4 * r : ℕ) : ℤ) := by
    intro d
    have h1 : ∀ e n : ℤ, q ^ (e + 2 * r * n) = q ^ e := fun e n => by
      rw [zpow_add₀ h0, (zpow_eq_one_iff hq _).2 ⟨n, rfl⟩, mul_one]
    have e1 := h1 d 2
    have e2 := h1 (-d) (-2)
    have e3 := h1 (b * d) (2 * b)
    have e4 := h1 (-(b * d)) (-2 * b)
    have e5 := h1 (d * d - 1) (4 * d + 8 * r)
    change (q ^ (d + (4 * r : ℕ)) - q ^ (-(d + (4 * r : ℕ)))) *
      (q ^ (b * (d + (4 * r : ℕ))) - q ^ (-(b * (d + (4 * r : ℕ))))) *
        q ^ ((d + (4 * r : ℕ)) * (d + (4 * r : ℕ)) - 1) =
      (q ^ d - q ^ (-d)) * (q ^ (b * d) - q ^ (-(b * d))) * q ^ (d * d - 1)
    rw [← e1, ← e2, ← e3, ← e4, ← e5]
    push_cast
    ring_nf
  rw [kinkSum, ← sum_range_translate hper 1, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have h1 := hW 1 j
  have h2 := hW b j
  rw [one_mul] at h1
  rw [← h2, ← h1]
  ring

end Leaf

section Tree

variable [CharZero K] {ζ : K} (hr : 2 ≤ r) (hζ : ζ ≠ 0) (hq : IsPrimitiveRoot (ζ ^ 2) (2 * r))

include hr hq

omit [CharZero K] in
theorem sub_mul_weightSum (n : ℤ) (k : ℕ) :
    ((ζ ^ 2) ^ n - (ζ ^ 2) ^ (-n)) * weightSum (Units.mk0 ζ hζ) n k =
      (ζ ^ 2) ^ (n * (k + 1)) - (ζ ^ 2) ^ (-(n * (k + 1))) := by
  have h0 := hq.ne_zero (by omega : 2 * r ≠ 0)
  have h1 : weightSum (Units.mk0 ζ hζ) n k =
      ∑ i ∈ range (k + 1), (ζ ^ 2) ^ (n * (2 * (i : ℤ) - k)) := by
    refine sum_congr rfl fun i _ => ?_
    rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, mul_assoc, zpow_mul]
    norm_cast
  have h2 := sum_range_sub (fun i : ℕ => (ζ ^ 2) ^ (n * (2 * (i : ℤ) - k - 1))) (k + 1)
  rw [h1, mul_sum]
  refine (sum_congr rfl fun i _ => ?_).trans (h2.trans ?_)
  · rw [sub_mul, ← zpow_add₀ h0, ← zpow_add₀ h0]
    congr 2 <;> push_cast <;> ring
  · congr 2 <;> push_cast <;> ring

omit [CharZero K] hr hq in
theorem val_zpow_two_mul (n : ℤ) : ((Units.mk0 ζ hζ ^ (2 * n) : Kˣ) : K) = (ζ ^ 2) ^ n := by
  rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, zpow_mul]
  norm_cast

omit [CharZero K] in
/-- The product of the scalars of the two leaves of a node. -/
theorem node_mul (j : ℕ) : ((ζ ^ 2) ^ (1 : ℤ) - (ζ ^ 2) ^ (-1 : ℤ)) ^ 3 *
    (weightSum (Units.mk0 ζ hζ) 1 j * leafSum (Units.mk0 ζ hζ) (4 * r) (-2) j *
      leafSum (Units.mk0 ζ hζ) (4 * r) 2 j) = 64 * r * tangent (ζ ^ 2) r (j + 1) := by
  have h0 := hq.ne_zero (by omega : 2 * r ≠ 0)
  have hW := sub_mul_weightSum hr hζ hq
  set q := ζ ^ 2 with hqdef
  set s := Units.mk0 ζ hζ with hs
  have hplus : (q ^ (1 : ℤ) - q ^ (-1 : ℤ)) * (q ^ ((j : ℤ) + 1) - q ^ (-((j : ℤ) + 1))) *
      leafSum s (4 * r) 2 j = kinkSum q r (j + 1) := by
    rw [← mul_sum_leaf hr hq (weightSum s) hW, leafSum, ringSum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [hs, val_zpow_two_mul, ← hqdef]
    congr 3
    ring
  have hminus : (q ^ (1 : ℤ) - q ^ (-1 : ℤ)) * (q ^ ((j : ℤ) + 1) - q ^ (-((j : ℤ) + 1))) *
      leafSum s (4 * r) (-2) j = kinkSum q⁻¹ r (j + 1) := by
    rw [← mul_sum_leaf hr hq.inv (weightSum s) fun n k => by
      simp only [inv_zpow', neg_neg]
      linear_combination -hW n k]
    have h1 : leafSum s (4 * r) (-2) j = ∑ i ∈ range (4 * r),
        weightSum s 1 i * q⁻¹ ^ (((i : ℤ) + 1) * (i + 1) - 1) * weightSum s (j + 1) i := by
      rw [leafSum, ringSum]
      refine sum_congr rfl fun i _ => ?_
      rw [hs, neg_mul, ← mul_neg, val_zpow_two_mul, ← hqdef, inv_zpow']
      congr 4
      ring
    rw [h1]
    simp only [inv_zpow', neg_neg]
    ring
  have hkink := kinkSum_mul_kinkSum_inv hr hq ((j : ℤ) + 1)
  have h1 := hW 1 j
  rw [one_mul] at h1
  set b : ℤ := (j : ℤ) + 1 with hb
  have hx : q ^ b * q ^ (-b) = 1 := by
    rw [← zpow_add₀ h0, add_neg_cancel, zpow_zero]
  have ht := tangent_mul hr hq b
  by_cases hσ : q ^ b - q ^ (-b) = 0
  · have h2 : weightSum s 1 j = 0 := by
      rw [hσ] at h1
      exact (mul_eq_zero.1 h1).resolve_left (zpow_sub_zpow_neg_ne_zero hr hq)
    have h3 : tangent q r b = 0 := by
      unfold tangent
      split_ifs with h
      · have h4 := one_add_zpow_ne_zero hr hq h
        have h5 : (1 - q ^ b) * (1 + q ^ b) = 0 := by
          linear_combination (-q ^ b) * hσ - hx
        rw [(mul_eq_zero.1 h5).resolve_right h4, zero_div]
      · rfl
    rw [h2, h3]
    ring
  · refine mul_left_cancel₀ hσ ?_
    have h2 : (q ^ b - q ^ (-b)) * tangent q r b =
        tangent q r b * (1 + q ^ b) * (1 - q ^ (-b)) := by
      linear_combination tangent q r b * hx
    have h3 : (q ^ b - q ^ (-b)) * (64 * r * tangent q r b) =
        kinkSum q r b * kinkSum q⁻¹ r b := by
      rw [hkink, mul_left_comm, h2, ht]
      split_ifs <;> ring
    rw [h3, ← hplus, ← hminus]
    linear_combination (q ^ (1 : ℤ) - q ^ (-1 : ℤ)) ^ 2 * (q ^ b - q ^ (-b)) *
      leafSum s (4 * r) (-2) j * leafSum s (4 * r) 2 j * h1

omit [CharZero K] in
/-- The value of the tree of rings as a double sum over the colours of the two nodes. -/
theorem mul_treeSum : ((ζ ^ 2) ^ (1 : ℤ) - (ζ ^ 2) ^ (-1 : ℤ)) * treeSum (Units.mk0 ζ hζ) (4 * r) =
    ∑ j ∈ range (4 * r), ∑ i ∈ range (4 * r),
      (weightSum (Units.mk0 ζ hζ) 1 j * leafSum (Units.mk0 ζ hζ) (4 * r) (-2) j *
        leafSum (Units.mk0 ζ hζ) (4 * r) 2 j) *
      (weightSum (Units.mk0 ζ hζ) 1 i * leafSum (Units.mk0 ζ hζ) (4 * r) (-2) i *
        leafSum (Units.mk0 ζ hζ) (4 * r) 2 i) *
      ((ζ ^ 2) ^ (((j : ℤ) + 1) * (i + 1)) - (ζ ^ 2) ^ (-(((j : ℤ) + 1) * (i + 1)))) := by
  have hW := sub_mul_weightSum hr hζ hq
  have hσ := zpow_sub_zpow_neg_ne_zero hr hq
  set q := ζ ^ 2 with hqdef
  set s := Units.mk0 ζ hζ with hs
  have h1 : ∀ k i : ℕ, (q ^ (1 : ℤ) - q ^ (-1 : ℤ)) * (weightSum s 1 k * weightSum s (k + 1) i) =
      q ^ (((k : ℤ) + 1) * (i + 1)) - q ^ (-(((k : ℤ) + 1) * (i + 1))) := by
    intro k i
    have h2 := hW 1 k
    rw [one_mul] at h2
    rw [← mul_assoc, h2, hW]
  have hsymm : ∀ k j : ℕ, weightSum s 1 k * weightSum s (k + 1) j =
      weightSum s 1 j * weightSum s (j + 1) k := fun k j => by
    refine mul_left_cancel₀ hσ ?_
    rw [h1, h1, mul_comm ((k : ℤ) + 1)]
  have h3 : treeSum s (4 * r) = ∑ j ∈ range (4 * r), weightSum s 1 j * leafSum s (4 * r) (-2) j *
      leafSum s (4 * r) 2 j * (weightSum s 1 j * ringSum s (4 * r)
        (fun i => weightSum s 1 i * leafSum s (4 * r) (-2) i * leafSum s (4 * r) 2 i) j) := by
    have h4 : ∀ (ψ : ℕ → K) (k : ℕ), ringSum s (4 * r) ψ k * weightSum s 1 k =
        ∑ j ∈ range (4 * r), ψ j * (weightSum s 1 j * weightSum s (j + 1) k) := fun ψ k => by
      rw [ringSum, sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [← hsymm]
      ring
    have h5 : treeSum s (4 * r) = ∑ k ∈ range (4 * r), ∑ j ∈ range (4 * r),
        weightSum s 1 k * ((s ^ (2 * ((k : ℤ) * (k + 2))) : Kˣ) : K) *
          (weightSum s 1 j * leafSum s (4 * r) (-2) j * ringSum s (4 * r)
            (fun i => weightSum s 1 i * leafSum s (4 * r) (-2) i * leafSum s (4 * r) 2 i) j *
              (weightSum s 1 j * weightSum s (j + 1) k)) := by
      refine sum_congr rfl fun k _ => ?_
      rw [mul_assoc _ (ringSum s (4 * r) _ k), h4, mul_sum]
    rw [h5, sum_comm]
    refine sum_congr rfl fun j _ => ?_
    have h6 : leafSum s (4 * r) 2 j = ∑ k ∈ range (4 * r),
        weightSum s 1 k * ((s ^ (2 * ((k : ℤ) * (k + 2))) : Kˣ) : K) * weightSum s (j + 1) k := rfl
    rw [mul_assoc _ (leafSum s (4 * r) 2 j), mul_left_comm, h6, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    ring
  rw [h3, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [ringSum, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← h1]
  ring

/-- **The tree of rings at a root of unity.**  If `ζ ^ 2 = q` is a primitive root of unity of the
order `2 r`, the value of the tree of rings with the Kirby colour, times `(q - q⁻¹) ^ 7`, is
`65536 r³ (-1) ^ r` times the sum of `(1 - q ^ c) / (1 + q ^ c)` over the `c < r` of the parity of
`r + 1`. -/
theorem treeSum_eq :
    ((ζ ^ 2) ^ (1 : ℤ) - (ζ ^ 2) ^ (-1 : ℤ)) ^ 7 * treeSum (Units.mk0 ζ hζ) (4 * r) =
      65536 * r ^ 3 * (-1) ^ r * ∑ c ∈ range r, tangent (ζ ^ 2) r c := by
  have h1 := mul_treeSum hr hζ hq
  have h2 := node_mul hr hζ hq
  set q := ζ ^ 2 with hqdef
  set F : ℕ → K := fun j => weightSum (Units.mk0 ζ hζ) 1 j *
    leafSum (Units.mk0 ζ hζ) (4 * r) (-2) j * leafSum (Units.mk0 ζ hζ) (4 * r) 2 j with hF
  have h3 : (q ^ (1 : ℤ) - q ^ (-1 : ℤ)) ^ 7 * treeSum (Units.mk0 ζ hζ) (4 * r) =
      (64 * r) ^ 2 * ∑ j ∈ range (4 * r), ∑ i ∈ range (4 * r),
        tangent q r (j + 1) * tangent q r (i + 1) *
          (q ^ (((j : ℤ) + 1) * (i + 1)) - q ^ (-(((j : ℤ) + 1) * (i + 1)))) := by
    rw [show (q ^ (1 : ℤ) - q ^ (-1 : ℤ)) ^ 7 * treeSum (Units.mk0 ζ hζ) (4 * r) =
      (q ^ (1 : ℤ) - q ^ (-1 : ℤ)) ^ 6 * ((q ^ (1 : ℤ) - q ^ (-1 : ℤ)) *
        treeSum (Units.mk0 ζ hζ) (4 * r)) by ring, h1, mul_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have e1 := h2 j
    have e2 := h2 i
    linear_combination (q ^ (((j : ℤ) + 1) * (i + 1)) - q ^ (-(((j : ℤ) + 1) * (i + 1)))) *
      ((q ^ (1 : ℤ) - q ^ (-1 : ℤ)) ^ 3 * F i * e1 + 64 * r * tangent q r (j + 1) * e2)
  -- translation of the two sums
  have h4 : ∀ b : ℤ, Function.Periodic (fun c : ℤ => tangent q r b * tangent q r c *
      (q ^ (b * c) - q ^ (-(b * c)))) ((4 * r : ℕ) : ℤ) := by
    intro b c
    have e1 := periodic_tangent hr hq b c
    have e2 := periodic_tangent hr hq (-b) c
    simp only [mul_neg] at e1 e2
    have e3 : ∀ x : ℤ, tangent q r b * tangent q r x * (q ^ (b * x) - q ^ (-(b * x))) =
        tangent q r b * (tangent q r x * q ^ (x * b) - tangent q r x * q ^ (-(x * b))) := by
      intro x
      rw [mul_comm b x]
      ring
    change tangent q r b * tangent q r (c + (4 * r : ℕ)) * (q ^ (b * (c + (4 * r : ℕ))) -
      q ^ (-(b * (c + (4 * r : ℕ))))) =
        tangent q r b * tangent q r c * (q ^ (b * c) - q ^ (-(b * c)))
    rw [e3, e3, e1, e2]
  have h5 : ∑ j ∈ range (4 * r), ∑ i ∈ range (4 * r), tangent q r (j + 1) * tangent q r (i + 1) *
      (q ^ (((j : ℤ) + 1) * (i + 1)) - q ^ (-(((j : ℤ) + 1) * (i + 1)))) =
        ∑ b ∈ range (4 * r), ∑ c ∈ range (4 * r), tangent q r b * tangent q r c *
          (q ^ ((b : ℤ) * c) - q ^ (-((b : ℤ) * c))) := by
    refine (sum_congr rfl fun (j : ℕ) _ => sum_range_translate (h4 ((j : ℤ) + 1)) 1).trans ?_
    refine sum_comm.trans ((sum_congr rfl fun (c : ℕ) _ => ?_).trans sum_comm)
    have e := sum_range_translate (h4 c) 1
    refine Eq.trans (sum_congr rfl fun b _ => ?_) (e.trans (sum_congr rfl fun b _ => ?_)) <;>
    rw [mul_comm (tangent q r c), mul_comm (c : ℤ)]
  rw [h3, h5, sum_tangent_mul_tangent hr hq]
  ring

end Tree

end Disproofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
