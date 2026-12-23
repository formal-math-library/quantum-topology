/-
Fans with given rays at equal angles.
-/
import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.Fan
import Mathlib.Data.Nat.Nth

/-!
# Fans with rays at equal angles

In a periodic sequence in which no two neighbours are marked there are increasing angles with gaps
less than a half turn at which the marked places stand at equal angles.

## Main result

* `Manifold3.exists_isFanLog`
-/

open Set Nat
open scoped Real

noncomputable section

namespace Manifold3

variable {n : ℕ} {W : ℕ → Prop} [DecidablePred W]

theorem count_add_period (hW : ∀ i, W (i + n) ↔ W i) (i : ℕ) :
    count W (i + n) = count W i + count W n := by
  rw [Nat.add_comm i, Nat.count_add, Nat.add_comm]
  simp only [Nat.add_comm n, hW]

omit [DecidablePred W] in
theorem infinite_of_period (hn : 0 < n) (hW : ∀ i, W (i + n) ↔ W i) (h0 : W 0) :
    (Set.ofPred W).Infinite := by
  refine infinite_of_injective_forall_mem (f := fun k : ℕ => k * n)
    (fun a b h => Nat.eq_of_mul_eq_mul_right hn h) fun k => ?_
  induction k with
  | zero => simpa using h0
  | succ k ih => simpa [Nat.succ_mul, hW] using ih

theorem nth_add_period (hn : 0 < n) (hW : ∀ i, W (i + n) ↔ W i) (h0 : W 0) (k : ℕ) :
    nth W (k + count W n) = nth W k + n := by
  have hinf := infinite_of_period hn hW h0
  have h := nth_count ((hW _).2 (nth_mem_of_infinite hinf k))
  rwa [count_add_period hW, count_nth_of_infinite hinf] at h

variable (n W) in
/-- The angle of the place `i`: the marked places stand at equal angles, and the angle grows evenly
between them. -/
def markAngle (i : ℕ) : ℝ :=
  2 * π / count W n * ((count W (i + 1) - 1 : ℕ) + (i - nth W (count W (i + 1) - 1)) /
    (nth W (count W (i + 1) - 1 + 1) - nth W (count W (i + 1) - 1)))

section

variable (hinf : (Set.ofPred W).Infinite) (h0 : W 0)

include hinf in
theorem markAngle_eq {i a : ℕ} (h : nth W a ≤ i) (h' : i < nth W (a + 1)) :
    markAngle n W i = 2 * π / count W n *
      (a + (i - nth W a) / (nth W (a + 1) - nth W a)) := by
  have h1 := (lt_nth_iff_count_lt hinf).2 (Nat.lt_succ_of_le h)
  have h2 := (count_le_iff_le_nth hinf).2 (Nat.succ_le_of_lt h')
  have h3 : count W (i + 1) - 1 = a := by
    rw [Nat.succ_eq_add_one] at h1 h2
    omega
  rw [markAngle, h3]

include hinf h0 in
theorem exists_nth_le (i : ℕ) : ∃ a, nth W a ≤ i ∧ i < nth W (a + 1) := by
  have h1 : 0 < count W (i + 1) := by
    rw [lt_nth_iff_count_lt hinf, nth_zero_of_zero h0]
    exact Nat.succ_pos i
  refine ⟨count W (i + 1) - 1, ?_, ?_⟩
  · exact Nat.lt_succ_iff.1 ((lt_nth_iff_count_lt hinf).1 (Nat.sub_lt h1 one_pos))
  · exact Nat.lt_of_succ_le ((count_le_iff_le_nth hinf).1 (Nat.sub_add_cancel h1).ge)

include hinf in
theorem markAngle_succ {i a : ℕ} (h : nth W a ≤ i) (h' : i < nth W (a + 1)) :
    markAngle n W (i + 1) - markAngle n W i =
      2 * π / count W n / (nth W (a + 1) - nth W a) := by
  have hm : (0 : ℝ) < nth W (a + 1) - nth W a := by
    rw [sub_pos]
    exact_mod_cast nth_strictMono hinf (Nat.lt_succ_self a)
  rw [markAngle_eq hinf h h']
  rcases (Nat.succ_le_of_lt h').lt_or_eq with h2 | h2
  · rw [markAngle_eq hinf (h.trans (Nat.le_succ i)) h2]
    push_cast
    field_simp
    ring
  · rw [markAngle_eq hinf (a := a + 1) h2.ge (h2.le.trans_lt (nth_strictMono hinf
      (Nat.lt_succ_self _)))]
    have h3 : ((i + 1 : ℕ) : ℝ) = nth W (a + 1) := by exact_mod_cast h2
    rw [h3, sub_self, zero_div, show (i : ℝ) = nth W (a + 1) - 1 by rw [← h3]; push_cast; ring]
    push_cast
    field_simp
    ring

end

section Periodic

variable (hn : 0 < n) (hW : ∀ i, W (i + n) ↔ W i) (h0 : W 0)

include hn h0 in
theorem count_pos_of_zero : 0 < count W n := by
  have h := count_monotone W (show 1 ≤ n from hn)
  rwa [count_succ, count_zero, if_pos h0] at h

include hn hW h0 in
theorem markAngle_add (i : ℕ) : markAngle n W (i + n) = markAngle n W i + 2 * π := by
  have hinf := infinite_of_period hn hW h0
  have hp : (count W n : ℝ) ≠ 0 := by exact_mod_cast (count_pos_of_zero hn h0).ne'
  obtain ⟨a, h, h'⟩ := exists_nth_le hinf h0 i
  have h1 := nth_add_period hn hW h0 a
  have h2 := nth_add_period hn hW h0 (a + 1)
  rw [Nat.add_right_comm] at h2
  rw [markAngle_eq hinf h h', markAngle_eq hinf (a := a + count W n) (by omega) (by omega), h1, h2]
  push_cast
  field_simp
  ring

include hW h0 in
theorem markAngle_succ_mem (hn : 3 ≤ n) (hadj : ∀ i, W i → ¬ W (i + 1)) (i : ℕ) :
    markAngle n W (i + 1) - markAngle n W i ∈ Ioo 0 π := by
  have hn0 : 0 < n := by omega
  have hinf := infinite_of_period hn0 hW h0
  have hp := count_pos_of_zero hn0 h0
  obtain ⟨a, h, h'⟩ := exists_nth_le hinf h0 i
  have hm : nth W a + 2 ≤ nth W (a + 1) := by
    have h1 := nth_strictMono hinf (Nat.lt_succ_self a)
    have h2 : nth W (a + 1) ≠ nth W a + 1 := fun e =>
      hadj _ (nth_mem_of_infinite hinf a) (e ▸ nth_mem_of_infinite hinf (a + 1))
    simp only [Nat.succ_eq_add_one] at h1
    omega
  have key : 2 < count W n * (nth W (a + 1) - nth W a) := by
    rcases Nat.lt_or_ge 1 (count W n) with h1 | h1
    · have := Nat.mul_le_mul h1 (show 2 ≤ nth W (a + 1) - nth W a by omega)
      omega
    · have h2 : count W n = 1 := by omega
      have h3 := nth_add_period hn0 hW h0 a
      rw [h2] at h3 ⊢
      omega
  have key' : (2 : ℝ) < count W n * (nth W (a + 1) - nth W a) := by
    rw [← Nat.cast_sub (by omega)]
    exact_mod_cast key
  have hp' : (0 : ℝ) < count W n := by exact_mod_cast hp
  have hm' : (0 : ℝ) < nth W (a + 1) - nth W a := by
    rw [sub_pos]
    exact_mod_cast (by omega : nth W a < nth W (a + 1))
  rw [markAngle_succ hinf h h', div_div]
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [Real.pi_pos]

end Periodic

/-- **Marked places at equal angles**: if no two neighbours in a periodic sequence are marked, there
is a fan in which the marked places stand at equal angles. -/
theorem exists_isFanLog (hn : 3 ≤ n) (hW : ∀ i, W (i + n) ↔ W i) (h0 : W 0)
    (hadj : ∀ i, W i → ¬ W (i + 1)) :
    ∃ ℓ : ℤ → ℂ, IsFanLog n ℓ ∧
      ∀ i : ℕ, W i → ℓ i = (2 * π * count W i / count W n : ℝ) * Complex.I := by
  have hn0 : 0 < n := by omega
  have hn' : (n : ℤ) ≠ 0 := by omega
  -- the angles of all integers
  let θ : ℤ → ℝ := fun k => markAngle n W (k % n).toNat + 2 * π * (k / n : ℤ)
  have hθ (r : ℕ) (hr : r ≤ n) (q : ℤ) : θ (n * q + r) = markAngle n W r + 2 * π * q := by
    rcases hr.lt_or_eq with h | rfl
    · have h1 : ((n : ℤ) * q + r) % n = r := by
        rw [Int.add_comm, Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      have h2 : ((n : ℤ) * q + r) / n = q := by
        rw [Int.add_comm, Int.add_mul_ediv_left _ _ hn', Int.ediv_eq_zero_of_lt (by omega)
          (by omega), zero_add]
      simp only [θ, h1, h2, Int.toNat_natCast]
    · have h1 : ((r : ℤ) * q + r) % r = 0 := by simp
      have h2 : ((r : ℤ) * q + r) / r = q + 1 := by
        rw [show (r : ℤ) * q + r = r * (q + 1) by ring, Int.mul_ediv_cancel_left _ hn']
      have h3 := markAngle_add hn0 hW h0 0
      rw [Nat.zero_add] at h3
      simp only [θ, h1, h2, Int.toNat_zero, h3]
      push_cast
      ring
  have hdiv (k : ℤ) : k = n * (k / n) + ((k % n).toNat : ℤ) := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hn'), Int.mul_ediv_add_emod]
  have hlt (k : ℤ) : (k % n).toNat < n := by
    have := Int.emod_lt_of_pos k (show (0 : ℤ) < n by omega)
    have := Int.emod_nonneg k hn'
    omega
  have hper (r q : ℕ) : markAngle n W (r + q * n) = markAngle n W r + 2 * π * q := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, markAngle_add hn0 hW h0, ih]
      push_cast
      ring
  refine ⟨fun k => θ k * Complex.I, ⟨fun k => ?_, fun k => ?_⟩, fun i hi => ?_⟩
  · have h1 : θ (k + n) = θ k + 2 * π := by
      simp only [θ, Int.add_emod_right, Int.add_ediv_of_dvd_right (dvd_refl (n : ℤ)),
        Int.ediv_self hn']
      push_cast
      ring
    simp only [h1]
    push_cast
    ring
  · have h1 := hθ _ (hlt k).le (k / n)
    have h2 := hθ ((k % n).toNat + 1) (hlt k) (k / n)
    rw [← hdiv] at h1
    rw [Nat.cast_succ, ← add_assoc, ← hdiv] at h2
    have h3 := markAngle_succ_mem hW h0 hn hadj (k % n).toNat
    simpa [h1, h2] using h3
  · have hinf := infinite_of_period hn0 hW h0
    have h1 : θ i = markAngle n W i := by
      have h2 := hθ _ (hlt i).le ((i : ℤ) / n)
      rw [← hdiv] at h2
      rw [h2, ← Int.natCast_mod, Int.toNat_natCast, ← Int.natCast_div, Int.cast_natCast, ← hper,
        Nat.mod_add_div']
    have h3 : nth W (count W i) = i := nth_count hi
    have h4 : i < nth W (count W i + 1) := by
      conv_lhs => rw [← h3]
      exact nth_strictMono hinf (Nat.lt_succ_self _)
    simp only [h1, markAngle_eq hinf h3.le h4, h3, sub_self, zero_div, add_zero]
    congr 2
    ring

end Manifold3
