/-
Gates on one side of a told line.
-/
import Canon.Lemmas.FerromagneticPoint.AffinityStrictness
import Canon.Lemmas.FerromagneticPoint.Gates
import Canon.Lemmas.FerromagneticPoint.Landing

/-!
# Gates on one side of a told line

If a rectangle twice as long as high does not tell its left side from its right side, then a domain
wall of this size passes a told line through a given single gap with an affinity that decreases
like a power of the size, with an exponent below `1` as soon as the noise is a little larger.

For the wall of the rectangle may end at any place of its upper side, so it costs at most the
length of this side to fix the place; more noise decreases the exponent.

## Main results

* `ComparisonTheorems.RandomBond.tells_affinity`: the error in terms of the affinity.
* `ComparisonTheorems.RandomBond.exists_div_pow_le_affinity`: the affinity of a single gap.
* `ComparisonTheorems.RandomBond.exists_div_pow_le_sum`: the same in terms of likelihood ratios.
-/

open Finset
open scoped Classical
open ToricCode (edgeFaces)

namespace ComparisonTheorems.RandomBond

section Network

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {ends : E → V × V}
  {p : E → ℝ} {H : Set E} {K U W A S : Set V}

/-- The affinity of the two relative signs of `U` and of the other told spins. -/
theorem noiseMean_sqrt_toldRatio (h : ∀ e, 0 < p e ∧ p e < 1) :
    noiseMean p (fun c => √(toldRatio ends (seen p H) K U c)) =
      affinity (noise (seen p H)) ((cut ends).comp (vanishing K).subtype) (border ends U) := by
  rw [affinity_eq_sum fun c => (noise_pos (seen_mem h H) c).le]
  exact noiseMean_congr (fun c c' hc => congrArg (√·) (dependsOn_toldRatio H K U hc))
    fun e he => (if_pos he).symm

/-- A window tells a relative sign with an error of at most half the affinity. -/
theorem tells_affinity (h : ∀ e, 0 < p e ∧ p e < 1) :
    Tells ends p W A S (affinity (noise (seen p (inside ends W)))
      ((cut ends).comp (vanishing (A ∪ S)).subtype) (border ends A) / 2) := by
  have hP := seen_mem h (inside ends W)
  have hw := toldWeight_pos (ends := ends) (K := A ∪ S) hP
  refine (tells_posterior h).mono subset_rfl subset_rfl subset_rfl ?_
  rw [affinity_eq_sum (fun c => (noise_pos hP c).le), noiseMean, sum_div]
  refine sum_le_sum fun c _ => ?_
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (noise_pos hP c).le
  change _ ≤ √(toldWeight ends (seen p (inside ends W)) (A ∪ S) (c + border ends A) /
    toldWeight ends (seen p (inside ends W)) (A ∪ S) c) / 2
  have h₂ := hw c
  have h₃ := hw (c + border ends A)
  generalize toldWeight ends (seen p (inside ends W)) (A ∪ S) c = x at *
  generalize toldWeight ends (seen p (inside ends W)) (A ∪ S) (c + border ends A) = y at *
  have h₄ : y = √(y / x) ^ 2 * x := by
    rw [Real.sq_sqrt (div_pos h₃ h₂).le, div_mul_cancel₀ _ h₂.ne']
  have h₅ := Real.sqrt_nonneg (y / x)
  generalize √(y / x) = s at *
  subst h₄
  rw [div_le_div_iff₀ (by positivity) two_pos]
  nlinarith [mul_nonneg (mul_nonneg h₅ h₂.le) (sq_nonneg (s - 1))]

end Network

variable {L : ℕ} [NeZero L] {q ε : ℝ} {n z : ℕ}

/-- If the two halves of a straight line are known from each other across the gap in its middle,
then so are the two ends of the upper side of a rectangle across any gap. -/
theorem Tells.hook_of_half (hq : 0 < q ∧ q < 1) (hL : 2 * n + 3 ≤ L) (hz : z < 2 * n)
    (h : Tells (edgeFaces L) (fun _ => q) (box L 0 (2 * n + 1) 0 n) (box L 0 n n n)
      (box L (n + 1) (2 * n + 1) n n) ε) :
    Tells (edgeFaces L) (fun _ => q) (box L 0 (2 * n) 0 n) (leftHook L n z)
      (rightHook L n (2 * n) (z + 1)) ε := by
  wlog hzn : z < n generalizing z
  · refine Tells.hook_reflect (by omega) (by omega) (by omega) ?_
    rw [show 2 * n - z = 2 * n - (z + 1) + 1 by omega]
    exact this (by omega) (by omega)
  -- the half box is cut at the left side of the rectangle
  have h₁ : Tells (edgeFaces L) (fun _ => q) (box L (n - z) (2 * n + 1) 0 n)
      (box L (n + 1) (2 * n + 1) n n) (box L (n - z) (n - z) 0 n ∪ box L (n - z) n n n) ε := by
    refine h.symm.shorten (fun _ => hq) (fun e he he' => ?_) (fun v hv => ?_) fun v hv hv' => ?_
    · have := val_of_mem_inside (by omega) (by omega) he
      simp only [inside, Set.mem_ofPred_eq, mem_box, Set.mem_union] at *
      omega
    · rw [mem_box] at *; omega
    · simp only [mem_box, Set.mem_union] at *; omega
  have h5 : ∀ v : ZMod L, n - z ≤ v.val → (v + -((n - z : ℕ) : ZMod L)).val = v.val - (n - z) :=
    fun v hv => by
      have h6 : (((n - z : ℕ) : ZMod L)).val = n - z := ZMod.val_natCast_of_lt (by omega)
      rw [← sub_eq_add_neg, ZMod.val_sub (by omega), h6]
  refine h₁.symm.add (-((n - z : ℕ) : ZMod L), 0) (fun v hv => ?_) (fun v hv => ?_) fun v hv => ?_
  all_goals
    simp only [Set.mem_union, mem_box, mem_rightHook, mem_leftHook, Prod.fst_add, Prod.snd_add,
      add_zero] at *
    rw [h5 _ (by omega)]
    omega

/-- **The affinity of a single gap** in a told line of length `2 * n`, for the bonds on one side of
the line, is at least a power of `n` with an exponent above `-1`, if the rectangle of length `2 * n`
and height `n` does not tell its left side from its right side when the noise is a little
smaller. -/
theorem exists_div_pow_le_affinity {q p : ℝ} (hq : 0 < q) (hqp : q < p) (hp : p < 1 / 2) :
    ∃ k : ℝ, 0 < k ∧ k < 1 ∧ ∃ δ > 0, ∀ (n : ℕ), 1 ≤ n →
      (∃ (L : ℕ) (_ : NeZero L), 2 * n + 2 ≤ L ∧ ¬RectTells L q (2 * n) n (1 / 4000)) →
      ∀ (L : ℕ) [NeZero L], 2 * n + 3 ≤ L → ∀ H ⊆ inside (edgeFaces L) (box L 0 (2 * n + 1) 0 n),
        δ / (n : ℝ) ^ k ≤ affinity (noise (seen (fun _ => p) H))
          ((cut (edgeFaces L)).comp (vanishing (box L 0 (2 * n + 1) n n)).subtype)
          (border (edgeFaces L) (box L 0 n n n)) := by
  obtain ⟨k, hk₀, hk₁, key⟩ := exists_affinity_rpow_le hq.le hqp hp.le
  refine ⟨k, hk₀, hk₁, (1 / 8000) ^ k, by positivity, fun n hn ⟨L₀, _, hL₀, h₀⟩ L _ hL H hH => ?_⟩
  have hq₁ : ∀ e : ZMod L × ZMod L × Fin 2, 0 < (fun _ => q) e ∧ (fun _ => q) e < 1 :=
    fun _ => ⟨hq, by dsimp only; linarith⟩
  have h₁ : 1 / (8000 * n : ℝ) ≤ affinity (noise (seen (fun _ => q)
      (inside (edgeFaces L) (box L 0 (2 * n + 1) 0 n))))
      ((cut (edgeFaces L)).comp (vanishing (box L 0 (2 * n + 1) n n)).subtype)
      (border (edgeFaces L) (box L 0 n n n)) := by
    by_contra! h₁
    refine h₀ (RectTells.transfer (L := L) ?_ (by omega) (by omega) (by omega) (by omega))
    have h₂ := tells_affinity (ends := edgeFaces L) (W := box L 0 (2 * n + 1) 0 n)
      (A := box L 0 n n n) (S := box L (n + 1) (2 * n + 1) n n) hq₁
    have h₃ : box L 0 n n n ∪ box L (n + 1) (2 * n + 1) n n = box L 0 (2 * n + 1) n n := by
      ext v
      simp only [Set.mem_union, mem_box]
      omega
    rw [h₃] at h₂
    refine (Tells.of_hook_gaps (a := 0) (b := 2 * n) ⟨hq, by linarith⟩ (by omega) (by omega)
      (by omega) (by omega) le_rfl fun z _ hz => h₂.hook_of_half ⟨hq, by linarith⟩ hL hz).mono
      subset_rfl (fun v hv => ?_) (fun v hv => ?_) ?_
    · rw [mem_leftHook] at hv; rw [mem_box]; omega
    · have h₅ : ((2 * n : ℕ) : ZMod L).val = 2 * n := ZMod.val_natCast_of_lt (by omega)
      rw [mem_rightHook] at hv; rw [mem_box]; omega
    · rw [lt_div_iff₀ (by positivity)] at h₁
      rw [Nat.sub_zero]
      push_cast
      linarith
  refine le_trans ?_ (key _ _ _ (seen (fun _ => q) (inside (edgeFaces L) (box L 0 (2 * n + 1) 0 n)))
    _ _ fun e => ?_)
  · refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow (by positivity) h₁ hk₀.le)
    rw [← Real.div_rpow (by norm_num) (Nat.cast_nonneg _), div_div]
  · by_cases he : e ∈ H
    · rw [seen, seen, if_pos he, if_pos (hH he)]
      exact .inr (.inr ⟨⟨hq.le, le_rfl⟩, le_rfl, hp.le⟩)
    · have := seen_mem hq₁ (inside (edgeFaces L) (box L 0 (2 * n + 1) 0 n)) e
      exact .inr (.inl ⟨⟨this.1.le, this.2.le⟩, if_neg he⟩)

/-- **The affinity of a single gap** as the mean square root of the likelihood ratio. -/
theorem exists_div_pow_le_sum {q p : ℝ} (hq : 0 < q) (hqp : q < p) (hp : p < 1 / 2) :
    ∃ k : ℝ, 0 < k ∧ k < 1 ∧ ∃ δ > 0, ∀ (L n : ℕ) [NeZero L] (s : ℕ → ℕ) (J : ℕ), 1 ≤ s J →
      s J ≤ n → 2 * n + 3 ≤ L →
      (∃ (L₀ : ℕ) (_ : NeZero L₀), 2 * s J + 2 ≤ L₀ ∧
        ¬RectTells L₀ q (2 * s J) (s J) (1 / 4000)) →
      δ / (s J : ℝ) ^ k ≤ ∑ c, noise (fun _ => p) c * √(lowerRatio L n p s c J) := by
  obtain ⟨k, hk₀, hk₁, δ, hδ, key⟩ := exists_div_pow_le_affinity hq hqp hp
  refine ⟨k, hk₀, hk₁, δ, hδ, fun L n _ s J hJ hn hL h => ?_⟩
  have hp₁ : 0 < p ∧ p < 1 := ⟨hq.trans hqp, by linarith⟩
  have h₁ := noiseMean_rightDisc (L := 2 * n + 3) (L' := L) (i := 0) (j := n) hp₁ hL (by omega)
    (by omega) (by omega) (s := fun _ : Unit => s J) (fun _ => hn) fun r => √(r ())
  have h₂ := noiseMean_rightDisc (L := 2 * n + 3) (L' := 2 * s J + 3) (i := 0) (j := n) hp₁ le_rfl
    (by omega) (by omega) (by omega) (s := fun _ : Unit => s J) (fun _ => le_rfl) fun r => √(r ())
  refine (key (s J) hJ h (2 * s J + 3) le_rfl (lowerDisc _ (s J) (s J)) ?_).trans_eq ?_
  · refine Set.sdiff_subset.trans (inside_mono fun v hv => ?_)
    rw [mem_box] at *
    omega
  · rw [← noiseMean_sqrt_toldRatio fun _ => hp₁, ← h₂, h₁]
    rfl

end ComparisonTheorems.RandomBond
