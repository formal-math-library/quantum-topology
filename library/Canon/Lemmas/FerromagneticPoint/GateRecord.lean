/-
A column with a gate falls into two parts.
-/
import Canon.Lemmas.FerromagneticPoint.GateErrors
import Canon.Lemmas.FerromagneticPoint.Gates

/-!
# A column with a gate falls into two parts

If a gap in a told column is a gate up to a large scale, then the bonds within this distance say
hardly anything about the relative sign of the two parts of the column.  So on a gate of a smaller
scale the best guess from fewer bonds errs at least as often as there are gates of the large scale.

## Main results

* `ComparisonTheorems.RandomBond.le_setError_of_mem_gate`: the error of the best guess on a gate.
* `ComparisonTheorems.RandomBond.le_noiseMean_gate`: the same in a smaller window.
-/

open Finset Real
open scoped Classical
open ToricCode (edgeFaces)

namespace ComparisonTheorems.RandomBond

section Ratio

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] {ends : E → V × V} {p : E → ℝ}
  {K K' U U' A B : Set V} {S : Set E} {q t : ℝ}

/-- Told spins away from the window do not matter. -/
theorem toldRatio_congr (hp : ∀ e, 0 < p e ∧ p e < 1) (hK : ∀ v ∈ touched ends S, v ∈ K ↔ v ∈ K')
    (hU : ∀ v ∈ touched ends S, v ∈ U ↔ v ∈ U') (c : E → ZMod 2) :
    toldRatio ends (seen p S) K U c = toldRatio ends (seen p S) K' U' c := by
  have h := toldRatio_comp (ends := ends) (ends' := ends) hp hp (Set.injOn_id S) (fun _ _ => rfl)
    (fun e _ => .inl rfl) (Set.injOn_id _) hK hU c
  rw [Set.image_id] at h
  exact h.symm

/-- One bond says little. -/
theorem mul_noise_seen_le (hq : 0 < q ∧ q < 1 / 2) {e₀ : E} {g : E → ZMod 2}
    (hg : ∀ e ∈ S, e ≠ e₀ → g e = 0) (c : E → ZMod 2) :
    q * noise (seen (fun _ => q) S) c ≤ (1 - q) * noise (seen (fun _ => q) S) (c + g) := by
  have h1 : ∀ c : E → ZMod 2, noise (seen (fun _ => q) S) c =
      (if c e₀ = 0 then 1 - seen (fun _ => q) S e₀ else seen (fun _ => q) S e₀) *
        ∏ e ∈ univ.erase e₀, if c e = 0 then 1 - seen (fun _ => q) S e else
          seen (fun _ => q) S e := fun c => (mul_prod_erase univ _ (mem_univ e₀)).symm
  have h2 : ∀ e ∈ univ.erase e₀, (if (c + g) e = 0 then 1 - seen (fun _ => q) S e else
      seen (fun _ => q) S e) = if c e = 0 then 1 - seen (fun _ => q) S e else
        seen (fun _ => q) S e := fun e he => by
    by_cases heS : e ∈ S
    · rw [Pi.add_apply, hg e heS (ne_of_mem_erase he), add_zero]
    · simp only [seen, if_neg heS]
      norm_num
  rw [h1, h1, prod_congr rfl h2, ← mul_assoc, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun e _ => ?_)
  · simp only [seen]
    split_ifs <;> nlinarith
  · simp only [seen]
    split_ifs <;> linarith

/-- The likelihood ratio from bonds of which only one has ends of different signs. -/
theorem toldRatio_mem (hq : 0 < q ∧ q < 1 / 2) {e₀ : E}
    (hU : ∀ e ∈ S, e ≠ e₀ → border ends U e = 0) (c : E → ZMod 2) :
    q ≤ (1 - q) * toldRatio ends (seen (fun _ => q) S) K U c ∧
      q * toldRatio ends (seen (fun _ => q) S) K U c ≤ 1 - q := by
  have h1 : ∀ c, q * toldWeight ends (seen (fun _ => q) S) K c ≤
      (1 - q) * toldWeight ends (seen (fun _ => q) S) K (c + border ends U) := fun c => by
    rw [toldWeight_eq_sum, toldWeight_eq_sum, mul_sum, mul_sum]
    refine sum_le_sum fun σ _ => ?_
    rw [add_right_comm]
    exact mul_noise_seen_le hq hU _
  have h2 : 0 < toldWeight ends (seen (fun _ => q) S) K c :=
    toldWeight_pos (seen_mem (fun _ => ⟨hq.1, by linarith⟩) S) c
  have h3 := h1 (c + border ends U)
  rw [border_add_border] at h3
  rw [toldRatio, ← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ h2, div_le_iff₀ h2]
  exact ⟨h1 c, h3⟩

/-- The error of the best guess in terms of the likelihood ratio. -/
theorem le_setError (hp : ∀ e, 0 < p e ∧ p e < 1) (hq : 0 < q) (ht : t ≤ 1) {c : E → ZMod 2}
    (h : q * t ≤ (1 - q) * toldRatio ends p (A ∪ B) A c)
    (h' : q * t * toldRatio ends p (A ∪ B) A c ≤ 1 - q) : q * t ≤ setError ends p A B c := by
  have h1 := toldWeight_pos (ends := ends) (K := A ∪ B) hp c
  have h2 := toldWeight_pos (ends := ends) (K := A ∪ B) hp (c + border ends A)
  have h3 := mul_le_of_le_one_right hq.le ht
  rw [toldRatio, ← mul_div_assoc, le_div_iff₀ h1] at h
  rw [toldRatio, ← mul_div_assoc, div_le_iff₀ h1] at h'
  rw [setError, le_div_iff₀ (add_pos h1 h2), le_min_iff]
  constructor <;> nlinarith

end Ratio

variable {L L' i j k n N x₁ x₂ y₁ y₂ : ℕ} [NeZero L] {q C : ℝ} {s : ℕ → ℕ} {ψ : ℕ → ℝ}
  {c : ZMod L × ZMod L × Fin 2 → ZMod 2}

/-- **On a gate the two parts of the column do not know each other.** -/
theorem le_setError_of_mem_gate (hq : 0 < q ∧ q < 1 / 2) (hi : i + s n + 2 ≤ L)
    (hj : j + s n + 3 ≤ L) (hc : c ∈ gate L i j q s C ψ n) :
    q * exp (-2 * C) ≤ setError (edgeFaces L) (seen (fun _ => q) (inside (edgeFaces L)
      (box L (i - s n) (i + s n) (j + 1 - s n) (j + s n)))) (box L i i (j + 1) (j + s n))
        (box L i i (j + 1 - s n) j) c := by
  have hq' : ∀ e : ZMod L × ZMod L × Fin 2, 0 < q ∧ q < 1 := fun _ => ⟨hq.1, by linarith⟩
  set W := box L (i - s n) (i + s n) (j + 1 - s n) (j + s n) with hW
  set A := box L i i (j + 1) (j + s n) with hA
  set K := A ∪ box L i i (j + 1 - s n) j with hK
  have hK' : ∀ v, v ∈ K ↔ v.1.val = i ∧ j + 1 ≤ v.2.val + s n ∧ v.2.val ≤ j + s n := fun v => by
    simp only [hK, hA, Set.mem_union, mem_box]
    omega
  have hval : ∀ e ∈ inside (edgeFaces L) W, _ := fun e he =>
    val_of_mem_inside (by omega) (by omega) he
  -- the bonds in the column
  obtain ⟨T, hT⟩ : ∃ T, T = inside (edgeFaces L) W ∩ inside (edgeFaces L) (column L i) := ⟨_, rfl⟩
  have h1 : inside (edgeFaces L) W = rightDisc L i j (s n) ∪ leftDisc L i j (s n) ∪ T := by
    ext e
    constructor
    · intro he
      have h2 := hval e he
      have h3 := he
      simp only [hT, rightDisc, leftDisc, inside, column, Set.mem_union, Set.mem_sdiff,
        Set.mem_inter_iff, Set.mem_ofPred_eq, mem_box, hW] at *
      omega
    · rintro ((he | he) | he)
      · exact inside_mono (fun v hv => by rw [hW, mem_box] at *; omega) he.1
      · exact inside_mono (fun v hv => by rw [hW, mem_box] at *; omega) he.1
      · exact (hT ▸ he).1
  have hR : ∀ v ∈ touched (edgeFaces L) (rightDisc L i j (s n)),
      v ∈ box L i (i + s n) (j + 1 - s n) (j + s n) := by
    rintro _ ⟨e, he, rfl | rfl⟩
    exacts [he.1.1, he.1.2]
  have hL : ∀ v ∈ touched (edgeFaces L) (leftDisc L i j (s n)),
      v ∈ box L (i - s n) i (j + 1 - s n) (j + s n) := by
    rintro _ ⟨e, he, rfl | rfl⟩
    exacts [he.1.1, he.1.2]
  have hT' : ∀ v ∈ touched (edgeFaces L) T, v ∈ K := by
    rintro _ ⟨e, he, rfl | rfl⟩ <;> rw [hT] at he
    · exact (hK' _).2 ⟨he.2.1, by have := he.1.1; rw [hW, mem_box] at this; omega⟩
    · exact (hK' _).2 ⟨he.2.2, by have := he.1.2; rw [hW, mem_box] at this; omega⟩
  -- the three likelihood ratios
  have h2 : toldRatio (edgeFaces L) (seen (fun _ => q) (inside (edgeFaces L) W)) K A c =
      rightRatio L i j q s c n * leftRatio L i j q s c n *
        toldRatio (edgeFaces L) (seen (fun _ => q) T) K A c := by
    rw [h1, toldRatio_union (Set.disjoint_union_left.2 ⟨?_, ?_⟩) (fun v hv => hT' v hv.2) hq',
      toldRatio_union (disjoint_disc L i j (s n)) (fun v hv => ?_) hq', rightRatio, leftRatio]
    · congr 2
      · refine toldRatio_congr hq' (fun v hv => ?_) (fun v hv => ?_) c
        · have := hR v hv
          rw [hK', column, Set.mem_ofPred_eq]
          rw [mem_box] at this
          omega
        · have := hR v hv
          rw [hA, above, Set.mem_ofPred_eq]
          rw [mem_box] at *
          omega
      · refine toldRatio_congr hq' (fun v hv => ?_) (fun v hv => ?_) c
        · have := hL v hv
          rw [hK', column, Set.mem_ofPred_eq]
          rw [mem_box] at this
          omega
        · have := hL v hv
          rw [hA, above, Set.mem_ofPred_eq]
          rw [mem_box] at *
          omega
    · have h3 := hR v hv.1
      have h4 := hL v hv.2
      rw [hK']
      rw [mem_box] at *
      omega
    · exact Set.disjoint_left.2 fun e he he' => he.2 (hT ▸ he').2
    · exact Set.disjoint_left.2 fun e he he' => he.2 (hT ▸ he').2
  -- the bond in the gap
  obtain ⟨e₀, h3⟩ : ∃ e₀, ∀ e ∈ T, e ≠ e₀ → border (edgeFaces L) A e = 0 := by
    have h3 : ∀ e ∈ T, border (edgeFaces L) A e ≠ 0 → (edgeFaces L e).1.1.val = i ∧
        (edgeFaces L e).1.2.val = j + 1 ∧ (edgeFaces L e).2.1.val = i ∧
          (edgeFaces L e).2.2.val = j := fun e he h => by
      rw [hT] at he
      have h4 := hval e he.1
      have h5 : (edgeFaces L e).1.1.val = i := he.2.1
      have h6 : (edgeFaces L e).2.1.val = i := he.2.2
      have h7 := he.1.1
      have h8 := he.1.2
      simp only [border, cut_apply, Set.indicator, hA, hW, mem_box, Pi.one_apply] at h h7 h8
      split_ifs at h
      · exact absurd (CharTwo.add_self_eq_zero _) h
      · omega
      · omega
      · exact absurd (add_zero _) h
    by_cases h4 : ∃ e₀ ∈ T, border (edgeFaces L) A e₀ ≠ 0
    · obtain ⟨e₀, h4, h5⟩ := h4
      refine ⟨e₀, fun e he hne => by_contra fun h => hne (eq_of_edgeFaces (by omega) (.inl ?_))⟩
      have h6 := h3 e he h
      have h7 := h3 e₀ h4 h5
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> refine ZMod.val_injective L ?_ <;> omega
    · exact ⟨0, fun e he _ => by_contra fun h => h4 ⟨e, he, h⟩⟩
  have h4 := toldRatio_mem (K := K) hq h3 c
  -- the two sides of the column
  have h5 : ∀ S, 0 < toldRatio (edgeFaces L) (seen (fun _ => q) S) (column L i) (above L i j) c :=
    fun S => div_pos (toldWeight_pos (seen_mem hq' S) _) (toldWeight_pos (seen_mem hq' S) _)
  have h6 : 0 < rightRatio L i j q s c n := h5 _
  have h7 : 0 < leftRatio L i j q s c n := h5 _
  have h8 : |log (rightRatio L i j q s c n * leftRatio L i j q s c n)| ≤ 2 * C := by
    rw [log_mul h6.ne' h7.ne']
    rcases hc with ⟨h, h'⟩ | ⟨h, h'⟩ <;> have h := abs_le.1 (h n le_rfl) <;>
      have h' := abs_le.1 (h' n le_rfl) <;> rw [Pi.neg_apply] at * <;> rw [abs_le] <;>
      constructor <;> linarith
  rw [abs_le, ← neg_mul, le_log_iff_exp_le (mul_pos h6 h7), log_le_iff_le_exp (mul_pos h6 h7)] at h8
  have h9 : exp (-2 * C) * exp (2 * C) = 1 := by rw [← exp_add, neg_mul, neg_add_cancel, exp_zero]
  have h10 := exp_pos (-2 * C)
  refine le_setError (seen_mem hq' _) hq.1 (by nlinarith [h8.1.trans h8.2]) ?_ ?_ <;>
    rw [← hK, h2]
  · nlinarith [mul_le_mul h4.1 h8.1 h10.le (hq.1.le.trans h4.1)]
  · have h11 := mul_le_mul ((mul_le_mul_of_nonneg_left h8.2 h10.le).trans_eq h9) h4.2
      (mul_pos hq.1 (div_pos (toldWeight_pos (seen_mem hq' T) _)
        (toldWeight_pos (seen_mem hq' T) _))).le zero_le_one
    linarith

/-- **The error on a gate of a smaller scale**, in a smaller window. -/
theorem le_noiseMean_gate (hq : 0 < q ∧ q < 1 / 2) [NeZero L'] (hs : Monotone s) (hkn : k ≤ n)
    (hN : s n ≤ N) (hL' : 2 * N + 3 ≤ L') (hi : N ≤ i) (hi' : i + N + 2 ≤ L) (hj : N ≤ j + 1)
    (hj' : j + N + 3 ≤ L) (hx₁ : i ≤ x₁ + s n ∧ x₁ + s k ≤ i) (hx₂ : x₂ ≤ i + s n ∧ i + s k ≤ x₂)
    (hy₁ : j + 1 ≤ y₁ + s n ∧ y₁ + s k ≤ j + 1) (hy₂ : y₂ ≤ j + s n ∧ j + s k ≤ y₂) :
    q * exp (-2 * C) * (nearProb (noise fun _ => q) (lowerRatio L' N q s) C ψ n *
      nearProb (noise fun _ => q) (lowerRatio L' N q s) C (-ψ) n) ≤
    noiseMean (seen (fun _ => q) (inside (edgeFaces L) (box L x₁ x₂ y₁ y₂))) fun c =>
      (gate L i j q s C ψ k).indicator 1 c * setError (edgeFaces L)
        (seen (fun _ => q) (inside (edgeFaces L) (box L x₁ x₂ y₁ y₂)))
        (box L i i (j + 1) y₂) (box L i i y₁ j) c := by
  have hq' : ∀ e : ZMod L × ZMod L × Fin 2, 0 < q ∧ q < 1 := fun _ => ⟨hq.1, by linarith⟩
  have hk := hs hkn
  obtain ⟨f, hf⟩ : ∃ f : (ZMod L × ZMod L × Fin 2 → ZMod 2) → ℝ,
      f = (gate L i j q s C ψ k).indicator 1 := ⟨_, rfl⟩
  have h1 : ∀ c, 0 ≤ f c := fun c => hf ▸ Set.indicator_nonneg (fun _ _ => zero_le_one) c
  have h2 : ∀ {c c'}, (c ∈ gate L i j q s C ψ k ↔ c' ∈ gate L i j q s C ψ k) → f c = f c' :=
    fun {c c'} h => by
      simp only [hf, Set.indicator, h, Pi.one_apply]
  rw [← hf]
  refine le_trans ?_ (noiseMean_mul_setError_mono
    (D := inside (edgeFaces L) (box L (i - s n) (i + s n) (j + 1 - s n) (j + s n)))
    (A := box L i i (j + 1) (j + s n)) (S := box L i i (j + 1 - s n) j) hq'
    (inside_mono fun v hv => ?_) (fun v hv => ?_) (fun v hv => ?_)
    (Set.disjoint_left.2 fun v hv hv' => ?_) h1 (fun c c' hc => h2 (mem_gate_congr hs fun e he =>
      hc e ?_)) fun c σ a b ha hb => h2 (add_cut_mem_gate (a := a) (b := b) hs fun v hv hv' => ?_))
  · -- gates of the large scale
    have h3 : ∀ c c' : ZMod L × ZMod L × Fin 2 → ZMod 2, (∀ e ∈ inside (edgeFaces L)
        (box L (i - s n) (i + s n) (j + 1 - s n) (j + s n)), c e = c' e) →
          (c ∈ gate L i j q s C ψ n ↔ c' ∈ gate L i j q s C ψ n) := fun c c' hc =>
      mem_gate_congr hs fun e he => hc e <| by
        rcases he with he | he <;> refine inside_mono (fun v hv => ?_) he.1 <;>
          rw [mem_box] at * <;> omega
    refine (mul_le_mul_of_nonneg_left (sum_gate_mem (hq' 0) hs hN hL' hi hi' hj hj').1
      (mul_pos hq.1 (exp_pos _)).le).trans ?_
    rw [sum_filter, mul_sum]
    refine le_trans (le_of_eq ?_) (noiseMean_mono (seen_mem hq' _) (F := fun c =>
      if c ∈ gate L i j q s C ψ n then q * exp (-2 * C) else 0) fun c => ?_)
    · refine .trans (sum_congr rfl fun c _ => ?_) (noiseMean_congr (p := fun _ => q)
        (fun c c' hc => if_congr (h3 c c' hc) rfl rfl) fun e he => (if_pos he).symm)
      split_ifs <;> ring
    · split_ifs with hc
      · have h4 : f c = 1 := by
          rw [hf]
          exact Set.indicator_of_mem (hc.imp (.imp (fun h m hm => h m (hm.trans hkn))
            fun h m hm => h m (hm.trans hkn)) (.imp (fun h m hm => h m (hm.trans hkn))
            fun h m hm => h m (hm.trans hkn))) 1
        rw [h4, one_mul]
        exact le_setError_of_mem_gate hq (by omega) (by omega) hc
      · exact mul_nonneg (h1 c) (div_nonneg (le_min (toldWeight_pos (seen_mem hq' _) _).le
          (toldWeight_pos (seen_mem hq' _) _).le) (add_pos (toldWeight_pos (seen_mem hq' _) _)
            (toldWeight_pos (seen_mem hq' _) _)).le)
  · rw [mem_box] at *; omega
  · rw [mem_box] at *; omega
  · rw [mem_box] at *; omega
  · rw [mem_box] at *; omega
  · rcases he with he | he <;> refine inside_mono (fun v hv => ?_) he.1 <;> rw [mem_box] at * <;>
      omega
  · split_ifs with h
    · exact ha v (by rw [mem_box] at *; omega)
    · exact hb v (by rw [mem_box] at *; omega)

end ComparisonTheorems.RandomBond
