/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Bord.Map
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.Carried
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The signs with which tuples of vectors cover a point

Of the tuples of `k` vectors that omit one of `k + 1` vectors in the plane of a simplex, those
that cover a general point do so with signs that cancel: the point lies on a segment of
coefficients, and its two ends are the tuples that cover it.

## Main results

* `DefectTQFT.StratifiedComplex.hitSign_comp_perm`: the sign of a permuted tuple;
* `DefectTQFT.StratifiedComplex.sum_hitSign_succAbove`: the cancellation;
* `DefectTQFT.StratifiedComplex.hitSign_eq_sum_update`: the cancellation at a further vector;
* `DefectTQFT.StratifiedComplex.hitSign_eq_zero`: tuples in a proper face cover with sign zero.
-/

open Finset

noncomputable section

namespace DefectTQFT.StratifiedComplex

variable {k : ℕ} {t : Finset ℕ} {ht : t.card = k} {y : ℕ → ℝ}

theorem hitSign_of_exists {p : Fin k → ℕ → ℝ}
    (h : ∃ a : Fin k → ℝ, (∀ i, 0 < a i) ∧ ∑ i, a i • p i = y) :
    hitSign t ht y p = (SignType.sign (frameDet t ht p) : ℤ) := by
  rw [hitSign]
  exact if_pos h

theorem hitSign_of_not_exists {p : Fin k → ℕ → ℝ}
    (h : ¬ ∃ a : Fin k → ℝ, (∀ i, 0 < a i) ∧ ∑ i, a i • p i = y) :
    hitSign t ht y p = 0 := by
  rw [hitSign]
  exact if_neg h

theorem hitSign_of_det_eq_zero {p : Fin k → ℕ → ℝ} (h : frameDet t ht p = 0) :
    hitSign t ht y p = 0 := by
  by_cases h' : ∃ a : Fin k → ℝ, (∀ i, 0 < a i) ∧ ∑ i, a i • p i = y
  · rw [hitSign_of_exists h', h, sign_zero]
    rfl
  · exact hitSign_of_not_exists h'

/-- Permuting a tuple multiplies its sign by that of the permutation. -/
theorem hitSign_comp_perm (p : Fin k → ℕ → ℝ) (σ : Equiv.Perm (Fin k)) :
    hitSign t ht y (p ∘ σ) = (Equiv.Perm.sign σ : ℤ) * hitSign t ht y p := by
  have hiff : (∃ a : Fin k → ℝ, (∀ i, 0 < a i) ∧ ∑ i, a i • (p ∘ σ) i = y) ↔
      ∃ a : Fin k → ℝ, (∀ i, 0 < a i) ∧ ∑ i, a i • p i = y := by
    refine ⟨fun ⟨a, ha, hs⟩ => ⟨a ∘ σ.symm, fun i => ha _, ?_⟩,
      fun ⟨a, ha, hs⟩ => ⟨a ∘ σ, fun i => ha _, ?_⟩⟩
    · rw [← hs]
      exact Fintype.sum_equiv σ.symm _ _ fun i => by simp
    · rw [← hs]
      exact Fintype.sum_equiv σ _ _ fun i => rfl
  have hdet : frameDet t ht (p ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * frameDet t ht p :=
    Matrix.det_permute σ (Matrix.of fun a b => p a (t.orderEmbOfFin ht b))
  by_cases h : ∃ a : Fin k → ℝ, (∀ i, 0 < a i) ∧ ∑ i, a i • p i = y
  · rw [hitSign_of_exists h, hitSign_of_exists (hiff.2 h), hdet, sign_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [hs] <;> simp
  · rw [hitSign_of_not_exists h, hitSign_of_not_exists (mt hiff.1 h), mul_zero]

/-- A tuple with all its vectors in a proper face covers with sign zero. -/
theorem hitSign_eq_zero {p : Fin k → ℕ → ℝ} {v : ℕ} (hv : v ∈ t) (hp : ∀ i, p i v = 0) :
    hitSign t ht y p = 0 := by
  refine hitSign_of_det_eq_zero ?_
  obtain ⟨j, rfl⟩ : ∃ j, t.orderEmbOfFin ht j = v :=
    Set.mem_range.1 (by rw [range_orderEmbOfFin]; exact hv)
  exact Matrix.det_eq_zero_of_column_eq_zero j hp

/-- On a line of coefficients through those of a point with total change zero, an end at which
the coefficient `i` vanishes and grows gives one at which another vanishes and falls. -/
theorem exists_coefficients_falling {m : Type*} [Fintype m] [DecidableEq m] {c μ : m → ℝ}
    (hc : ∑ i, c i = 0) {i : m} (hi : 0 < c i) {s : ℝ}
    (h0 : μ i + s * c i = 0) (hpos : ∀ j, j ≠ i → 0 < μ j + s * c j) :
    ∃ j s', c j < 0 ∧ μ j + s' * c j = 0 ∧ ∀ l, 0 ≤ μ l + s' * c l := by
  have hne : (univ.filter fun j => c j < 0).Nonempty := by
    by_contra h
    have h' : ∀ j, 0 ≤ c j := fun j => not_lt.1 fun hj => h ⟨j, by simp [hj]⟩
    have := (sum_eq_zero_iff_of_nonneg fun j _ => h' j).1 hc i (mem_univ i)
    linarith
  obtain ⟨j, hj, hmin⟩ := exists_min_image _ (fun j => μ j / -c j) hne
  have hjn : c j < 0 := (mem_filter.1 hj).2
  refine ⟨j, μ j / -c j, hjn, ?_, fun l => ?_⟩
  · rw [div_mul_eq_mul_div, div_neg, mul_div_assoc, div_self hjn.ne, mul_one, add_neg_cancel]
  have hsle : s ≤ μ j / -c j := by
    rw [le_div_iff₀ (neg_pos.2 hjn)]
    have := hpos j fun h => by rw [h] at hjn; linarith
    linarith
  rcases lt_or_ge (c l) 0 with hl | hl
  · have h1 := hmin l (mem_filter.2 ⟨mem_univ l, hl⟩)
    rw [div_le_div_iff₀ (neg_pos.2 hjn) (neg_pos.2 hl)] at h1
    rw [div_mul_eq_mul_div]
    have : μ l + μ j * c l / -c j = (μ l * -c j + μ j * c l) / -c j := by
      rw [add_div, mul_div_cancel_right₀ _ (neg_pos.2 hjn).ne', mul_div_assoc]
    rw [this]
    exact div_nonneg (by linarith) (neg_pos.2 hjn).le
  · rcases eq_or_ne l i with rfl | hli
    · nlinarith
    · nlinarith [hpos l hli]

/-- The signed tuples that omit one of `k + 1` vectors cancel over a general point. -/
theorem sum_hitSign_succAbove (v : Fin (k + 1) → ℕ → ℝ)
    (hv : ∀ i, ∑ l ∈ t, v i l = 1 ∧ ∀ l ∉ t, v i l = 0)
    (hgen : IsGeneralPoint y (Set.range v) k) :
    ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) * hitSign t ht y (v ∘ i.succAbove) = 0 := by
  classical
  let D : Fin (k + 1) → ℝ := fun i => frameDet t ht (v ∘ i.succAbove)
  by_cases hall : ∀ i, D i = 0
  · exact sum_eq_zero fun i _ => by rw [hitSign_of_det_eq_zero (hall i), mul_zero]
  push Not at hall
  obtain ⟨i₀, hi₀⟩ := hall
  -- the relation between the vectors
  let c : Fin (k + 1) → ℝ := fun i => (-1) ^ (i : ℕ) * D i
  have hrel : ∑ i, c i • v i = 0 := by
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    by_cases hl : l ∈ t
    swap
    · exact sum_eq_zero fun i _ => by rw [(hv i).2 l hl, mul_zero]
    obtain ⟨b, rfl⟩ : ∃ b, t.orderEmbOfFin ht b = l :=
      Set.mem_range.1 (by rw [range_orderEmbOfFin]; exact hl)
    let N : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.of fun i =>
      Fin.cons (v i (t.orderEmbOfFin ht b)) fun b' => v i (t.orderEmbOfFin ht b')
    have hN : N.det = 0 := Matrix.det_zero_of_column_eq (Fin.succ_ne_zero b).symm fun i => by
      simp [N]
    rw [Matrix.det_succ_column_zero] at hN
    rw [← hN]
    refine sum_congr rfl fun i _ => ?_
    simp only [c, D, N, frameDet, Matrix.of_apply, Fin.cons_zero]
    rw [show (Matrix.of fun i => (Fin.cons (v i (t.orderEmbOfFin ht b))
        fun b' => v i (t.orderEmbOfFin ht b') : Fin (k + 1) → ℝ)).submatrix i.succAbove Fin.succ =
      Matrix.of fun a b' => (v ∘ i.succAbove) a (t.orderEmbOfFin ht b') from
        Matrix.ext fun a b' => by simp]
    ring
  have hc0 : c i₀ ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hi₀
  have hcsum : ∑ i, c i = 0 := by
    have h := congrArg (fun f : ℕ → ℝ => ∑ l ∈ t, f l) hrel
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sum_const_zero] at h
    rw [sum_comm] at h
    simpa [← mul_sum, fun i => (hv i).1] using h
  have hindep : LinearIndependent ℝ (v ∘ i₀.succAbove) := linearIndependent_of_frameDet_ne_zero hi₀
  -- all relations are multiples of this one
  have hker : ∀ a : Fin (k + 1) → ℝ, ∑ i, a i • v i = 0 → ∀ i, a i = a i₀ / c i₀ * c i := by
    intro a ha i
    have hb : ∑ i, (a i - a i₀ / c i₀ * c i) • v i = 0 := by
      simp only [sub_smul, sum_sub_distrib, mul_smul, ← smul_sum, ha, hrel, smul_zero, sub_zero]
    rw [Fin.sum_univ_succAbove _ i₀, div_mul_cancel₀ _ hc0, sub_self, zero_smul, zero_add] at hb
    have h0 := Fintype.linearIndependent_iff.1 hindep _ hb
    rcases Fin.eq_self_or_eq_succAbove i₀ i with rfl | ⟨j, rfl⟩
    · rw [div_mul_cancel₀ _ hc0]
    · linarith [h0 j]
  -- positive coefficients
  let P : Fin (k + 1) → Prop := fun i => ∃ a : Fin (k + 1) → ℝ,
    a i = 0 ∧ (∀ j, j ≠ i → 0 < a j) ∧ ∑ j, a j • v j = y
  have hP : ∀ i, (∃ a : Fin k → ℝ, (∀ j, 0 < a j) ∧ ∑ j, a j • (v ∘ i.succAbove) j = y) ↔ P i := by
    intro i
    refine ⟨fun ⟨a, ha, hs⟩ => ⟨i.insertNth 0 a, Fin.insertNth_apply_same .., fun j hj => ?_, ?_⟩,
      fun ⟨a, hi, ha, hs⟩ => ⟨a ∘ i.succAbove, fun j => ha _ (i.succAbove_ne j), ?_⟩⟩
    · obtain ⟨j', rfl⟩ := (Fin.eq_self_or_eq_succAbove i j).resolve_left hj
      rw [Fin.insertNth_apply_succAbove]
      exact ha j'
    · rw [Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same, zero_smul, zero_add]
      simpa using hs
    · rw [← hs, Fin.sum_univ_succAbove (fun j => a j • v j) i, hi, zero_smul, zero_add]
      rfl
  have htwo : ∀ a : Fin (k + 1) → ℝ, ∑ j, a j • v j = y → ∀ i j, i ≠ j → a i = 0 → a j ≠ 0 := by
    intro a ha i j hij hai haj
    refine hgen (((univ.erase i).erase j).image v) ?_ ?_ ?_
    · rw [coe_image]
      exact Set.image_subset_range _ _
    · refine card_image_le.trans_lt ?_
      rw [card_erase_of_mem (mem_erase.2 ⟨hij.symm, mem_univ _⟩), card_erase_of_mem (mem_univ _),
        card_univ, Fintype.card_fin]
      have h2 : 2 ≤ k + 1 :=
        (card_pair hij).symm.trans_le ((card_le_univ _).trans_eq (Fintype.card_fin _))
      omega
    · rw [← ha, ← Finset.sum_subset (subset_univ ((univ.erase i).erase j)) fun l _ hl => ?_]
      · exact Submodule.sum_mem _ fun l hl =>
          Submodule.smul_mem _ _ (Submodule.subset_span (mem_coe.2 (mem_image_of_mem v hl)))
      · simp only [mem_erase, mem_univ, and_true, ne_eq, not_and, not_not] at hl
        rcases em (l = j) with rfl | h
        · rw [haj, zero_smul]
        · rw [hl h, hai, zero_smul]
  have hsign : ∀ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) * hitSign t ht y (v ∘ i.succAbove) =
      (if P i ∧ 0 < c i then 1 else 0) - if P i ∧ c i < 0 then 1 else 0 := by
    intro i
    by_cases hPi : P i
    swap
    · rw [hitSign_of_not_exists (mt (hP i).1 hPi), mul_zero, if_neg (mt And.left hPi),
        if_neg (mt And.left hPi), sub_zero]
    rw [hitSign_of_exists ((hP i).2 hPi)]
    simp only [hPi, true_and, c]
    change (-1 : ℤ) ^ (i : ℕ) * (SignType.sign (D i) : ℤ) = _
    rcases neg_one_pow_eq_or ℝ (i : ℕ) with h | h <;>
      rcases lt_trichotomy (D i) 0 with hd | hd | hd <;>
      rcases neg_one_pow_eq_or ℤ (i : ℕ) with h' | h' <;>
      first
        | (simp [h, h', hd, sign_neg, sign_pos, hd.not_gt]; done)
        | (exfalso; rcases Nat.even_or_odd (i : ℕ) with he | he <;>
            norm_num [he.neg_one_pow] at *)
  simp only [hsign, sum_sub_distrib, sum_boole]
  -- each kind of end is unique
  have huniq : ∀ σ : ℝ, ∀ i j, P i → P j → 0 < σ * c i → 0 < σ * c j → i = j := by
    intro σ i j ⟨a, hai, ha, hsa⟩ ⟨b, hbj, hb, hsb⟩ hci hcj
    by_contra hij
    obtain ⟨d, hd⟩ : ∃ d, ∀ l, b l - a l = d * c l :=
      ⟨(b i₀ - a i₀) / c i₀, hker (fun l => b l - a l) (by
        simp only [sub_smul, sum_sub_distrib, hsa, hsb, sub_self])⟩
    have h1 := hd i
    have h2 := hd j
    rw [hai, sub_zero] at h1
    rw [hbj, zero_sub] at h2
    have h3 : 0 < b i * (σ * σ) := mul_pos (hb i hij) (mul_self_pos.2 fun h => by simp [h] at hci)
    have h4 : 0 < a j * (σ * σ) :=
      mul_pos (ha j (Ne.symm hij)) (mul_self_pos.2 fun h => by simp [h] at hci)
    rcases lt_trichotomy 0 (d * σ) with hds | hds | hds
    · nlinarith [mul_pos hds hcj]
    · nlinarith
    · nlinarith [mul_pos_of_neg_of_neg hds (neg_neg_of_pos hci)]
  have hexists : ∀ σ : ℝ, σ ≠ 0 → ∀ i, P i → 0 < σ * c i → ∃ j, P j ∧ σ * c j < 0 := by
    intro σ hσ i ⟨a, hai, ha, hsa⟩ hci
    obtain ⟨j, s, hj, hj0, hnn⟩ := exists_coefficients_falling (c := fun l => σ * c l) (μ := a)
      (by rw [← mul_sum, hcsum, mul_zero]) hci (s := 0) (by simp [hai])
      (fun l hl => by simpa using ha l hl)
    have hsum : ∑ l, (a l + s * (σ * c l)) • v l = y := by
      simp only [add_smul, sum_add_distrib, mul_smul, ← smul_sum, hrel, smul_zero, add_zero, hsa]
    exact ⟨j, ⟨_, hj0, fun l hl => (hnn l).lt_of_ne
      (htwo _ hsum j l hl.symm hj0).symm, hsum⟩, hj⟩
  let Ppos := univ.filter fun i => P i ∧ 0 < c i
  let Pneg := univ.filter fun i => P i ∧ c i < 0
  have h1 : Ppos.card ≤ 1 := card_le_one.2 fun i hi j hj =>
    huniq 1 i j (mem_filter.1 hi).2.1 (mem_filter.1 hj).2.1 (by simpa using (mem_filter.1 hi).2.2)
      (by simpa using (mem_filter.1 hj).2.2)
  have h2 : Pneg.card ≤ 1 := card_le_one.2 fun i hi j hj =>
    huniq (-1) i j (mem_filter.1 hi).2.1 (mem_filter.1 hj).2.1
      (by simpa using (mem_filter.1 hi).2.2) (by simpa using (mem_filter.1 hj).2.2)
  have h3 : Ppos.Nonempty ↔ Pneg.Nonempty := by
    refine ⟨fun ⟨i, hi⟩ => ?_, fun ⟨i, hi⟩ => ?_⟩
    · obtain ⟨j, hj, hjc⟩ := hexists 1 one_ne_zero i (mem_filter.1 hi).2.1
        (by simpa using (mem_filter.1 hi).2.2)
      exact ⟨j, mem_filter.2 ⟨mem_univ j, hj, by simpa using hjc⟩⟩
    · obtain ⟨j, hj, hjc⟩ := hexists (-1) (by norm_num) i (mem_filter.1 hi).2.1
        (by simpa using (mem_filter.1 hi).2.2)
      exact ⟨j, mem_filter.2 ⟨mem_univ j, hj, by simpa using hjc⟩⟩
  have h4 : Ppos.card = Pneg.card := by
    rcases Ppos.eq_empty_or_nonempty with h | h
    · rw [h, card_empty, eq_comm, card_eq_zero, ← not_nonempty_iff_eq_empty, ← h3, h]
      exact not_nonempty_empty
    · have := h.card_pos
      have := (h3.1 h).card_pos
      omega
  rw [sub_eq_zero]
  exact_mod_cast h4

/-- Over a general point a tuple covers with the total sign of the tuples that a further vector
gives in the places of its members. -/
theorem hitSign_eq_sum_update (g : Fin k → ℕ → ℝ) (u : ℕ → ℝ)
    (hg : ∀ i, ∑ l ∈ t, g i l = 1 ∧ ∀ l ∉ t, g i l = 0)
    (hu : ∑ l ∈ t, u l = 1 ∧ ∀ l ∉ t, u l = 0)
    (hgen : IsGeneralPoint y (insert u (Set.range g)) k) :
    hitSign t ht y g = ∑ j, hitSign t ht y (Function.update g j u) := by
  cases k with
  | zero =>
    rw [card_eq_zero.1 ht, sum_empty] at hu
    exact absurd hu.1 zero_ne_one
  | succ m =>
    have hmove : ∀ j : Fin (m + 1), hitSign t ht y (Fin.cons u g ∘ j.succ.succAbove) =
        (-1 : ℤ) ^ (j : ℕ) * hitSign t ht y (Function.update g j u) := fun j => by
      rw [show Fin.cons u g ∘ j.succ.succAbove = Function.update g j u ∘ ⇑j.cycleRange.symm from
        funext fun i => by
          cases i using Fin.cases <;> simp [Function.update_of_ne, Fin.succAbove_ne],
        hitSign_comp_perm, Equiv.Perm.sign_symm, Fin.sign_cycleRange]
      simp
    have h := sum_hitSign_succAbove (ht := ht) (y := y) (Fin.cons u g)
      (Fin.cases hu hg)
      (by rwa [Fin.range_cons])
    rw [Fin.sum_univ_succ, Fin.succAbove_zero, show Fin.cons u g ∘ Fin.succ = g from
      Fin.cons_comp_succ (α := ℕ → ℝ) u g, sum_congr rfl fun j _ => by
        rw [hmove j, Fin.val_succ, pow_succ, ← mul_assoc, mul_right_comm _ (-1 : ℤ), ← mul_pow,
          neg_mul_neg, one_mul, one_pow, one_mul, neg_one_mul]] at h
    rw [Fin.val_zero, pow_zero, one_mul, sum_neg_distrib] at h
    linarith

end DefectTQFT.StratifiedComplex
