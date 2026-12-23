/-
Changing the times and members of a limiting chain.
-/
import Canon.Lemmas.FloerAnalysis.CPT.Chain
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Analysis.Normed.Group.Real

/-!
# Changing a limiting chain

A limit of a chain keeps its meaning when members are changed outside the closed strip, when the
times of one member are changed by a convergent amount, and when a constant member is inserted at
times far from all the others.

## Main results

* `FloerAnalysis.IsChainLimit.congr`: members that agree on the strip.
* `FloerAnalysis.IsChainLimit.retime`: other times for one member.
* `FloerAnalysis.IsChainLimit.insert_const`: a constant member in between.
-/

open Filter Set
open scoped Topology

namespace FloerAnalysis

variable {W : Type*} [MetricSpace W] {f : ℕ → ℝ × ℝ → W} {m : ℕ} {p : Fin (m + 1) → W}
  {v : Fin m → ℝ × ℝ → W} {c : ℕ → Fin m → ℝ}

/-- Members that agree on the closed strip give the same limits. -/
theorem IsChainLimit.congr (h : IsChainLimit f m p v c) {v' : Fin m → ℝ × ℝ → W}
    (hv : ∀ i, EqOn (v' i) (v i) (Icc (0 : ℝ) 1 ×ˢ univ)) : IsChainLimit f m p v' c := by
  refine ⟨h.gap, fun i R ε hε => ?_, fun i ε hε => ?_, fun i ε hε => ?_, h.neck⟩
  · filter_upwards [h.tendsto i R ε hε] with n hn z hz
    rw [hv i ⟨hz.1, mem_univ _⟩]
    exact hn z hz
  · obtain ⟨R, hR⟩ := h.end_bot i ε hε
    exact ⟨R, fun z hz => by rw [hv i ⟨hz.1, mem_univ _⟩]; exact hR z hz⟩
  · obtain ⟨R, hR⟩ := h.end_top i ε hε
    exact ⟨R, fun z hz => by rw [hv i ⟨hz.1, mem_univ _⟩]; exact hR z hz⟩

/-- The times of the member `k` may be changed by a convergent amount; the member is then the
limit seen from the new times. -/
theorem IsChainLimit.retime (h : IsChainLimit f m p v c) (k : Fin m) {c' : ℕ → ℝ} {a : ℝ}
    (ha : Tendsto (fun n => c n k - c' n) atTop (𝓝 a)) {g : ℝ × ℝ → W}
    (hg : ∀ R : ℝ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ stripBox (-R) R,
      dist (f n (z.1, z.2 + c' n)) (g z) < ε)
    (hvk : ContinuousOn (v k) (Icc (0 : ℝ) 1 ×ˢ univ)) :
    (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), g z = v k (z.1, z.2 - a)) ∧
      IsChainLimit f m p (Function.update v k g) fun n => Function.update (c n) k (c' n) := by
  have hga : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), g z = v k (z.1, z.2 - a) := by
    intro z hz
    refine eq_of_forall_dist_le fun ε hε => ?_
    have hε3 : 0 < ε / 3 := by linarith
    have ht : Tendsto (fun n => z.2 + c' n - c n k) atTop (𝓝 (z.2 - a)) :=
      (tendsto_const_nhds.sub ha).congr fun n => by ring
    have hpair : Tendsto (fun n => ((z.1, z.2 + c' n - c n k) : ℝ × ℝ)) atTop
        (𝓝[Icc (0 : ℝ) 1 ×ˢ univ] (z.1, z.2 - a)) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.prodMk_nhds ht,
        Eventually.of_forall fun n => ⟨hz.1, mem_univ _⟩⟩
    obtain ⟨n, h1, h2, h3, h4⟩ := ((hg (|z.2|) _ hε3).and ((h.tendsto k (|z.2 - a| + 1) _ hε3).and
      ((Metric.tendsto_nhds.1 ((hvk (z.1, z.2 - a) ⟨hz.1, mem_univ _⟩).tendsto.comp hpair) _
        hε3).and (Metric.tendsto_nhds.1 ht 1 one_pos)))).exists
    have e1 := h1 z ⟨hz.1, abs_le.1 le_rfl⟩
    have hmem : |z.2 + c' n - c n k| ≤ |z.2 - a| + 1 := by
      rw [Real.dist_eq] at h4
      linarith [abs_sub_abs_le_abs_sub (z.2 + c' n - c n k) (z.2 - a)]
    have e2 := h2 (z.1, z.2 + c' n - c n k) ⟨hz.1, abs_le.1 hmem⟩
    simp only [sub_add_cancel] at e2
    simp only [Function.comp_apply] at h3
    linarith [dist_triangle_left (g z) (v k (z.1, z.2 - a)) (f n (z.1, z.2 + c' n)),
      dist_triangle (f n (z.1, z.2 + c' n)) (v k (z.1, z.2 + c' n - c n k)) (v k (z.1, z.2 - a))]
  refine ⟨hga, fun i j hij => ?_, fun i R ε hε => ?_, fun i ε hε => ?_, fun i ε hε => ?_,
    fun ε hε => ?_⟩
  · rcases eq_or_ne i k with rfl | hi
    · simp only [Function.update_self, Function.update_of_ne hij.ne']
      exact ((h.gap i j hij).atTop_add ha).congr fun n => by ring
    rcases eq_or_ne j k with rfl | hj
    · simp only [Function.update_self, Function.update_of_ne hi]
      exact ((h.gap i j hij).atTop_add ha.neg).congr fun n => by ring
    · simp only [Function.update_of_ne hi, Function.update_of_ne hj]
      exact h.gap i j hij
  · rcases eq_or_ne i k with rfl | hi
    · simpa only [Function.update_self] using hg R ε hε
    · simpa only [Function.update_of_ne hi] using h.tendsto i R ε hε
  · rcases eq_or_ne i k with rfl | hi
    · obtain ⟨R, hR⟩ := h.end_bot i ε hε
      refine ⟨R - a, fun z hz => ?_⟩
      rw [Function.update_self, hga z ⟨hz.1, mem_univ _⟩]
      exact hR _ ⟨hz.1, show z.2 - a ≤ -R by linarith [mem_Iic.1 hz.2]⟩
    · simpa only [Function.update_of_ne hi] using h.end_bot i ε hε
  · rcases eq_or_ne i k with rfl | hi
    · obtain ⟨R, hR⟩ := h.end_top i ε hε
      refine ⟨R + a, fun z hz => ?_⟩
      rw [Function.update_self, hga z ⟨hz.1, mem_univ _⟩]
      exact hR _ ⟨hz.1, show R ≤ z.2 - a by linarith [mem_Ici.1 hz.2]⟩
    · simpa only [Function.update_of_ne hi] using h.end_top i ε hε
  · obtain ⟨R, hR⟩ := h.neck ε hε
    refine ⟨R + |a| + 1, ?_⟩
    filter_upwards [hR, Metric.tendsto_nhds.1 ha 1 one_pos] with n hn hna j z hz h1 h2
    have hdiff : |c n k - c' n| ≤ |a| + 1 := by
      rw [Real.dist_eq] at hna
      linarith [abs_sub_abs_le_abs_sub (c n k - c' n) a]
    have hb := abs_le.1 hdiff
    refine hn j z hz (fun i hi => ?_) fun i hi => ?_
    · have := h1 i hi
      rcases eq_or_ne i k with rfl | hik
      · rw [Function.update_self] at this
        linarith [hb.2]
      · rw [Function.update_of_ne hik] at this
        linarith [abs_nonneg a]
    · have := h2 i hi
      rcases eq_or_ne i k with rfl | hik
      · rw [Function.update_self] at this
        linarith [hb.1]
      · rw [Function.update_of_ne hik] at this
        linarith [abs_nonneg a]

/-- The value of an index after a gap is closed or opened. -/
theorem val_predAbove_succAbove (k : Fin (m + 1)) (j : Fin (m + 2)) (i : Fin m) :
    ((k.predAbove j : ℕ) = if (k : ℕ) < j then (j : ℕ) - 1 else j) ∧
      ((k.succAbove i : ℕ) = if (i : ℕ) < k then (i : ℕ) else i + 1) := by
  constructor
  · unfold Fin.predAbove
    simp only [Fin.lt_def, Fin.val_castSucc]
    split_ifs <;> simp
  · unfold Fin.succAbove
    simp only [Fin.lt_def, Fin.val_castSucc]
    split_ifs <;> simp

/-- A constant member may be inserted at times that drift away from all the others. -/
theorem IsChainLimit.insert_const (h : IsChainLimit f m p v c) (k : Fin (m + 1)) {c' : ℕ → ℝ}
    (hlt : ∀ i : Fin m, i.castSucc < k → Tendsto (fun n => c' n - c n i) atTop atTop)
    (hge : ∀ i : Fin m, k ≤ i.castSucc → Tendsto (fun n => c n i - c' n) atTop atTop) :
    IsChainLimit f (m + 1) (fun j => p (k.predAbove j))
      (Fin.insertNth k (fun _ => p k) v : Fin (m + 1) → ℝ × ℝ → W)
      fun n => (Fin.insertNth k (c' n) (c n) : Fin (m + 1) → ℝ) := by
  refine ⟨fun i j hij => ?_, fun i R ε hε => ?_, fun i ε hε => ?_, fun i ε hε => ?_,
    fun ε hε => ?_⟩
  · induction i using Fin.succAboveCases k <;> induction j using Fin.succAboveCases k
    · exact absurd hij (lt_irrefl _)
    · rename_i j
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      exact hge j (Fin.lt_succAbove_iff_le_castSucc k j |>.1 hij)
    · rename_i i
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      exact hlt i (Fin.succAbove_lt_iff_castSucc_lt k i |>.1 hij)
    · rename_i i j
      simp only [Fin.insertNth_apply_succAbove]
      exact h.gap i j (Fin.succAbove_lt_succAbove_iff.1 hij)
  · induction i using Fin.succAboveCases k
    · simp only [Fin.insertNth_apply_same]
      obtain ⟨R', hR'⟩ := h.neck ε hε
      filter_upwards [hR', eventually_all.2 fun i : Fin m => (eventually_imp_distrib_left.2
          fun hi : i.castSucc < k => (hlt i hi).eventually_ge_atTop (R + R')),
        eventually_all.2 fun i : Fin m => (eventually_imp_distrib_left.2
          fun hi : k ≤ i.castSucc => (hge i hi).eventually_ge_atTop (R + R'))] with n hn h1 h2 z hz
      refine hn k _ ⟨hz.1, mem_univ _⟩ (fun i hi => ?_) fun i hi => ?_
      · linarith [h1 i hi, hz.2.1]
      · linarith [h2 i hi, hz.2.2]
    · rename_i i
      simpa only [Fin.insertNth_apply_succAbove] using h.tendsto i R ε hε
  · induction i using Fin.succAboveCases k
    · exact ⟨0, fun z _ => by simp [hε]⟩
    · rename_i i
      obtain ⟨R, hR⟩ := h.end_bot i ε hε
      refine ⟨R, fun z hz => ?_⟩
      rw [Fin.insertNth_apply_succAbove]
      have e : k.predAbove (k.succAbove i).castSucc = i.castSucc := by
        obtain ⟨h1, h2⟩ := val_predAbove_succAbove k (k.succAbove i).castSucc i
        simp only [Fin.val_castSucc, h2] at h1
        rw [Fin.ext_iff, Fin.val_castSucc, h1]
        split_ifs <;> omega
      rw [e]
      exact hR z hz
  · induction i using Fin.succAboveCases k
    · exact ⟨0, fun z _ => by simp [hε]⟩
    · rename_i i
      obtain ⟨R, hR⟩ := h.end_top i ε hε
      refine ⟨R, fun z hz => ?_⟩
      rw [Fin.insertNth_apply_succAbove]
      have e : k.predAbove (k.succAbove i).succ = i.succ := by
        obtain ⟨h1, h2⟩ := val_predAbove_succAbove k (k.succAbove i).succ i
        simp only [Fin.val_succ, h2] at h1
        rw [Fin.ext_iff, Fin.val_succ, h1]
        split_ifs <;> omega
      rw [e]
      exact hR z hz
  · obtain ⟨R, hR⟩ := h.neck ε hε
    refine ⟨R, ?_⟩
    filter_upwards [hR] with n hn j z hz h1 h2
    refine hn _ z hz (fun i hi => ?_) fun i hi => ?_
    · have := h1 (k.succAbove i) (by
        obtain ⟨e1, e2⟩ := val_predAbove_succAbove k j i
        rw [Fin.lt_def, Fin.val_castSucc, e1] at hi
        rw [Fin.lt_def, Fin.val_castSucc, e2]
        split_ifs at hi ⊢ <;> omega)
      rwa [Fin.insertNth_apply_succAbove] at this
    · have := h2 (k.succAbove i) (by
        obtain ⟨e1, e2⟩ := val_predAbove_succAbove k j i
        rw [Fin.le_def, Fin.val_castSucc, e1] at hi
        rw [Fin.le_def, Fin.val_castSucc, e2]
        split_ifs at hi ⊢ <;> omega)
      rwa [Fin.insertNth_apply_succAbove] at this

end FloerAnalysis
