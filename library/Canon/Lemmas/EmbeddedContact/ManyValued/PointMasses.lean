/-
Functions on a disc that tend to sums of point masses.
-/
import Mathlib.Data.List.GetD
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Sums of point masses as limits

Functions on a disc that vanish off a bounded number of small discs, are nearly non-negative and
have integers as integrals over discs with boundary off their support tend to sums of point masses,
after passing to a subsequence.

## Main results

* `EmbeddedContact.exists_cover_of_volume_le`: coverings by few discs.
* `EmbeddedContact.exists_subseq_tendsto_sum`: the limits.
-/

open Complex MeasureTheory Metric Set Filter Topology
open scoped ENNReal

namespace EmbeddedContact

/-- A set whose neighbourhood has a small area is covered by few discs. -/
theorem exists_cover_of_volume_le {S W : Set ℂ} {ε : ℝ} {M : ℕ} (hε : 0 < ε)
    (hW : ∀ z ∈ S, ball z ε ⊆ W) (hM : volume W ≤ M * volume (ball (0 : ℂ) ε))
    (hS : ∀ z ∈ S, ‖z‖ ≤ 1) :
    ∃ c : Fin M → ℂ, (∀ j, ‖c j‖ ≤ 1) ∧ ∀ z ∈ S, ∃ j, dist z (c j) ≤ 2 * ε := by
  classical
  -- separated sets
  let P (C : Finset ℂ) : Prop := (C : Set ℂ) ⊆ S ∧ (C : Set ℂ).Pairwise fun z w => 2 * ε < dist z w
  have hP (C : Finset ℂ) (hC : P C) : C.card ≤ M := by
    have h₁ : C.card * volume (ball (0 : ℂ) ε) ≤ volume W := by
      have h₂ : volume (⋃ z ∈ C, ball z ε) = ∑ z ∈ C, volume (ball z ε) :=
        measure_biUnion_finset (fun z hz w hw hzw => ball_disjoint_ball (by
          linarith [hC.2 hz hw hzw])) fun _ _ => measurableSet_ball
      have h₃ (z : ℂ) : volume (ball z ε) = volume (ball (0 : ℂ) ε) :=
        Measure.addHaar_ball_center volume z ε
      simp only [h₃, Finset.sum_const, nsmul_eq_mul] at h₂
      rw [← h₂]
      exact measure_mono (iUnion₂_subset fun z hz => hW z (hC.1 hz))
    have h₂ := h₁.trans hM
    rw [ENNReal.mul_le_mul_iff_left (measure_ball_pos _ _ hε).ne' measure_ball_lt_top.ne] at h₂
    exact_mod_cast h₂
  obtain ⟨C, hC, hmax⟩ : ∃ C, P C ∧ ∀ C', P C' → C'.card ≤ C.card := by
    have hb : BddAbove {k | ∃ C, P C ∧ C.card = k} := ⟨M, by rintro _ ⟨C, hC, rfl⟩; exact hP C hC⟩
    obtain ⟨C, hC, hk⟩ := Nat.sSup_mem (s := {k | ∃ C, P C ∧ C.card = k})
      ⟨0, ∅, by simp [P], rfl⟩ hb
    exact ⟨C, hC, fun C' hC' => hk ▸ le_csSup hb ⟨C', hC', rfl⟩⟩
  refine ⟨fun j => C.toList.getD j 0, fun j => ?_, fun z hz => ?_⟩
  · change ‖C.toList.getD j 0‖ ≤ 1
    by_cases hj : (j : ℕ) < C.toList.length
    · rw [List.getD_eq_getElem _ _ hj]
      exact hS _ (hC.1 (Finset.mem_toList.1 (List.getElem_mem hj)))
    · rw [List.getD_eq_default _ _ (not_lt.1 hj), norm_zero]
      exact zero_le_one
  · obtain ⟨w, hw, hzw⟩ : ∃ w ∈ C, dist z w ≤ 2 * ε := by
      by_contra! h
      have hzC : z ∉ C := fun hz => by
        have := h z hz
        rw [dist_self] at this
        linarith
      have := hmax (insert z C) ⟨by
        rw [Finset.coe_insert]
        exact insert_subset hz hC.1, by
        rw [Finset.coe_insert]
        exact hC.2.insert fun w hw _ => ⟨h w hw, dist_comm z w ▸ h w hw⟩⟩
      rw [Finset.card_insert_of_notMem hzC] at this
      omega
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (Finset.mem_toList.2 hw)
    refine ⟨⟨i, (hi.trans_eq C.length_toList).trans_le (hP C hC)⟩, ?_⟩
    change dist z (C.toList.getD i 0) ≤ 2 * ε
    rwa [List.getD_eq_getElem _ _ hi]

/-- Functions on a disc with integral `N` that vanish off few small discs, are nearly non-negative
and have integers as integrals over discs: a subsequence tends to a sum of `N` point masses. -/
theorem exists_subseq_tendsto_sum {t : ℕ → ℂ → ℝ} {S : ℕ → Set ℂ} {η : ℕ → ℝ} {M N : ℕ} {B R : ℝ}
    (hR : 1 < R) (ht : ∀ n, IntegrableOn (t n) (ball 0 R))
    (h0 : ∀ n, ∀ z ∈ ball 0 R, z ∉ S n → t n z = 0) (hB : ∀ n, ∫ z in ball 0 R, |t n z| ≤ B)
    (hneg : Tendsto (fun n => ∫ z in ball 0 R, max (-t n z) 0) atTop (𝓝 0)) {c : ℕ → Fin M → ℂ}
    (hc : ∀ n j, ‖c n j‖ ≤ 1) (hcS : ∀ n, ∀ z ∈ S n, ∃ j, dist z (c n j) ≤ η n)
    (hη : Tendsto η atTop (𝓝 0))
    (hint : ∀ n p r, 0 < r → closedBall p r ⊆ ball 0 R → (∀ z ∈ S n, dist z p ≠ r) →
      ∃ m : ℤ, ∫ z in ball p r, t n z = m) (hN : ∀ n, ∫ z in ball 0 R, t n z = N) :
    ∃ (φ : ℕ → ℕ) (y : Fin N → ℂ), StrictMono φ ∧ (∀ i, ‖y i‖ ≤ 1) ∧ ∀ h : ℂ → ℂ, Continuous h →
      Tendsto (fun n => ∫ z in ball 0 R, (t (φ n) z : ℂ) * h z) atTop (𝓝 (∑ i, h (y i))) := by
  classical
  -- the centres converge
  obtain ⟨a, ha, φ, hφ, hφa⟩ := (isCompact_closedBall (0 : Fin M → ℂ) 1).tendsto_subseq (x := c)
    fun n => mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 (hc n))
  have ha₁ (j) : ‖a j‖ ≤ 1 := (norm_le_pi_norm a j).trans (mem_closedBall_zero_iff.1 ha)
  let A : Finset ℂ := Finset.univ.image a
  have hA (p) (hp : p ∈ A) : ‖p‖ ≤ 1 := by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hp
    exact ha₁ j
  obtain ⟨r, ⟨hr₁, hr₂⟩, hr₀⟩ : ∃ r : ℝ, (1 + r < R ∧ ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 2 * r < dist p q) ∧
      0 < r := by
    have e₁ : ∀ᶠ r in 𝓝 (0 : ℝ), 1 + r < R :=
      (by fun_prop : ContinuousAt (fun r : ℝ => 1 + r) 0).eventually_lt continuousAt_const
        (by simpa using hR)
    have e₂ : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 2 * r < dist p q :=
      (Finset.eventually_all A).2 fun p _ => (Finset.eventually_all A).2 fun q _ =>
        eventually_imp_distrib_left.2 fun hpq =>
          (by fun_prop : ContinuousAt (fun r : ℝ => 2 * r) 0).eventually_lt continuousAt_const
            (by simpa using hpq)
    exact (((e₁.and e₂).filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioi 0)).exists
  have near (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n in atTop, ∀ z ∈ S (φ n), ∃ p ∈ A, dist z p < δ := by
    filter_upwards [(tendsto_iff_dist_tendsto_zero.1 hφa).eventually_lt_const (half_pos hδ),
      (hη.comp hφ.tendsto_atTop).eventually_lt_const (half_pos hδ)] with n h₁ h₂ z hz
    obtain ⟨j, hj⟩ := hcS _ z hz
    refine ⟨a j, Finset.mem_image_of_mem a (Finset.mem_univ j), ?_⟩
    have h₃ : dist (c (φ n) j) (a j) < δ / 2 := (dist_le_pi_dist _ _ j).trans_lt h₁
    have h₄ : η (φ n) < δ / 2 := h₂
    linarith [dist_triangle z (c (φ n) j) (a j)]
  -- integrals are sums over the discs
  have hsub (p) (hp : p ∈ A) : closedBall p r ⊆ ball 0 R :=
    closedBall_subset_ball' (by rw [dist_zero_right]; linarith [hA p hp])
  have hsum {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
      (hn : ∀ z ∈ S n, ∃ p ∈ A, dist z p < r) {f : ℂ → E}
      (hf : IntegrableOn f (ball 0 R)) (hf₀ : ∀ z ∈ ball 0 R, z ∉ S n → f z = 0) :
      ∫ z in ball 0 R, f z = ∑ p ∈ A, ∫ z in ball p r, f z := by
    have hsub' : ⋃ p ∈ A, ball p r ⊆ ball 0 R :=
      iUnion₂_subset fun p hp => ball_subset_closedBall.trans (hsub p hp)
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball hsub' fun z hz =>
      hf₀ z hz.1 fun hzS => hz.2 ?_]
    · refine integral_biUnion_finset A (fun _ _ => measurableSet_ball) (fun p hp q hq hpq =>
        ball_disjoint_ball ?_) fun p hp => hf.mono_set (ball_subset_closedBall.trans (hsub p hp))
      linarith [hr₂ p hp q hq hpq]
    · obtain ⟨p, hp, hzp⟩ := hn z hzS
      exact mem_biUnion hp hzp
  -- the masses converge
  let m (n : ℕ) : A → ℝ := fun p => ∫ z in ball p.1 r, t n z
  have hmono {f : ℂ → ℝ} (hf : IntegrableOn f (ball 0 R)) (hf₀ : ∀ z, 0 ≤ f z) (p : A) :
      ∫ z in ball p.1 r, f z ≤ ∫ z in ball 0 R, f z :=
    setIntegral_mono_set hf (.of_forall hf₀)
      (ball_subset_closedBall.trans (hsub _ p.2)).eventuallyLE
  have hB₀ : 0 ≤ B := (integral_nonneg fun _ => abs_nonneg _).trans (hB 0)
  have hm (n : ℕ) (p : A) : |m n p| ≤ B :=
    abs_integral_le_integral_abs.trans ((hmono (ht n).abs (fun _ => abs_nonneg _) p).trans (hB n))
  obtain ⟨b, -, ψ, hψ, hψb⟩ := (isCompact_closedBall (0 : A → ℝ) B).tendsto_subseq (x := m ∘ φ)
    fun n => mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg hB₀).2 fun p => hm _ p)
  have hb (p : A) : Tendsto (fun n => m (φ (ψ n)) p) atTop (𝓝 (b p)) :=
    ((continuous_apply p).tendsto b).comp hψb
  have near' (δ : ℝ) (hδ : 0 < δ) := hψ.tendsto_atTop.eventually (near δ hδ)
  have hbn (p : A) : ∃ k : ℕ, b p = k := by
    have h₁ : b p ∈ range ((↑) : ℤ → ℝ) := by
      refine Int.isClosedEmbedding_coe_real.isClosed_range.mem_of_tendsto (hb p) ?_
      filter_upwards [near' r hr₀] with n hn
      have hz (z) (hz : z ∈ S (φ (ψ n))) : dist z p ≠ r := by
        obtain ⟨q, hq, hzq⟩ := hn z hz
        rcases eq_or_ne (p : ℂ) q with h | h
        · rw [h]
          exact hzq.ne
        · have h₁ := hr₂ p p.2 q hq h
          have h₂ := dist_triangle (p : ℂ) z q
          rw [dist_comm (p : ℂ) z] at h₂
          exact (by linarith : r < dist z p).ne'
      obtain ⟨j, hj⟩ := hint (φ (ψ n)) p r hr₀ (hsub _ p.2) hz
      exact ⟨j, hj.symm⟩
    have h₂ : 0 ≤ b p := by
      have h := ((hneg.comp hφ.tendsto_atTop).comp hψ.tendsto_atTop).neg
      rw [neg_zero] at h
      refine le_of_tendsto_of_tendsto' h (hb p) fun n => ?_
      have hi : IntegrableOn (fun z => max (-t (φ (ψ n)) z) 0) (ball 0 R) :=
        (ht _).neg.sup (integrable_zero _ _ _)
      refine (neg_le_neg (hmono hi (fun _ => le_max_right _ _) p)).trans ?_
      rw [← integral_neg]
      refine setIntegral_mono_on (hi.mono_set ?_).neg ((ht _).mono_set ?_) measurableSet_ball
        fun z _ => neg_le.1 (le_max_left _ _)
      all_goals exact ball_subset_closedBall.trans (hsub _ p.2)
    obtain ⟨j, hj⟩ := h₁
    rw [← hj] at h₂ ⊢
    exact ⟨j.toNat, by exact_mod_cast (Int.toNat_of_nonneg (by exact_mod_cast h₂)).symm⟩
  choose k hk using hbn
  have hkN : ∑ p, k p = N := by
    have h₁ : Tendsto (fun n => ∑ p, m (φ (ψ n)) p) atTop (𝓝 (∑ p, b p)) :=
      tendsto_finsetSum _ fun p _ => hb p
    have h₂ : Tendsto (fun n => ∑ p, m (φ (ψ n)) p) atTop (𝓝 N) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [near' r hr₀] with n hn
      rw [← hN (φ (ψ n)), hsum hn (ht _) (h0 _), ← Finset.sum_coe_sort]
    have h₃ := tendsto_nhds_unique h₁ h₂
    simp only [hk] at h₃
    exact_mod_cast h₃
  let e : (Σ p : A, Fin (k p)) ≃ Fin N := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sigma]
    simpa only [Fintype.card_fin] using hkN)
  refine ⟨φ ∘ ψ, fun i => (e.symm i).1, hφ.comp hψ, fun i => hA _ (e.symm i).1.2, fun h hh => ?_⟩
  have hy : ∑ i, h ((e.symm i).1 : ℂ) = ∑ p : A, (b p : ℂ) * h p := by
    rw [e.symm.sum_comp fun x => h (x.1 : ℂ), Fintype.sum_sigma]
    simp [hk]
  rw [hy]
  have hth (n : ℕ) {g : ℂ → ℂ} (hg : Continuous g) :
      IntegrableOn (fun z => (t n z : ℂ) * g z) (ball 0 R) := by
    obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hg.continuousOn
    exact (ht n).ofReal.mul_bdd (c := D) hg.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_ball fun z hz => hD z (ball_subset_closedBall hz))
  have h₁ (p : A) : Tendsto (fun n => ∫ z in ball p.1 r, (t (φ (ψ n)) z : ℂ) * (h z - h p)) atTop
      (𝓝 0) := by
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨δ, hδ, hδh⟩ := Metric.continuous_iff.1 hh p (ε / (B + 1)) (by positivity)
    refine eventually_atTop.1 ?_
    filter_upwards [near' (min δ r) (lt_min hδ hr₀)] with n hn
    rw [dist_zero_right]
    have hsub' : ball p.1 r ⊆ ball 0 R := ball_subset_closedBall.trans (hsub _ p.2)
    refine (norm_integral_le_of_norm_le ((IntegrableOn.mono_set (ht (φ (ψ n))).abs hsub').const_mul
      (ε / (B + 1))) (ae_restrict_of_forall_mem measurableSet_ball fun z hz => ?_)).trans_lt ?_
    · rw [norm_mul, norm_real, Real.norm_eq_abs, mul_comm]
      by_cases hzS : z ∈ S (φ (ψ n))
      · obtain ⟨q, hq, hzq⟩ := hn z hzS
        have hpq : (p : ℂ) = q := by
          by_contra hpq
          have h₁ := hr₂ p p.2 q hq hpq
          have h₂ := dist_triangle_left (p : ℂ) q z
          linarith [mem_ball.1 hz, hzq.trans_le (min_le_right δ r)]
        rw [← hpq] at hzq
        gcongr
        rw [← dist_eq_norm]
        exact (hδh z (hzq.trans_le (min_le_left δ r))).le
      · rw [h0 _ z (hsub' hz) hzS, abs_zero, mul_zero, mul_zero]
    · rw [integral_const_mul]
      have h₂ := (hmono (ht (φ (ψ n))).abs (fun _ => abs_nonneg _) p).trans (hB (φ (ψ n)))
      refine (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans_lt ?_
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
  have h₂ (p : A) : Tendsto (fun n => ∫ z in ball p.1 r, (t (φ (ψ n)) z : ℂ) * h z) atTop
      (𝓝 ((b p : ℂ) * h p)) := by
    have h₃ := (((continuous_ofReal.tendsto _).comp (hb p)).mul_const (h p)).add (h₁ p)
    rw [add_zero] at h₃
    refine h₃.congr fun n => ?_
    have hsub' : ball p.1 r ⊆ ball 0 R := ball_subset_closedBall.trans (hsub _ p.2)
    have e₁ : ∫ z in ball p.1 r, (t (φ (ψ n)) z : ℂ) = (m (φ (ψ n)) p : ℂ) := integral_ofReal
    simp only [mul_sub]
    rw [integral_sub ((hth _ hh).mono_set hsub') ((hth _ continuous_const).mono_set hsub'),
      integral_mul_const, e₁]
    exact add_sub_cancel _ _
  refine (tendsto_finsetSum Finset.univ fun p _ => h₂ p).congr' ?_
  filter_upwards [near' r hr₀] with n hn
  rw [Function.comp_apply, hsum hn (hth _ hh) fun z hz hzS => by
    rw [h0 _ z hz hzS, ofReal_zero, zero_mul]]
  exact Finset.sum_coe_sort A fun p => ∫ z in ball p r, (t (φ (ψ n)) z : ℂ) * h z

end EmbeddedContact
