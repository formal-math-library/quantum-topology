/-
Intersections of curves with small discs across their limit.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.AcrossDiscs
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Small discs across a limit of curves

A sequence of curves in a symplectisation tends near a point to an immersed holomorphic disc with
multiplicity one.  In coordinates in which this disc is a plane, all small discs that are nearly
affine and across this plane meet the curves once, from one index on.

## Main results

* `EmbeddedContact.IsBox.exists_contMDiff`: coordinates are part of a smooth map of `ℂ × ℂ`.
* `EmbeddedContact.IsBox.eventually_count_eq_one`: the numbers of intersections.
-/

open Complex Filter Metric Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {Z : ℕ → Set (ℝ × M)} {c : ℕ → (ℂ → ℝ × M) → ℤ}
  {Φ Φ' : ℂ × ℂ → ℝ × M} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {m : ℝ × M → ℕ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- **Coordinates** are part of a smooth map of the whole space. -/
theorem IsBox.exists_contMDiff (h : IsBox X (ball 0 3) Φ J) : ∃ Φ' : ℂ × ℂ → ℝ × M,
    ContMDiff 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ' ∧ ∀ p, ‖p‖ ≤ 1 → Φ' p = Φ p := by
  let χ : ContDiffBump (0 : ℂ × ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨fun p => Φ (χ p • p), contMDiffOn_univ.1 (h.contMDiffOn.comp
    (χ.contDiff.smul contDiff_id).contMDiff.contMDiffOn fun p _ => ?_), fun p hp => ?_⟩
  · change χ p • p ∈ ball (0 : ℂ × ℂ) 3
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg χ.nonneg]
    by_cases hp : ‖p‖ < 2
    · exact (mul_le_of_le_one_left (norm_nonneg p) χ.le_one).trans_lt (hp.trans_le (by norm_num))
    · rw [χ.zero_of_le_dist (by simpa using hp)]
      simp
  · beta_reduce
    rw [χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hp), one_smul]

/-- **Small discs across the limit** meet the curves once. -/
theorem IsBox.eventually_count_eq_one (hX : IsTamedStructure α X) (hΦ : IsBox X (ball 0 3) Φ J)
    (hJ : 0 < (J 0 (0, 1)).2.im) (hφ : IsHolomorphicMap X (ball 0 1) fun z => Φ (z, 0))
    (hΦ' : ContMDiff 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ') (hΦΦ : ∀ p, ‖p‖ ≤ 1 → Φ' p = Φ p)
    (hc : ∀ n, IsDiscCount (Z n) (c n)) (hZ : TendstoCurve α X univ Z c (fun _ => 0) m) {δ : ℝ}
    (hδ : δ ≤ 1) (hm : ∀ q : ℂ × ℂ, ‖q‖ ≤ δ → m (Φ q) = if q.2 = 0 then 1 else 0) {s κ : ℝ}
    (hs : 0 < s) (hsδ : s ≤ δ) (hκ : 0 < κ) :
    ∀ᶠ n in atTop, ∀ (G : ℂ → ℂ × ℂ) (b : ℂ), ContDiff ℝ ∞ G → κ ≤ ‖b‖ → ‖b‖ ≤ 1 →
      (∀ z, ‖z‖ = 1 → ‖G z‖ ≤ δ ∧ ‖(G z).2 - s * b * z‖ ≤ s * κ / 2) →
        (∀ z, ‖z‖ = 1 → Φ' (G z) ∉ Z n) ∧ c n (fun z => Φ' (G z)) = 1 := by
  have hδ0 : 0 < δ := hs.trans_le hsδ
  let K : Set (ℂ × ℂ) := {q | ‖q‖ ≤ δ ∧ s * κ / 2 ≤ ‖q.2‖}
  have hK : IsCompact K := by
    refine (isCompact_closedBall (0 : ℂ × ℂ) δ).of_isClosed_subset
      ((isClosed_le continuous_norm continuous_const).inter
        (isClosed_le continuous_const continuous_snd.norm))
      fun q hq => mem_closedBall_zero_iff.2 hq.1
  have h1 := hZ.eventually_notMem (Φ' '' K) (hK.image hΦ'.continuous) (subset_univ _) (by
    rintro _ ⟨q, hq, rfl⟩
    have h2 : q.2 ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) hq.2)
    rw [hΦΦ q (hq.1.trans hδ), hm q hq.1, if_neg h2])
  have h2 : ∀ᶠ n in atTop, c n (fun z => Φ' (0, s * z)) = 1 := by
    have h0 : (0 : ℂ × ℂ) ∈ ball (0 : ℂ × ℂ) 3 := mem_ball_self (by norm_num)
    have hsz (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖((0 : ℂ), (s : ℂ) * z)‖ ≤ δ := by
      rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _), norm_mul, norm_real,
        Real.norm_of_nonneg hs.le]
      exact (mul_le_of_le_one_right hs.le hz).trans hsδ
    have h3 : ball (0 : ℂ × ℂ) 3 ∈ 𝓝 (0 : ℂ × ℂ) := isOpen_ball.mem_nhds h0
    have h2 : intersectionSign α (fun z => Φ (z, 0)) (fun z => Φ' (0, s * z)) 0 0 = 1 := by
      refine (hΦ.intersectionSign_eq (φ := fun z => Φ (z, 0)) hX h0 rfl one_ne_zero
        (A := (0 : ℂ →L[ℝ] ℂ).prod (s • ContinuousLinearMap.id ℝ ℂ))
        (fun v => ⟨?_, hφ.2 0 (mem_ball_self one_pos) v⟩) (fun v => ?_) hJ).trans ?_
      · rw [hΦ.pairDeriv_eq (g := fun z => (z, 0)) (z := 0) h3
          ((hasFDerivAt_id (0 : ℂ)).prodMk (hasFDerivAt_const 0 0)) .rfl v]
        simp [Prod.mk_zero_zero]
      · have h4 := hΦ.pairDeriv_eq (g := fun z : ℂ => (0, (s : ℂ) * z)) (z := 0)
          (D := fun z => Φ' (0, s * z)) (by simpa [Prod.mk_zero_zero] using h3)
          ((hasFDerivAt_const 0 0).prodMk ((hasFDerivAt_id (0 : ℂ)).const_mul (s : ℂ)))
          (by
            filter_upwards [closedBall_mem_nhds (0 : ℂ) one_pos] with z hz
            exact hΦΦ _ ((hsz z (mem_closedBall_zero_iff.1 hz)).trans hδ)) v
        simpa [Prod.mk_zero_zero] using h4
      · simp [hs]
    have h4 : m (Φ (0, 0)) = 1 := (hm 0 (by simpa using hδ0.le)).trans (if_pos rfl)
    refine (hZ.eventually_eq (fun z => Φ (z, 0)) (fun z => Φ' (0, s * z)) hφ
      (hΦ'.comp (contDiff_const.prodMk (contDiff_const.mul contDiff_id)).contMDiff)
      (mapsTo_univ _ _) ?_ (fun U hU => ?_) (fun z hz => ?_) ?_).mono fun n hn => ?_
    · simpa [Prod.mk_zero_zero] using hΦΦ 0 (by simp)
    · change ∀ᶠ q in 𝓝 (Φ 0), _
      rw [← hΦ.map_nhds isOpen_ball h0, eventually_map]
      filter_upwards [closedBall_mem_nhds (0 : ℂ × ℂ) hδ0, continuous_fst.continuousAt hU]
        with p hp hpU hp0
      have h5 := hm p (mem_closedBall_zero_iff.1 hp)
      have h6 : p.2 = 0 := by_contra fun h => hp0 (h5.trans (if_neg h))
      exact ⟨(h5.trans (if_pos h6)).trans h4.symm, p.1, hpU, by rw [← h6]⟩
    · have h5 := hsz z (mem_closedBall_zero_iff.1 hz)
      rw [hΦΦ _ (h5.trans hδ), hm _ h5]
      simp [hs.ne']
    · rw [h2]
      exact one_ne_zero
    · rw [h2, h4] at hn
      simpa [raise] using hn
  filter_upwards [h1, h2] with n h1 h2 G b hG hb hb1 hGb
  have h3 (q : ℂ × ℂ) (hq : q ∈ K) : Φ' q ∉ Z n := by
    simpa [raise] using h1 _ (mem_image_of_mem Φ' hq)
  have h4 (H : ℝ × ℂ → ℂ × ℂ) (hH : ContDiff ℝ ∞ H)
      (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, ‖z‖ = 1 → H (t, z) ∈ K) :
      c n (fun z => Φ' (H (0, z))) = c n fun z => Φ' (H (1, z)) :=
    (hc n).eq_of_homotopy (fun y => Φ' (H y)) (hΦ'.comp hH.contMDiff)
      fun t ht z hz => h3 _ (h t ht z hz)
  have hb0 : b ≠ 0 := norm_pos_iff.1 (hκ.trans_le hb)
  have hsb (z : ℂ) (hz : ‖z‖ = 1) : ‖(s : ℂ) * b * z‖ = s * ‖b‖ := by
    rw [norm_mul, norm_mul, hz, mul_one, norm_real, Real.norm_of_nonneg hs.le]
  have h5 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (z : ℂ) (hz : ‖z‖ = 1) :
      (1 - t) • G z + t • ((0 : ℂ), (s : ℂ) * b * z) ∈ K := by
    obtain ⟨h6, h7⟩ := hGb z hz
    have h8 := hsb z hz
    refine ⟨(norm_add_le _ _).trans ?_, ?_⟩
    · have h9 : ‖((0 : ℂ), (s : ℂ) * b * z)‖ = s * ‖b‖ := by
        rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _), h8]
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.1, Real.norm_of_nonneg (sub_nonneg.2 ht.2),
        h9]
      nlinarith [ht.1, ht.2, mul_le_of_le_one_right hs.le hb1]
    · have h9 : ((1 - t) • G z + t • ((0 : ℂ), (s : ℂ) * b * z)).2 =
          s * b * z + (1 - t) • ((G z).2 - s * b * z) := by
        simp only [Prod.snd_add, Prod.smul_snd, real_smul]
        push_cast
        ring
      have h10 := norm_sub_le_norm_add ((s : ℂ) * b * z) ((1 - t) • ((G z).2 - s * b * z))
      rw [h9]
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht.2), h8] at h10
      nlinarith [ht.1, ht.2, norm_nonneg ((G z).2 - s * b * z)]
  refine ⟨fun z hz => h3 _ (by simpa using h5 0 (by simp) z hz), ?_⟩
  have h6 := h4 (fun p => (1 - p.1) • G p.2 + p.1 • (0, s * b * p.2))
    (((contDiff_const.sub contDiff_fst).smul (hG.comp contDiff_snd)).add (contDiff_fst.smul
      (contDiff_const.prodMk (contDiff_const.mul contDiff_snd)))) h5
  have h7 := h4 (fun p => (0, exp ((1 - p.1) * log (s * b) + p.1 * log s) * p.2))
    (contDiff_const.prodMk ((contDiff_exp.comp
      (((contDiff_const.sub (ofRealCLM.contDiff.comp contDiff_fst)).mul contDiff_const).add
        ((ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const))).mul contDiff_snd))
    fun t ht z hz => ?_
  · have h8 : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
    simp only [sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add] at h6
    simp only [ofReal_zero, ofReal_one, sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add,
      exp_log (mul_ne_zero h8 hb0), exp_log h8] at h7
    exact h6.trans (h7.trans h2)
  · have h8 : ((1 - t) * log (s * b) + t * log s : ℂ).re =
        (1 - t) * Real.log (s * ‖b‖) + t * Real.log s := by
      simp [log_re, abs_of_pos hs]
    have h9 : s * ‖b‖ ≤ s := mul_le_of_le_one_right hs.le hb1
    have h10 : 0 < s * ‖b‖ := mul_pos hs (norm_pos_iff.2 hb0)
    have h11 := Real.log_le_log h10 h9
    have h12 : ‖exp ((1 - t) * log (s * b) + t * log s) * z‖ =
        Real.exp ((1 - t) * Real.log (s * ‖b‖) + t * Real.log s) := by
      rw [norm_mul, hz, mul_one, norm_exp, h8]
    refine ⟨?_, ?_⟩
    · rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _), h12]
      refine le_trans ?_ hsδ
      rw [← Real.le_log_iff_exp_le hs]
      nlinarith [ht.1, ht.2]
    · rw [h12]
      refine le_trans (b := s * ‖b‖) (by nlinarith) ?_
      rw [← Real.log_le_iff_le_exp h10]
      nlinarith [ht.1, ht.2]

end EmbeddedContact
