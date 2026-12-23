/-
Product immersions from regular homotopies.
-/
import Canon.Lemmas.Analysis.PuncturedTorus.SpreadPoint
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Spreading a regular homotopy

A periodic immersion `G₀` near `ℝⁿ × 0` and a homotopy of immersions from it, away from the
punctures, to a product, give a product immersion: the homotopy is read along a long zigzag in a
collar of each puncture.

## Main results

* `PuncturedTorus.exists_isProductImmersion_of_homotopy`.
-/

open Filter Set
open scoped Topology ContDiff

noncomputable section

namespace PuncturedTorus

variable {n : ℕ}

private def amp (r d α s : ℝ) : ℝ :=
  α * (Real.smoothTransition ((s - (r + 2 * d)) / d) *
    Real.smoothTransition ((r + 6 * d - s) / d))

private def timing (r d s : ℝ) : ℝ :=
  Real.smoothTransition ((s - (r + 3 * d)) / (2 * d))

private def spread (G₀ : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) × ℝ)
    (H : ℝ → EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) × ℝ) (r d α K : ℝ)
    (p : EuclideanSpace ℝ (Fin n) × ℝ) : EuclideanSpace ℝ (Fin n) × ℝ :=
  if puncDist p.1 < r + d then G₀ p
  else H (timing r d (puncDist p.1)) (collarMove (amp r d α) K (centre p.1) p)

private theorem collarMove_add {A : ℝ → ℝ} {K : ℝ} (c v : EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    collarMove A K (c + v) (p.1 + v, p.2) =
      ((collarMove A K c p).1 + v, (collarMove A K c p).2) := by
  simp only [collarMove, add_sub_add_right_eq_sub]
  rw [add_right_comm]

section Profile

variable {r d α : ℝ}

private theorem contDiff_amp : ContDiff ℝ ∞ (amp r d α) :=
  contDiff_const.mul ((Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const d)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const d)))

private theorem contDiff_timing : ContDiff ℝ ∞ (timing r d) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

private theorem amp_nonneg (hα : 0 ≤ α) (s : ℝ) : 0 ≤ amp r d α s :=
  mul_nonneg hα (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))

private theorem amp_le (hα : 0 ≤ α) (s : ℝ) : amp r d α s ≤ α :=
  mul_le_of_le_one_right hα (mul_le_one₀ (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _))

private theorem amp_eq_zero (hd : 0 < d) {s : ℝ} (hs : s ≤ r + 2 * d ∨ r + 6 * d ≤ s) :
    amp r d α s = 0 := by
  rcases hs with h | h
  · simp [amp, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith : s - (r + 2 * d) ≤ 0) hd.le)]
  · simp [amp, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith : r + 6 * d - s ≤ 0) hd.le)]

private theorem amp_eq (hd : 0 < d) {s : ℝ} (hs : s ∈ Icc (r + 3 * d) (r + 5 * d)) :
    amp r d α s = α := by
  have h1 : (1 : ℝ) ≤ (s - (r + 2 * d)) / d := by rw [le_div_iff₀ hd]; linarith [hs.1]
  have h2 : (1 : ℝ) ≤ (r + 6 * d - s) / d := by rw [le_div_iff₀ hd]; linarith [hs.2]
  simp [amp, Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2]

private theorem deriv_amp_eq_zero (hd : 0 < d) (hα : 0 ≤ α) {s : ℝ}
    (hs : s ∈ Icc (r + 3 * d) (r + 5 * d)) : deriv (amp r d α) s = 0 :=
  IsLocalMax.deriv_eq_zero (Eventually.of_forall fun y => by
    rw [amp_eq hd hs]
    exact amp_le hα y)

private theorem timing_of_le (hd : 0 < d) {s : ℝ} (hs : s ≤ r + 3 * d) : timing r d s = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

private theorem timing_of_ge (hd : 0 < d) {s : ℝ} (hs : r + 5 * d ≤ s) : timing r d s = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)

private theorem deriv_timing_eq_zero (hd : 0 < d) {s : ℝ}
    (hs : s ∉ Icc (r + 3 * d) (r + 5 * d)) : deriv (timing r d) s = 0 := by
  rcases not_and_or.1 hs with h | h <;> rw [not_le] at h
  · have : timing r d =ᶠ[𝓝 s] fun _ => 0 :=
      (eventually_lt_nhds h).mono fun y hy => timing_of_le hd hy.le
    exact this.deriv_eq.trans (by simp)
  · have : timing r d =ᶠ[𝓝 s] fun _ => 1 :=
      (eventually_gt_nhds h).mono fun y hy => timing_of_ge hd hy.le
    exact this.deriv_eq.trans (by simp)

end Profile

/-- The derivative of a family of immersions bounds the space part of its kernel by the time
part, uniformly on compact sets. -/
theorem exists_kernel_bound {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] {S : Set (ℝ × E)}
    (hS : IsCompact S) {D : ℝ × E → ℝ × E →L[ℝ] W} (hD : ContinuousOn D S)
    (hinj : ∀ q ∈ S, ∀ v, D q (0, v) = 0 → v = 0) :
    ∃ L, 0 ≤ L ∧ ∀ q ∈ S, ∀ s v, D q (s, v) = 0 → ‖v‖ ≤ L * |s| := by
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn hD
  let f : (ℝ × E) × E → ℝ := fun z => ‖D z.1 (0, z.2)‖
  have hf : ContinuousOn f (S ×ˢ Metric.sphere (0 : E) 1) :=
    ((hD.comp continuousOn_fst fun z hz => hz.1).clm_apply
      (continuousOn_const.prodMk continuousOn_snd)).norm
  rcases (S ×ˢ Metric.sphere (0 : E) 1).eq_empty_or_nonempty with he | hne
  · refine ⟨0, le_rfl, fun q hq s v _ => ?_⟩
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · have hmem : (q, ‖v‖⁻¹ • v) ∈ S ×ˢ Metric.sphere (0 : E) 1 :=
        ⟨hq, by simp [norm_smul, hv]⟩
      rw [he] at hmem
      exact hmem.elim
  obtain ⟨z₀, hz₀, hmin⟩ := (hS.prod (isCompact_sphere _ _)).exists_isMinOn hne hf
  have hm : 0 < f z₀ := norm_pos_iff.2 fun h => by
    have := hinj _ hz₀.1 _ h
    simpa [this] using hz₀.2
  refine ⟨max B 0 / f z₀, by positivity, fun q hq s v h => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp only [norm_zero]
    positivity
  have h1 : f z₀ * ‖v‖ ≤ ‖D q (0, v)‖ := by
    have hmem : (q, ‖v‖⁻¹ • v) ∈ S ×ˢ Metric.sphere (0 : E) 1 :=
      ⟨hq, by simp [norm_smul, hv]⟩
    have := hmin hmem
    simp only [mem_ofPred_eq, f] at this
    rw [show ((0 : ℝ), ‖v‖⁻¹ • v) = ‖v‖⁻¹ • ((0 : ℝ), v) by simp, map_smul, norm_smul] at this
    rw [norm_inv, norm_norm, inv_mul_eq_div, le_div_iff₀ (norm_pos_iff.2 hv)] at this
    exact this
  have h2 : D q (0, v) = -(s • D q (1, 0)) := by
    rw [← map_smul, eq_neg_iff_add_eq_zero, ← map_add]
    simpa [add_comm] using h
  have h3 : ‖D q (0, v)‖ ≤ max B 0 * |s| := by
    rw [h2, norm_neg, norm_smul, mul_comm, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ _).trans ?_) (abs_nonneg s)
    simpa using Or.inl (hB q hq)
  rw [div_mul_eq_mul_div, le_div_iff₀ hm, mul_comm]
  exact h1.trans h3

/-- **A regular homotopy to a product gives a product immersion.** -/
theorem exists_isProductImmersion_of_homotopy
    {G₀ : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) × ℝ}
    {H : ℝ → EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) × ℝ}
    {O : Set (EuclideanSpace ℝ (Fin n) × ℝ)} {r η : ℝ} (hr₀ : 0 ≤ r) (hr : r < 1 / 2)
    (hη : 0 < η) (hG₀per : ∀ x k t, G₀ (x + intVec k, t) = G₀ (x, t))
    (hG₀ : ∀ x, IsImmersiveAt G₀ (x, 0)) (hO : IsOpen O)
    (hOr : ∀ x, ∀ t : ℝ, r < puncDist x → |t| < η → (x, t) ∈ O)
    (hHper : ∀ τ x k t, H τ (x + intVec k, t) = H τ (x, t))
    (hH : ∀ τ, ∀ p ∈ O, ContDiffAt ℝ ∞ (fun q : ℝ × _ => H q.1 q.2) (τ, p))
    (hHi : ∀ τ, ∀ p ∈ O, Function.Injective (fderiv ℝ (H τ) p))
    (hH0 : ∀ p ∈ O, H 0 p = G₀ p)
    (hH1 : ∀ p ∈ O, (p.1, 0) ∈ O → H 1 p = ((H 1 (p.1, 0)).1, p.2)) :
    ∃ g : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) × ℝ, ∃ r',
      IsProductImmersion g r' := by
  set d := (1 / 2 - r) / 8 with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  set α := min d η / 4 with hα
  have hα0 : 0 < α := by rw [hα]; positivity
  have hαd : α ≤ d / 4 := by rw [hα]; gcongr; exact min_le_left _ _
  have hαη : α ≤ η / 4 := by rw [hα]; gcongr; exact min_le_right _ _
  set c₀ : EuclideanSpace ℝ (Fin n) := centre 0
  let Φ : ℝ × (EuclideanSpace ℝ (Fin n) × ℝ) → EuclideanSpace ℝ (Fin n) × ℝ :=
    fun q => H q.1 q.2
  have hΦev : ∀ τ, ∀ p ∈ O, ∀ᶠ q in 𝓝 (τ, p), ContDiffAt ℝ ∞ Φ q := fun τ p hp =>
    Eventually.mono ((hO.preimage continuous_snd).mem_nhds
      (show (τ, p) ∈ Prod.snd ⁻¹' O from hp)) fun q hq => hH q.1 q.2 hq
  -- the compact part of the collar
  set T : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    {p | r + d ≤ ‖p.1 - c₀‖ ∧ ‖p.1 - c₀‖ ≤ r + 7 * d ∧ |p.2| ≤ η / 2}
  have hpunc : ∀ x, ‖x - c₀‖ < 1 / 2 → centre x = c₀ := fun x hx =>
    centre_eq (k := fun _ => (⌊(0 : ℝ)⌋)) (fun i => rfl) hx
  have hTO : T ⊆ O := fun p hp => by
    refine hOr p.1 p.2 ?_ (hp.2.2.trans_lt (by linarith))
    have hlt : r + 7 * d < 1 / 2 := by rw [hd]; linarith
    rw [puncDist, hpunc p.1 (hp.2.1.trans_lt hlt)]
    linarith [hp.1]
  have hTc : IsCompact T := by
    refine ((isCompact_closedBall c₀ (r + 7 * d)).prod (isCompact_Icc (a := -(η / 2))
      (b := η / 2))).of_isClosed_subset ?_ fun p hp =>
        ⟨by simpa [dist_eq_norm] using hp.2.1, abs_le.1 hp.2.2⟩
    have hn : Continuous fun p : EuclideanSpace ℝ (Fin n) × ℝ => ‖p.1 - c₀‖ := by fun_prop
    have ha : Continuous fun p : EuclideanSpace ℝ (Fin n) × ℝ => |p.2| := by fun_prop
    exact (isClosed_le continuous_const hn).inter
      ((isClosed_le hn continuous_const).inter (isClosed_le ha continuous_const))
  have hspace : ∀ τ, ∀ p ∈ O, ∀ v, fderiv ℝ Φ (τ, p) (0, v) = fderiv ℝ (H τ) p v := by
    intro τ p hp v
    have h := ((hH τ p hp).differentiableAt (by simp)).hasFDerivAt.comp p
      ((hasFDerivAt_const τ p).prodMk (hasFDerivAt_id p))
    rw [show H τ = Φ ∘ fun q => (τ, q) from rfl, h.fderiv]
    rfl
  obtain ⟨L, hL0, hL⟩ := exists_kernel_bound (D := fderiv ℝ Φ)
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hTc)
    (fun q hq => ((hH q.1 q.2 (hTO hq.2)).continuousAt_fderiv (by simp)).continuousWithinAt)
    fun q hq v hv => (injective_iff_map_eq_zero _).1 (hHi q.1 q.2 (hTO hq.2)) v
      ((hspace q.1 q.2 (hTO hq.2) v).symm.trans hv)
  obtain ⟨T', hT'⟩ := (isCompact_Icc (a := r + 3 * d) (b := r + 5 * d)).exists_bound_of_continuousOn
    ((contDiff_timing (r := r) (d := d)).continuous_deriv (by simp)).continuousOn
  set K := (4 * (L * max T' 0) + 1) / α with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  set A := amp r d α
  let G := spread G₀ H r d α K
  have hper : ∀ x k t, G (x + intVec k, t) = G (x, t) := by
    intro x k t
    simp only [G, spread, puncDist_add_intVec, centre_add_intVec]
    split_ifs
    · exact hG₀per x k t
    · rw [collarMove_add (centre x) (intVec k) (x, t), hHper]
  have hA0' : ∀ {σ : ℝ}, σ < r + 2 * d ∨ r + 6 * d < σ → A =ᶠ[𝓝 σ] fun _ => 0 := by
    rintro σ (h | h)
    · exact (eventually_lt_nhds h).mono fun y hy => amp_eq_zero hd0 (Or.inl hy.le)
    · exact (eventually_gt_nhds h).mono fun y hy => amp_eq_zero hd0 (Or.inr hy.le)
  -- the spread map inside and outside
  have hin : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ, |p.2| < η → puncDist p.1 < r + 2 * d →
      G p = G₀ p := by
    intro p hp hp'
    simp only [G, spread]
    split_ifs with h
    · rfl
    · have hne : p.1 ≠ centre p.1 := fun he => by
        have : puncDist p.1 = 0 := by rw [puncDist, ← he, sub_self, norm_zero]
        linarith
      rw [timing_of_le hd0 (by linarith), collarMove_eq_self (hA0' (Or.inl hp')) hne]
      exact hH0 p (hOr p.1 p.2 (by linarith) hp)
  have hout : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ, r + 6 * d < puncDist p.1 → G p = H 1 p := by
    intro p hp'
    have hne : p.1 ≠ centre p.1 := fun he => by
      have : puncDist p.1 = 0 := by rw [puncDist, ← he, sub_self, norm_zero]
      linarith
    simp only [G, spread]
    rw [if_neg (by linarith), timing_of_ge hd0 (by linarith),
      collarMove_eq_self (hA0' (Or.inr hp')) hne]
  -- immersive at height zero
  have himm₀ : ∀ x, centre x = c₀ → IsImmersiveAt G (x, 0) := by
    intro x hx
    have hc : Continuous fun p : EuclideanSpace ℝ (Fin n) × ℝ => puncDist p.1 :=
      continuous_puncDist.comp continuous_fst
    have hband : ∀ᶠ p in 𝓝 (x, (0 : ℝ)), |p.2| < η :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using hη)
    rcases lt_or_ge (puncDist x) (r + 2 * d) with h1 | h1
    · exact (hG₀ x).congr ((hband.and (hc.continuousAt.eventually_lt continuousAt_const h1)).mono
        fun p hp => hin p hp.1 hp.2)
    rcases lt_or_ge (r + 6 * d) (puncDist x) with h2 | h2
    · have hxO : (x, (0 : ℝ)) ∈ O := hOr x 0 (by linarith) (by simpa using hη)
      have hI : IsImmersiveAt (H 1) (x, 0) := by
        refine ⟨?_, hHi 1 _ hxO⟩
        filter_upwards [hO.mem_nhds hxO] with q hq
        exact (hH 1 q hq).comp q (contDiffAt_const.prodMk contDiffAt_id)
      have hfar : ∀ᶠ p in 𝓝 (x, (0 : ℝ)), r + 6 * d < puncDist p.1 :=
        (isOpen_lt continuous_const hc).mem_nhds h2
      exact hI.congr (hfar.mono fun p hp => hout p hp)
    have hx' : puncDist x = ‖x - c₀‖ := by rw [puncDist, hx]
    rw [hx'] at h1 h2
    have hxc : x ≠ c₀ := fun he => by
      rw [he, sub_self, norm_zero] at h1
      linarith
    have hlt : puncDist x < 1 / 2 := by rw [hx', hd] at *; linarith
    have hev : G =ᶠ[𝓝 (x, (0 : ℝ))]
        fun p => Φ (timing r d ‖p.1 - c₀‖, collarMove A K c₀ p) := by
      filter_upwards [(continuous_fst.tendsto (x, (0 : ℝ))).eventually (eventually_centre_eq hlt),
        (isOpen_lt continuous_const hc).mem_nhds
          (show r + d < puncDist x by rw [hx']; linarith)] with p hp hp'
      simp only [G, spread]
      rw [if_neg (not_lt.2 (le_of_lt hp'))]
      simp only [puncDist, hp, hx, A, Φ]
    refine IsImmersiveAt.congr ?_ hev
    -- the moved point stays in the compact part
    set σ := ‖x - c₀‖
    have hzz : |(zigzag A K σ).1 - σ| ≤ α ∧ |(zigzag A K σ).2| ≤ α := by
      have hle : |A σ| ≤ α := by
        rw [abs_of_nonneg (amp_nonneg hα0.le σ)]
        exact amp_le hα0.le σ
      constructor
      · simp only [zigzag, sub_sub_cancel_left, abs_neg, abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans hle
      · simp only [zigzag, abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans hle
    have hzpos : 0 < (zigzag A K σ).1 := by linarith [(abs_le.1 hzz.1).1]
    have hmem : collarMove A K c₀ (x, 0) ∈ T := by
      have hn : ‖(collarMove A K c₀ (x, 0)).1 - c₀‖ = (zigzag A K σ).1 := by
        have hσ : 0 < σ := by linarith
        simp [collarMove, norm_smul, ← show σ = ‖x - c₀‖ from rfl, abs_of_pos hzpos,
          abs_of_pos hσ, hσ.ne']
      refine ⟨by rw [hn]; linarith [(abs_le.1 hzz.1).1],
        by rw [hn]; linarith [(abs_le.1 hzz.1).2], ?_⟩
      have h : (collarMove A K c₀ (x, 0)).2 = (zigzag A K σ).2 := by simp [collarMove, σ]
      rw [h]
      linarith [hzz.2]
    have hS : (timing r d σ, collarMove A K c₀ (x, 0)) ∈ Icc (0 : ℝ) 1 ×ˢ T :=
      ⟨⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, hmem⟩
    refine isImmersiveAt_collar (L := L) contDiff_amp contDiff_timing hxc (amp_nonneg hα0.le _)
      hK0 hzpos (hΦev _ _ (hTO hmem)) (fun v hv => ?_) (fun s v => hL _ hS s v) ?_
    · exact (injective_iff_map_eq_zero _).1 (hHi _ _ (hTO hmem)) v
        ((hspace _ _ (hTO hmem) v).symm.trans hv)
    · by_cases hσI : σ ∈ Icc (r + 3 * d) (r + 5 * d)
      · refine Or.inr (lt_of_lt_of_le ?_ (le_abs_zigzagDeriv (amp_eq hd0 hσI)
          (deriv_amp_eq_zero hd0 hα0.le hσI) hα0.le hK0))
        have hb : |deriv (timing r d) σ| ≤ max T' 0 := (hT' σ hσI).trans (le_max_left _ _)
        have hmul : L * |deriv (timing r d) σ| ≤ L * max T' 0 := mul_le_mul_of_nonneg_left hb hL0
        rw [hK, mul_div_cancel₀ _ hα0.ne']
        linarith
      · exact Or.inl (deriv_timing_eq_zero hd0 hσI)
  have himm : ∀ x, IsImmersiveAt G (x, 0) := by
    intro x
    set k : Fin n → ℤ := fun i => ⌊x i⌋
    have h1 : centre (x - intVec k) = c₀ := by
      ext i
      simp [k, c₀]
    have h2 : IsImmersiveAt (G ∘ fun p => p + (-intVec k, (0 : ℝ))) (x, 0) := by
      refine IsImmersiveAt.comp ?_ (isImmersiveAt_add_const _)
      simpa [← sub_eq_add_neg] using himm₀ _ h1
    refine h2.congr (Eventually.of_forall fun p => ?_)
    have := hper (p.1 - intVec k) k p.2
    rw [sub_add_cancel] at this
    rw [Function.comp_apply, show p + (-intVec k, (0 : ℝ)) = (p.1 - intVec k, p.2) by
      ext <;> simp [sub_eq_add_neg]]
    exact this
  -- a uniform window
  obtain ⟨ε, hε, hεball⟩ : ∃ ε > (0 : ℝ), ∀ y : EuclideanSpace ℝ (Fin n),
      (∀ i, y i ∈ Icc (0 : ℝ) 1) → ∀ t : ℝ, |t| < ε → IsImmersiveAt G (y, t) := by
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ),
        ∀ y ∈ {y : EuclideanSpace ℝ (Fin n) | ∀ i, y i ∈ Icc (0 : ℝ) 1},
          IsImmersiveAt G (y, t) := by
      refine isCompact_unitCube.eventually_forall_of_forall_eventually fun y _ => ?_
      have hs : Tendsto (fun q : ℝ × EuclideanSpace ℝ (Fin n) => (q.2, q.1)) (𝓝 (0, y))
          (𝓝 (y, 0)) := continuous_swap.tendsto' _ _ rfl
      exact hs.eventually (himm y).eventually
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 hev
    exact ⟨ε, hε, fun y hy t ht => h (by simpa [Real.dist_eq] using ht) y hy⟩
  set e := min ε η with he
  have he0 : 0 < e := lt_min hε hη
  let Q : EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) × ℝ :=
    (ContinuousLinearMap.fst ℝ _ ℝ).prod (e • ContinuousLinearMap.snd ℝ _ ℝ)
  let Q' : EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) × ℝ :=
    (ContinuousLinearMap.fst ℝ _ ℝ).prod (e⁻¹ • ContinuousLinearMap.snd ℝ _ ℝ)
  refine ⟨fun p => Q' (G (Q p)), r + 6 * d, by rw [hd]; linarith, fun x k t => ?_,
    fun x t ht => ?_, fun x t hx ht => ?_⟩
  · simp [Q, hper]
  · have het : |e * t| < e := by
      rw [abs_mul, abs_of_pos he0]
      exact mul_lt_of_lt_one_right he0 ht
    obtain ⟨y, k, hy, rfl⟩ := exists_sub_intVec_mem x
    have hG : IsImmersiveAt G (y + intVec k, e * t) := by
      have h : IsImmersiveAt (G ∘ fun p => p + (-intVec k, (0 : ℝ))) (y + intVec k, e * t) := by
        refine IsImmersiveAt.comp ?_ (isImmersiveAt_add_const _)
        simpa using hεball y hy _ (het.trans_le (min_le_left _ _))
      refine h.congr (Eventually.of_forall fun p => ?_)
      have := hper (p.1 - intVec k) k p.2
      rw [sub_add_cancel] at this
      rw [Function.comp_apply, show p + (-intVec k, (0 : ℝ)) = (p.1 - intVec k, p.2) by
        ext <;> simp [sub_eq_add_neg]]
      exact this
    have hQ' : Function.Injective Q' := fun a b hab => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hab
      exact Prod.ext h1 (mul_left_cancel₀ (inv_ne_zero he0.ne') h2)
    have hQ : Function.Injective Q := fun a b hab => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hab
      exact Prod.ext h1 (mul_left_cancel₀ he0.ne' h2)
    exact (isImmersiveAt_of_linear Q' hQ').comp (IsImmersiveAt.comp
      (show IsImmersiveAt G (Q (y + intVec k, t)) from hG) (isImmersiveAt_of_linear Q hQ))
  · have hrr : r < puncDist x := by linarith
    have hxO : (x, (0 : ℝ)) ∈ O := hOr x 0 hrr (by simpa using hη)
    have het : |e * t| < η := by
      rw [abs_mul, abs_of_pos he0]
      exact (mul_lt_of_lt_one_right he0 ht).trans_le (min_le_right _ _)
    have h1 := hH1 (x, e * t) (hOr x _ hrr het) hxO
    simp [Q, Q', hout (x, e * t) hx, hout (x, 0) hx, h1, he0.ne']

end PuncturedTorus

end
