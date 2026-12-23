/-
Frames that are changed in narrow tubes.
-/
import Canon.Lemmas.EmbeddedContact.Flat.FlatDiscs
import Canon.Lemmas.EmbeddedContact.Flat.FlattenedFamily
import Canon.Lemmas.EmbeddedContact.Flat.FrameFamily

/-!
# Frames that are changed in narrow tubes

A contact form near a closed orbit is changed in narrow tubes, and holomorphic discs across the
orbit are changed to planes.  There is one frame for which the new discs are holomorphic.  It is the
old frame far from the axis, and near the axis it consists of the Reeb field and the coordinate
vectors.  Its derivatives are bounded, and the linearised flow is near that on the axis.

## Main definition

* `EmbeddedContact.Flat.IsFlattenedFrame T C δ H e E v V`: frames with these properties.

## Main results

* `EmbeddedContact.Flat.norm_variation_sub_le`: the linearised flow of a structure near the axis.
* `EmbeddedContact.Flat.exists_forall_eventually_isFlattenedFrame`: the new frames.
-/

open Complex Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace EmbeddedContact.Flat

/-- The linearised flow of a structure near the axis. -/
theorem norm_variation_sub_le {M : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {n : ℝ × ℂ → ℂ}
    {C C' s ε : ℝ} (hM : HasTubeBounds C s {s} M)
    (hM0 : ∀ t, M (t, 0) = frameMul stdFrame ![1, 0, 0]) (hn : HasTubeBounds C' s {s} n)
    (hn0 : ∀ t, n (t, 0) = 0) {p : ℝ × ℂ} (hp : ‖p.2‖ < s)
    (h : ∀ᶠ q in 𝓝 p, (M q (0, 1, I * n q)).2 = 0) {w x : ℂ}
    (hx : ‖fderiv ℝ n p (0, w) - x‖ ≤ ε * ‖w‖) :
    ‖(fderiv ℝ M p (0, w) (0, 1, 0)).2.2 - x‖ ≤ (2 * C * C' * s + ε) * ‖w‖ := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hM p hp).2.1
  have hC' : 0 ≤ C' := (norm_nonneg _).trans (hn p hp).2.1
  have hs : 0 ≤ s := (norm_nonneg _).trans hp.le
  have h1 := congrArg Prod.snd (fderiv_apply_of_eq_zero ((hM p hp).1.differentiableAt (by simp))
    ((hn p hp).1.differentiableAt (by simp)) h (0, w))
  set y := fderiv ℝ n p (0, w) with hy
  have hy' : ‖y‖ ≤ C' * ‖w‖ := by
    refine ((fderiv ℝ n p).le_of_opNorm_le (hn p hp).2.1 _).trans_eq ?_
    simp
  have h2 : (frameMul stdFrame ![1, 0, 0] (0, 0, I * y)).2.2 = -y := by
    rw [frameMul_stdFrame]
    change I * (I * y) = -y
    rw [← mul_assoc, I_mul_I, neg_one_mul]
  have h3 : (fderiv ℝ M p (0, w) (0, 1, 0)).2.2 - x =
      -((M p - M (p.1, 0)) (0, 0, I * y)).2.2 + (y - x) -
        (fderiv ℝ M p (0, w) (0, 0, I * n p)).2.2 := by
    simp only [h1, hM0, _root_.sub_apply, Prod.snd_sub, Prod.snd_neg, h2]
    ring
  have h4 (u : ℝ × ℝ × ℂ) : ‖u.2.2‖ ≤ ‖u‖ := (norm_snd_le _).trans (norm_snd_le _)
  have h5 (z : ℂ) : ‖((0 : ℝ), (0 : ℝ), I * z)‖ = ‖z‖ := by simp
  have h6 := hM.norm_sub_le hp
  have h7 := hn.norm_sub_le hp
  rw [hn0, sub_zero] at h7
  rw [h3]
  refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  rw [norm_neg]
  have h8 : ‖((M p - M (p.1, 0)) (0, 0, I * y)).2.2‖ ≤ C * s * (C' * ‖w‖) := by
    refine (h4 _).trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
    rw [h5]
    gcongr
    exact h6.trans (by gcongr)
  have h9 : ‖(fderiv ℝ M p (0, w) (0, 0, I * n p)).2.2‖ ≤ C * ‖w‖ * (C' * s) := by
    refine (h4 _).trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
    rw [h5]
    gcongr
    · refine ((fderiv ℝ M p).le_of_opNorm_le (hM p hp).2.1 _).trans_eq ?_
      simp
    · exact h7.trans (by gcongr)
  calc _ ≤ C * s * (C' * ‖w‖) + ε * ‖w‖ + C * ‖w‖ * (C' * s) := by gcongr
    _ = _ := by ring

/-- The frame `E` with the components `V` of the Reeb field of the changed form is standard near the
axis, and it is the old frame far from it.  The derivatives of the frame and of its structure are
bounded by `C`. -/
structure IsFlattenedFrame (T C δ : ℝ) (H : ℝ × ℂ → ℝ) (e E : ℝ × ℂ → Fin 3 → ℝ × ℂ)
    (v V : ℝ × ℂ → Fin 3 → ℝ) : Prop extends IsTubeFrame (4 * δ) (flattened δ H) E V where
  periodic (t : ℝ) (z : ℂ) : E (t + T, z) = E (t, z) ∧ V (t + T, z) = V (t, z)
  apply_zero (t : ℝ) : E (t, 0) = stdFrame
  hasTubeBounds_frame : HasTubeBounds C (4 * δ) {4 * δ} E
  hasTubeBounds_field : HasTubeBounds C (4 * δ) {4 * δ} V
  hasTubeBounds_form : HasTubeBounds C (4 * δ) {4 * δ} fun p (k : Fin 3) =>
    (1 - flattened δ H p) * (E p k).1 + ⟪I * p.2, (E p k).2⟫ / 2
  eq_of_le (p : ℝ × ℂ) (hp : 2 * δ ≤ ‖p.2‖) (hp' : ‖p.2‖ < 4 * δ) : E p = e p ∧ V p = v p
  eq_of_lt (p : ℝ × ℂ) (hp : ‖p.2‖ < δ) :
    E p = ![reebField (flattened δ H) p, (0, 1), (0, I)] ∧ V p = ![1, 0, 0]
  norm_fderiv_le (p : ℝ × ℂ) (hp : ‖p.2‖ < 4 * δ) :
    ‖fderiv ℝ (fun q => frameMul (E q) (V q)) p‖ ≤ C
  norm_sub_le (p : ℝ × ℂ) (hp : ‖p.2‖ < 4 * δ) (w : ℂ) :
    ‖(fderiv ℝ (fun q => frameMul (E q) (V q)) p (0, w) (0, 1, 0)).2.2 - hessian H p.1 w‖ ≤
      C * δ * ‖w‖

variable {T ρ r C₀ : ℝ} {H : ℝ × ℂ → ℝ} {e : ℝ × ℂ → Fin 3 → ℝ × ℂ} {v : ℝ × ℂ → Fin 3 → ℝ}
  {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {G : ℝ × ℂ → ℝ × ℝ × ℂ}

/-- **The new frames** in narrow tubes, and the new discs. -/
theorem exists_forall_eventually_isFlattenedFrame (hT : 0 < T) (hH : ContDiff ℝ ∞ H)
    (hp : ∀ t z, H (t + T, z) = H (t, z)) (h0 : ∀ t, H (t, 0) = 0)
    (h1 : ∀ t, fderiv ℝ H (t, 0) = 0) (he : ContDiff ℝ ∞ e)
    (hep : ∀ t z, e (t + T, z) = e (t, z)) (he0 : ∀ t, e (t, 0) = stdFrame) (hρ : 0 < ρ)
    (h : IsTubeFrame ρ H e v) (hr : 0 < r) (hG : HasNormalDiscs K T r C₀ G)
    (hK : ∀ p : ℝ × ℂ, ‖p.2‖ < ρ → K p = frameMul (e p) (v p)) :
    ∃ r' > 0, ∃ C, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ (E : ℝ × ℂ → Fin 3 → ℝ × ℂ) (V : ℝ × ℂ → Fin 3 → ℝ),
      IsFlattenedFrame T C δ H e E v V ∧
      ∀ K', (∀ q : ℝ × ℂ, ‖q.2‖ < 4 * δ → K' q = frameMul (E q) (V q)) →
        (∀ q : ℝ × ℂ, 2 * δ ≤ ‖q.2‖ → ‖q.2‖ < ρ → K' q = K q) →
        HasNormalDiscs K' T r' C (flatDisc G δ) := by
  have h4 : (0 : ℝ) < 4 := by norm_num
  have hO {s : ℝ} {p : ℝ × ℂ} (h : ‖p.2‖ < s) : ∀ᶠ q : ℝ × ℂ in 𝓝 p, ‖q.2‖ < s :=
    (isOpen_lt continuous_snd.norm continuous_const).mem_nhds h
  obtain ⟨hg, hgp, hg0, hg1⟩ := hG.sub
  obtain ⟨r₁, hr₁, k, hk, hkp, hkg, hk2⟩ := exists_norm_fderiv_cutDisc_le hT hg hgp hg0 hg1
  obtain ⟨ψ, hψ⟩ := exists_discInverse hk hk2
  have hkn {p : ℝ × ℂ} (hp : ‖p.2‖ < r₁) : k =ᶠ[𝓝 p] fun q => G q - (0, q) :=
    (hO hp).mono fun q hq => hkg q (le_of_lt hq)
  have hk0 (t : ℝ) : k (t, 0) = 0 := by rw [hkg _ (by simpa using hr₁.le), hg0]
  have hk1 (t : ℝ) : fderiv ℝ k (t, 0) = 0 := by
    rw [(hkn (by simpa using hr₁)).fderiv_eq, hg1]
  -- the families of frames
  have hl := isTubeFamily_fderiv_flattened h4 hT hH hp h0 h1
  have hR := isTubeFamily_reebField h4 hT hH hp h0 h1
  have hD := isTubeFamily_discDeriv h4 hT hk hkp hk0 hk1 (hψ.mono fun _ h => h.1)
  have hu : IsTubeFamily 4 (0, 1) fun δ => blend δ e 1 := isTubeFamily_blend h4 hT he hep he0 1
  have hw : IsTubeFamily 4 (0, I) fun δ => blend δ e 2 := isTubeFamily_blend h4 hT he hep he0 2
  obtain ⟨hE, hV⟩ := IsTubeFamily.newFrame h4 hl hR hD hu hw
  have hgen := IsTubeFamily.eventually_isGeneral h4 hl hR hD hu hw fun δ =>
    tubeArea_reebField (contDiff_flattened hH δ)
  have hn := hl.comp_contDiff h4 fibreGradient.contDiff
  rw [map_zero] at hn
  obtain ⟨C₃, hM⟩ := hE.frameMul h4 hV
  obtain ⟨C₈, hA⟩ := hE.form h4 hT hH hp h0 h1
  obtain ⟨C₁, hE⟩ := hE
  obtain ⟨C₂, hV⟩ := hV
  obtain ⟨C₄, hn⟩ := hn
  obtain ⟨C₅, hC₅, h5⟩ := exists_norm_fderiv_fibreGradient_sub_le hH hT hp h0 h1 4
  obtain ⟨C₆, h6⟩ := exists_norm_flatDisc_sub_le hT hG
  obtain ⟨C₇, hC₇, h7⟩ := exists_norm_iteratedFDeriv_le hT hk hkp
    (iteratedFDeriv_eq_zero_of_lt_two hk0 hk1) 0
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 8 * δ < min r₁ r ∧ 4 * δ < ρ ∧ C₇ * 64 * δ < 1 / 4 :=
    (eventually_lt_of_eq_zero (by fun_prop) (by simp) (lt_min hr₁ hr)).and
      ((eventually_lt_of_eq_zero (by fun_prop) (by simp) hρ).and
        (eventually_lt_of_eq_zero (by fun_prop) (by simp) (by norm_num)))
  obtain ⟨C, hC1, hC2, hC3, hC5, hC6, hC8⟩ : ∃ C, C₁ ≤ C ∧ C₂ ≤ C ∧ C₃ ≤ C ∧
      2 * C₃ * C₄ * 4 + C₅ ≤ C ∧ C₆ ≤ C ∧ C₈ ≤ C :=
    ⟨C₁ ⊔ (C₂ ⊔ (C₃ ⊔ ((2 * C₃ * C₄ * 4 + C₅) ⊔ (C₆ ⊔ C₈)))), by simp⟩
  refine ⟨min (min r₁ r) (2 / 3 * ρ), by positivity, C, ?_⟩
  filter_upwards [hE, hV, hM, hn, hA, hgen, hψ, h6, hsmall,
    eventually_mul_le_one (c := 8) (by norm_num), self_mem_nhdsWithin] with δ hE hV hM hn hA hgen
      ⟨⟨hψ1, hψ2, hψ3⟩, hψ4⟩ h6 ⟨hδ1, hδ2, hδ3⟩ hδ8 (hδ : 0 < δ)
  set E := fun q => newFrame (fderiv ℝ (flattened δ H) q) (reebField (flattened δ H) q)
    (discDeriv k δ (ψ δ q)) (blend δ e 1 q) (blend δ e 2 q)
  set V := fun q => newField (fderiv ℝ (flattened δ H) q) (reebField (flattened δ H) q)
    (discDeriv k δ (ψ δ q)) (blend δ e 1 q) (blend δ e 2 q)
  have hs : 0 < 4 * δ := by positivity
  have hFs := contDiff_flattened hH δ
  have hFp := flattened_periodic hp δ
  -- the derivatives of the discs near the axis
  have hkD {p : ℝ × ℂ} (hp : ‖p.2‖ < r₁) : discDeriv k δ p = fderiv ℝ (flatDisc G δ) p := by
    rw [fderiv_flatDisc hG.contDiff, discDeriv, discDeriv]
    congr 1
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [hkn hp] with q hq
    rw [cutDisc, cutDisc, hq]
  have hv0 (t : ℝ) : discShift k δ (t, 0) = 0 := by
    rw [discShift, cutDisc, hk0, smul_zero]
    rfl
  have hkq {p : ℝ × ℂ} (hp : ‖p.2‖ < r₁) : (flatDisc G δ p).2 = p + discShift k δ p := by
    rw [discShift, cutDisc, hkg p hp.le]
    rfl
  have hF : IsTubeFrame (4 * δ) (flattened δ H) E V :=
    ⟨fun p hp => ⟨(hE.1 p hp).1, (hV.1 p hp).1⟩, fun p hp => (hgen p hp).isInvertible_newFrame,
      fun p hp => (hgen p hp).newField_dotProduct_self, fun p hp => (hgen p hp).frameSum_newField,
      fun p hp => (hgen p hp).tubeArea_newFrame⟩
  refine ⟨E, V, ⟨hF, ?_, hE.2, hE.1.mono_singleton hs le_rfl hC1, hV.1.mono_singleton hs le_rfl hC2,
    hA.1.mono_singleton hs le_rfl hC8, ?_, ?_, fun p hp => (hM.1 p hp).2.1.trans hC3, ?_⟩, ?_⟩
  · -- periodicity
    intro t z
    have hcp (t : ℝ) (z : ℂ) : cutDisc k δ (t + T, z) = cutDisc k δ (t, z) := by
      rw [cutDisc, cutDisc, hkp]
    have h8 := inverse_add_period (fun t z => congrArg Prod.snd (hcp t z)) hψ3 hψ4 t z
    have h9 : discDeriv k δ (ψ δ (t + T, z)) = discDeriv k δ (ψ δ (t, z)) := by
      rw [h8, discDeriv, periodic_fderiv hcp]
      rfl
    have h10 : reebField (flattened δ H) (t + T, z) = reebField (flattened δ H) (t, z) := by
      rw [reebField_eq hFs, reebField_eq hFs, periodic_fderiv hFp, hFp]
    have h11 (j : Fin 3) : blend δ e j (t + T, z) = blend δ e j (t, z) := by
      rw [blend, blend, hep]
    simp only [E, V, h9, h10, h11, periodic_fderiv hFp, and_self]
  · -- nothing changes far from the axis
    intro q hq hq'
    have hqρ := hq'.trans hδ2
    have h8 : ‖(ψ δ q).2‖ < 8 * δ :=
      (norm_snd_inverse_le (contDiff_discShift hk δ) hψ1 hv0 hψ3 q).trans_lt (by linarith)
    obtain ⟨h9, h9'⟩ := lt_min_iff.1 (h8.trans hδ1)
    set p := ψ δ q with hpq
    have h10 : 3 * δ ^ 2 < ‖p.2‖ ^ 2 := by
      have h11 := h7 p.1 p.2 (h8.le.trans hδ8.2)
      rw [norm_iteratedFDeriv_zero] at h11
      have h12 : ‖(discShift k δ p).2‖ ≤ C₇ * (8 * δ) ^ 2 := by
        refine (norm_snd_le _).trans ((norm_snd_le _).trans ?_)
        rw [cutDisc, norm_smul]
        refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (h11.trans (by gcongr))
        rw [discCutoff, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _
      have h13 : ‖q.2‖ ≤ ‖p.2‖ + ‖(discShift k δ p).2‖ := by
        conv_lhs => rw [← hψ3 q, ← hpq, Prod.snd_add]
        exact norm_add_le _ _
      have h14 : C₇ * (8 * δ) ^ 2 ≤ 1 / 4 * δ := by
        calc _ = C₇ * 64 * δ * δ := by ring
          _ ≤ _ := by gcongr
      nlinarith
    have h11 : discDeriv k δ p = fderiv ℝ G p :=
      (hkD h9).trans (flatDisc_eventuallyEq hδ h10).fderiv_eq
    have h12 : (G p).2 = q := by
      rw [← flatDisc_eq (G := G) hδ h10.le, hkq h9, hψ3]
    have h13 := hG.apply_fderiv p 1 h9'
    rw [h12, hK q hqρ, mul_one] at h13
    have h14 (j : Fin 3) : blend δ e j q = e q j := by
      rw [blend, cutoff_eq_one hδ hq, one_smul, add_sub_cancel]
    have h15 := fderiv_flattened_eq hH hδ hq
    have h16 : reebField (flattened δ H) q = frameSum (e q) (v q) := by
      rw [h.frameSum_eq q hqρ, reebField_eq hFs, reebField_eq hH, h15, flattened_eq hδ hq]
    have h17 := newFrame_eq (h.isInvertible q hqρ) (h.dotProduct_self q hqρ)
      (h15.symm ▸ h.tubeArea_apply q hqρ) h16 (h11.symm ▸ h13) (hgen q hq').area_pos
    simp only [E, V, h14]
    exact h17
  · -- the discs are planes near the axis
    intro q hq
    have h8 : discShift k δ q = 0 := by
      rw [discShift, cutDisc_eq_zero hδ hq.le]
      rfl
    have h9 : ψ δ q = q := by
      have h9 := hψ4 q
      rwa [h8, add_zero] at h9
    have h10 : discDeriv k δ q = ContinuousLinearMap.inr ℝ ℝ (ℝ × ℂ) := by
      have h11 : cutDisc k δ =ᶠ[𝓝 q] fun _ => 0 :=
        (hO hq).mono fun x hx => cutDisc_eq_zero hδ (le_of_lt hx)
      rw [discDeriv, h11.fderiv_eq, fderiv_fun_const]
      exact add_zero _
    have h14 (j : Fin 3) : blend δ e j q = stdFrame j := by
      rw [blend, cutoff_eq_zero hδ hq.le, zero_smul, add_zero]
    simp only [E, V, h9, h10, h14]
    exact newFrame_inr (hF.reebField_ne_zero (by linarith))
  · -- the linearised flow
    intro p hp w
    refine (norm_variation_sub_le hM.1 hM.2 hn.1 hn.2 hp
      ((hO hp).mono fun q hq => hF.frameMul_gradient hq hFs)
      (h5 δ hδ hδ8.1 (by linarith) p hp.le w)).trans ?_
    calc _ = (2 * C₃ * C₄ * 4 + C₅) * δ * ‖w‖ := by ring
      _ ≤ _ := by gcongr
  · -- the discs
    intro K' hK' hK''
    refine hasNormalDiscs_flatDisc hG hδ (fun p hp => (h6.2 p ?_).trans hC6) fun p w hp => ?_
    · exact hp.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    obtain ⟨hp1, hp3⟩ := lt_min_iff.1 hp
    obtain ⟨hp1, hp2⟩ := lt_min_iff.1 hp1
    rw [hkq hp1]
    have h8 := norm_apply_le_half (contDiff_discShift hk δ) hψ1 hv0 p
    have h9 : ‖(p + discShift k δ p).2‖ ≤ 3 / 2 * ‖p.2‖ := by
      refine (norm_add_le _ _).trans ?_
      have := (norm_snd_le (discShift k δ p)).trans h8
      linarith
    rcases lt_or_ge ‖(p + discShift k δ p).2‖ (4 * δ) with h10 | h10
    · have h11 := (hgen _ h10).frameMul_newFrame w
      rw [hψ4, hkD hp1] at h11
      rw [hK' _ h10]
      simp only [E, V]
      rw [hψ4, hkD hp1]
      exact h11
    · have h11 : 3 * δ ^ 2 < ‖p.2‖ ^ 2 := by nlinarith
      have h12 := hG.apply_fderiv p w hp2
      rw [← flatDisc_eq (G := G) hδ h11.le, hkq hp1, ← (flatDisc_eventuallyEq hδ h11).fderiv_eq]
        at h12
      rw [hK'' _ (by linarith) (by linarith)]
      exact h12

end EmbeddedContact.Flat
