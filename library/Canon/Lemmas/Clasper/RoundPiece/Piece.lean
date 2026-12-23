/-
The standard disc in a round disc with given bands.
-/
import Canon.Lemmas.Clasper.RoundPiece.ArcGerms
import Canon.Lemmas.Clasper.RoundPiece.Map

/-!
# The standard disc in a round disc with given bands

Three bands attached to the unit disc along arcs of its boundary, and given near these arcs, are
the bands of a copy of the standard disc which fills the unit disc but for small notches at the
ends of the arcs.

## Main results

* `Clasper.exists_pieceMap`
-/

open Set Function Filter Metric Manifold
open scoped ContDiff Topology

noncomputable section

namespace Clasper

/-- The chord of the standard disc at slot `0`. -/
def endChord : Set ℂ := {z | z.re = 2 ∧ |z.im| ≤ 21 / 10}

/-- The radial map which carries an arc of the unit circle to the line of the chord at slot `0`. -/
def chordPoint (ξ : ℂ) : ℂ := (2 * ‖ξ‖ / ξ.re) • ξ

/-- The distance of the image from the line through the centre parallel to the chord. -/
theorem chordPoint_re {ξ : ℂ} (h : ξ.re ≠ 0) : (chordPoint ξ).re = 2 * ‖ξ‖ := by
  rw [chordPoint, Complex.real_smul, Complex.re_ofReal_mul]
  field_simp

/-- The distance of the points of the chord from the centre. -/
theorem norm_le_of_mem_endChord {w : ℂ} (hw : w ∈ endChord) : ‖w‖ ≤ 29 / 10 := by
  refine le_of_sq_le_sq ?_ (by norm_num)
  rw [Complex.sq_norm, Complex.normSq_apply, hw.1]
  nlinarith [abs_nonneg w.im, sq_abs w.im, hw.2]

/-- The radial map from the chord to the circle keeps the sides. -/
theorem norm_smul_chord {w : ℂ} (hw : 0 < w.re) : ‖(w.re / (2 * ‖w‖)) • w‖ = w.re / 2 := by
  have h0 : 0 < ‖w‖ := hw.trans_le (Complex.re_le_norm w)
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp

/-- The radial map inverts the one that carries the chord to the circle. -/
theorem chordPoint_smul {w : ℂ} (hw : 0 < w.re) : chordPoint ((w.re / (2 * ‖w‖)) • w) = w := by
  have h0 : 0 < ‖w‖ := hw.trans_le (Complex.re_le_norm w)
  rw [chordPoint, norm_smul_chord hw, Complex.smul_re, smul_eq_mul, smul_smul]
  convert one_smul ℝ w
  field_simp

/-- The radial map is smooth with positive Jacobian. -/
theorem contDiffAt_chordPoint {ξ : ℂ} (h : 0 < ξ.re) :
    ContDiffAt ℝ ∞ chordPoint ξ ∧ 0 < (fderiv ℝ chordPoint ξ).det := by
  have h0 : ξ ≠ 0 := fun h' => by simp [h'] at h
  have hF : ContDiffAt ℝ ∞ (fun ξ : ℂ => 2 * ‖ξ‖ / ξ.re) ξ :=
    (contDiffAt_const.mul (contDiffAt_norm ℝ h0)).div Complex.reCLM.contDiff.contDiffAt h.ne'
  refine ⟨hF.smul contDiffAt_id, ?_⟩
  have hFd := (hF.differentiableAt (by simp)).hasFDerivAt
  have hM : HasFDerivAt chordPoint ((2 * ‖ξ‖ / ξ.re) • ContinuousLinearMap.id ℝ ℂ +
      (fderiv ℝ (fun ξ : ℂ => 2 * ‖ξ‖ / ξ.re) ξ).smulRight ξ) ξ := hFd.smul (hasFDerivAt_id ξ)
  have hline : HasDerivAt (fun t : ℝ => t • ξ) ξ 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const ξ
  have h1 : HasDerivAt (fun t : ℝ => 2 * ‖t • ξ‖ / (t • ξ).re)
      (fderiv ℝ (fun ξ : ℂ => 2 * ‖ξ‖ / ξ.re) ξ ξ) 1 :=
    hFd.comp_hasDerivAt_of_eq 1 hline (by simp)
  have h2 : fderiv ℝ (fun ξ : ℂ => 2 * ‖ξ‖ / ξ.re) ξ ξ = 0 := by
    refine h1.unique ((hasDerivAt_const (1 : ℝ) (2 * ‖ξ‖ / ξ.re)).congr_of_eventuallyEq ?_)
    filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with t ht
    rw [norm_smul, Real.norm_of_nonneg ht.le, Complex.real_smul, Complex.re_ofReal_mul]
    field_simp
  rw [hM.fderiv, det_smul_id_add_smulRight, h2, add_zero]
  have : 0 < ‖ξ‖ := norm_pos_iff.2 h0
  positivity

/-- A band given by a germ at the chord of the standard disc: the chord goes to the unit circle,
with the sides kept, and the orientation is preserved. -/
structure IsBandGerm (f : ℂ → ℂ) : Prop where
  /-- The germ is smooth and keeps the sides. -/
  eventually : ∀ z ∈ endChord, ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ f w ∧
    SignType.sign (‖f w‖ - 1) = SignType.sign (w.re - 2)
  /-- The germ preserves orientation. -/
  det_pos : ∀ z ∈ endChord, 0 < (fderiv ℝ f z).det

namespace IsBandGerm

variable {f : ℂ → ℂ}

/-- The germ carries the chord to the unit circle. -/
theorem norm_eq (h : IsBandGerm f) {z : ℂ} (hz : z ∈ endChord) : ‖f z‖ = 1 := by
  have h1 := (h.eventually z hz).self_of_nhds.2
  rwa [hz.1, sub_self, sign_zero, sign_eq_zero_iff, sub_eq_zero] at h1

/-- The germ is continuous at the chord. -/
theorem continuousOn (h : IsBandGerm f) : ContinuousOn f endChord := fun z hz =>
  (h.eventually z hz).self_of_nhds.1.continuousAt.continuousWithinAt

/-- A rotated band. -/
theorem mul (h : IsBandGerm f) {u : ℂ} (hu : ‖u‖ = 1) : IsBandGerm fun w => u * f w := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · filter_upwards [h.eventually z hz] with w hw
    exact ⟨contDiffAt_const.mul hw.1, by rw [norm_mul, hu, one_mul, hw.2]⟩
  · have h1 : HasDerivAt (fun z => u * z) u (f z) := by
      simpa using (hasDerivAt_id (f z)).const_mul u
    exact det_fderiv_comp_pos (g := fun z => u * z) h1.complexToReal_fderiv.differentiableAt
      ((h.eventually z hz).self_of_nhds.1.differentiableAt (by simp))
      (det_fderiv_pos_of_hasDerivAt h1 (norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)))
      (h.det_pos z hz)

end IsBandGerm

variable {f : ℂ → ℂ}

/-- A map which carries the chord to the unit circle, keeps the sides and preserves orientation
runs through its arc counterclockwise. -/
theorem IsBandGerm.strictMonoOn_arg (hf : IsBandGerm f)
    (hslit : ∀ z ∈ endChord, f z ∈ Complex.slitPlane) :
    StrictMonoOn (fun y : ℝ => (f ⟨2, y⟩).arg) (Icc (-(21 / 10)) (21 / 10)) := by
  let g : ℂ → ℂ := fun w => Complex.log (f (w + 2))
  have hmem : ∀ y ∈ Icc (-(21 / 10) : ℝ) (21 / 10), (⟨2, y⟩ : ℂ) ∈ endChord := fun y hy =>
    ⟨rfl, abs_le.2 hy⟩
  have hadd : ∀ y : ℝ, (y : ℂ) * Complex.I + 2 = ⟨2, y⟩ := fun y => by
    apply Complex.ext <;> simp
  have hder : ∀ y ∈ Icc (-(21 / 10) : ℝ) (21 / 10), ∃ d, 0 < d ∧
      HasDerivAt (fun y : ℝ => (f ⟨2, y⟩).arg) d y := fun y hy => by
    have hz := hmem y hy
    have hfz : DifferentiableAt ℝ f (y * Complex.I + 2) := by
      rw [hadd]
      exact (hf.eventually _ hz).self_of_nhds.1.differentiableAt (by simp)
    have hf2 : DifferentiableAt ℝ (fun w => f (w + 2)) (y * Complex.I) :=
      DifferentiableAt.comp (g := f) (f := fun w : ℂ => w + 2) _ hfz
        (differentiableAt_id.add_const 2)
    have hs : f (y * Complex.I + 2) ∈ Complex.slitPlane := by
      rw [hadd]
      exact hslit _ hz
    have hg : DifferentiableAt ℝ g (y * Complex.I) :=
      DifferentiableAt.comp (g := Complex.log) (f := fun w => f (w + 2)) _
        (Complex.hasStrictDerivAt_log hs).hasDerivAt.complexToReal_fderiv.differentiableAt hf2
    have hc : Tendsto (fun w : ℂ => w + 2) (𝓝 (y * Complex.I)) (𝓝 ⟨2, y⟩) := by
      rw [← hadd]
      exact (continuous_add_const 2).tendsto _
    have h1 := fderiv_pos_of_keeps_axis (g := g) (y := y * Complex.I) (by simp) hg (by
      have h2 := hf2.continuousAt.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds hs)
      filter_upwards [h2, hc.eventually (hf.eventually _ hz)] with w h3 h4
      rw [sign_log_re (Complex.slitPlane_ne_zero h3), h4.2]
      simp)
      (det_fderiv_log_comp_pos hf2 hs (by
        rw [fderiv_comp_add_right, hadd]
        exact hf.det_pos _ hz))
    have hl : HasDerivAt (fun y : ℝ => (y : ℂ) * Complex.I) Complex.I y := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I
    refine ⟨_, h1.2.2, (Complex.imCLM.hasFDerivAt.comp_hasDerivAt y
      (hg.hasFDerivAt.comp_hasDerivAt y hl)).congr_of_eventuallyEq (.of_forall fun t => ?_)⟩
    show _ = (Complex.log (f (t * Complex.I + 2))).im
    rw [hadd, Complex.log_im]
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun y hy => ?_) fun y hy => ?_
  · obtain ⟨d, -, hd⟩ := hder y hy
    exact hd.continuousAt.continuousWithinAt
  · obtain ⟨d, h, hd⟩ := hder y (interior_subset hy)
    rwa [hd.deriv]

/-- The arguments of the directions of the slots. -/
def slotAngle : Fin 3 → ℝ := ![0, 2 * Real.pi / 3, -(2 * Real.pi / 3)]

/-- The directions of the slots in terms of their arguments. -/
theorem slotDir_eq_slotAngle (k : Fin 3) :
    slotDir k = Real.cos (slotAngle k) + Real.sin (slotAngle k) * Complex.I := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  have hc : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hs : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [h, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [slotDir_eq_cases]
  fin_cases k
  · simp [slotAngle]
  · simp only [slotAngle, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, hc, hs]
    apply Complex.ext <;> simp
    norm_num
  · simp only [slotAngle, Fin.reduceFinMk, Matrix.cons_val, Real.cos_neg, Real.sin_neg, hc, hs]
    apply Complex.ext <;> simp
    norm_num

/-- The argument of a point of the chord, seen from the centre. -/
theorem abs_arg_lt_of_mem_endChord {w : ℂ} (hw : w ∈ endChord) : |w.arg| < Real.pi / 3 := by
  have h0 : w ≠ 0 := fun h => by simpa [h] using hw.1
  have h1 := norm_le_of_mem_endChord hw
  have h2 : Real.cos (Real.pi / 3) < Real.cos |w.arg| := by
    rw [Real.cos_abs, Complex.cos_arg h0, Real.cos_pi_div_three, hw.1,
      lt_div_iff₀ (norm_pos_iff.2 h0)]
    linarith
  exact (Real.strictAntiOn_cos.lt_iff_gt ⟨by positivity, by linarith [Real.pi_pos]⟩
    ⟨abs_nonneg _, Complex.abs_arg_le_pi w⟩).1 h2

/-- The argument of a point in the directions near a slot. -/
theorem arg_slotDir_mul {w : ℂ} (hw : w ∈ endChord) {r : ℝ} (hr : 0 < r) (k : Fin 3) :
    (slotDir k * (r • w)).arg = slotAngle k + w.arg := by
  have h0 : w ≠ 0 := fun h => by simpa [h] using hw.1
  have h1 := abs_lt.1 (abs_arg_lt_of_mem_endChord hw)
  have h2 : slotAngle k + w.arg ∈ Ioc (-Real.pi) Real.pi := by
    have := Real.pi_pos
    fin_cases k <;> simp [slotAngle] <;> constructor <;> linarith
  rw [← Complex.arg_mul_cos_add_sin_mul_I (mul_pos hr (norm_pos_iff.2 h0)) h2]
  congr 1
  conv_lhs => rw [slotDir_eq_slotAngle, ← Complex.norm_mul_cos_add_sin_mul_I w]
  push_cast
  rw [Complex.cos_add, Complex.sin_add, Complex.real_smul]
  linear_combination ((r : ℂ) * ‖w‖ * Complex.sin (slotAngle k) * Complex.sin w.arg) *
    Complex.I_sq

/-- The chord is compact. -/
theorem isCompact_endChord : IsCompact endChord := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ((isBounded_closedBall (x := (0 : ℂ))
    (r := 5)).subset fun z hz => ?_)
  · exact (isClosed_eq Complex.continuous_re continuous_const).inter
      (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)
  · rw [mem_closedBall_zero_iff]
    refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
    rw [hz.1, abs_two]
    linarith [hz.2]

/-- A point in a direction close to that of a slot is not so close to the others. -/
theorem slotCoord_le_norm_div_two {z : ℂ} {j k : Fin 3} (hz : z ≠ 0)
    (hk : 17 / 25 * ‖z‖ ≤ slotCoord k z) (hj : j ≠ k) : slotCoord j z ≤ ‖z‖ / 2 := by
  have h0 := norm_pos_iff.2 hz
  have h := slotCoord_le_half (norm_inv_smul_self hz) (k := k) (j := j) (by
    rwa [map_smul, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ h0]) hj
  rwa [map_smul, smul_eq_mul, inv_mul_eq_div, div_le_iff₀ h0, one_div_mul_eq_div] at h

/-- **Extension of germs along three arcs.**  Three germs at the chord of the standard disc, which
carry it to disjoint arcs of the unit circle, are given by one diffeomorphism of the plane that
keeps the unit disc and the points near the origin. -/
theorem exists_discMap_of_chords {β : Fin 3 → ℂ → ℂ}
    (hβ : ∀ k, IsBandGerm (β k))
    (hslit : ∀ k, ∀ z ∈ endChord, β k z ∈ Complex.slitPlane)
    (hord : ∀ z ∈ endChord, ∀ z' ∈ endChord,
      (β 2 z).arg < (β 0 z').arg ∧ (β 0 z).arg < (β 1 z').arg) :
    ∃ H : ℂ → ℂ, ContDiff ℝ ∞ H ∧ Bijective H ∧ (∀ z, 0 < (fderiv ℝ H z).det) ∧
      (∀ z, SignType.sign (‖H z‖ - 1) = SignType.sign (‖z‖ - 1)) ∧
      (∀ z, ‖z‖ ≤ 3 / 5 → H z = z) ∧
      ∀ k, ∀ z ∈ endChord, ∀ᶠ w in 𝓝 z, H (slotDir k * ((w.re / (2 * ‖w‖)) • w)) = β k w := by
  classical
  let S : ℂ → ℂ := fun w => (w.re / (2 * ‖w‖)) • w
  let T : Fin 3 → ℂ → ℂ := fun k z => chordPoint (starRingEnd ℂ (slotDir k) * z)
  have hre : ∀ w ∈ endChord, 0 < w.re := fun w hw => hw.1 ▸ two_pos
  have hconj : ∀ k (z : ℂ), starRingEnd ℂ (slotDir k) * (slotDir k * z) = z := fun k z => by
    rw [← mul_assoc, Complex.conj_mul', norm_slotDir]
    simp
  have hTS : ∀ k w, 0 < w.re → T k (slotDir k * S w) = w := fun k w hw => by
    simp only [T, S, hconj, chordPoint_smul hw]
  have hSre : ∀ w, 0 < w.re → 0 < (S w).re := fun w hw => by
    have h0 : 0 < ‖w‖ := hw.trans_le (Complex.re_le_norm w)
    simp only [S, Complex.smul_re, smul_eq_mul]
    positivity
  have hS1 : ∀ w ∈ endChord, ‖S w‖ = 1 := fun w hw => by
    rw [norm_smul_chord (hre w hw), hw.1]
    norm_num
  -- the slot near which a point lies
  let κ : ℂ → Fin 3 := fun z => if 17 / 25 * ‖z‖ < slotCoord 1 z then 1 else
    if 17 / 25 * ‖z‖ < slotCoord 2 z then 2 else 0
  have hκ : ∀ k z, z ≠ 0 → 17 / 25 * ‖z‖ < slotCoord k z → κ z = k := fun k z hz hk => by
    have h0 := norm_pos_iff.2 hz
    have hj : ∀ j, j ≠ k → ¬17 / 25 * ‖z‖ < slotCoord j z := fun j hj h => by
      linarith [slotCoord_le_norm_div_two hz hk.le hj]
    fin_cases k
    · simp only [κ, if_neg (hj 1 (by decide)), if_neg (hj 2 (by decide))]
      rfl
    · simp only [κ]
      exact if_pos hk
    · simp only [κ, if_neg (hj 1 (by decide))]
      exact if_pos hk
  let G : ℂ → ℂ := fun z => β (κ z) (T (κ z) z)
  have hSc : ∀ w, 0 < w.re → ContinuousAt S w := fun w hw =>
    (Complex.continuous_re.continuousAt.div (continuous_const.mul continuous_norm).continuousAt
      (mul_pos two_pos (hw.trans_le (Complex.re_le_norm w))).ne').smul continuousAt_id
  have hSn : ∀ k, ∀ w ∈ endChord, ‖slotDir k * S w‖ = 1 := fun k w hw => by
    rw [norm_mul, norm_slotDir, one_mul, hS1 w hw]
  have hGT : ∀ k, ∀ w ∈ endChord, ∀ᶠ z in 𝓝 (slotDir k * S w), G z = β k (T k z) := by
    intro k w hw
    have h1 : 17 / 25 * ‖slotDir k * S w‖ < slotCoord k (slotDir k * S w) := by
      have h0 : 0 < ‖w‖ := (hre w hw).trans_le (Complex.re_le_norm w)
      rw [hSn k w hw, slotCoord_mul_self]
      simp only [S, Complex.smul_re, smul_eq_mul, hw.1]
      rw [show 2 / (2 * ‖w‖) * 2 = 2 / ‖w‖ by field_simp, lt_div_iff₀ h0]
      linarith [norm_le_of_mem_endChord hw]
    filter_upwards [(isOpen_lt (continuous_const.mul continuous_norm)
      (slotCoord k).continuous).mem_nhds h1, isOpen_compl_singleton.mem_nhds
        (show slotDir k * S w ≠ 0 from norm_ne_zero_iff.1 (by rw [hSn k w hw]; exact one_ne_zero))]
      with z hz hz0
    simp only [G, hκ k z hz0 hz]
  -- the radial map at the arcs
  have hT : ∀ k z, 0 < (starRingEnd ℂ (slotDir k) * z).re → ContDiffAt ℝ ∞ (T k) z ∧
      0 < (fderiv ℝ (T k) z).det := fun k z hz => by
    have hl : HasDerivAt (fun z => starRingEnd ℂ (slotDir k) * z)
        (starRingEnd ℂ (slotDir k)) z := by
      simpa using (hasDerivAt_id z).const_mul (starRingEnd ℂ (slotDir k))
    have h1 := contDiffAt_chordPoint hz
    have h2 : ContDiff ℝ ∞ fun z => starRingEnd ℂ (slotDir k) * z :=
      contDiff_const.mul contDiff_id
    refine ⟨ContDiffAt.comp (g := chordPoint) (f := fun z => starRingEnd ℂ (slotDir k) * z) z h1.1
      h2.contDiffAt, det_fderiv_comp_pos (g := chordPoint) (h1.1.differentiableAt (by simp))
      (h2.differentiable (by simp) z) h1.2 (det_fderiv_pos_of_hasDerivAt hl fun h => ?_)⟩
    have := norm_slotDir k
    rw [← Complex.norm_conj, h, norm_zero] at this
    exact zero_ne_one this
  have hTre : ∀ k, ∀ w ∈ endChord,
      ∀ᶠ z in 𝓝 (slotDir k * S w), 0 < (starRingEnd ℂ (slotDir k) * z).re := fun k w hw =>
    (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_const_mul _))).mem_nhds
      (by
        show 0 < (starRingEnd ℂ (slotDir k) * (slotDir k * S w)).re
        rw [hconj]
        exact hSre w (hre w hw))
  have hTc : ∀ k, ∀ w ∈ endChord, Tendsto (T k) (𝓝 (slotDir k * S w)) (𝓝 w) := fun k w hw => by
    have h := (hT k _ (hTre k w hw).self_of_nhds).1.continuousAt.tendsto
    rwa [hTS k w (hre w hw)] at h
  have hGw : ∀ k, ∀ w ∈ endChord, G (slotDir k * S w) = β k w := fun k w hw => by
    rw [(hGT k w hw).self_of_nhds, hTS k w (hre w hw)]
  have harg : ∀ k, ∀ w ∈ endChord, (slotDir k * S w).arg = slotAngle k + w.arg := fun k w hw =>
    arg_slotDir_mul hw (div_pos (hre w hw)
      (mul_pos two_pos ((hre w hw).trans_le (Complex.re_le_norm w)))) k
  obtain ⟨H, h1, h2, h3, h4, h5, h6⟩ := exists_discMap_extending (G := G)
    (A := ⋃ k, (fun w => slotDir k * S w) '' endChord)
    (isCompact_iUnion fun k => isCompact_endChord.image_of_continuousOn fun w hw =>
      (continuousAt_const.mul (hSc w (hre w hw))).continuousWithinAt)
    (by
      rintro _ ⟨_, ⟨k, rfl⟩, w, hw, rfl⟩
      exact hSn k w hw)
    (by
      rintro _ ⟨_, ⟨k, rfl⟩, w, hw, rfl⟩
      refine Complex.mem_slitPlane_iff_arg.2 ⟨?_, norm_ne_zero_iff.1 (by
        rw [hSn k w hw]; exact one_ne_zero)⟩
      have h1 := (abs_lt.1 (abs_arg_lt_of_mem_endChord hw)).2
      rw [harg k w hw]
      refine ne_of_lt ?_
      have := Real.pi_pos
      fin_cases k <;> simp [slotAngle] <;> linarith)
    (by
      rintro _ ⟨_, ⟨k, rfl⟩, w, hw, rfl⟩
      filter_upwards [eventually_eventually_nhds.2 (hGT k w hw),
        (hTc k w hw).eventually ((hβ k).eventually w hw), hTre k w hw] with z e1 e2 e3
      refine ⟨(ContDiffAt.comp (g := β k) z e2.1 (hT k z e3).1).congr_of_eventuallyEq e1, ?_⟩
      rw [e1.self_of_nhds, e2.2]
      simp only [T, chordPoint_re e3.ne', norm_mul, Complex.norm_conj, norm_slotDir, one_mul]
      rw [show 2 * ‖z‖ - 2 = 2 * (‖z‖ - 1) by ring, sign_mul, sign_pos two_pos, one_mul])
    (by
      rintro _ ⟨_, ⟨k, rfl⟩, w, hw, rfl⟩
      have e := hTS k w (hre w hw)
      have e1 := (hβ k).eventually w hw
      have e2 := hT k _ (hTre k w hw).self_of_nhds
      have e3 : G =ᶠ[𝓝 (slotDir k * S w)] β k ∘ T k := hGT k w hw
      rw [e3.fderiv_eq]
      exact det_fderiv_comp_pos (g := β k) (by
        rw [e]; exact e1.self_of_nhds.1.differentiableAt (by simp))
        (e2.1.differentiableAt (by simp)) (by rw [e]; exact (hβ k).det_pos w hw) e2.2)
    (by
      rintro _ ⟨_, ⟨k, rfl⟩, w, hw, rfl⟩
      show G (slotDir k * S w) ∈ _
      rw [hGw k w hw]
      exact hslit k w hw)
    (by
      rintro _ ⟨_, ⟨k, rfl⟩, w, hw, rfl⟩ _ ⟨_, ⟨j, rfl⟩, w', hw', rfl⟩ h
      simp only [hGw k w hw, hGw j w' hw'] at h ⊢
      rw [harg k w hw, harg j w' hw'] at h
      have b1 := abs_lt.1 (abs_arg_lt_of_mem_endChord hw)
      have b2 := abs_lt.1 (abs_arg_lt_of_mem_endChord hw')
      have hpi := Real.pi_pos
      rcases eq_or_ne k j with rfl | hkj
      · have h1 := Real.strictMonoOn_tan ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          (lt_of_add_lt_add_left h)
        rw [Complex.tan_arg, Complex.tan_arg, hw.1, hw'.1] at h1
        have h2 := (hβ k).strictMonoOn_arg (hslit k) (abs_le.1 hw.2) (abs_le.1 hw'.2)
          (by linarith)
        simp only at h2
        rwa [show (⟨2, w.im⟩ : ℂ) = w from Complex.ext hw.1.symm rfl,
          show (⟨2, w'.im⟩ : ℂ) = w' from Complex.ext hw'.1.symm rfl] at h2
      · have h2 : (2 : ℂ) ∈ endChord := ⟨rfl, by norm_num⟩
        fin_cases k <;> fin_cases j <;> simp [slotAngle] at h hkj
        · exact (hord w hw w' hw').2
        · exfalso
          linarith
        · exfalso
          linarith
        · exfalso
          linarith
        · exact (hord w hw w' hw').1
        · exact (hord w hw 2 h2).1.trans (hord 2 h2 w' hw').2)
  refine ⟨H, h1, h2, h3, h4, h5, fun k z hz => ?_⟩
  have e1 := eventually_nhdsSet_iff_forall.1 h6 (slotDir k * S z)
    (mem_iUnion.2 ⟨k, mem_image_of_mem _ hz⟩)
  have e2 : Tendsto (fun w => slotDir k * S w) (𝓝 z) (𝓝 (slotDir k * S z)) :=
    continuousAt_const.mul (hSc z (hre z hz))
  filter_upwards [e2.eventually (e1.and (hGT k z hz)),
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (hre z hz)] with w h7 h8
  rw [h7.1, h7.2, hTS k w h8]

variable {a b : ℝ} {β : Fin 3 → ℂ → ℂ} {V : Set ℂ}

/-- **The standard disc in a round disc with given bands.**  Three bands attached to the unit disc
along arcs, numbered by the slots in the order of the arcs, and given by germs `β k` at the chord
of the standard disc, are the bands of an embedding `σ` of the standard disc in the unit disc.  The
points of the unit disc which are missing lie in a given neighbourhood of the ends of the arcs.
The embedding is the given map `z ↦ (a + b |z|) z / |z|` in the inner part. -/
theorem exists_pieceMap (ha : 0 ≤ a) (hb0 : 0 < b) (hb : b ≤ 1 / 3)
    (hab : a + b * (8 / 5) ≤ 8 / 15)
    (hβ : ∀ k, IsBandGerm (β k))
    (hslit : ∀ k, ∀ z ∈ endChord, β k z ∈ Complex.slitPlane)
    (hord : ∀ z ∈ endChord, ∀ z' ∈ endChord,
      (β 2 z).arg < (β 0 z').arg ∧ (β 0 z).arg < (β 1 z').arg)
    (hV : IsOpen V) (hVc : ∀ k, ∀ z ∈ endChord, |z.im| = 21 / 10 → β k z ∈ V) :
    ∃ σ : ℂ → ℂ, (∀ z ≠ 0, ContDiffAt ℝ ∞ σ z ∧ 0 < (fderiv ℝ σ z).det) ∧ InjOn σ {0}ᶜ ∧
      (∀ z, ‖z‖ ≤ 8 / 5 → σ z = ((a + b * ‖z‖) / ‖z‖) • z) ∧
      (∀ z ≠ 0, ∀ r ∈ Ioc 0 (8 / 5 : ℝ), r < ‖z‖ ↔ a + b * r < ‖σ z‖) ∧
      (∀ k, ∀ z ∈ endChord, ∀ᶠ w in 𝓝 z, σ (slotDir k * w) = β k w) ∧
      (∀ z ∈ discPlane, ‖σ z‖ ≤ 1) ∧
      ∀ ζ, a < ‖ζ‖ → ‖ζ‖ ≤ 1 → ζ ∉ V →
        ∃ z ∈ discPlane, z ≠ 0 ∧ σ z = ζ ∧ (‖ζ‖ < 1 → z ∈ interior discPlane) := by
  obtain ⟨H, hH, hHb, hHd, hHs, hHi, hHβ⟩ := exists_discMap_of_chords hβ hslit hord
  have hle : ∀ z, ‖H z‖ ≤ 1 ↔ ‖z‖ ≤ 1 := fun z => by
    rw [← sub_nonpos, ← sign_nonpos_iff, hHs, sign_nonpos_iff, sub_nonpos]
  have hlt : ∀ z, ‖H z‖ < 1 ↔ ‖z‖ < 1 := fun z => by
    rw [← sub_neg, ← sign_eq_neg_one_iff, hHs, sign_eq_neg_one_iff, sub_neg]
  -- the points near the origin are kept
  have hin : ∀ z, ∀ r ≤ (3 / 5 : ℝ), r < ‖H z‖ ↔ r < ‖z‖ := fun z r hr => by
    rcases le_or_gt ‖z‖ (3 / 5) with h | h
    · rw [hHi z h]
    · refine iff_of_true (hr.trans_lt (not_le.1 fun h' => ?_)) (hr.trans_lt h)
      rw [hHb.1 (hHi _ h')] at h'
      exact h.not_ge h'
  obtain ⟨P, hP, hPi, hPr, hPn, hPc, hP1, hPs⟩ := exists_roundMap ha hb0 hb hab
    (hV.preimage hH.continuous) fun k w h1 h2 => by
      have hz : (⟨2, w.im * (29 / 10)⟩ : ℂ) ∈ endChord := ⟨rfl, by
        rw [abs_mul, h2]
        norm_num⟩
      have hn : ‖(⟨2, w.im * (29 / 10)⟩ : ℂ)‖ = 29 / 10 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm, Complex.normSq_apply]
        have := sq_abs w.im
        rw [h2] at this
        nlinarith
      have e := (hHβ k _ hz).self_of_nhds
      have e1 : ((2 : ℝ) / (2 * (29 / 10))) • (⟨2, w.im * (29 / 10)⟩ : ℂ) = w := by
        apply Complex.ext
        · rw [Complex.smul_re, h1]
          norm_num
        · rw [Complex.smul_im]
          simp
          ring
      rw [hn, e1] at e
      show H _ ∈ V
      rw [e]
      refine hVc k _ hz ?_
      rw [abs_mul, h2]
      norm_num
  refine ⟨H ∘ P, fun z hz => ?_, hHb.1.comp_injOn hPi, fun z hz => ?_, fun z hz r hr => ?_,
    fun k z hz => ?_, fun z hz => (hle _).2 (hP1 z hz), fun ζ h1 h2 h3 => ?_⟩
  · have h1 := hP z hz
    exact ⟨hH.contDiffAt.comp z h1.1, det_fderiv_comp_pos (hH.differentiable (by simp) _)
      (h1.1.differentiableAt (by simp)) (hHd _) h1.2⟩
  · rw [comp_apply, hPr z hz]
    refine hHi _ ?_
    rw [norm_smul, norm_div, norm_norm, Real.norm_of_nonneg (by positivity)]
    rcases eq_or_ne z 0 with rfl | h0
    · norm_num
    · rw [div_mul_cancel₀ _ (norm_ne_zero_iff.2 h0)]
      nlinarith
  · rw [comp_apply, hin _ _ (by nlinarith [hr.2]), hPn z hz r hr]
  · filter_upwards [hHβ k z hz, hPc k z hz.1 hz.2] with w h1 h2
    rw [comp_apply, h2, ← h1, mul_smul_comm]
  · obtain ⟨ζ', rfl⟩ := hHb.2 ζ
    obtain ⟨z, hz, hz0, hzP, hzi⟩ := hPs ζ' ((hin _ _ (by linarith)).1 h1) ((hle _).1 h2) h3
    exact ⟨z, hz, hz0, by rw [comp_apply, hzP], fun h => hzi ((hlt _).1 h)⟩

end Clasper
