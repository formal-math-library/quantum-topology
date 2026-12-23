/-
The equations of a pane are sheets.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Pane.Sheets

/-!
# The equations of a pane are sheets

Off the middle of the places every equation changes with the place.  In the middle, a zero of the
equations of a pair is at a height at most `1`, where they change with the height, except for two
points of the sheet with the two tubes, where they change with the angle; a zero of the equations
of a circle is at a height below `21/4`.  From the height `23/4` on, the sheets of a pair are the
two straight parallels.

## Main results

* `FoamCat.KirbyColour.isPaneSheet_neckFn`, `isPaneSheet_capMix`, `isPaneSheet_straightMix`,
  `isPaneSheet_circleMix`, `isPaneSheet_pinchedFn`: the sheets.
* `FoamCat.KirbyColour.abs_pairPlace_lt_of_capMix` and its companions: their zeros are in a box.
* `FoamCat.KirbyColour.capMix_eventuallyEq` and its companions: they are stationary off the box.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter
open Lasagna (copyRadius)

noncomputable section

namespace FoamCat.KirbyColour

open Lasagna.LevelSheet (Slice lift)
open Lasagna.TubeNeck (bulge bulge_pos bulge_mul_half)

/-! ### The plane -/

theorem abs_paneCos_le_one (w : ℂ) : |paneCos w| ≤ 1 := by
  rw [paneCos, abs_div, abs_of_pos (paneNorm_pos w), div_le_one (paneNorm_pos w)]
  refine (Complex.abs_re_le_norm w).trans (Real.le_sqrt_of_sq_le ?_)
  linarith [Real.smoothTransition.le_one (4 * ‖w‖ ^ 2 - 2)]

theorem paneInner_eq_zero {w : ℂ} (h : 1 ≤ ‖w‖) : paneInner w = 0 := by
  rw [paneInner, Real.smoothTransition.one_of_one_le (by nlinarith), sub_self]

/-- Heights up to `6` come from the norms of the pane only. -/
theorem norm_mem_of_abs_paneHeight_le {w : ℂ} (h : |paneHeight w| ≤ 6) :
    ‖w‖ ∈ Icc (1 : ℝ) (7 / 4) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  unfold paneHeight at h1 h2
  exact norm_mem_of_paneLevel ⟨by linarith, by linarith⟩

theorem abs_paneHeight_of_norm {w : ℂ} (h : ‖w‖ = 1 ∨ ‖w‖ = 7 / 4) : |paneHeight w| = 6 := by
  rcases h with h | h <;> rw [paneHeight, paneLevel_eq (by linarith) (by linarith), h]
  · norm_num
  · rw [show (2 : ℝ) - 7 / 4 = ((2 : ℝ) ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow, neg_div,
      mul_div_assoc, div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
    norm_num

theorem norm_mem_Ioo_of_abs_paneHeight_lt {w : ℂ} (h : |paneHeight w| < 6) :
    ‖w‖ ∈ Ioo (1 : ℝ) (7 / 4) := by
  obtain ⟨h1, h2⟩ := norm_mem_of_abs_paneHeight_le h.le
  exact ⟨h1.lt_of_ne fun e => h.ne (abs_paneHeight_of_norm (.inl e.symm)),
    h2.lt_of_ne fun e => h.ne (abs_paneHeight_of_norm (.inr e))⟩

/-- A point whose height and place are small is in the box. -/
theorem lift_mem_paneBox {j : ℕ} {h : ℝ} (hh : h ≤ 6) {q : Slice}
    (hv : |paneHeight q.1| < h) (hu : |pairPlace j q.2| < 8) : lift q ∈ paneBox j h := by
  refine ⟨norm_mem_Ioo_of_abs_paneHeight_lt (hv.trans_le hh), hv, ?_⟩
  simpa [lift, Lasagna.LevelSheet.lift] using hu

theorem norm_eq_or_of_paneWindow {q : Slice} (h : paneWindow q = 0) :
    ‖q.1‖ = 1 ∨ ‖q.1‖ = 7 / 4 := by
  have hn := norm_nonneg q.1
  rcases mul_eq_zero.1 h with e | e
  · left; nlinarith
  · right; nlinarith

theorem abs_paneHeight_of_paneWindow {q : Slice} (h : paneWindow q = 0) :
    |paneHeight q.1| = 6 :=
  abs_paneHeight_of_norm (norm_eq_or_of_paneWindow h)

theorem fderiv_paneWindow_radial_ne {q : Slice} (h : paneWindow q = 0) :
    fderiv ℝ paneWindow q (q.1, 0) ≠ 0 := by
  have hc : HasDerivAt (fun r : ℝ => q + (r - 1) • ((q.1, 0) : Slice)) ((q.1, 0) : Slice) 1 := by
    simpa using (((hasDerivAt_id (1 : ℝ)).sub_const 1).smul_const ((q.1, 0) : Slice)).const_add q
  have hw := (contDiff_paneWindow.differentiable (by simp) q).hasFDerivAt
  have h1 := (show HasFDerivAt paneWindow (fderiv ℝ paneWindow q)
    ((fun r : ℝ => q + (r - 1) • ((q.1, 0) : Slice)) 1) by simpa using hw).comp_hasDerivAt 1 hc
  have hpoly : HasDerivAt (fun r : ℝ => (r ^ 2 * ‖q.1‖ ^ 2 - 1) * (49 / 16 - r ^ 2 * ‖q.1‖ ^ 2))
      (2 * ‖q.1‖ ^ 2 * (49 / 16 - ‖q.1‖ ^ 2) + (‖q.1‖ ^ 2 - 1) * -(2 * ‖q.1‖ ^ 2)) 1 := by
    have hsq : HasDerivAt (fun r : ℝ => r ^ 2 * ‖q.1‖ ^ 2) (2 * ‖q.1‖ ^ 2) 1 := by
      simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const (‖q.1‖ ^ 2)
    simpa using (hsq.sub_const 1).fun_mul (hsq.const_sub (49 / 16))
  have e : (fun r : ℝ => paneWindow (q + (r - 1) • ((q.1, 0) : Slice))) = fun r : ℝ =>
      (r ^ 2 * ‖q.1‖ ^ 2 - 1) * (49 / 16 - r ^ 2 * ‖q.1‖ ^ 2) := by
    funext r
    have e1 : (q + (r - 1) • ((q.1, 0) : Slice)).1 = r • q.1 := by
      simp [sub_smul]
    rw [paneWindow, e1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have h2 := HasDerivAt.unique h1 (e ▸ hpoly)
  rw [h2]
  rcases norm_eq_or_of_paneWindow h with e' | e' <;> rw [e'] <;> norm_num

/-- A smooth function is regular where it changes along a curve. -/
theorem fderiv_ne_zero_of_curve {G : Slice → ℝ} {γ : ℝ → Slice} {a d : ℝ}
    (hG : ContDiff ℝ ∞ G) (hγ : DifferentiableAt ℝ γ a) (h : HasDerivAt (G ∘ γ) d a)
    (hd : d ≠ 0) : fderiv ℝ G (γ a) ≠ 0 := by
  intro h0
  have h1 := (hG.differentiable (by simp) (γ a)).hasFDerivAt.comp_hasDerivAt a hγ.hasDerivAt
  rw [h0, zero_apply] at h1
  exact hd (h.unique h1)

/-- An equation is regular where it changes with the place. -/
theorem fderiv_paneFn_ne_of_place {j : ℕ} {f : ℝ → ℝ → ℂ → ℝ} {q : Slice} {d : ℝ}
    (hG : ContDiff ℝ ∞ (paneFn j f))
    (h : HasDerivAt (fun u => f (paneHeight q.1) u q.1) d (pairPlace j q.2)) (hd : d ≠ 0) :
    fderiv ℝ (paneFn j f) q ≠ 0 := by
  have hγ : DifferentiableAt ℝ
      (fun u : ℝ => ((q.1, pairMiddle j + pairHalf j * u / 6) : Slice)) (pairPlace j q.2) := by
    fun_prop
  have e : pairMiddle j + pairHalf j * pairPlace j q.2 / 6 = q.2 := by
    rw [pairPlace]; field_simp [(pairHalf_pos j).ne']; ring
  have hc : HasDerivAt (paneFn j f ∘ fun u : ℝ =>
      ((q.1, pairMiddle j + pairHalf j * u / 6) : Slice))
      (parallelSign j * d) (pairPlace j q.2) := by
    refine (h.const_mul _).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
    simp [paneFn, pairPlace_middle_add]
  have := fderiv_ne_zero_of_curve hG hγ hc (mul_ne_zero (parallelSign_ne_zero j) hd)
  simpa [e] using this

theorem contDiff_paneBase (t : ℝ) : ContDiff ℝ ∞ fun l => paneBase l t := by
  have : ContDiff ℝ ∞ fun l => levelRadius 2 l := by
    unfold levelRadius; fun_prop
  exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub this)).mul contDiff_const)

theorem paneHeight_paneBase {v : ℝ} (h : |v| ≤ 6) (t : ℝ) :
    paneHeight (paneBase (1 + v / 6) t) = v := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [paneHeight, paneLevel_paneBase ⟨by linarith, by linarith⟩]
  ring

theorem norm_paneBase_height {v : ℝ} (h : |v| ≤ 6) (t : ℝ) :
    ‖paneBase (1 + v / 6) t‖ ∈ Icc (1 : ℝ) (7 / 4) :=
  norm_mem_of_abs_paneHeight_le (by rwa [paneHeight_paneBase h])

theorem paneCos_paneBase_height {v : ℝ} (h : |v| ≤ 6) (t : ℝ) :
    paneCos (paneBase (1 + v / 6) t) = Real.cos t := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  exact paneCos_paneBase ⟨by linarith, by linarith⟩ t

theorem arg_paneBase {l t : ℝ} (hl : l ∈ Icc (0 : ℝ) 2) (ht : t ∈ Ioc (-Real.pi) Real.pi) :
    Complex.arg (paneBase l t) = t := by
  obtain ⟨h1, h2⟩ := levelRadius_mem hl
  rw [paneBase, Complex.arg_real_mul _ (by linarith), Complex.arg_exp_mul_I,
    (toIocMod_eq_self _).2 ⟨ht.1, by linarith [ht.2]⟩]

theorem paneBase_height_arg {w : ℂ} (h : |paneHeight w| ≤ 6) :
    paneBase (1 + paneHeight w / 6) (Complex.arg w) = w := by
  obtain ⟨h1, h2⟩ := norm_mem_of_abs_paneHeight_le h
  rw [show 1 + paneHeight w / 6 = paneLevel w by rw [paneHeight]; ring, paneBase,
    levelRadius_paneLevel (by linarith) (by linarith), sub_sub_cancel,
    Complex.norm_mul_exp_arg_mul_I]

/-- An equation is regular where it changes with the height at a fixed angle. -/
theorem fderiv_paneFn_ne_of_height {j : ℕ} {f : ℝ → ℝ → ℂ → ℝ} {q : Slice} {d : ℝ}
    {h : ℝ → ℝ} (hG : ContDiff ℝ ∞ (paneFn j f)) (hV : |paneHeight q.1| < 6)
    (he : (fun v => f v (pairPlace j q.2) (paneBase (1 + v / 6) (Complex.arg q.1)))
      =ᶠ[𝓝 (paneHeight q.1)] h)
    (hh : HasDerivAt h d (paneHeight q.1)) (hd : d ≠ 0) : fderiv ℝ (paneFn j f) q ≠ 0 := by
  have hγ : DifferentiableAt ℝ
      (fun v : ℝ => ((paneBase (1 + v / 6) (Complex.arg q.1), q.2) : Slice)) (paneHeight q.1) :=
    (DifferentiableAt.comp (g := fun l => paneBase l (Complex.arg q.1)) _
      ((contDiff_paneBase _).differentiable (by simp) _) (by fun_prop)).prodMk (by fun_prop)
  have hn : ∀ᶠ v in 𝓝 (paneHeight q.1), |v| < 6 :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds hV
  have hc : HasDerivAt (paneFn j f ∘ fun v : ℝ =>
      ((paneBase (1 + v / 6) (Complex.arg q.1), q.2) : Slice))
      (parallelSign j * d) (paneHeight q.1) := by
    refine (hh.const_mul _).congr_of_eventuallyEq ?_
    filter_upwards [hn, he] with v hv hfv
    simp only [comp_apply, paneFn, paneHeight_paneBase hv.le]
    rw [hfv]
  have := fderiv_ne_zero_of_curve hG hγ hc (mul_ne_zero (parallelSign_ne_zero j) hd)
  simpa [paneBase_height_arg hV.le] using this

/-- An equation is regular where it changes with the angle. -/
theorem fderiv_paneFn_ne_of_angle {j : ℕ} {f : ℝ → ℝ → ℂ → ℝ} {q : Slice} {d : ℝ}
    {h : ℝ → ℝ} (hG : ContDiff ℝ ∞ (paneFn j f)) (hV : |paneHeight q.1| ≤ 6)
    (he : (fun t => f (paneHeight q.1) (pairPlace j q.2)
      (paneBase (1 + paneHeight q.1 / 6) t)) =ᶠ[𝓝 (Complex.arg q.1)] h)
    (hh : HasDerivAt h d (Complex.arg q.1)) (hd : d ≠ 0) : fderiv ℝ (paneFn j f) q ≠ 0 := by
  have hγ : DifferentiableAt ℝ
      (fun t : ℝ => ((paneBase (1 + paneHeight q.1 / 6) t, q.2) : Slice)) (Complex.arg q.1) := by
    unfold paneBase; fun_prop
  have hc : HasDerivAt (paneFn j f ∘ fun t : ℝ =>
      ((paneBase (1 + paneHeight q.1 / 6) t, q.2) : Slice))
      (parallelSign j * d) (Complex.arg q.1) := by
    refine (hh.const_mul _).congr_of_eventuallyEq ?_
    filter_upwards [he] with t hft
    simp only [comp_apply, paneFn, paneHeight_paneBase hV]
    rw [hft]
  have := fderiv_ne_zero_of_curve hG hγ hc (mul_ne_zero (parallelSign_ne_zero j) hd)
  simpa [paneBase_height_arg hV] using this

/-! ### The profiles -/

theorem le_bentSquare {a v : ℝ} (h36 : a ≤ 36) (hv : a ≤ v ^ 2) : a ≤ bentSquare v := by
  have h0 := Real.smoothTransition.nonneg ((v ^ 2 - 49 / 4) / 18)
  have h1 := Real.smoothTransition.le_one ((v ^ 2 - 49 / 4) / 18)
  unfold bentSquare
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hv), mul_nonneg h0 (sub_nonneg.2 h36)]

theorem bentSquare_nonneg (v : ℝ) : 0 ≤ bentSquare v :=
  le_bentSquare (by norm_num) (sq_nonneg v)

theorem smoothAbs_neg (v : ℝ) : smoothAbs (-v) = smoothAbs v := by simp [smoothAbs]

theorem neckDip_neg (v : ℝ) : neckDip (-v) = neckDip v := by
  simp [neckDip, discDrop, smoothAbs_neg]

theorem neckDip_eq_zero {v : ℝ} (h : 4 / 5 ≤ |v|) : neckDip v = 0 := by
  rw [neckDip, discDrop_eq_zero h, mul_zero]

theorem neckDip_nonneg (v : ℝ) : 0 ≤ neckDip v :=
  mul_nonneg (by positivity) (discDrop_nonneg v)

theorem discDrop_le_one {v : ℝ} (h : 3 / 10 ≤ |v|) : discDrop v ≤ 1 := by
  rw [discDrop, smoothAbs_eq (by nlinarith [sq_abs v])]
  have := expNegInvGlue.monotone (show 4 / 5 - |v| ≤ 1 / 2 by linarith)
  nlinarith [bulge_mul_half, mul_le_mul_of_nonneg_left this bulge_pos.le]

theorem one_add_sq_lt_neckDip {v : ℝ} (h : |v| < 3 / 10) : 1 + v ^ 2 < neckDip v :=
  lt_mul_of_one_lt_right (by positivity) (one_lt_discDrop h)

/-- The derivative of the dip stays below that of the square from `3/10` on. -/
theorem exists_hasDerivAt_neckDip {v : ℝ} (hv : 3 / 10 ≤ v) :
    ∃ d, HasDerivAt neckDip d v ∧ d < 2 * v := by
  rcases le_or_gt (4 / 5) v with h | h
  · refine ⟨0, ?_, by linarith⟩
    have hd := (contDiff_neckDip.differentiable (by simp) v).hasDerivAt
    have hmin : IsLocalMin neckDip v := Eventually.of_forall fun x => by
      rw [neckDip_eq_zero (h.trans (le_abs_self v))]; exact neckDip_nonneg x
    rwa [hmin.deriv_eq_zero] at hd
  · have ha : 0 < 4 / 5 - v := by linarith
    have hdrop := discDrop_le_one (hv.trans (le_abs_self v))
    have he : discDrop =ᶠ[𝓝 v] fun x => 25 / 9 * bulge * Real.exp (-(4 / 5 - x)⁻¹) := by
      filter_upwards [Ioo_mem_nhds (show 1 / 5 < v by linarith) h] with x hx
      rw [discDrop, smoothAbs_eq (by nlinarith [hx.1]), abs_of_pos (by linarith [hx.1]),
        expNegInvGlue_of_pos (by linarith [hx.2])]
    have h1 : HasDerivAt (fun x => 25 / 9 * bulge * Real.exp (-(4 / 5 - x)⁻¹))
        (-(25 / 9 * bulge * (Real.exp (-(4 / 5 - v)⁻¹) * ((4 / 5 - v) ^ 2)⁻¹))) v := by
      refine (((((hasDerivAt_id' v).const_sub (4 / 5)).fun_inv ha.ne').fun_neg.exp).const_mul
        (25 / 9 * bulge)).congr_deriv ?_
      field_simp
    have h2 := h1.congr_of_eventuallyEq he
    have h3 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * v) v := by
      simpa using (hasDerivAt_pow 2 v).const_add (1 : ℝ)
    refine ⟨_, h3.fun_mul h2, ?_⟩
    have hneg : -(25 / 9 * bulge * (Real.exp (-(4 / 5 - v)⁻¹) * ((4 / 5 - v) ^ 2)⁻¹)) < 0 :=
      neg_lt_zero.2 (mul_pos (mul_pos (by norm_num) bulge_pos)
        (mul_pos (Real.exp_pos _) (inv_pos.2 (pow_pos ha 2))))
    nlinarith [mul_neg_of_pos_of_neg (show (0 : ℝ) < 1 + v ^ 2 by positivity) hneg]

/-- A part of the dip does not undo the change of the square from `3/10` on. -/
theorem exists_hasDerivAt_neckDip_ne {v k : ℝ} (hv : 3 / 10 ≤ |v|) (hk : k ∈ Icc (0 : ℝ) 1) :
    ∃ d, HasDerivAt neckDip d v ∧ 2 * v - k * d ≠ 0 := by
  have key : ∀ {x d : ℝ}, 3 / 10 ≤ x → d < 2 * x → 0 < 2 * x - k * d := by
    intro x d hx hd
    rcases le_or_gt d 0 with h0 | h0
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hk.1 h0]
    · nlinarith [mul_le_mul_of_nonneg_right hk.2 h0.le]
  rcases le_abs.1 hv with h | h
  · obtain ⟨d, hd, hlt⟩ := exists_hasDerivAt_neckDip h
    exact ⟨d, hd, (key h hlt).ne'⟩
  · obtain ⟨d, hd, hlt⟩ := exists_hasDerivAt_neckDip h
    have h2 : HasDerivAt neckDip (d * -1) v :=
      (hd.comp v (hasDerivAt_neg v)).congr_of_eventuallyEq
        (Eventually.of_forall fun x => by simp [neckDip_neg])
    refine ⟨_, h2, ?_⟩
    have := key h hlt
    intro e
    linarith

/-! ### Sheets from their zeros -/

/-- The two straight parallels at a far height. -/
def edgeFn (j : ℕ) (q : Slice) : ℝ := parallelSign j * (pairPlace j q.2 ^ 2 - 36)

theorem fderiv_edgeFn_radial (j : ℕ) (q : Slice) (z : ℂ) :
    fderiv ℝ (edgeFn j) q (z, 0) = 0 := by
  have h : DifferentiableAt ℝ (fun x => parallelSign j * (pairPlace j x ^ 2 - 36)) q.2 :=
    ((((contDiff_pairPlace j).pow 2).sub contDiff_const).const_smul (parallelSign j : ℝ)
      |>.differentiable (by simp) q.2)
  show fderiv ℝ ((fun x => parallelSign j * (pairPlace j x ^ 2 - 36)) ∘ Prod.snd) q (z, 0) = 0
  rw [fderiv_comp q h differentiableAt_snd]
  simp [fderiv_snd]

/-- An equation with bounded zeros that is straight at the two edges is a sheet. -/
theorem isPaneSheet_mk {j : ℕ} {f : ℝ → ℝ → ℂ → ℝ} (hG : ContDiff ℝ ∞ (paneFn j f))
    (hreg : ∀ q, paneFn j f q = 0 → fderiv ℝ (paneFn j f) q ≠ 0)
    (hbd : ∀ q, paneFn j f q = 0 → |pairPlace j q.2| < 8)
    (hedge : ∀ q, paneFn j f q = 0 → |paneHeight q.1| = 6 →
      paneFn j f =ᶠ[𝓝 q] edgeFn j) :
    IsPaneSheet (paneFn j f) where
  contDiff := hG
  regular := hreg
  bounded := by
    refine ⟨|pairMiddle j| + pairHalf j * 2, fun q hq => ?_⟩
    have e : pairMiddle j + pairHalf j * pairPlace j q.2 / 6 = q.2 := by
      rw [pairPlace]; field_simp [(pairHalf_pos j).ne']; ring
    have hp := pairHalf_pos j
    obtain ⟨h1, h2⟩ := abs_lt.1 (hbd q hq.1)
    rw [abs_le]
    constructor <;>
      nlinarith [le_abs_self (pairMiddle j), neg_abs_le (pairMiddle j)]
  transverse q h0 hw := ⟨(q.1, 0),
    by rw [(hedge q h0 (abs_paneHeight_of_paneWindow hw)).fderiv_eq, fderiv_edgeFn_radial],
    fderiv_paneWindow_radial_ne hw⟩

theorem paneFn_eq_zero_iff {j : ℕ} {f : ℝ → ℝ → ℂ → ℝ} {q : Slice} :
    paneFn j f q = 0 ↔ f (paneHeight q.1) (pairPlace j q.2) q.1 = 0 := by
  simp [paneFn, parallelSign_ne_zero j]

theorem abs_pairPlace_lt_eight {j : ℕ} {q : Slice} (h : pairPlace j q.2 ^ 2 ≤ 38) :
    |pairPlace j q.2| < 8 :=
  abs_lt_of_sq_lt_sq (by linarith) (by norm_num)

theorem paneFn_eventuallyEq_edgeFn {j : ℕ} {f : ℝ → ℝ → ℂ → ℝ} {q : Slice} {a : ℝ}
    (hq : a < |paneHeight q.1|)
    (h : ∀ᶠ p in 𝓝 q, a < |paneHeight p.1| →
      f (paneHeight p.1) (pairPlace j p.2) p.1 = pairPlace j p.2 ^ 2 - 36) :
    paneFn j f =ᶠ[𝓝 q] edgeFn j := by
  filter_upwards [h, (isOpen_lt continuous_const
    ((contDiff_paneHeight.continuous.comp continuous_fst).abs)).mem_nhds hq] with p hp hp'
  rw [paneFn, edgeFn, hp hp']

/-- A zero where an equation is straight is at one of the places `±6`. -/
theorem abs_pairPlace_eq_six_of_eventuallyEq {j : ℕ} {G : Slice → ℝ} {q : Slice}
    (hG : G =ᶠ[𝓝 q] edgeFn j) (h : G q = 0) : |pairPlace j q.2| = 6 := by
  rw [hG.eq_of_nhds, edgeFn, mul_eq_zero] at h
  have h' := h.resolve_left (parallelSign_ne_zero j)
  nlinarith [sq_abs (pairPlace j q.2), abs_nonneg (pairPlace j q.2)]

theorem contDiff_capDipFn : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => capDipFn p.1 p.2.1 p.2.2 :=
  contDiff_neckFn.add (contDiff_neckDip.comp contDiff_fst)

theorem contDiff_capCupFn : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => capCupFn p.1 p.2.1 p.2.2 :=
  (((contDiff_fst.comp contDiff_snd).pow 2).sub (contDiff_bentSquare.comp contDiff_fst)).add
    (contDiff_heightCutoff.comp contDiff_fst)

theorem contDiff_straightDipFn :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => straightDipFn p.1 p.2.1 p.2.2 :=
  contDiff_neckFn.sub (contDiff_neckDip.comp (contDiff_fst.comp contDiff_snd))

theorem contDiff_straightFn : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => straightFn p.1 p.2.1 p.2.2 :=
  (((contDiff_fst.comp contDiff_snd).pow 2).sub (contDiff_bentSquare.comp contDiff_fst)).sub
    (contDiff_heightCutoff.comp contDiff_fst)

theorem contDiff_circleFn : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => circleFn p.1 p.2.1 p.2.2 :=
  ((contDiff_fst.comp contDiff_snd).pow 2).sub (contDiff_circleSquare.comp contDiff_fst)

theorem contDiff_roundFn : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => roundFn p.1 p.2.1 p.2.2 :=
  (((contDiff_fst.comp contDiff_snd).pow 2).add (contDiff_fst.pow 2)).sub contDiff_const

/-- The straight change of two equations is smooth in the change and the point. -/
theorem contDiff_paneFn_mixFn (j : ℕ) {f g : ℝ → ℝ → ℂ → ℝ}
    (hf : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => f p.1 p.2.1 p.2.2)
    (hg : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => g p.1 p.2.1 p.2.2) :
    ContDiff ℝ ∞ fun p : ℝ × Slice => paneFn j (mixFn f g p.1) p.2 := by
  have hc : ContDiff ℝ ∞ fun p : ℝ × Slice =>
      ((paneHeight p.2.1, pairPlace j p.2.2, p.2.1) : ℝ × ℝ × ℂ) :=
    (contDiff_paneHeight.comp (contDiff_fst.comp contDiff_snd)).prodMk
      (((contDiff_pairPlace j).comp (contDiff_snd.comp contDiff_snd)).prodMk
        (contDiff_fst.comp contDiff_snd))
  exact contDiff_const.mul (((contDiff_const.sub contDiff_fst).mul (hf.comp hc)).add
    (contDiff_fst.mul (hg.comp hc)))

theorem contDiff_paneFn_stage (j : ℕ) {f g : ℝ → ℝ → ℂ → ℝ} (s : ℝ)
    (hf : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => f p.1 p.2.1 p.2.2)
    (hg : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => g p.1 p.2.1 p.2.2) :
    ContDiff ℝ ∞ (paneFn j (mixFn f g s)) :=
  (contDiff_paneFn_mixFn j hf hg).comp (contDiff_const.prodMk contDiff_id)

theorem mixFn_zero (f g : ℝ → ℝ → ℂ → ℝ) : mixFn f g 0 = f := by
  funext v u w; simp [mixFn]

theorem mixFn_one (f g : ℝ → ℝ → ℂ → ℝ) : mixFn f g 1 = g := by
  funext v u w; simp [mixFn]

/-- The derivative of the square less a constant. -/
theorem hasDerivAt_sq_sub (u c : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2 - c) (2 * u) u := by
  simpa using (hasDerivAt_pow 2 u).sub_const c

/-! ### The sheet with the two tubes -/

variable {j : ℕ} {q : Slice}

theorem abs_pairPlace_lt_of_neckFn (h : paneFn j neckFn q = 0) : |pairPlace j q.2| < 8 := by
  rw [paneFn_eq_zero_iff, neckFn] at h
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_paneCos_le_one q.1)
  obtain ⟨h3, h4⟩ := heightCutoff_mem (paneHeight q.1)
  exact abs_pairPlace_lt_eight (by
    nlinarith [bentSquare_le (paneHeight q.1), mul_nonneg (sub_nonneg.2 h2) h3])

theorem sq_le_one_of_bentSquare_le {v : ℝ} (h : bentSquare v ≤ 1) : v ^ 2 ≤ 1 := by
  by_contra hc
  rw [not_le] at hc
  rcases le_or_gt (v ^ 2) (49 / 4) with hv | hv
  · rw [bentSquare_eq_sq hv] at h; linarith
  · linarith [le_bentSquare (show (49 / 4 : ℝ) ≤ 36 by norm_num) hv.le]

theorem neckFn_eventuallyEq (hV : 23 / 4 ≤ |paneHeight q.1|) :
    paneFn j neckFn =ᶠ[𝓝 q] edgeFn j :=
  paneFn_eventuallyEq_edgeFn (a := 11 / 2) (by linarith) (Eventually.of_forall fun p hp => by
    have : (121 / 4 : ℝ) ≤ paneHeight p.1 ^ 2 := by nlinarith [sq_abs (paneHeight p.1)]
    rw [neckFn, bentSquare_eq this, heightCutoff_eq_zero (by linarith)]
    ring)

theorem isPaneSheet_neckFn (j : ℕ) : IsPaneSheet (paneFn j neckFn) := by
  refine isPaneSheet_mk (contDiff_paneFn j contDiff_neckFn) (fun q h => ?_)
    (fun q h => abs_pairPlace_lt_of_neckFn h) fun q _ h6 => neckFn_eventuallyEq (by linarith)
  have hG := contDiff_paneFn j contDiff_neckFn
  rcases ne_or_eq (pairPlace j q.2) 0 with hu | hu
  · refine fderiv_paneFn_ne_of_place hG ?_ (mul_ne_zero two_ne_zero hu)
    unfold neckFn
    simpa using ((hasDerivAt_sq_sub (pairPlace j q.2) (bentSquare (paneHeight q.1))).sub_const
      (paneCos q.1 * heightCutoff (paneHeight q.1)))
  rw [paneFn_eq_zero_iff, neckFn, hu] at h
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_paneCos_le_one q.1)
  obtain ⟨h3, h4⟩ := heightCutoff_mem (paneHeight q.1)
  have hv : paneHeight q.1 ^ 2 ≤ 1 := sq_le_one_of_bentSquare_le (by
    nlinarith [mul_nonneg (show 0 ≤ paneCos q.1 + 1 by linarith) h3])
  rw [bentSquare_eq_sq (by linarith), heightCutoff_eq_one (by linarith)] at h
  have hV : |paneHeight q.1| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  have hcos : paneCos q.1 = Real.cos (Complex.arg q.1) := by
    conv_lhs => rw [← paneBase_height_arg (w := q.1) (by linarith)]
    exact paneCos_paneBase_height (by linarith) _
  rcases ne_or_eq (paneHeight q.1) 0 with hv0 | hv0
  · refine fderiv_paneFn_ne_of_height (d := -(2 * paneHeight q.1))
      (h := fun v => -(v ^ 2 - -paneCos q.1)) hG (by linarith) ?_
      (hasDerivAt_sq_sub (paneHeight q.1) (-paneCos q.1)).neg (by simpa using hv0)
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds
      (show |paneHeight q.1| < 2 by linarith)] with v (hv' : |v| < 2)
    rw [neckFn, hu, bentSquare_eq_sq (by nlinarith [sq_abs v, abs_nonneg v]),
      heightCutoff_eq_one (by nlinarith [sq_abs v, abs_nonneg v]),
      paneCos_paneBase_height (by linarith), ← hcos]
    ring
  · rw [hv0] at h
    have hc : Real.cos (Complex.arg q.1) = 0 := by rw [← hcos]; linarith
    refine fderiv_paneFn_ne_of_angle (d := Real.sin (Complex.arg q.1))
      (h := fun t => -Real.cos t) hG (by linarith) (Eventually.of_forall fun t => ?_)
      ((Real.hasDerivAt_cos (Complex.arg q.1)).fun_neg.congr_deriv (neg_neg _)) ?_
    · dsimp only
      rw [neckFn, hu, paneCos_paneBase_height (by linarith), hv0,
        bentSquare_eq_sq (by norm_num), heightCutoff_eq_one (by norm_num)]
      ring
    · intro hs
      have := Real.sin_sq_add_cos_sq (Complex.arg q.1)
      rw [hs, hc] at this
      norm_num at this

/-! ### The discs about the axis of the heights -/

section CapMix

variable {s : ℝ}

theorem capMix_eq (s v u : ℝ) (w : ℂ) :
    mixFn capDipFn capCupFn s v u w =
      u ^ 2 - bentSquare v - ((1 - s) * paneCos w - s) * heightCutoff v + (1 - s) * neckDip v := by
  rw [mixFn, capDipFn, capCupFn, neckFn]; ring

theorem capMix_coeff_mem (hs : s ∈ Icc (0 : ℝ) 1) (w : ℂ) :
    (1 - s) * paneCos w - s ∈ Icc (-1 : ℝ) (1 - 2 * s) := by
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_paneCos_le_one w)
  constructor <;> nlinarith [hs.1, hs.2]

theorem abs_pairPlace_lt_of_capMix (hs : s ∈ Icc (0 : ℝ) 1)
    (h : paneFn j (mixFn capDipFn capCupFn s) q = 0) : |pairPlace j q.2| < 8 := by
  rw [paneFn_eq_zero_iff, capMix_eq] at h
  obtain ⟨h1, h2⟩ := capMix_coeff_mem hs q.1
  obtain ⟨h3, h4⟩ := heightCutoff_mem (paneHeight q.1)
  exact abs_pairPlace_lt_eight (by
    nlinarith [bentSquare_le (paneHeight q.1), mul_le_mul_of_nonneg_right h2 h3, hs.1,
      mul_nonneg (sub_nonneg.2 hs.2) (neckDip_nonneg (paneHeight q.1))])

theorem capMix_eventuallyEq (s : ℝ) (hV : 23 / 4 ≤ |paneHeight q.1|) :
    paneFn j (mixFn capDipFn capCupFn s) =ᶠ[𝓝 q] edgeFn j :=
  paneFn_eventuallyEq_edgeFn (a := 11 / 2) (by linarith) (Eventually.of_forall fun p hp => by
    have : (121 / 4 : ℝ) ≤ paneHeight p.1 ^ 2 := by nlinarith [sq_abs (paneHeight p.1)]
    rw [capMix_eq, bentSquare_eq this, heightCutoff_eq_zero (by linarith),
      neckDip_eq_zero (by linarith)]
    ring)

theorem isPaneSheet_capMix (j : ℕ) (hs : s ∈ Icc (0 : ℝ) 1) :
    IsPaneSheet (paneFn j (mixFn capDipFn capCupFn s)) := by
  have hG := contDiff_paneFn_stage j s contDiff_capDipFn contDiff_capCupFn
  refine isPaneSheet_mk hG (fun q h => ?_) (fun q h => abs_pairPlace_lt_of_capMix hs h)
    fun q _ h6 => capMix_eventuallyEq s (by linarith)
  rcases ne_or_eq (pairPlace j q.2) 0 with hu | hu
  · refine fderiv_paneFn_ne_of_place hG ?_ (mul_ne_zero two_ne_zero hu)
    simp only [capMix_eq]
    simpa using ((hasDerivAt_sq_sub (pairPlace j q.2) (bentSquare (paneHeight q.1))).sub_const
      (((1 - s) * paneCos q.1 - s) * heightCutoff (paneHeight q.1))).add_const
      ((1 - s) * neckDip (paneHeight q.1))
  rw [paneFn_eq_zero_iff, capMix_eq, hu] at h
  obtain ⟨h1, h2⟩ := capMix_coeff_mem hs q.1
  obtain ⟨h3, h4⟩ := heightCutoff_mem (paneHeight q.1)
  have hv : paneHeight q.1 ^ 2 ≤ 1 := by
    rcases le_or_gt (4 / 5) |paneHeight q.1| with h' | h'
    · rw [neckDip_eq_zero h'] at h
      exact sq_le_one_of_bentSquare_le (by
        nlinarith [mul_nonneg (show 0 ≤ 1 + ((1 - s) * paneCos q.1 - s) by linarith) h3])
    · nlinarith [sq_abs (paneHeight q.1), abs_nonneg (paneHeight q.1)]
  rw [bentSquare_eq_sq (by linarith), heightCutoff_eq_one (by linarith)] at h
  have hV : |paneHeight q.1| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  have hge : 3 / 10 ≤ |paneHeight q.1| := by
    by_contra hc
    rw [not_le] at hc
    have hd := one_add_sq_lt_neckDip hc
    have hsq : paneHeight q.1 ^ 2 < 1 := by
      nlinarith [sq_abs (paneHeight q.1), abs_nonneg (paneHeight q.1)]
    rcases hs.2.lt_or_eq with hs1 | hs1
    · nlinarith [mul_lt_mul_of_pos_left hd (sub_pos.2 hs1), mul_le_mul_of_nonneg_left hsq.le hs.1]
    · subst hs1; linarith
  obtain ⟨d, hd, hne⟩ := exists_hasDerivAt_neckDip_ne (k := 1 - s) hge
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine fderiv_paneFn_ne_of_height (d := -(2 * paneHeight q.1) + (1 - s) * d)
    (h := fun v => -(v ^ 2 - -((1 - s) * paneCos q.1 - s)) + (1 - s) * neckDip v) hG
    (by linarith) ?_
    ((hasDerivAt_sq_sub (paneHeight q.1) _).neg.add (hd.const_mul (1 - s)))
    (fun e => hne (by linarith))
  filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds
    (show |paneHeight q.1| < 2 by linarith)] with v (hv' : |v| < 2)
  have hcos : paneCos q.1 = Real.cos (Complex.arg q.1) := by
    conv_lhs => rw [← paneBase_height_arg (w := q.1) (by linarith)]
    exact paneCos_paneBase_height (by linarith) _
  rw [capMix_eq, hu, bentSquare_eq_sq (by nlinarith [sq_abs v, abs_nonneg v]),
    heightCutoff_eq_one (by nlinarith [sq_abs v, abs_nonneg v]),
    paneCos_paneBase_height (by linarith), ← hcos]
  ring

theorem isPaneSheet_capDipFn (j : ℕ) : IsPaneSheet (paneFn j capDipFn) := by
  simpa [mixFn_zero] using isPaneSheet_capMix j (s := 0) (by simp)

theorem isPaneSheet_capCupFn (j : ℕ) : IsPaneSheet (paneFn j capCupFn) := by
  simpa [mixFn_one] using isPaneSheet_capMix j (s := 1) (by simp)

end CapMix

/-! ### The discs about the axis of the places -/

section StraightMix

variable {s : ℝ}

theorem straightMix_eq (s v u : ℝ) (w : ℂ) :
    mixFn straightDipFn straightFn s v u w =
      u ^ 2 - bentSquare v - ((1 - s) * paneCos w + s) * heightCutoff v - (1 - s) * neckDip u := by
  rw [mixFn, straightDipFn, straightFn, neckFn]; ring

theorem straightMix_coeff_mem (hs : s ∈ Icc (0 : ℝ) 1) (w : ℂ) :
    (1 - s) * paneCos w + s ∈ Icc (2 * s - 1) (1 : ℝ) := by
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_paneCos_le_one w)
  constructor <;> nlinarith [hs.1, hs.2]

/-- No zero is near the middle of the places. -/
theorem three_tenths_le_of_straightMix (hs : s ∈ Icc (0 : ℝ) 1)
    (h : paneFn j (mixFn straightDipFn straightFn s) q = 0) : 3 / 10 ≤ |pairPlace j q.2| := by
  rw [paneFn_eq_zero_iff, straightMix_eq] at h
  obtain ⟨h1, h2⟩ := straightMix_coeff_mem hs q.1
  obtain ⟨h3, h4⟩ := heightCutoff_mem (paneHeight q.1)
  by_contra hc
  rw [not_le] at hc
  have hd := one_add_sq_lt_neckDip hc
  have hu : pairPlace j q.2 ^ 2 < 1 := by
    nlinarith [sq_abs (pairPlace j q.2), abs_nonneg (pairPlace j q.2)]
  rcases le_or_gt (paneHeight q.1 ^ 2) 9 with hv | hv
  · rw [heightCutoff_eq_one hv] at h
    rcases hs.2.lt_or_eq with hs1 | hs1
    · nlinarith [mul_lt_mul_of_pos_left hd (sub_pos.2 hs1), bentSquare_nonneg (paneHeight q.1),
        mul_le_mul_of_nonneg_left hu.le hs.1]
    · subst hs1; linarith [bentSquare_nonneg (paneHeight q.1)]
  · have := le_bentSquare (show (9 : ℝ) ≤ 36 by norm_num) hv.le
    nlinarith [mul_nonneg (show 0 ≤ 1 + ((1 - s) * paneCos q.1 + s) by linarith [hs.1]) h3,
      mul_nonneg (sub_nonneg.2 hs.2) (neckDip_nonneg (pairPlace j q.2))]

theorem abs_pairPlace_lt_of_straightMix (hs : s ∈ Icc (0 : ℝ) 1)
    (h : paneFn j (mixFn straightDipFn straightFn s) q = 0) : |pairPlace j q.2| < 8 := by
  by_contra hc
  rw [not_lt] at hc
  rw [paneFn_eq_zero_iff, straightMix_eq, neckDip_eq_zero (by linarith)] at h
  obtain ⟨h1, h2⟩ := straightMix_coeff_mem hs q.1
  obtain ⟨h3, h4⟩ := heightCutoff_mem (paneHeight q.1)
  nlinarith [bentSquare_le (paneHeight q.1), mul_le_mul_of_nonneg_right h2 h3,
    sq_abs (pairPlace j q.2)]

theorem straightMix_eventuallyEq (s : ℝ) (hV : 23 / 4 ≤ |paneHeight q.1|)
    (hU : 4 / 5 < |pairPlace j q.2|) :
    paneFn j (mixFn straightDipFn straightFn s) =ᶠ[𝓝 q] edgeFn j := by
  refine paneFn_eventuallyEq_edgeFn (a := 11 / 2) (by linarith) ?_
  filter_upwards [(isOpen_lt continuous_const (((contDiff_pairPlace j).continuous.comp
    continuous_snd).abs)).mem_nhds hU] with p (hu : 4 / 5 < |pairPlace j p.2|) hp
  have : (121 / 4 : ℝ) ≤ paneHeight p.1 ^ 2 := by nlinarith [sq_abs (paneHeight p.1)]
  rw [straightMix_eq, bentSquare_eq this, heightCutoff_eq_zero (by linarith),
    neckDip_eq_zero hu.le]
  ring

theorem abs_pairPlace_eq_six_of_straightMix (hs : s ∈ Icc (0 : ℝ) 1)
    (hV : 23 / 4 ≤ |paneHeight q.1|)
    (h : paneFn j (mixFn straightDipFn straightFn s) q = 0) : |pairPlace j q.2| = 6 := by
  rw [paneFn_eq_zero_iff, straightMix_eq] at h
  have : (121 / 4 : ℝ) ≤ paneHeight q.1 ^ 2 := by nlinarith [sq_abs (paneHeight q.1)]
  rw [bentSquare_eq this, heightCutoff_eq_zero (by linarith)] at h
  have hd : neckDip (pairPlace j q.2) = 0 := by
    by_contra hne
    have hc : |pairPlace j q.2| < 4 / 5 := by
      by_contra hc; exact hne (neckDip_eq_zero (not_lt.1 hc))
    nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (neckDip_nonneg (pairPlace j q.2)),
      sq_abs (pairPlace j q.2), abs_nonneg (pairPlace j q.2)]
  rw [hd] at h
  nlinarith [sq_abs (pairPlace j q.2), abs_nonneg (pairPlace j q.2)]

theorem straightMix_eventuallyEq_of_zero (hs : s ∈ Icc (0 : ℝ) 1)
    (hV : 23 / 4 ≤ |paneHeight q.1|)
    (h : paneFn j (mixFn straightDipFn straightFn s) q = 0) (s' : ℝ) :
    paneFn j (mixFn straightDipFn straightFn s') =ᶠ[𝓝 q] edgeFn j :=
  straightMix_eventuallyEq s' hV (by rw [abs_pairPlace_eq_six_of_straightMix hs hV h]; norm_num)

theorem isPaneSheet_straightMix (j : ℕ) (hs : s ∈ Icc (0 : ℝ) 1) :
    IsPaneSheet (paneFn j (mixFn straightDipFn straightFn s)) := by
  have hG := contDiff_paneFn_stage j s contDiff_straightDipFn contDiff_straightFn
  refine isPaneSheet_mk hG (fun q h => ?_) (fun q h => abs_pairPlace_lt_of_straightMix hs h)
    fun q h h6 => straightMix_eventuallyEq_of_zero hs (by linarith) h s
  obtain ⟨d, hd, hne⟩ := exists_hasDerivAt_neckDip_ne (k := 1 - s)
    (three_tenths_le_of_straightMix hs h) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine fderiv_paneFn_ne_of_place hG ?_ hne
  simp only [straightMix_eq]
  simpa using (((hasDerivAt_sq_sub (pairPlace j q.2) (bentSquare (paneHeight q.1))).sub_const
    (((1 - s) * paneCos q.1 + s) * heightCutoff (paneHeight q.1))).fun_sub
    (hd.const_mul (1 - s)))

theorem isPaneSheet_straightDipFn (j : ℕ) : IsPaneSheet (paneFn j straightDipFn) := by
  simpa [mixFn_zero] using isPaneSheet_straightMix j (s := 0) (by simp)

theorem isPaneSheet_straightFn (j : ℕ) : IsPaneSheet (paneFn j straightFn) := by
  simpa [mixFn_one] using isPaneSheet_straightMix j (s := 1) (by simp)

end StraightMix

/-! ### The circle and its round form -/

section CircleMix

variable {s : ℝ}

theorem circleSquare_neg (v : ℝ) : circleSquare (-v) = circleSquare v := by
  simp only [circleSquare, neg_sq, ← sub_eq_add_neg, sub_neg_eq_add]
  ring

theorem circleSquare_of_mem {v : ℝ} (h : v ∈ Icc (0 : ℝ) 6) :
    circleSquare v = bentSquare (6 - v) - heightCutoff (6 - v) := by
  have h6 : (121 / 4 : ℝ) ≤ (6 + v) ^ 2 := by nlinarith [h.1]
  rw [circleSquare, bentSquare_eq h6, heightCutoff_eq_zero (by linarith),
    Real.smoothTransition.zero_of_nonpos (by nlinarith [h.1, h.2])]
  ring

theorem circleSquare_neg_of_le {v : ℝ} (h : 21 / 4 ≤ |v|) : circleSquare v < 0 := by
  have key : ∀ x : ℝ, 21 / 4 ≤ x → circleSquare x < 0 := fun x hx => by
    rcases le_or_gt x 6 with h6 | h6
    · rw [circleSquare_of_mem ⟨by linarith, h6⟩, bentSquare_eq_sq (by nlinarith),
        heightCutoff_eq_one (by nlinarith)]
      nlinarith
    · rw [circleSquare, bentSquare_eq (v := 6 + x) (by nlinarith),
        heightCutoff_eq_zero (v := 6 + x) (by nlinarith)]
      rcases le_or_gt x 7 with h7 | h7
      · rcases eq_or_lt_of_le h7 with rfl | h7'
        · rw [Real.smoothTransition.one_of_one_le (by norm_num)]
          linarith [bentSquare_le (6 - 7 : ℝ), (heightCutoff_mem (6 - 7 : ℝ)).1]
        · rw [bentSquare_eq_sq (by nlinarith), heightCutoff_eq_one (by nlinarith)]
          nlinarith [Real.smoothTransition.nonneg ((x ^ 2 - 36) / 12)]
      · rw [Real.smoothTransition.one_of_one_le (by nlinarith)]
        linarith [bentSquare_le (6 - x), (heightCutoff_mem (6 - x)).1]
  rcases le_abs.1 h with h' | h'
  · exact key v h'
  · rw [← circleSquare_neg]; exact key _ h'

theorem monotoneOn_bentSquare_sub_heightCutoff :
    MonotoneOn (fun d => bentSquare d - heightCutoff d) (Icc 0 6) := by
  intro x hx y hy hxy
  have hsq : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx.1 hxy 2
  have hy2 : y ^ 2 ≤ 36 := by nlinarith [hy.1, hy.2]
  have hS : Real.smoothTransition ((x ^ 2 - 49 / 4) / 18) ≤
      Real.smoothTransition ((y ^ 2 - 49 / 4) / 18) :=
    Real.smoothTransition.monotone (by linarith)
  have hC : Real.smoothTransition ((x ^ 2 - 9) / 3) ≤
      Real.smoothTransition ((y ^ 2 - 9) / 3) :=
    Real.smoothTransition.monotone (by linarith)
  have := Real.smoothTransition.le_one ((x ^ 2 - 49 / 4) / 18)
  simp only [bentSquare, heightCutoff]
  nlinarith [mul_nonneg (sub_nonneg.2 hy2) (sub_nonneg.2 hS),
    mul_nonneg (sub_nonneg.2 this) (sub_nonneg.2 hsq)]

theorem circleSquare_le (v : ℝ) : circleSquare v ≤ 36 := by
  have key : ∀ x : ℝ, 0 ≤ x → circleSquare x ≤ 36 := fun x hx => by
    rcases le_or_gt x 6 with h6 | h6
    · rw [circleSquare_of_mem ⟨hx, h6⟩]
      linarith [bentSquare_le (6 - x), (heightCutoff_mem (6 - x)).1]
    · linarith [circleSquare_neg_of_le (v := x) (by rw [abs_of_nonneg hx]; linarith)]
  rcases le_total 0 v with h | h
  · exact key v h
  · rw [← circleSquare_neg]; exact key _ (neg_nonneg.2 h)

theorem circleMix_eq (s v u : ℝ) (w : ℂ) :
    mixFn circleFn roundFn s v u w =
      u ^ 2 - ((1 - s) * circleSquare v + s * (9 / 25 - v ^ 2)) := by
  rw [mixFn, circleFn, roundFn]; ring

theorem abs_paneHeight_lt_of_circleMix (hs : s ∈ Icc (0 : ℝ) 1)
    (h : paneFn j (mixFn circleFn roundFn s) q = 0) : |paneHeight q.1| < 21 / 4 := by
  rw [paneFn_eq_zero_iff, circleMix_eq] at h
  by_contra hc
  rw [not_lt] at hc
  have hC := circleSquare_neg_of_le hc
  have hR : 9 / 25 - paneHeight q.1 ^ 2 < 0 := by nlinarith [sq_abs (paneHeight q.1)]
  rcases hs.2.lt_or_eq with hs1 | hs1
  · nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 hs1) hC,
      mul_nonpos_of_nonneg_of_nonpos hs.1 hR.le, sq_nonneg (pairPlace j q.2)]
  · subst hs1; nlinarith [sq_nonneg (pairPlace j q.2)]

theorem abs_pairPlace_lt_of_circleMix (hs : s ∈ Icc (0 : ℝ) 1)
    (h : paneFn j (mixFn circleFn roundFn s) q = 0) : |pairPlace j q.2| < 8 := by
  rw [paneFn_eq_zero_iff, circleMix_eq] at h
  exact abs_pairPlace_lt_eight (by
    nlinarith [circleSquare_le (paneHeight q.1), sq_nonneg (paneHeight q.1), hs.1, hs.2,
      mul_le_mul_of_nonneg_left (circleSquare_le (paneHeight q.1)) (sub_nonneg.2 hs.2)])

/-- The square of the place on a stage changes with the height where it vanishes. -/
theorem exists_hasDerivAt_circleMix (hs : s ∈ Icc (0 : ℝ) 1) {v : ℝ}
    (h : (1 - s) * circleSquare v + s * (9 / 25 - v ^ 2) = 0) (hv : |v| < 6) :
    ∃ d ≠ 0, HasDerivAt (fun x => (1 - s) * circleSquare x + s * (9 / 25 - x ^ 2)) d v := by
  have hq : ∀ x : ℝ, HasDerivAt (fun y : ℝ => 9 / 25 - y ^ 2) (-(2 * x)) x := fun x => by
    simpa using (hasDerivAt_pow 2 x).const_sub (9 / 25 : ℝ)
  have key : ∀ x : ℝ, 0 ≤ x → x < 6 →
      (1 - s) * circleSquare x + s * (9 / 25 - x ^ 2) = 0 →
      ∃ d ≠ 0, HasDerivAt (fun y => (1 - s) * circleSquare y + s * (9 / 25 - y ^ 2)) d x := by
    intro x hx0 hx6 hz
    have hd := (contDiff_circleSquare.differentiable (by simp) x).hasDerivAt
    refine ⟨_, ?_, (hd.const_mul (1 - s)).fun_add ((hq x).const_mul s)⟩
    have hxpos : 0 < x := hx0.lt_of_ne fun e => by
      subst e
      rw [circleSquare_of_mem ⟨le_rfl, by norm_num⟩, bentSquare_eq (by norm_num),
        heightCutoff_eq_zero (by norm_num)] at hz
      nlinarith [hs.1, hs.2]
    have hanti : AntitoneOn circleSquare (Icc 0 6) := fun a ha b hb hab => by
      rw [circleSquare_of_mem ha, circleSquare_of_mem hb]
      exact monotoneOn_bentSquare_sub_heightCutoff ⟨by linarith [hb.2], by linarith [hb.1]⟩
        ⟨by linarith [ha.2], by linarith [ha.1]⟩ (by linarith)
    have hle : deriv circleSquare x ≤ 0 := by
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hxpos hx6)]
      exact hanti.derivWithin_nonpos
    rcases hs.1.lt_or_eq with hs0 | hs0
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hs.2) hle, mul_pos hs0 hxpos]
    · subst hs0
      simp only [sub_zero, one_mul, zero_mul, add_zero] at hz ⊢
      have h5 : x = 5 := by
        rw [circleSquare_of_mem ⟨hx0, hx6.le⟩] at hz
        rcases le_or_gt 3 (6 - x) with h3 | h3
        · linarith [le_bentSquare (show (9 : ℝ) ≤ 36 by norm_num)
            (show (9 : ℝ) ≤ (6 - x) ^ 2 by nlinarith), (heightCutoff_mem (6 - x)).2]
        · rw [bentSquare_eq_sq (by nlinarith), heightCutoff_eq_one (by nlinarith)] at hz
          nlinarith
      subst h5
      have he : circleSquare =ᶠ[𝓝 5] fun y => (6 - y) ^ 2 - 1 := by
        filter_upwards [Ioo_mem_nhds (show (4 : ℝ) < 5 by norm_num)
          (show (5 : ℝ) < 6 by norm_num)] with y hy
        rw [circleSquare_of_mem ⟨by linarith [hy.1], hy.2.le⟩,
          bentSquare_eq_sq (by nlinarith [hy.1, hy.2]),
          heightCutoff_eq_one (by nlinarith [hy.1, hy.2])]
      have h2 : HasDerivAt (fun y : ℝ => (6 - y) ^ 2 - 1) (-2) 5 :=
        ((((hasDerivAt_id' (5 : ℝ)).const_sub 6).fun_pow 2).sub_const 1).congr_deriv (by norm_num)
      rw [(h2.congr_of_eventuallyEq he).deriv]
      norm_num
  rcases le_total 0 v with h0 | h0
  · exact key v h0 (abs_lt.1 hv).2 h
  · obtain ⟨d, hd, hh⟩ := key (-v) (by linarith) (by linarith [(abs_lt.1 hv).1])
      (by rw [circleSquare_neg, neg_sq]; exact h)
    exact ⟨d * -1, mul_ne_zero hd (by norm_num),
      (hh.comp v (hasDerivAt_neg v)).congr_of_eventuallyEq
      (Eventually.of_forall fun x => by simp [circleSquare_neg])⟩

theorem isPaneSheet_circleMix (j : ℕ) (hs : s ∈ Icc (0 : ℝ) 1) :
    IsPaneSheet (paneFn j (mixFn circleFn roundFn s)) := by
  have hG := contDiff_paneFn_stage j s contDiff_circleFn contDiff_roundFn
  refine isPaneSheet_mk hG (fun q h => ?_) (fun q h => abs_pairPlace_lt_of_circleMix hs h)
    fun q h h6 => absurd (abs_paneHeight_lt_of_circleMix hs h) (by linarith)
  rcases ne_or_eq (pairPlace j q.2) 0 with hu | hu
  · refine fderiv_paneFn_ne_of_place hG ?_ (mul_ne_zero two_ne_zero hu)
    simp only [circleMix_eq]
    exact hasDerivAt_sq_sub _ _
  have hV : |paneHeight q.1| < 6 := (abs_paneHeight_lt_of_circleMix hs h).trans (by norm_num)
  rw [paneFn_eq_zero_iff, circleMix_eq, hu] at h
  obtain ⟨d, hd0, hd⟩ := exists_hasDerivAt_circleMix hs (by linarith) hV
  refine fderiv_paneFn_ne_of_height
    (h := fun v => -((1 - s) * circleSquare v + s * (9 / 25 - v ^ 2))) hG hV
    (Eventually.of_forall fun v => ?_) hd.fun_neg (neg_ne_zero.2 hd0)
  simp only [circleMix_eq, hu]
  ring

theorem isPaneSheet_circleFn (j : ℕ) : IsPaneSheet (paneFn j circleFn) := by
  simpa [mixFn_zero] using isPaneSheet_circleMix j (s := 0) (by simp)

theorem isPaneSheet_roundFn (j : ℕ) : IsPaneSheet (paneFn j roundFn) := by
  simpa [mixFn_one] using isPaneSheet_circleMix j (s := 1) (by simp)

end CircleMix

/-! ### The pinched sweep -/

theorem contDiff_pinchRadius : ContDiff ℝ ∞ pinchRadius := by
  have hin : ContDiff ℝ ∞ paneInner := contDiff_const.sub (contDiff_step 20 18)
  suffices h : ContDiff ℝ ∞ fun w : ℂ => (1 - paneInner w) * discDrop (Complex.arg w) from
    contDiff_const.mul (contDiff_const.sub h)
  refine contDiff_iff_contDiffAt.2 fun w => ?_
  by_cases hw : ‖w‖ ^ 2 < 9 / 10
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (continuous_norm.pow 2) continuous_const).mem_nhds hw]
      with z (hz : ‖z‖ ^ 2 < 9 / 10)
    rw [paneInner, Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring
  by_cases hs : w ∈ Complex.slitPlane
  · have harg : ContDiffAt ℝ ∞ Complex.arg w := by
      have := (Complex.imCLM.contDiff.contDiffAt.comp w
        ((Complex.contDiffAt_log (n := ∞) hs).restrict_scalars ℝ))
      exact this.congr_of_eventuallyEq
        (Eventually.of_forall fun z => by simp [Complex.log_im])
    exact (contDiffAt_const.sub hin.contDiffAt).mul
      (contDiff_discDrop.contDiffAt.comp w harg)
  · have hre : w.re < 0 := by
      rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hs
      refine hs.1.lt_of_ne fun e => hw ?_
      rw [show w = 0 from Complex.ext e hs.2]; norm_num
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds hre]
      with z (hz : z.re < 0)
    have : Real.pi / 2 < |Complex.arg z| := by
      by_contra hc
      exact absurd (Complex.abs_arg_le_pi_div_two_iff.1 (not_lt.1 hc)) (not_le.2 hz)
    rw [discDrop_eq_zero (by linarith [Real.pi_gt_three]), mul_zero]

theorem contDiff_pinchedFn : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => pinchedFn p.1 p.2.1 p.2.2 :=
  (((contDiff_fst.comp contDiff_snd).pow 2).add (contDiff_fst.pow 2)).sub
    (contDiff_pinchRadius.comp (contDiff_snd.comp contDiff_snd))

theorem pinchRadius_le (w : ℂ) : pinchRadius w ≤ 9 / 25 := by
  rw [pinchRadius]
  refine mul_le_of_le_one_right (by norm_num) (sub_le_self _ (mul_nonneg ?_ (discDrop_nonneg _)))
  rw [paneInner, sub_sub_cancel]
  exact Real.smoothTransition.nonneg _

theorem abs_paneHeight_lt_of_pinchedFn (h : paneFn j pinchedFn q = 0) :
    |paneHeight q.1| < 21 / 4 := by
  rw [paneFn_eq_zero_iff, pinchedFn] at h
  exact abs_lt_of_sq_lt_sq (by nlinarith [pinchRadius_le q.1]) (by norm_num)

theorem abs_pairPlace_lt_of_pinchedFn (h : paneFn j pinchedFn q = 0) :
    |pairPlace j q.2| < 8 := by
  rw [paneFn_eq_zero_iff, pinchedFn] at h
  exact abs_pairPlace_lt_eight (by nlinarith [pinchRadius_le q.1])

/-- The drop changes where it is `1`. -/
theorem exists_hasDerivAt_discDrop {t : ℝ} (h : discDrop t = 1) :
    ∃ d ≠ 0, HasDerivAt discDrop d t := by
  have ht : |t| = 3 / 10 := by
    rcases lt_trichotomy |t| (3 / 10) with hlt | heq | hgt
    · linarith [one_lt_discDrop hlt]
    · exact heq
    · exfalso
      rcases le_or_gt (4 / 5) |t| with h' | h'
      · rw [discDrop_eq_zero h'] at h; norm_num at h
      · rw [discDrop, smoothAbs_eq (by nlinarith [sq_abs t]),
          expNegInvGlue_of_pos (by linarith)] at h
        have hlt : Real.exp (-(4 / 5 - |t|)⁻¹) < expNegInvGlue (1 / 2) := by
          rw [expNegInvGlue_of_pos (by norm_num), Real.exp_lt_exp, neg_lt_neg_iff]
          exact inv_strictAnti₀ (by linarith) (by linarith)
        nlinarith [bulge_mul_half, mul_lt_mul_of_pos_left hlt bulge_pos]
  have hd := (contDiff_discDrop.differentiable (by simp) t).hasDerivAt
  refine ⟨_, fun e => ?_, hd⟩
  have hdip : HasDerivAt neckDip (2 * t) t := by
    have h3 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).const_add (1 : ℝ)
    have := h3.fun_mul hd
    rw [e, h, mul_one, mul_zero, add_zero] at this
    exact this
  obtain ⟨d, hd', hne⟩ := exists_hasDerivAt_neckDip_ne (v := t) (k := 1) (by linarith) (by simp)
  rw [hd'.unique hdip] at hne
  exact hne (by ring)

theorem isPaneSheet_pinchedFn (j : ℕ) : IsPaneSheet (paneFn j pinchedFn) := by
  have hG := contDiff_paneFn j contDiff_pinchedFn
  refine isPaneSheet_mk hG (fun q h => ?_) (fun q h => abs_pairPlace_lt_of_pinchedFn h)
    fun q h h6 => absurd (abs_paneHeight_lt_of_pinchedFn h) (by linarith)
  rcases ne_or_eq (pairPlace j q.2) 0 with hu | hu
  · refine fderiv_paneFn_ne_of_place hG ?_ (mul_ne_zero two_ne_zero hu)
    unfold pinchedFn
    simpa using ((hasDerivAt_pow 2 (pairPlace j q.2)).add_const
      (paneHeight q.1 ^ 2)).sub_const (pinchRadius q.1)
  have hV : |paneHeight q.1| < 6 := (abs_paneHeight_lt_of_pinchedFn h).trans (by norm_num)
  have hn := (norm_mem_of_abs_paneHeight_le hV.le).1
  rw [paneFn_eq_zero_iff, pinchedFn, pinchRadius, paneInner_eq_zero hn, hu] at h
  have harg := Complex.arg_mem_Ioc q.1
  rcases ne_or_eq (paneHeight q.1) 0 with hv0 | hv0
  · refine fderiv_paneFn_ne_of_height (d := 2 * paneHeight q.1)
      (h := fun v => v ^ 2 - 9 / 25 * (1 - discDrop (Complex.arg q.1))) hG hV ?_
      (hasDerivAt_sq_sub _ _) (mul_ne_zero two_ne_zero hv0)
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hV] with v (hv : |v| < 6)
    rw [pinchedFn, pinchRadius, paneInner_eq_zero (norm_paneBase_height hv.le _).1, hu,
      arg_paneBase ⟨by linarith [(abs_lt.1 hv).1], by linarith [(abs_lt.1 hv).2]⟩ harg]
    ring
  · rw [hv0] at h
    have h1 : discDrop (Complex.arg q.1) = 1 := by linarith
    obtain ⟨d, hd0, hd⟩ := exists_hasDerivAt_discDrop h1
    have hlt : |Complex.arg q.1| < 4 / 5 := by
      by_contra hc; rw [discDrop_eq_zero (not_lt.1 hc)] at h1; norm_num at h1
    refine fderiv_paneFn_ne_of_angle (d := -(9 / 25 * -d))
      (h := fun t => -(9 / 25 * (1 - discDrop t))) hG hV.le ?_
      ((hd.const_sub 1).const_mul (9 / 25)).fun_neg (by simpa using hd0)
    filter_upwards [Ioo_mem_nhds (abs_lt.1 hlt).1 (abs_lt.1 hlt).2] with t ht
    rw [pinchedFn, pinchRadius, paneInner_eq_zero (norm_paneBase_height hV.le _).1, hu, hv0,
      arg_paneBase ⟨by norm_num, by norm_num⟩
        ⟨by linarith [ht.1, Real.pi_gt_three], by linarith [ht.2, Real.pi_gt_three]⟩]
    ring

end FoamCat.KirbyColour

end
