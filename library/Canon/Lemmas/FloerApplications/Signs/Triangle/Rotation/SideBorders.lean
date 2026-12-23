/-
A border at the last corner after one turn is close to a border of the half turned strip at the
first corner.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.SpliceFraming
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.BorderNear
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.SideNear

/-!
# Borders at the last corner turned once, for long necks

The vectors of a border of the strip moved to the last end become after one turn, up to an error
that tends to zero with the length of the neck, those of the half turned border moved to the first
end, and the equations, which evaluate at points that tend to each other, become the equations of
that border.

## Main results

* `FarFloer.Signs.exists_norm_rotate_movedTarget_sub_le`: the closeness of the vectors.
* `FarFloer.Signs.exists_abs_rotate_sideBorder_sub_le`: the closeness of the equations.
-/

open MeasureTheory Set Filter Topology Complex
open HeegaardFloer hiding halfPlanePoint
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Punctured FloerAnalysis.Orientation
open FloerAnalysis.StripTurn (turn turn_apply turn_turn turn_mem_strip_iff)
open FarFloer.ContactIndependence (triangleStrip triangleWeight triangleForms)
open scoped ENNReal ContDiff Real ComplexConjugate

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

/-- The equations of a transported border. -/
theorem transport_Q {U V : Type*} (g : SingularInstanton.Border U V) (o : V → V)
    (e : U → U) (u : U) (i : Fin g.n) : (g.transport o e).Q u i = g.Q (e u) i :=
  rfl

/-- The half turn with its sign keeps the decaying right-hand sides. -/
theorem flipOut_mem_stripTargets {v : ℝ × ℝ → Fin d → ℂ} (hv : v ∈ stripTargets d) :
    flipOut d v ∈ stripTargets d :=
  (targetSubmodule d).neg_mem (flipBack_mem_stripTargets hv)

/-- The factor of the turn tends to minus one deep in the first end. -/
theorem exists_norm_rotationFactor_add_one_le {η : ℝ} (hη : 0 < η) :
    ∃ L : ℝ, ∀ p ∈ strip, p.2 ≤ -L → ‖rotationFactor p + 1‖ ≤ η := by
  obtain ⟨e, T, he, hΦ⟩ := exists_cornerCoord_left
  have hR := (endLimit_triangleWeight 1).2.comp_near (η := -1) (σ := -1) he (v := (1, 0))
    (fun s hs => by constructor <;> simp <;> linarith [hs.1, hs.2]) (T₀ := T)
    (Φ := cornerCoord) fun p hp ht => by
      obtain ⟨hpt, e⟩ := hΦ p hp (by simpa using ht)
      exact ⟨by simpa using e, (mapsTo_cornerCoord hpt).1⟩
  have h := (((endLimit_triangleWeight (-1)).1.prodMk
    (endLimit_cornerDeriv_left.prodMk hR)).comp_contDiff
    (Φ := fun a : ℝ × ℂ × ℝ => ((a.1 * a.2.2 : ℝ) : ℂ) * conj a.2.1 + 1)
    (((ofRealCLM.contDiff.comp (contDiff_fst.mul (contDiff_snd.comp contDiff_snd))).mul
      (conjCLE.contDiff.comp (contDiff_fst.comp contDiff_snd))).add contDiff_const)).congr_limit
        (m := fun _ => 0) fun s _ => by simp
  obtain ⟨L, hL⟩ := exists_forall_norm_le_of_endLimit h hη
  refine ⟨L, fun p hp ht => ?_⟩
  simpa [rotationFactor, div_eq_mul_inv] using hL p hp (by simp; linarith)

/-- A bounded vector is bounded by that multiple of the vector with all components one. -/
theorem norm_le_mul_norm_one {v : Fin d → ℂ} {a : ℝ} (h : ‖v‖ ≤ a) :
    ‖v‖ ≤ a * ‖fun _ : Fin d => (1 : ℂ)‖ := by
  have ha : 0 ≤ a := (norm_nonneg v).trans h
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
  refine ((norm_le_pi_norm v k).trans h).trans (le_mul_of_one_le_right ha ?_)
  simpa using norm_le_pi_norm (fun _ : Fin d => (1 : ℂ)) k

/-- **The vectors.**  For long necks a vector moved to the last end becomes after one turn the
half turned vector moved to the first end, up to a small error. -/
theorem exists_norm_rotate_movedTarget_sub_le {v : ℝ × ℝ → Fin d → ℂ} (hv : v ∈ stripTargets d)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℝ, ∀ T ≥ L,
      ‖(triangleSpaces d).tgt ⟨rotateTarget d (movedTarget 1 T v),
          rotateTarget_mem (movedTarget_mem hv 1 T)⟩ -
        (triangleSpaces d).tgt ⟨movedTarget (-1) T (flipOut d v),
          movedTarget_mem (flipOut_mem_stripTargets hv) (-1) T⟩‖ ≤ δ := by
  obtain ⟨k, hk, K, hK⟩ := exists_decay_one hv
  have he : MemLp (fun y : ℝ × ℝ => 1 * Real.exp (-k * |y.2|)) 4
      (puncturedMeasure (∅ : Finset ℝ)) := by
    rw [puncturedMeasure_empty]
    exact TR.memLp_exp_decay (by norm_num) four_ne_top 1 hk
  set e : Lp ℝ 4 (puncturedMeasure (∅ : Finset ℝ)) := he.toLp _
  set A := |K| * Real.exp k
  have hA : 0 ≤ A := by positivity
  set ε := δ / (4 * (10 * ‖e‖ + 1)) with hεdef
  have hε0 : 0 < ε := by positivity
  have hε : 2 * ε * (10 * ‖e‖) ≤ δ / 2 := by
    rw [hεdef, show 2 * (δ / (4 * (10 * ‖e‖ + 1))) * (10 * ‖e‖) =
      δ / 2 * (10 * ‖e‖ / (10 * ‖e‖ + 1)) by field_simp; ring]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  set η := min 1 (ε / (2 * (A + 1)))
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hηA : 2 * (η * A) ≤ ε := by
    have := mul_le_mul_of_nonneg_right (min_le_right 1 (ε / (2 * (A + 1)))) hA
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at this
    nlinarith
  obtain ⟨L₁, hL₁, hleft, hright⟩ := exists_cornerCoord_near_turn hη0
  obtain ⟨L₂, hL₂⟩ := exists_norm_rotationFactor_add_one_le hη0
  set L := max (max L₁ L₂) 7
  have hL : L₁ ≤ L ∧ L₂ ≤ L ∧ 7 ≤ L :=
    ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      le_max_right _ _⟩
  set L' := L + 1
  let β : ContDiffBump (0 : ℝ × ℝ) := ⟨L' + 1, L' + 2, by linarith, by linarith⟩
  set b : ℝ × ℝ → Fin d → ℂ := strip.indicator fun x _ => ((β x : ℝ) : ℂ)
  have hb : b ∈ stripTargets d := indicator_mem_stripTargets
    (β.hasCompactSupport.comp_left (g := fun (r : ℝ) (_ : Fin d) => (r : ℂ)) (by ext; simp))
    (contDiff_pi.2 fun _ => ofRealCLM.contDiff.comp β.contDiff)
  have hb1 : ∀ x ∈ strip, |x.2| ≤ L' → b x = fun _ => 1 := fun x hx h => by
    have : β x = 1 := β.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
      exact ⟨by rw [abs_of_nonneg hx.1.1]; linarith [hx.1.2],
        h.trans (le_add_of_nonneg_right zero_le_one)⟩)
    simp [b, indicator_of_mem hx, this]
  set g₁ := movedTarget 1 0 b
  set g₂ := movedTarget (-1) 0 b
  set U₁ := (triangleSpaces d).tgt ⟨rotateTarget d g₁, rotateTarget_mem (movedTarget_mem hb 1 0)⟩
  set U₂ := (triangleSpaces d).tgt ⟨g₂, movedTarget_mem hb (-1) 0⟩
  set G : Lp ℝ 4 (puncturedMeasure ({0} : Finset ℝ)) :=
    (Lp.memLp U₁).norm.toLp _ + (Lp.memLp U₂).norm.toLp _
  have hlim : Tendsto (fun T : ℝ => |K| * Real.exp (-k * (2 * T - L')) * ‖G‖) atTop (𝓝 0) := by
    have h : Tendsto (fun T : ℝ => Real.exp (-k * (2 * T - L'))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_atTop_add_const_right _ (-L')
        (tendsto_id.const_mul_atTop two_pos)).const_mul_atTop_of_neg (neg_neg_iff_pos.2 hk))
    simpa using (h.const_mul |K|).mul_const ‖G‖
  refine eventually_atTop.1 ?_
  filter_upwards [hlim.eventually_le_const (half_pos hδ), eventually_ge_atTop L'] with T hT hTL
  set c := |K| * Real.exp (-k * (2 * T - L'))
  have hfar : ∀ y ∈ strip, 2 * T - L' ≤ |y.2| → ‖v y‖ ≤ c * ‖fun _ : Fin d => (1 : ℂ)‖ :=
    fun y hy h => norm_le_mul_norm_one (((hK y hy).1.trans
      (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (abs_nonneg K)))
  have hone : ∀ (σ : ℤˣ) (T : ℝ) (f : ℝ × ℝ → Fin d → ℂ) (x : ℝ × ℝ), movedTarget σ T f x =
      Real.smoothTransition (((σ : ℤ) : ℝ) * x.2) • f (x.1, x.2 - ((σ : ℤ) : ℝ) * (2 * T)) :=
    fun _ _ _ _ => rfl
  have hae : ∀ g : triangleTargetSubmodule d,
      ((triangleSpaces d).tgt g : TriangleE d) =ᵐ[puncturedMeasure ({0} : Finset ℝ)]
        fun x => scaleRatio x • (g : ℝ × ℝ → Fin d → ℂ) x :=
    triangleTargetEmb_ae_eq four_ne_top
  refine (norm_scaled_sub_le (τ := -(2 * T)) (hae _) (hae _) (k := k) (e := e)
    (he.coeFn_toLp.trans (Eventually.of_forall fun y => one_mul _)) G (ε := ε) (c := c) hε0.le
    (by positivity) hL.2.2 (fun p hp h => ?_) ?_).trans (by linarith)
  · -- deep in the first end
    obtain ⟨-, hxs, hd⟩ := hleft p hp.1 (by linarith)
    have hy : ((cornerCoord p).1, (cornerCoord p).2 - 2 * T) ∈ strip := ⟨hxs.1, mem_univ _⟩
    have hy' : turn (p.1, p.2 + 2 * T) ∈ strip := turn_mem_strip_iff.2 ⟨hp.1.1, mem_univ _⟩
    have hx2 := abs_le.1 ((norm_snd_le _).trans (hd.trans (min_le_left _ _)))
    rw [Prod.snd_sub, turn_apply] at hx2
    show ‖rotateTarget d (movedTarget 1 T v) p - movedTarget (-1) T (flipOut d v) p‖ ≤ _
    rw [rotateTarget_apply _ hp, hone, hone]
    simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, neg_one_mul, one_mul,
      sub_neg_eq_add]
    rw [Real.smoothTransition.one_of_one_le (show 1 ≤ (cornerCoord p).2 by linarith [hx2.1]),
      Real.smoothTransition.one_of_one_le (show 1 ≤ -p.2 by linarith), one_smul, one_smul]
    set y : ℝ × ℝ := ((cornerCoord p).1, (cornerCoord p).2 - 2 * T)
    set y' : ℝ × ℝ := turn (p.1, p.2 + 2 * T)
    have eyy : y - y' = cornerCoord p - turn p := by
      ext <;> simp [y, y', turn_apply]
      ring
    have hyy : ‖y - y'‖ ≤ η := eyy ▸ hd
    have hy2 : |p.2 + 2 * T| = |y'.2| := by
      simp only [y', turn_apply]
      exact (abs_neg _).symm
    rw [hy2,
      show flipOut d v (p.1, p.2 + 2 * T) = -v y' from rfl, sub_neg_eq_add,
      show rotationFactor p • v y + v y' = (rotationFactor p + 1) • v y + -(v y - v y') by
        rw [add_smul, one_smul]; abel]
    have hη1 : η ≤ 1 := min_le_left _ _
    have hvy : ‖v y‖ ≤ A * Real.exp (-k * |y'.2|) := by
      refine (hK y hy).1.trans ((mul_le_mul_of_nonneg_right (le_abs_self K)
        (Real.exp_pos _).le).trans ?_)
      rw [mul_assoc |K|, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg K)
      have h' := ((norm_snd_le (y - y')).trans (hyy.trans hη1))
      rw [Real.norm_eq_abs, Prod.snd_sub, abs_sub_comm] at h'
      nlinarith [abs_sub_abs_le_abs_sub y'.2 y.2]
    have hsub := norm_sub_le_of_decay hv.2.1 hk (fun x hx => (hK x hx).2) hy hy' (hyy.trans hη1)
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_smul]
    calc ‖rotationFactor p + 1‖ * ‖v y‖ + ‖v y - v y'‖
        ≤ η * (A * Real.exp (-k * |y'.2|)) + A * Real.exp (-k * |y'.2|) * η :=
          add_le_add (mul_le_mul (hL₂ p hp.1 (by linarith)) hvy (norm_nonneg _) hη0.le)
            (hsub.trans (mul_le_mul_of_nonneg_left hyy (by positivity)))
      _ = 2 * (η * A) * Real.exp (-k * |y'.2|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hηA (Real.exp_pos _).le
  · -- off it
    filter_upwards [Lp.coeFn_add ((Lp.memLp U₁).norm.toLp _) ((Lp.memLp U₂).norm.toLp _),
      (Lp.memLp U₁).norm.coeFn_toLp, (Lp.memLp U₂).norm.coeFn_toLp,
      hae ⟨rotateTarget d g₁, rotateTarget_mem (movedTarget_mem hb 1 0)⟩,
      hae ⟨g₂, movedTarget_mem hb (-1) 0⟩, ae_mem_openStrip] with p e₁ e₂ e₃ e₄ e₅ hp h
    have hp' := openStrip_subset_triangleStrip hp
    have hc : 0 ≤ c := by positivity
    rw [e₁, Pi.add_apply, e₂, e₃, Real.norm_of_nonneg (by positivity), e₄, e₅, norm_smul,
      norm_smul, Real.norm_of_nonneg (scaleRatio_pos hp').le, ← mul_add, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (scaleRatio_pos hp').le
    rw [mul_add]
    refine add_le_add ?_ ?_
    · rw [rotateTarget_apply _ hp', norm_smul, rotateTarget_apply _ hp', norm_smul,
        mul_left_comm c]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [hone, show g₁ = movedTarget 1 0 b from rfl, hone, norm_smul, norm_smul, mul_left_comm c]
      simp only [Units.val_one, Int.cast_one, one_mul, mul_zero, sub_zero]
      rcases le_or_gt (cornerCoord p).2 0 with h0 | h0
      · simp [Real.smoothTransition.zero_of_nonpos h0]
      have hxs := (mapsTo_cornerCoord hp').1
      have hup : (cornerCoord p).2 < L' := by
        by_contra hc'
        rw [not_lt] at hc'
        obtain ⟨-, -, hd⟩ := hright _ hxs (by linarith)
        rw [cornerCoord_iterate_three hp'] at hd
        have h2 := abs_le.1 ((norm_snd_le _).trans (hd.trans (min_le_left _ _)))
        rw [Prod.snd_sub, turn_apply] at h2
        linarith [h2.2]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [show b ((cornerCoord p).1, (cornerCoord p).2) = _ from
        hb1 _ hxs (abs_le.2 ⟨by linarith, hup.le⟩)]
      exact hfar _ ⟨hxs.1, mem_univ _⟩ (by
        show 2 * T - L' ≤ |(cornerCoord p).2 - 2 * T|
        linarith [neg_le_abs ((cornerCoord p).2 - 2 * T)])
    · rw [hone, show g₂ = movedTarget (-1) 0 b from rfl, hone, norm_smul, norm_smul,
        mul_left_comm c]
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
        mul_zero, sub_neg_eq_add, sub_zero]
      rcases le_or_gt 0 p.2 with h0 | h0
      · simp [Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 h0)]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [show b (p.1, p.2) = _ from hb1 _ hp'.1 (abs_le.2 ⟨by linarith, by linarith⟩),
        show flipOut d v (p.1, p.2 + 2 * T) = -v (turn (p.1, p.2 + 2 * T)) from rfl, norm_neg]
      exact hfar _ (turn_mem_strip_iff.2 ⟨hp'.1.1, mem_univ _⟩) (by
        rw [turn_apply]
        show 2 * T - L' ≤ |-(p.2 + 2 * T)|
        linarith [neg_le_abs (-(p.2 + 2 * T))])

/-- **The equations.**  For long necks the equations of a border moved to the last end are
admitted after one turn and close to those of the half turned border moved to the first end. -/
theorem exists_abs_rotate_sideBorder_sub_le {f : StripBorder d}
    (hf : ∀ i, (fun u => f.Q u i) ∈ stripForms d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℝ, ∀ T ≥ L, ∀ i : Fin f.n,
      (fun ξ => f.Q (stripShift (-sideShift 1 T) ((rotateChange d).back ξ)) i) ∈ triangleForms d ∧
        ∀ w : TriangleW d,
          |f.Q (stripShift (-sideShift 1 T) ((rotateChange d).back (Punctured.rep w))) i -
            f.Q (flipBack d (stripShift (-sideShift (-1) T) (Punctured.rep w))) i| ≤ δ * ‖w‖ := by
  suffices h : ∀ i : Fin f.n, ∀ᶠ T in atTop,
      (fun ξ => f.Q (stripShift (-sideShift 1 T) ((rotateChange d).back ξ)) i) ∈ triangleForms d ∧
        ∀ w : TriangleW d,
          |f.Q (stripShift (-sideShift 1 T) ((rotateChange d).back (Punctured.rep w))) i -
            f.Q (flipBack d (stripShift (-sideShift (-1) T) (Punctured.rep w))) i| ≤ δ * ‖w‖ from
    eventually_atTop.1 (eventually_all.2 h)
  intro i
  obtain ⟨y, ℓ, hy, hl⟩ := hf i
  obtain ⟨Kh, hKh0, hKh⟩ := exists_norm_triangleEval_sub_le (d := d) two_lt_four four_ne_top
  obtain ⟨η, hη, hsmall⟩ : ∃ η > 0, ∀ z : ℝ, 0 ≤ z → z ≤ η →
      ‖ℓ‖ * (Kh * z ^ (1 - 2 / (4 : ℝ≥0∞).toReal)) ≤ δ := by
    have hc : ContinuousAt (fun z : ℝ => ‖ℓ‖ * (Kh * z ^ (1 - 2 / (4 : ℝ≥0∞).toReal))) 0 :=
      continuousAt_const.mul (continuousAt_const.mul
        (Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num))))
    obtain ⟨η, hη, hη'⟩ := Metric.continuousAt_iff.1 hc δ hδ
    refine ⟨η / 2, half_pos hη, fun z hz0 hz => ?_⟩
    have := hη' (x := z) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hz0]; linarith)
    rw [Real.zero_rpow (by norm_num : (1 : ℝ) - 2 / (4 : ℝ≥0∞).toReal ≠ 0), mul_zero, mul_zero,
      Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans this.le
  obtain ⟨L, hL1, -, hright⟩ := exists_cornerCoord_near_turn (lt_min hη one_pos)
  filter_upwards [eventually_ge_atTop (|y.2| + L + 3)] with T hT
  set z : ℝ × ℝ := (y.1, y.2 + 2 * T)
  have hzs : z ∈ strip := ⟨hy.1, mem_univ _⟩
  have hz2 : L + 2 ≤ z.2 := by
    show L + 2 ≤ y.2 + 2 * T
    linarith [neg_abs_le y.2, abs_nonneg y.2]
  obtain ⟨hzt, hxs, hd⟩ := hright z hzs (by linarith)
  set x := cornerCoord (cornerCoord z)
  have hQ : ∀ ξ : ℝ × ℝ → Fin d → ℂ,
      f.Q (stripShift (-sideShift 1 T) ((rotateChange d).back ξ)) i = ℓ (ξ x) := fun ξ => by
    rw [show (rotateChange d).back ξ = rotateSection d (rotateSection d ξ) from rfl,
      congrFun hl _, stripShift, show (y.1, y.2 - -sideShift 1 T) = z from
      Prod.ext rfl (by simp [z, sideShift]), rotateSection_apply _ hzt,
      rotateSection_apply _ (mapsTo_cornerCoord hzt)]
  refine ⟨⟨x, ℓ, mapsTo_cornerCoord (mapsTo_cornerCoord hzt), funext hQ⟩, fun w => ?_⟩
  have hside : f.Q (flipBack d (stripShift (-sideShift (-1) T) (Punctured.rep w))) i =
      ℓ (Punctured.rep w (turn z)) := by
    rw [congrFun hl _]
    show ℓ (Punctured.rep w ((turn y).1, (turn y).2 - -sideShift (-1) T)) = _
    rw [show ((turn y).1, (turn y).2 - -sideShift (-1) T) = turn z from
      Prod.ext (by simp [z, turn_apply]) (by simp [z, turn_apply, sideShift]; ring)]
  rw [hQ, hside, ← map_sub, ← Real.norm_eq_abs]
  have hx2 := abs_le.1 ((norm_snd_le _).trans (hd.trans (min_le_right _ _)))
  rw [Prod.snd_sub, turn_apply] at hx2
  have h := hKh (turn z) (turn_mem_strip_iff.2 hzs) x hxs
    (by rw [turn_apply]; show 1 ≤ |-z.2|; linarith [neg_le_abs (-z.2)])
    (by linarith [neg_le_abs x.2, hx2.2])
  refine (ℓ.le_opNorm _).trans ?_
  have h' := ContinuousLinearMap.le_of_opNorm_le _ h w
  rw [sub_apply, triangleEval_apply, triangleEval_apply] at h'
  refine (mul_le_mul_of_nonneg_left h' (norm_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hsmall _ (norm_nonneg _) (hd.trans (min_le_left _ _)))
    (norm_nonneg _)

end FarFloer.Signs
