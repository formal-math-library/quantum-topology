/-
The two sides of a neck on a circle.
-/
import Canon.Lemmas.FloerAnalysis.Stab.HalfDisc
import Canon.Lemmas.FloerAnalysis.Stab.NeckModel
import Mathlib.Analysis.Complex.OpenMapping

/-!
# The two sides of a neck on a circle

The circle of a neck cuts its band into two halves and the middle circle cuts the strip into two
halves.  With the sign `s`, the half band `s log ‖W‖ < 0` meets the half strip `0 < s log ‖V‖`
only, each half strip is connected, also without the negative reals, and a connected open set of
the surface off the circle stays connected without the disc of the connected sum.

## Main results

* `FloerAnalysis.Stab.Neck.norm_of_eq`: which halves overlap.
* `FloerAnalysis.Stab.Neck.isPreconnected_stripHalf`: the half strips.
* `FloerAnalysis.Stab.Neck.isPreconnected_inter_oldMap_source`: connected sets without the disc.
-/

open Set Metric Topology Real Function
open HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Stab.Neck

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] (N : Neck S)

/-- The band in the coordinate `u`. -/
theorem band_cayley {u : ℂ} (hu : ‖u‖ < 4 / N.scale) :
    cayley u ∈ annulus ∧ N.band (cayley u) = N.chart.symm u :=
  N.band_eq u hu

/-- The radius of the coordinate of the connected sum is at most `1/10` and exceeds the hole. -/
theorem radius_bounds : N.bandHole < 2 / N.scale ∧ 2 / N.scale < 4 / N.scale ∧
    4 / N.scale ≤ 1 / 10 ∧ N.stripHole ≤ 1 / 64 := by
  have h := N.scale_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [bandHole, div_lt_div_iff₀ (by positivity) h]; linarith
  · rw [div_lt_div_iff_of_pos_right h]; norm_num
  · rw [div_le_div_iff₀ h (by norm_num)]; linarith [N.forty_le_scale]
  · rw [stripHole]; linarith [N.slope_le]

/-- A point of the band that survives in the old piece is outside the hole. -/
theorem mem_bandSide_of_band_mem {W : ℂ} (hW : W ∈ annulus)
    (h : N.band W ∈ (oldMap N.coords).source) : W ∈ PantsModel.bandSide N.bandHole := by
  refine ⟨hW.1, hW.2, ?_⟩
  by_contra! hle
  obtain ⟨hr, -⟩ := N.sizes
  obtain ⟨h1, h2, -, -⟩ := N.radius_bounds
  have hne : 1 + W ≠ 0 := fun h0 => by
    rw [h0, norm_zero, mul_zero, norm_le_zero_iff] at hle
    exact two_ne_zero (show (2 : ℂ) = 0 by linear_combination h0 + hle)
  obtain ⟨hne', hinv⟩ := cayley_cayley hne
  set u := cayley W
  have hu : ‖u‖ ≤ N.bandHole := by
    show ‖(1 - W) / (1 + W)‖ ≤ _
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hne)]; exact hle
  have hu4 : ‖u‖ < 4 / N.scale := by linarith
  have hband : N.band W = N.chart.symm u := by rw [← hinv]; exact (N.band_cayley hu4).2
  rw [oldMap_source] at h
  refine h ⟨-N.scale * u, ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, norm_mul, N.norm_neg_scale]
    rw [bandHole, le_div_iff₀ (by have := N.scale_pos; positivity)] at hu
    linarith
  · rw [← N.coords_apply hu4, hband]
    exact (N.coords.coord 0).left_inv (N.mem_coords_source.2 ⟨u, hu4, rfl⟩)

/-- A point of the strip that survives in the torus piece is outside the hole. -/
theorem mem_stripSide_of_bend_mem {V : ℂ} (hV : V ≠ 0) (hlog : |Real.log ‖V‖| < π + 1)
    (h : N.bend (stripMap V) ∈ (newMap N.coords).source) : V ∈ N.stripSide := by
  refine ⟨hV, hlog, ?_⟩
  by_contra! hle
  obtain ⟨-, -, -, hq⟩ := N.radius_bounds
  have hne : 1 + V ≠ 0 := fun h0 => by
    rw [h0, norm_zero, mul_zero, norm_le_zero_iff] at hle
    exact two_ne_zero (show (2 : ℂ) = 0 by linear_combination h0 + hle)
  have hs : (N.slope : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 N.slope_pos.ne'
  set δ : ℂ := cayley V / N.slope with hδ
  have hδn : 4 * ‖δ‖ ≤ 1 / 4 := by
    rw [hδ, norm_div, Complex.norm_real, Real.norm_of_nonneg N.slope_pos.le, cayley, norm_div]
    have : ‖1 - V‖ / ‖1 + V‖ / N.slope ≤ 1 / 16 := by
      rw [div_le_iff₀ N.slope_pos, div_le_iff₀ (norm_pos_iff.2 hne)]
      rw [stripHole] at hle; linarith
    linarith
  have hb : N.bend (stripMap V) = (chartAt ℂ torusCenter).symm δ := by
    refine (N.bend_stripMap V hV hlog δ (by linarith [norm_nonneg δ])).2 ?_
    rw [hδ, mul_div_cancel₀ _ hs, cayley]
    field_simp
    ring
  have hδt : δ ∈ (chartAt ℂ torusCenter).target :=
    closedBall_three_subset_target (mem_closedBall_zero_iff.2 (by linarith [norm_nonneg δ]))
  have hys : (chartAt ℂ torusCenter).symm δ ∈ (torusCoordinates.coord 0).source := by
    refine (mem_scaledChart_source _ 0 _ _).2 ⟨(chartAt ℂ torusCenter).map_target hδt, ?_⟩
    rw [(chartAt ℂ torusCenter).right_inv hδt, sub_zero, norm_mul, Complex.norm_ofNat]
    linarith
  rw [newMap_source _ N.coords_target] at h
  refine h ⟨4 * δ, by rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_ofNat]; exact hδn, ?_⟩
  have hval : torusCoordinates.coord 0 ((chartAt ℂ torusCenter).symm δ) = 4 * δ := by
    show (4 : ℂ) * (chartAt ℂ torusCenter _ - 0) = _
    rw [(chartAt ℂ torusCenter).right_inv hδt, sub_zero]
  rw [← hval, (torusCoordinates.coord 0).left_inv hys, hb]

/-- Overlapping points lie on opposite sides of the unit circles. -/
theorem norm_of_eq {W V : ℂ} (hW : W ∈ PantsModel.bandSide N.bandHole) (hV : V ∈ N.stripSide)
    (h : N.bandPiece W = N.torusPiece V) :
    (‖W‖ < 1 ↔ 1 < ‖V‖) ∧ (‖W‖ = 1 ↔ ‖V‖ = 1) ∧ (1 < ‖W‖ ↔ ‖V‖ < 1) := by
  obtain ⟨-, -, -, -, hκ, -, -, -, -⟩ := N.sizes
  have he := (N.bandPiece_eq_torusPiece_iff hW hV).1 h
  set den : ℂ := (1 - N.neckSize : ℂ) - (1 + N.neckSize) * W with hden
  have hd : 0 < ‖den‖ := norm_pos_iff.2 fun h0 => by
    rw [h0, mul_zero] at he
    rw [hden] at h0
    have hW1 : W = 1 := by linear_combination (1 / 2 : ℂ) * he - (1 / 2 : ℂ) * h0
    have := hW.2.2
    rw [hW1, sub_self, norm_zero] at this
    nlinarith [norm_nonneg ((1 : ℂ) + 1), N.sizes.1]
  have hsq := PantsModel.sq_sub_sq_transition N.neckSize W
  rw [← hden, ← he, norm_mul] at hsq
  have key : (‖V‖ ^ 2 - 1) * ‖den‖ ^ 2 = 4 * N.neckSize * (1 - ‖W‖ ^ 2) := by linarith
  have hd2 : 0 < ‖den‖ ^ 2 := by positivity
  have hnV := norm_nonneg V
  have hnW := norm_nonneg W
  have a1 : 1 < ‖V‖ → ‖W‖ < 1 := fun hlt => by
    have := pos_of_mul_pos_right ((mul_pos (show 0 < ‖V‖ ^ 2 - 1 by nlinarith) hd2).trans_eq key)
      (by linarith)
    nlinarith
  have a2 : ‖V‖ < 1 → 1 < ‖W‖ := fun hlt => by
    have := pos_of_mul_pos_right ((mul_pos (show 0 < 1 - ‖V‖ ^ 2 by nlinarith) hd2).trans_eq
      (show _ = 4 * N.neckSize * (‖W‖ ^ 2 - 1) by linarith)) (by linarith)
    nlinarith
  have a3 : ‖V‖ = 1 → ‖W‖ = 1 := fun hq => by
    rw [hq, one_pow, sub_self, zero_mul, eq_comm, mul_eq_zero] at key
    rcases key with h | h <;> nlinarith
  rcases lt_trichotomy ‖V‖ 1 with hlt | hq | hgt
  · have := a2 hlt
    exact ⟨⟨fun _ => by linarith, fun _ => by linarith⟩,
      ⟨fun _ => by linarith, fun _ => by linarith⟩, ⟨fun _ => hlt, fun _ => this⟩⟩
  · have := a3 hq
    exact ⟨⟨fun _ => by linarith, fun _ => by linarith⟩, ⟨fun _ => hq, fun _ => this⟩,
      ⟨fun _ => by linarith, fun _ => by linarith⟩⟩
  · have := a1 hgt
    exact ⟨⟨fun _ => hgt, fun _ => this⟩, ⟨fun _ => by linarith, fun _ => by linarith⟩,
      ⟨fun _ => by linarith, fun _ => by linarith⟩⟩

/-- A point of both pieces is a point of the band. -/
theorem exists_band_of_eq_torusPiece {x : S} (hx : x ∈ (oldMap N.coords).source) {V : ℂ}
    (hV : V ∈ N.stripSide) (h : oldMap N.coords x = N.torusPiece V) :
    x ∈ (N.coords.coord 0).source ∧
      ∃ W ∈ PantsModel.bandSide N.bandHole, x = N.band W ∧ N.bandPiece W = N.torusPiece V := by
  obtain ⟨hxc, -⟩ := coord_of_oldMap_eq_newMap N.coords hx (N.bend_mem_newMap_source hV) h
  obtain ⟨u, hu, rfl⟩ := N.mem_coords_source.1 hxc
  obtain ⟨hua, hub⟩ := N.band_cayley hu
  refine ⟨hxc, cayley u, N.mem_bandSide_of_band_mem hua (by rwa [hub]), hub.symm, ?_⟩
  rw [bandPiece, hub, h]

/-- The half of the band with the sign `s`. -/
def bandHalf (s : ℝ) : Set S := N.band '' {W ∈ annulus | s * Real.log ‖W‖ < 0}

/-- The half of the strip with the sign `s`, up to the circle of radius `exp (s π)`. -/
def stripHalf (s : ℝ) : Set ℂ :=
  {V | V ≠ 0 ∧ 0 < s * Real.log ‖V‖ ∧ s * Real.log ‖V‖ < π}

/-- The half band is preconnected. -/
theorem isPreconnected_bandHalf (s : ℝ) : IsPreconnected (N.bandHalf s) := by
  refine IsPreconnected.image ?_ _ (N.contMDiffOn_band.continuousOn.mono fun W hW => hW.1)
  have h : {W ∈ annulus | s * Real.log ‖W‖ < 0} =
      Complex.exp '' {w : ℂ | w.re ∈ Ioo (-1 : ℝ) 1 ∧ s * w.re < 0} := by
    ext W
    constructor
    · rintro ⟨hW, hlt⟩
      obtain ⟨h0, habs⟩ := abs_log_lt_of_mem_annulus hW
      exact ⟨Complex.log W, ⟨by rw [Complex.log_re]; exact abs_lt.1 habs,
        by rwa [Complex.log_re]⟩, Complex.exp_log h0⟩
    · rintro ⟨w, ⟨⟨ha, hb⟩, hlt⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, by rwa [Complex.norm_exp, Real.log_exp]⟩ <;> rw [Complex.norm_exp] <;>
        exact Real.exp_lt_exp.2 (by linarith)
  rw [h]
  refine IsPreconnected.image ?_ _ Complex.continuous_exp.continuousOn
  refine (Convex.inter ((convex_Ioo _ _).linear_preimage Complex.reLm) ?_).isPreconnected
  exact convex_halfSpace_lt (f := fun w : ℂ => s * w.re) ⟨fun x y => by
    rw [Complex.add_re, mul_add], fun c x => by
    rw [Complex.smul_re, smul_eq_mul, smul_eq_mul]; ring⟩ 0

/-- A half strip, possibly without the negative reals, is open and preconnected. -/
theorem isPreconnected_stripHalf (s : ℝ) {A : Set ℂ}
    (hA : A = univ ∨ A = Complex.slitPlane) :
    IsOpen (stripHalf s ∩ A) ∧ IsPreconnected (stripHalf s ∩ A) := by
  set B : Set ℝ := {θ | A = univ ∨ θ ∈ Ioo (-π) π} with hB
  have hBc : Convex ℝ B := by
    rcases hA with h | h
    · rw [show B = univ from eq_univ_of_forall fun _ => Or.inl h]; exact convex_univ
    · rw [show B = Ioo (-π) π from Set.ext fun θ => ⟨fun hθ => hθ.resolve_left fun hu => ?_,
        Or.inr⟩]
      · exact convex_Ioo _ _
      · have h1 : (-1 : ℂ) ∈ Complex.slitPlane := by rw [← h, hu]; trivial
        rw [Complex.mem_slitPlane_iff] at h1; norm_num at h1
  have hBo : IsOpen B := by
    rcases hA with h | h
    · rw [show B = univ from eq_univ_of_forall fun _ => Or.inl h]; exact isOpen_univ
    · rw [show B = {θ : ℝ | A = univ} ∪ Ioo (-π) π from rfl]
      exact (isOpen_const).union isOpen_Ioo
  set R : Set ℂ := {w : ℂ | 0 < s * w.re ∧ s * w.re < π} ∩ Complex.im ⁻¹' B with hR
  have h : stripHalf s ∩ A = Complex.exp '' R := by
    ext V
    constructor
    · rintro ⟨⟨h0, h1, h2⟩, hVA⟩
      refine ⟨Complex.log V, ⟨by rw [mem_ofPred_eq, Complex.log_re]; exact ⟨h1, h2⟩, ?_⟩,
        Complex.exp_log h0⟩
      show (Complex.log V).im ∈ B
      rw [Complex.log_im]
      rcases hA with h | h
      · exact Or.inl h
      · refine Or.inr ⟨Complex.neg_pi_lt_arg V, lt_of_le_of_ne (Complex.arg_le_pi V) ?_⟩
        exact Complex.slitPlane_arg_ne_pi (h ▸ hVA)
    · rintro ⟨w, ⟨⟨h1, h2⟩, hwB⟩, rfl⟩
      refine ⟨⟨Complex.exp_ne_zero w, by rwa [Complex.norm_exp, Real.log_exp],
        by rwa [Complex.norm_exp, Real.log_exp]⟩, ?_⟩
      rcases hA with h | h
      · rw [h]; trivial
      · rw [h, Complex.mem_slitPlane_iff_arg]
        refine ⟨?_, Complex.exp_ne_zero w⟩
        rcases hwB with hu | hI
        · have h1 : (-1 : ℂ) ∈ Complex.slitPlane := by rw [← h, hu]; trivial
          rw [Complex.mem_slitPlane_iff] at h1; norm_num at h1
        · rw [Complex.arg_exp, (toIocMod_eq_self Real.two_pi_pos).2
            ⟨hI.1, by linarith [hI.2, Real.pi_pos]⟩]
          exact hI.2.ne
  rw [h]
  have hre : IsOpen {w : ℂ | 0 < s * w.re ∧ s * w.re < π} :=
    (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_re)).inter
      (isOpen_lt (continuous_const.mul Complex.continuous_re) continuous_const)
  refine ⟨Complex.isOpenMap_exp _ (hre.inter (hBo.preimage Complex.continuous_im)), ?_⟩
  refine IsPreconnected.image ?_ _ Complex.continuous_exp.continuousOn
  refine ((((convex_Ioo (0 : ℝ) π).linear_preimage (s • Complex.reLm)).inter
    (hBc.linear_preimage Complex.imLm))).isPreconnected

/-- The image of a small half disc under the linear fractional map lies in a half strip. -/
theorem cayley_halfBall_subset {s : ℝ} (hs : s = 1 ∨ s = -1) {a : ℂ}
    (ha : a ∈ halfBall (-s) (1 / 4)) : cayley a ∈ stripHalf s ∩ Complex.slitPlane := by
  obtain ⟨hn, hre⟩ := ha
  have hne := one_add_ne_zero (show ‖a‖ < 1 by linarith)
  obtain ⟨h1, -, h3⟩ := norm_cayley_lt_one_iff hne
  have h4 := norm_sub_norm_le (1 : ℂ) (-a)
  have h5 := norm_sub_norm_le (1 : ℂ) a
  have h6 : ‖1 - a‖ ≤ 1 + ‖a‖ := (norm_sub_le _ _).trans (by rw [norm_one])
  have h7 : ‖1 + a‖ ≤ 1 + ‖a‖ := (norm_add_le _ _).trans (by rw [norm_one])
  rw [norm_one, norm_neg, sub_neg_eq_add] at h4
  rw [norm_one] at h5
  have hb : 1 / 2 < ‖cayley a‖ ∧ ‖cayley a‖ < 2 := by
    rw [cayley, norm_div, lt_div_iff₀ (norm_pos_iff.2 hne), div_lt_iff₀ (norm_pos_iff.2 hne)]
    constructor <;> linarith
  have hne0 : cayley a ≠ 0 := norm_pos_iff.1 (by linarith [hb.1])
  have hl1 := Real.log_le_sub_one_of_pos (show 0 < ‖cayley a‖ by linarith [hb.1])
  have hl2 := Real.one_sub_inv_le_log_of_pos (show 0 < ‖cayley a‖ by linarith [hb.1])
  have hinv : ‖cayley a‖⁻¹ < 2 := by
    rw [inv_lt_iff_one_lt_mul₀ (by linarith [hb.1])]; linarith [hb.1]
  have hp := Real.pi_gt_three
  refine ⟨⟨hne0, ?_, ?_⟩, Or.inl ?_⟩
  · rcases hs with rfl | rfl
    · rw [one_mul]; exact Real.log_pos (h3.2 (by linarith))
    · rw [neg_one_mul, neg_pos]
      exact Real.log_neg (by linarith [hb.1]) (h1.2 (by linarith))
  · rcases hs with rfl | rfl <;> linarith [hb.2]
  · rw [cayley, Complex.div_re, ← add_div]
    refine div_pos ?_ (Complex.normSq_pos.2 hne)
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.sub_im, Complex.add_im,
      Complex.one_im]
    have : a.re ^ 2 + a.im ^ 2 < 1 := by
      have := Complex.normSq_eq_norm_sq a
      rw [Complex.normSq_apply] at this
      nlinarith [norm_nonneg a]
    nlinarith

/-- A half strip outside the hole, possibly without the negative reals, is preconnected. -/
theorem isPreconnected_stripHalf_inter_stripSide {s : ℝ} (hs : s = 1 ∨ s = -1) {A : Set ℂ}
    (hA : A = univ ∨ A = Complex.slitPlane) :
    IsPreconnected (stripHalf s ∩ A ∩ N.stripSide) := by
  obtain ⟨-, -, hq, -⟩ := N.sizes
  obtain ⟨-, -, -, hq4⟩ := N.radius_bounds
  obtain ⟨hopen, hconn⟩ := isPreconnected_stripHalf s hA
  have hball : ∀ a ∈ ball (0 : ℂ) (1 / 4), 1 + a ≠ 0 := fun a ha =>
    one_add_ne_zero (by rw [mem_ball_zero_iff] at ha; linarith)
  have hf : ContinuousOn cayley (ball 0 (1 / 4)) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) hball
  have hinj : InjOn cayley (ball 0 (1 / 4)) := fun a ha b hb h => by
    rw [← (cayley_cayley (hball a ha)).2, ← (cayley_cayley (hball b hb)).2, h]
  have himg : IsOpen (cayley '' halfBall (-s) (1 / 4)) := by
    have : cayley '' halfBall (-s) (1 / 4) =
        {V | 1 + V ≠ 0} ∩ cayley ⁻¹' halfBall (-s) (1 / 4) := by
      ext V
      constructor
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨h1, h2⟩ := cayley_cayley (hball a (mem_ball_zero_iff.2 ha.1))
        exact ⟨h1, by rwa [mem_preimage, h2]⟩
      · rintro ⟨hV, h⟩
        exact ⟨cayley V, h, (cayley_cayley hV).2⟩
    rw [this]
    exact (ContinuousOn.div (by fun_prop) (by fun_prop) fun V hV => hV).isOpen_inter_preimage
      (isOpen_ne_fun (by fun_prop) continuous_const) (isOpen_halfBall _ _).1
  have hH : cayley '' halfBall (-s) (1 / 4) ⊆ stripHalf s ∩ A := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨h1, h2⟩ := cayley_halfBall_subset hs ha
    refine ⟨h1, ?_⟩
    rcases hA with h | h <;> rw [h]
    exacts [mem_univ _, h2]
  have h := isPreconnected_sdiff_halfDisc (f := cayley) (s := -s)
    (by rcases hs with rfl | rfl <;> simp) hq.le (show N.stripHole < 1 / 4 by linarith) hf hinj
    hopen hconn himg hH fun a ha hre hO => by
      have hne := one_add_ne_zero (show ‖a‖ < 1 by linarith)
      have := (norm_cayley_lt_one_iff hne).2.1.2 hre
      have h0 := hO.1.2.1
      rw [this, Real.log_one, mul_zero] at h0
      exact lt_irrefl _ h0
  convert h using 1
  ext V
  refine and_congr_right fun hVO => ⟨fun hV => ?_, fun hV => ⟨hVO.1.1, ?_, ?_⟩⟩
  · rintro ⟨a, ⟨ha, -⟩, rfl⟩
    have hne := one_add_ne_zero (show ‖a‖ < 1 by linarith)
    obtain ⟨hne', hinv⟩ := cayley_cayley hne
    have h3 := hV.2.2
    rw [← lt_div_iff₀ (norm_pos_iff.2 hne'), ← norm_div] at h3
    rw [show (1 - cayley a) / (1 + cayley a) = a from hinv] at h3
    linarith
  · obtain ⟨-, h1, h2⟩ := hVO.1
    rcases hs with rfl | rfl <;> rw [abs_lt] <;> constructor <;> linarith [Real.pi_pos]
  · by_contra! hle
    have hne : 1 + V ≠ 0 := fun h0 => by
      rw [h0, norm_zero, mul_zero, norm_le_zero_iff] at hle
      exact two_ne_zero (show (2 : ℂ) = 0 by linear_combination h0 + hle)
    obtain ⟨hne', hinv⟩ := cayley_cayley hne
    refine hV ⟨cayley V, ⟨?_, ?_⟩, hinv⟩
    · rw [cayley, norm_div, div_le_iff₀ (norm_pos_iff.2 hne)]; exact hle
    · obtain ⟨-, h1, -⟩ := hVO.1
      obtain ⟨i1, -, i3⟩ := norm_cayley_lt_one_iff hne'
      rw [hinv] at i1 i3
      rcases hs with rfl | rfl
      · rw [one_mul] at h1
        have := i3.1 ((Real.log_pos_iff (norm_nonneg V)).1 h1)
        linarith
      · rw [neg_one_mul, neg_pos] at h1
        have := i1.1 ((Real.log_neg_iff (norm_pos_iff.2 hVO.1.1)).1 h1)
        linarith

/-- The half of the torus piece with the sign `s`, over the part `A` of the strip. -/
def torusHalf (s : ℝ) (A : Set ℂ) : Set (ModelSurface N.coords) :=
  N.torusPiece '' (stripHalf s ∩ A ∩ N.stripSide)

/-- A half of the torus piece is open and preconnected. -/
theorem isOpen_torusHalf {s : ℝ} (hs : s = 1 ∨ s = -1) {A : Set ℂ}
    (hA : A = univ ∨ A = Complex.slitPlane) :
    IsOpen (N.torusHalf s A) ∧ IsPreconnected (N.torusHalf s A) := by
  have hcont : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ N.torusPiece (stripHalf s ∩ A ∩ N.stripSide) :=
    fun V hV => (N.contMDiffAt_torusPiece hV.2).1.contMDiffWithinAt
  refine ⟨?_, (N.isPreconnected_stripHalf_inter_stripSide hs hA).image _ hcont.continuousOn⟩
  have hside : IsOpen N.stripSide := by
    have hlog : ContinuousOn (fun V : ℂ => |Real.log ‖V‖|) {0}ᶜ :=
      (continuous_norm.continuousOn.log fun V hV => norm_ne_zero_iff.2 hV).abs
    have h1 : IsOpen ({0}ᶜ ∩ (fun V : ℂ => |Real.log ‖V‖|) ⁻¹' Iio (π + 1)) :=
      hlog.isOpen_inter_preimage isOpen_compl_singleton isOpen_Iio
    have : N.stripSide = ({0}ᶜ ∩ (fun V : ℂ => |Real.log ‖V‖|) ⁻¹' Iio (π + 1)) ∩
        {V : ℂ | N.stripHole * ‖1 + V‖ < ‖1 - V‖} := by
      ext V
      exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩
    rw [this]
    exact h1.inter (isOpen_lt (by fun_prop) (by fun_prop))
  obtain ⟨e, het, hes, -⟩ := exists_chart_of_injOn
    ((isPreconnected_stripHalf s hA).1.inter hside) hcont
    (fun V hV V' hV' h => N.eq_of_torusPiece_eq hV.2 hV'.2 (by
      obtain ⟨-, a1, a2⟩ := hV.1.1
      obtain ⟨-, b1, b2⟩ := hV'.1.1
      rw [abs_lt]
      rcases hs with rfl | rfl <;> constructor <;> linarith [Real.pi_pos]) h)
    fun V hV => (N.contMDiffAt_torusPiece hV.2).2
  rw [torusHalf, ← hes, ← het, e.symm_image_target_eq_source]
  exact e.open_source

/-- A point of reference on the side `s` of the neck. -/
def sidePoint (s : ℝ) : S := N.chart.symm ((s * (2 / N.scale) : ℝ) : ℂ)

/-- The point of reference lies on both pieces, on the side `s`. -/
theorem sidePoint_spec {s : ℝ} (hs : s = 1 ∨ s = -1) :
    N.sidePoint s ∈ (oldMap N.coords).source ∧ N.sidePoint s ∈ N.bandHalf s ∧
      oldMap N.coords (N.sidePoint s) ∈ N.torusHalf s Complex.slitPlane := by
  obtain ⟨hr, -, hq, -, hκ, -, -, -, hκq⟩ := N.sizes
  obtain ⟨hr2, h24, h4, hq4⟩ := N.radius_bounds
  have hl := N.scale_pos
  set t : ℝ := s * (2 / N.scale) with ht
  have habs : |t| = 2 / N.scale := by
    rcases hs with rfl | rfl <;> simp [ht, abs_of_pos (show 0 < 2 / N.scale by positivity)]
  have hu : ‖(t : ℂ)‖ < 4 / N.scale := by rw [Complex.norm_real, Real.norm_eq_abs, habs]; linarith
  obtain ⟨hua, hub⟩ := N.band_cayley hu
  have hne := one_add_ne_zero (show ‖(t : ℂ)‖ < 1 by linarith)
  have hW : cayley t ∈ PantsModel.bandSide N.bandHole := by
    refine ⟨hua.1, hua.2, ?_⟩
    rw [← lt_div_iff₀ (norm_pos_iff.2 (cayley_cayley hne).1), ← norm_div,
      show (1 - cayley t) / (1 + cayley (t : ℂ)) = t from (cayley_cayley hne).2,
      Complex.norm_real, Real.norm_eq_abs, habs]
    exact hr2
  refine ⟨by rw [sidePoint, ← ht, ← hub]; exact N.band_mem_oldMap_source hW,
    ⟨cayley t, ⟨hua, ?_⟩, hub⟩, ?_⟩
  · obtain ⟨i1, -, i3⟩ := norm_cayley_lt_one_iff hne
    rcases hs with rfl | rfl
    · rw [one_mul]
      exact Real.log_neg (norm_pos_iff.2 (abs_log_lt_of_mem_annulus hua).1)
        (i1.2 (by simp [ht, hl]))
    · rw [neg_one_mul, neg_lt_zero]
      exact Real.log_pos (i3.2 (by simp [ht, hl]))
  · set a : ℝ := -(N.neckSize / t) with ha
    have ht0 : t ≠ 0 := abs_pos.1 (by rw [habs]; positivity)
    have habsa : |a| = 2 * N.stripHole := by
      rw [ha, abs_neg, abs_div, habs, abs_of_pos hκ, neckSize, stripHole]
      field_simp
      ring
    have hab : (a : ℂ) ∈ halfBall (-s) (1 / 4) := by
      refine ⟨by rw [Complex.norm_real, Real.norm_eq_abs, habsa]; linarith, ?_⟩
      rw [Complex.ofReal_re, ha, neg_mul_neg, ← mul_div_assoc]
      have hpos : 0 < 2 / N.scale := by positivity
      rcases hs with rfl | rfl
      · exact div_pos (by linarith) (by simp [ht, hpos])
      · exact div_pos_of_neg_of_neg (by linarith) (by simp [ht, hpos])
    obtain ⟨hVh, hVs⟩ := cayley_halfBall_subset hs hab
    have hane := one_add_ne_zero (show ‖(a : ℂ)‖ < 1 by linarith [hab.1])
    obtain ⟨hane', hainv⟩ := cayley_cayley hane
    have hV : cayley (a : ℂ) ∈ N.stripSide := by
      refine ⟨hVh.1, ?_, ?_⟩
      · obtain ⟨-, a1, a2⟩ := hVh
        rcases hs with rfl | rfl <;> rw [abs_lt] <;> constructor <;> linarith [Real.pi_pos]
      · rw [← lt_div_iff₀ (norm_pos_iff.2 hane'), ← norm_div,
          show (1 - cayley a) / (1 + cayley (a : ℂ)) = a from hainv, Complex.norm_real,
          Real.norm_eq_abs, habsa]
        linarith
    refine ⟨cayley a, ⟨⟨hVh, hVs⟩, hV⟩, ?_⟩
    rw [sidePoint, ← ht, ← hub]
    refine ((N.bandPiece_eq_torusPiece_iff hW hV).2 ?_).symm
    have hta : (t : ℂ) * a = -(N.neckSize : ℂ) := by
      rw [ha]; push_cast; rw [mul_neg, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 ht0)]
    simp only [cayley]
    field_simp
    linear_combination -4 * hta

/-- The half discs of the coordinate lie in the half bands. -/
theorem chart_symm_halfBall_subset {s : ℝ} (hs : s = 1 ∨ s = -1) :
    N.chart.symm '' halfBall s (4 / N.scale) ⊆ N.bandHalf s := by
  rintro _ ⟨u, ⟨hu, hre⟩, rfl⟩
  obtain ⟨hua, hub⟩ := N.band_cayley hu
  obtain ⟨-, -, h4, -⟩ := N.radius_bounds
  have hne := one_add_ne_zero (show ‖u‖ < 1 by linarith)
  obtain ⟨i1, -, i3⟩ := norm_cayley_lt_one_iff hne
  refine ⟨cayley u, ⟨hua, ?_⟩, hub⟩
  rcases hs with rfl | rfl
  · rw [one_mul] at hre ⊢
    exact Real.log_neg (norm_pos_iff.2 (abs_log_lt_of_mem_annulus hua).1) (i1.2 hre)
  · rw [neg_one_mul, neg_pos] at hre
    rw [neg_one_mul, neg_lt_zero]
    exact Real.log_pos (i3.2 hre)

/-- **Connected sets without the disc.**  An open preconnected set off the circle of the neck,
which contains each half band that it meets, stays preconnected without the disc of the connected
sum. -/
theorem isPreconnected_inter_oldMap_source {O : Set S} (hO : IsOpen O)
    (hOc : IsPreconnected O) (hcirc : Disjoint O (N.band '' sphere 0 1))
    (hhalf : ∀ s : ℝ, s = 1 ∨ s = -1 → (O ∩ N.bandHalf s).Nonempty → N.bandHalf s ⊆ O) :
    IsPreconnected (O ∩ (oldMap N.coords).source) := by
  obtain ⟨hr, -⟩ := N.sizes
  obtain ⟨hr2, h24, h4, -⟩ := N.radius_bounds
  have hsub : ball (0 : ℂ) (4 / N.scale) ⊆ N.chart.target := N.ball_subset_target
  have hax : ∀ u : ℂ, ‖u‖ ≤ N.bandHole → u.re = 0 → N.chart.symm u ∉ O := fun u hu hre hO' => by
    obtain ⟨-, hub⟩ := N.band_cayley (u := u) (by linarith)
    refine Set.disjoint_left.1 hcirc hO' ⟨cayley u, ?_, hub⟩
    rw [mem_sphere_zero_iff_norm]
    exact (norm_cayley_lt_one_iff (one_add_ne_zero (by linarith))).2.1.2 hre
  set K : ℝ → Set S := fun s =>
    N.chart.symm '' {u : ℂ | ‖u‖ ≤ N.bandHole ∧ 0 ≤ s * u.re} with hK
  have key : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ O' : Set S, IsOpen O' → IsPreconnected O' → O' ⊆ O →
      ((O ∩ N.bandHalf s).Nonempty → N.chart.symm '' halfBall s (4 / N.scale) ⊆ O') →
      IsPreconnected (O' \ K s) := by
    intro s hs O' hO' hOc' hsubO hin
    by_cases hne : (O ∩ N.bandHalf s).Nonempty
    · exact isPreconnected_sdiff_halfDisc hs hr.le (by linarith)
        (N.chart.continuousOn_symm.mono hsub) (N.chart.symm.injOn.mono hsub) hO' hOc'
        (N.chart.symm.isOpen_image_of_subset_source (isOpen_halfBall _ _).1
          fun u hu => hsub (mem_ball_zero_iff.2 hu.1)) (hin hne)
        fun u hu hre h => hax u hu hre (hsubO h)
    · have : O' \ K s = O' := sdiff_eq_left.2 (Set.disjoint_left.2 ?_)
      · rw [this]; exact hOc'
      rintro _ hx ⟨u, ⟨hu, hre⟩, rfl⟩
      rcases hre.lt_or_eq with h | h
      · exact hne ⟨_, hsubO hx, N.chart_symm_halfBall_subset hs ⟨u, ⟨by linarith, h⟩, rfl⟩⟩
      · refine hax u hu ?_ (hsubO hx)
        rcases hs with rfl | rfl <;> linarith
  have h1 := key 1 (Or.inl rfl) O hO hOc subset_rfl fun h =>
    (N.chart_symm_halfBall_subset (Or.inl rfl)).trans (hhalf 1 (Or.inl rfl) h)
  have hclK : IsClosed (K 1) := by
    refine (IsCompact.image_of_continuousOn ?_ (N.chart.continuousOn_symm.mono fun u hu =>
      hsub (mem_ball_zero_iff.2 (by linarith [hu.1])))).isClosed
    exact (isCompact_closedBall (0 : ℂ) N.bandHole).of_isClosed_subset
      ((isClosed_le continuous_norm continuous_const).inter
        (isClosed_le continuous_const (continuous_const.mul Complex.continuous_re)))
      fun u hu => mem_closedBall_zero_iff.2 hu.1
  have h2 := key (-1) (Or.inr rfl) (O \ K 1) (hO.sdiff hclK) h1 sdiff_subset fun h => by
    refine fun x hx => ⟨(N.chart_symm_halfBall_subset (Or.inr rfl)).trans
      (hhalf (-1) (Or.inr rfl) h) hx, ?_⟩
    obtain ⟨v, ⟨hv, hvre⟩, rfl⟩ := hx
    rintro ⟨u, ⟨hu, hre⟩, he⟩
    rw [N.chart.symm.injOn (hsub (mem_ball_zero_iff.2 (show ‖u‖ < 4 / N.scale by linarith)))
      (hsub (mem_ball_zero_iff.2 hv)) he] at hre
    linarith
  convert h2 using 1
  ext x
  rw [oldMap_source]
  constructor
  · rintro ⟨hxO, hx⟩
    have hin : ∀ s, x ∉ K s := fun s => by
      rintro ⟨u, ⟨hu, -⟩, rfl⟩
      refine hx ⟨-N.scale * u, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_mul, N.norm_neg_scale]
        rw [bandHole, le_div_iff₀ (by have := N.scale_pos; positivity)] at hu
        linarith
      · rw [← N.coords_apply (show ‖u‖ < 4 / N.scale by linarith)]
        exact (N.coords.coord 0).left_inv (N.mem_coords_source.2 ⟨u, by linarith, rfl⟩)
    exact ⟨⟨hxO, hin 1⟩, hin (-1)⟩
  · rintro ⟨⟨hxO, hx1⟩, hx2⟩
    refine ⟨hxO, ?_⟩
    rintro ⟨w, hw, rfl⟩
    rw [mem_closedBall_zero_iff] at hw
    have hwt : w ∈ (N.coords.coord 0).target := by
      rw [N.coords_target, mem_ball_zero_iff]; linarith
    obtain ⟨u, hu, hux⟩ := N.mem_coords_source.1 ((N.coords.coord 0).map_target hwt)
    have hwu : w = -N.scale * u := by
      rw [← (N.coords.coord 0).right_inv hwt, hux, N.coords_apply hu]
    rw [hwu, norm_mul, N.norm_neg_scale] at hw
    have hun : ‖u‖ ≤ N.bandHole := by
      rw [bandHole, le_div_iff₀ (by have := N.scale_pos; positivity)]; linarith
    rw [hux] at hx1 hx2
    rcases le_total 0 u.re with h | h
    · exact hx1 ⟨u, ⟨hun, by linarith⟩, rfl⟩
    · exact hx2 ⟨u, ⟨hun, by linarith⟩, rfl⟩

end FloerAnalysis.Stab.Neck

end
