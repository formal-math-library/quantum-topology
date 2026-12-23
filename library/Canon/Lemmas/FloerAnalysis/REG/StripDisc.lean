/-
A holomorphic disc read on the strip.
-/
import Canon.FloerAnalysis.DiskRegularity
import Canon.Lemmas.HeegaardFloer.CauchyRiemann
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Tactic

/-!
# Discs and strips

The map `stripForm u` of the strip `[0, 1] × ℝ` that belongs to a map `u` of the closed unit disc.
It is continuous, it is smooth inside when `u` is, its two edges and its two ends are those of
`u`, and for a holomorphic disc it satisfies `∂f/∂s + A (s, f) ∂f/∂t = 0` in any coordinates in
which the structures read as `A`.  Conversely, smoothness up to the edges of the strip gives
smoothness up to the boundary of the disc away from `±i`.

## Main results

* `FloerAnalysis.StripDisc.contMDiffOn_stripForm`: smoothness inside.
* `FloerAnalysis.StripDisc.mfderiv_stripForm_equation`: the equation on the strip.
* `FloerAnalysis.StripDisc.stripForm_equation`: the equation in coordinates.
* `FloerAnalysis.StripDisc.exists_mapsTo_halfStrip_top`,
  `FloerAnalysis.StripDisc.exists_mapsTo_halfStrip_bot`: the ends, uniformly in `s`.
* `FloerAnalysis.StripDisc.isSmoothUpToBoundary_of_stripForm`: from the strip to the disc.
-/

open Complex Set Filter
open scoped Manifold ContDiff Topology Real
open HeegaardFloer (diskExtension stripMap stripInv halfPlanePoint stripCoordinate)

noncomputable section

namespace FloerAnalysis

namespace StripDisc

/-! ### The two maps between the disc and the strip -/

/-- The point `p.1 + i p.2` of the closed strip is sent into the closed disc. -/
theorem stripMap_mem_closedBall {w : ℂ} (h : w.re ∈ Icc (0 : ℝ) 1) :
    stripMap w ∈ Metric.closedBall (0 : ℂ) 1 :=
  mem_closedBall_zero_iff.2 (HeegaardFloer.norm_stripMap_le h.1 h.2)

/-- The open strip is sent into the open disc. -/
theorem stripMap_mem_ball {w : ℂ} (h : w.re ∈ Ioo (0 : ℝ) 1) :
    stripMap w ∈ Metric.ball (0 : ℂ) 1 :=
  mem_ball_zero_iff.2 (HeegaardFloer.norm_stripMap_lt h.1 h.2)

/-- Reversing the strip by `w ↦ 1 - w` is reversing the disc by `z ↦ -z`. -/
theorem stripMap_one_sub {w : ℂ} (hE : cexp (π * I * w) + I ≠ 0) :
    stripMap (1 - w) = -stripMap w := by
  have h1 : cexp (π * I * (1 - w)) = -(cexp (π * I * w))⁻¹ := by
    rw [mul_sub, mul_one, Complex.exp_sub, Complex.exp_pi_mul_I]
    ring
  unfold HeegaardFloer.stripMap
  rw [h1]
  have h0 : cexp (π * I * w) ≠ 0 := Complex.exp_ne_zero _
  have h2 : -(cexp (π * I * w))⁻¹ + I ≠ 0 := by
    intro h
    apply hE
    have h3 : (-(cexp (π * I * w))⁻¹ + I) * cexp (π * I * w) = 0 := by rw [h, zero_mul]
    rw [add_mul, neg_mul, inv_mul_cancel₀ h0] at h3
    linear_combination (-I) * h3 + (cexp (π * I * w)) * I_mul_I
  generalize cexp (π * I * w) = e at hE h0 h2 ⊢
  rw [← neg_div, div_eq_div_iff h2 hE]
  field_simp
  linear_combination (2 * e) * I_mul_I

/-- The strip coordinate of the image of a point of the open strip is its real part. -/
theorem stripCoordinate_stripMap {w : ℂ} (h : w.re ∈ Ioo (0 : ℝ) 1) :
    stripCoordinate (stripMap w) = w.re := by
  have hE := HeegaardFloer.exp_pi_I_mul_add_I_ne_zero h.1.le h.2.le
  show arg (halfPlanePoint (stripMap w)) / π = w.re
  rw [HeegaardFloer.halfPlanePoint_stripMap hE,
    HeegaardFloer.arg_exp_pi_I_mul (by linarith [h.1]) h.2.le]
  field_simp

/-- The map of the strip onto the disc is smooth as a map of the real plane. -/
theorem contDiffAt_stripMap {w : ℂ} (hE : cexp (π * I * w) + I ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n stripMap w := by
  have hexp : ContDiffAt ℂ n (fun z : ℂ => cexp (π * I * z)) w :=
    (contDiffAt_const.mul contDiffAt_id).cexp
  have h : ContDiffAt ℂ n stripMap w :=
    (contDiffAt_const.mul (hexp.sub contDiffAt_const)).div (hexp.add contDiffAt_const) hE
  exact h.restrict_scalars ℝ

/-- Where `i (1 + i z) / (1 - i z)` avoids the negative real axis and `z ≠ -i`, the map of the
disc onto the strip is smooth. -/
theorem contDiffAt_stripInv {z : ℂ} (hz : z ≠ -I) (hs : halfPlanePoint z ∈ slitPlane)
    {n : WithTop ℕ∞} : ContDiffAt ℝ n stripInv z := by
  have h1 : ContDiffAt ℂ n halfPlanePoint z :=
    (contDiffAt_const.mul (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id))).div
      (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id))
      (HeegaardFloer.one_sub_I_mul_ne_zero hz)
  have h2 : ContDiffAt ℂ n stripInv z :=
    ((Complex.contDiffAt_log hs).comp z h1).div_const _
  exact h2.restrict_scalars ℝ

/-- A point of the closed disc other than `±i` does not correspond to `0`. -/
theorem halfPlanePoint_ne_zero {z : ℂ} (h1 : z ≠ I) (h2 : z ≠ -I) : halfPlanePoint z ≠ 0 := by
  intro h
  have h' := HeegaardFloer.eq_of_halfPlanePoint h2
  rw [h] at h'
  apply h1
  rw [h']
  field_simp
  simp

/-- A point of the closed disc other than `±i` corresponds to a point of the closed strip. -/
theorem re_stripInv_mem {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    (stripInv z).re ∈ Icc (0 : ℝ) 1 := by
  rw [HeegaardFloer.re_stripInv]
  have him : 0 ≤ (halfPlanePoint z).im := by
    rw [HeegaardFloer.im_halfPlanePoint]
    refine div_nonneg ?_ (normSq_nonneg _)
    rw [normSq_eq_norm_sq]
    have := mem_closedBall_zero_iff.1 hz
    nlinarith [norm_nonneg z]
  exact ⟨div_nonneg (arg_nonneg_iff.2 him) Real.pi_pos.le,
    (div_le_one Real.pi_pos).2 (arg_le_pi _)⟩

/-- The map of the disc onto the strip is inverse to the map of the strip onto the disc on the
closed disc without `±i`. -/
theorem stripMap_stripInv {z : ℂ} (h1 : z ≠ I) (h2 : z ≠ -I) : stripMap (stripInv z) = z := by
  unfold HeegaardFloer.stripMap
  rw [HeegaardFloer.exp_pi_I_mul_stripInv (halfPlanePoint_ne_zero h1 h2)]
  exact (HeegaardFloer.eq_of_halfPlanePoint h2).symm

/-- The point `w` of the closed strip with `w = 1 - stripInv (-z)` corresponds to `z` too. -/
theorem stripMap_one_sub_stripInv_neg {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1)
    (h1 : z ≠ I) (h2 : z ≠ -I) : stripMap (1 - stripInv (-z)) = z := by
  have hn : -z ∈ Metric.closedBall (0 : ℂ) 1 := by simpa using hz
  have hs := re_stripInv_mem hn
  rw [stripMap_one_sub (HeegaardFloer.exp_pi_I_mul_add_I_ne_zero hs.1 hs.2),
    stripMap_stripInv (fun h => h2 (by rw [← h, neg_neg]))
      (fun h => h1 (by rw [← neg_neg z, h, neg_neg])), neg_neg]

/-- Of a point other than `±i` and its opposite, one corresponds to a point
off the negative real axis. -/
theorem mem_slitPlane_or_neg {z : ℂ} (h1 : z ≠ I)
    (h2 : z ≠ -I) : halfPlanePoint z ∈ slitPlane ∨ halfPlanePoint (-z) ∈ slitPlane := by
  by_contra h
  rw [not_or, mem_slitPlane_iff, mem_slitPlane_iff, not_or, not_or, not_lt, not_ne_iff,
    not_lt, not_ne_iff] at h
  obtain ⟨⟨hre, him⟩, hre', -⟩ := h
  have hden : 0 < normSq (1 - I * z) := normSq_pos.2 (HeegaardFloer.one_sub_I_mul_ne_zero h2)
  have hden' : 0 < normSq (1 - I * -z) :=
    normSq_pos.2 (HeegaardFloer.one_sub_I_mul_ne_zero fun h => h1 (by simpa using congrArg Neg.neg h))
  rw [HeegaardFloer.re_halfPlanePoint, div_le_iff₀ hden, zero_mul] at hre
  rw [HeegaardFloer.re_halfPlanePoint, div_le_iff₀ hden', zero_mul, neg_re] at hre'
  rw [HeegaardFloer.im_halfPlanePoint, div_eq_zero_iff] at him
  have hre0 : z.re = 0 := by linarith
  rcases him with him | him
  · rw [sub_eq_zero, normSq_apply, hre0] at him
    have : z.im = 1 ∨ z.im = -1 := mul_self_eq_one_iff.1 (by linarith)
    rcases this with h | h
    · exact h1 (Complex.ext (by simpa using hre0) (by simpa using h))
    · exact h2 (Complex.ext (by simpa using hre0) (by simpa using h))
  · exact hden.ne' him

/-- Uniformly in `s`, the image of `s + i t` is close to `i` for large `t`. -/
theorem norm_stripMap_sub_I_le {w : ℂ} (hw : w.re ∈ Icc (0 : ℝ) 1) (him : 1 ≤ w.im) :
    ‖stripMap w - I‖ ≤ 4 * Real.exp (-(π * w.im)) := by
  have hE := HeegaardFloer.exp_pi_I_mul_add_I_ne_zero hw.1 hw.2
  have hn : ‖cexp (π * I * w)‖ = Real.exp (-(π * w.im)) := by
    rw [Complex.norm_exp]; simp
  have hsmall : Real.exp (-(π * w.im)) ≤ 1 / 2 := by
    have h3 : (1 : ℝ) ≤ π * w.im := by nlinarith [Real.two_le_pi]
    have h4 := Real.add_one_le_exp (π * w.im)
    rw [Real.exp_neg, one_div]
    gcongr
    linarith
  have heq : stripMap w - I = -2 * I * cexp (π * I * w) / (cexp (π * I * w) + I) := by
    unfold HeegaardFloer.stripMap
    rw [eq_div_iff hE, sub_mul, div_mul_cancel₀ _ hE]
    ring
  have hden : (1 : ℝ) / 2 ≤ ‖cexp (π * I * w) + I‖ := by
    have h := norm_sub_norm_le I (-cexp (π * I * w))
    rw [norm_I, norm_neg, hn, sub_neg_eq_add, add_comm I] at h
    linarith
  rw [heq, norm_div, div_le_iff₀ (by linarith)]
  simp only [norm_mul, norm_neg, Complex.norm_two, norm_I, mul_one, hn]
  nlinarith [Real.exp_pos (-(π * w.im))]

/-- For every neighbourhood of `i` the points `s + i t` with large `t` are sent into it. -/
theorem exists_forall_stripMap_mem_top {W : Set ℂ} (hW : W ∈ 𝓝 I) :
    ∃ R : ℝ, ∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 → R ≤ w.im → stripMap w ∈ W := by
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.1 hW
  have hlim : Tendsto (fun t : ℝ => 4 * Real.exp (-(π * t))) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop Real.pi_pos)).const_mul 4)
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hlim.eventually (eventually_lt_nhds hε))
  refine ⟨max R 1, fun w hw him => hεW ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  exact (norm_stripMap_sub_I_le hw ((le_max_right _ _).trans him)).trans_lt
    (hR _ ((le_max_left _ _).trans him))

/-- For every neighbourhood of `-i` the points `s + i t` with very negative `t` are sent into
it. -/
theorem exists_forall_stripMap_mem_bot {W : Set ℂ} (hW : W ∈ 𝓝 (-I)) :
    ∃ R : ℝ, ∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 → R ≤ -w.im → stripMap w ∈ W := by
  obtain ⟨R, hR⟩ := exists_forall_stripMap_mem_top (W := Neg.neg ⁻¹' W)
    ((continuous_neg.tendsto I).eventually_mem hW)
  refine ⟨R, fun w hw him => ?_⟩
  have hre : (1 - w).re ∈ Icc (0 : ℝ) 1 := by
    simp only [sub_re, one_re, mem_Icc]
    exact ⟨by linarith [hw.2], by linarith [hw.1]⟩
  have h := hR (1 - w) hre (by simpa using him)
  rwa [mem_preimage, stripMap_one_sub (HeegaardFloer.exp_pi_I_mul_add_I_ne_zero hw.1 hw.2),
    neg_neg] at h

/-! ### The strip form of a disc -/

variable {X : Type*} [TopologicalSpace X] {u : C(Metric.closedBall (0 : ℂ) 1, X)}

/-- The strip form is the disc's map at the corresponding point. -/
theorem stripForm_eq (u : C(Metric.closedBall (0 : ℂ) 1, X)) (p : ℝ × ℝ) :
    stripForm u p = diskExtension u (stripMap (Complex.equivRealProdCLM.symm p)) := by
  rw [Complex.equivRealProdCLM_symm_apply]
  rfl

/-- The real part of the point of the plane of a pair. -/
theorem re_equivRealProdCLM_symm (p : ℝ × ℝ) : (Complex.equivRealProdCLM.symm p).re = p.1 := by
  simp [Complex.equivRealProdCLM_symm_apply]

/-- The imaginary part of the point of the plane of a pair. -/
theorem im_equivRealProdCLM_symm (p : ℝ × ℝ) : (Complex.equivRealProdCLM.symm p).im = p.2 := by
  simp [Complex.equivRealProdCLM_symm_apply]

/-- On the closed disc the extension of a map of the disc is the map. -/
theorem diskExtension_apply {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    diskExtension u z = u ⟨z, hz⟩ :=
  dif_pos hz

/-- The extension of a map of the closed disc is continuous on the closed disc. -/
theorem continuousOn_diskExtension : ContinuousOn (diskExtension u) (Metric.closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact u.continuous.congr fun z => (diskExtension_apply z.2).symm

/-- The strip form of a disc is continuous on the closed strip. -/
theorem continuousOn_stripForm (u : C(Metric.closedBall (0 : ℂ) 1, X)) :
    ContinuousOn (stripForm u) (Icc (0 : ℝ) 1 ×ˢ univ) := by
  rw [show stripForm u = diskExtension u ∘ stripMap ∘ Complex.equivRealProdCLM.symm from
    funext (stripForm_eq u)]
  refine continuousOn_diskExtension.comp (fun p hp => ?_) fun p hp =>
    stripMap_mem_closedBall (by rw [re_equivRealProdCLM_symm]; exact hp.1)
  refine ((contDiffAt_stripMap (n := 0) ?_).continuousAt.comp
    Complex.equivRealProdCLM.symm.continuous.continuousAt).continuousWithinAt
  exact HeegaardFloer.exp_pi_I_mul_add_I_ne_zero (by rw [re_equivRealProdCLM_symm]; exact hp.1.1)
    (by rw [re_equivRealProdCLM_symm]; exact hp.1.2)

section Whitney

variable {Tα Tβ : Set X} {x y : X}

/-- The line `s = 0` of the strip is sent into the second subset. -/
theorem stripForm_mem_of_zero (hu : HeegaardFloer.IsWhitneyDisk Tα Tβ x y u) (t : ℝ) :
    stripForm u (0, t) ∈ Tβ := by
  have hre : (Complex.equivRealProdCLM.symm (0, t)).re = 0 := re_equivRealProdCLM_symm _
  rw [stripForm_eq, diskExtension_apply (stripMap_mem_closedBall (by rw [hre]; simp))]
  exact hu.2.2.2 _ (HeegaardFloer.norm_stripMap_of_re_eq_zero hre)
    (HeegaardFloer.re_stripMap_neg_of_re_eq_zero hre).le

/-- The line `s = 1` of the strip is sent into the first subset. -/
theorem stripForm_mem_of_one (hu : HeegaardFloer.IsWhitneyDisk Tα Tβ x y u) (t : ℝ) :
    stripForm u (1, t) ∈ Tα := by
  have hre : (Complex.equivRealProdCLM.symm (1, t)).re = 1 := re_equivRealProdCLM_symm _
  rw [stripForm_eq, diskExtension_apply (stripMap_mem_closedBall (by rw [hre]; simp))]
  exact hu.2.2.1 _ (HeegaardFloer.norm_stripMap_of_re_eq_one hre)
    (HeegaardFloer.re_stripMap_pos_of_re_eq_one hre).le

/-- The end `t → +∞` of the strip lies near `y`, uniformly in `s`. -/
theorem exists_mapsTo_halfStrip_top (hu : HeegaardFloer.IsWhitneyDisk Tα Tβ x y u) {W : Set X}
    (hW : W ∈ 𝓝 y) : ∃ R : ℝ, MapsTo (stripForm u) (halfStrip R) W := by
  have hI : I ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  have hc : ContinuousWithinAt (diskExtension u) (Metric.closedBall 0 1) I :=
    continuousOn_diskExtension I hI
  have hval : diskExtension u I = y := (diskExtension_apply hI).trans (hu.2.1 _ rfl)
  have hpre : diskExtension u ⁻¹' W ∈ 𝓝[Metric.closedBall 0 1] I := hc (hval.symm ▸ hW)
  obtain ⟨W', hW', hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hpre
  obtain ⟨R, hR⟩ := exists_forall_stripMap_mem_top hW'
  refine ⟨R, fun p hp => ?_⟩
  have hre : (Complex.equivRealProdCLM.symm p).re ∈ Icc (0 : ℝ) 1 := by
    rw [re_equivRealProdCLM_symm]; exact hp.1
  rw [stripForm_eq]
  exact hsub ⟨hR _ hre (by rw [im_equivRealProdCLM_symm]; exact hp.2),
    stripMap_mem_closedBall hre⟩

/-- The end `t → -∞` of the strip lies near `x`, uniformly in `s`. -/
theorem exists_mapsTo_halfStrip_bot (hu : HeegaardFloer.IsWhitneyDisk Tα Tβ x y u) {W : Set X}
    (hW : W ∈ 𝓝 x) : ∃ R : ℝ, MapsTo (fun p => stripForm u (p.1, -p.2)) (halfStrip R) W := by
  have hI : -I ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  have hc : ContinuousWithinAt (diskExtension u) (Metric.closedBall 0 1) (-I) :=
    continuousOn_diskExtension (-I) hI
  have hval : diskExtension u (-I) = x := (diskExtension_apply hI).trans (hu.1 _ rfl)
  have hpre : diskExtension u ⁻¹' W ∈ 𝓝[Metric.closedBall 0 1] (-I) := hc (hval.symm ▸ hW)
  obtain ⟨W', hW', hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hpre
  obtain ⟨R, hR⟩ := exists_forall_stripMap_mem_bot hW'
  refine ⟨R, fun p hp => ?_⟩
  have hre : (Complex.equivRealProdCLM.symm (p.1, -p.2)).re ∈ Icc (0 : ℝ) 1 := by
    rw [re_equivRealProdCLM_symm]; exact hp.1
  simp only [stripForm_eq]
  exact hsub ⟨hR _ hre (by rw [im_equivRealProdCLM_symm, neg_neg]; exact hp.2),
    stripMap_mem_closedBall hre⟩

end Whitney

/-! ### Smoothness and the equation -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {M : ModelWithCorners ℝ E H} [ChartedSpace H X]

/-- A disc that is smooth inside is smooth on the open strip. -/
theorem contMDiffOn_stripForm
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) M ∞ (diskExtension u) (Metric.ball 0 1)) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) M ∞ (stripForm u) (Ioo (0 : ℝ) 1 ×ˢ univ) := by
  rw [show stripForm u = diskExtension u ∘ stripMap ∘ Complex.equivRealProdCLM.symm from
    funext (stripForm_eq u)]
  refine hu.comp (fun p hp => ?_) fun p hp =>
    stripMap_mem_ball (by rw [re_equivRealProdCLM_symm]; exact hp.1)
  refine (ContDiffAt.contDiffWithinAt ?_).contMDiffWithinAt
  refine (contDiffAt_stripMap ?_).comp p Complex.equivRealProdCLM.symm.contDiff.contDiffAt
  exact HeegaardFloer.exp_pi_I_mul_add_I_ne_zero (by rw [re_equivRealProdCLM_symm]; exact hp.1.1.le)
    (by rw [re_equivRealProdCLM_symm]; exact hp.1.2.le)

/-- **The equation on the strip.**  The strip form `f` of a holomorphic disc satisfies
`∂f/∂s + J s ∂f/∂t = 0` on the open strip. -/
theorem mfderiv_stripForm_equation
    {J : ℝ → ∀ q : X, TangentSpace M q →L[ℝ] TangentSpace M q}
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (q : X) (v : TangentSpace M q), J s q (J s q v) = -v)
    (hu : HeegaardFloer.IsHolomorphicDisk M J u) {p : ℝ × ℝ} (hp : p.1 ∈ Ioo (0 : ℝ) 1) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) M (stripForm u) p (1, 0) +
      J p.1 (stripForm u p) (mfderiv 𝓘(ℝ, ℝ × ℝ) M (stripForm u) p (0, 1)) = 0 := by
  set w : ℂ := Complex.equivRealProdCLM.symm p with hw
  have hre : w.re = p.1 := re_equivRealProdCLM_symm p
  have hwI : w.re ∈ Ioo (0 : ℝ) 1 := hre.symm ▸ hp
  have hE := HeegaardFloer.exp_pi_I_mul_add_I_ne_zero hwI.1.le hwI.2.le
  have hz : stripMap w ∈ Metric.ball (0 : ℂ) 1 := stripMap_mem_ball hwI
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) M (diskExtension u) (stripMap w) :=
    (hu.1.contMDiffAt (Metric.isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)
  have heq := hu.2 _ hz
  rw [stripCoordinate_stripMap hwI, hre] at heq
  have hIcc : p.1 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hp
  set h : ℂ → X := diskExtension u ∘ stripMap with hh
  have hhd : MDifferentiableAt 𝓘(ℝ, ℂ) M h w :=
    hd.comp w ((contDiffAt_stripMap (n := 1) hE).differentiableAt one_ne_zero).mdifferentiableAt
  have hL : mfderiv 𝓘(ℝ, ℂ) M h w Complex.I =
      J p.1 (diskExtension u (stripMap w)) (mfderiv 𝓘(ℝ, ℂ) M h w (1 : ℂ)) :=
    HeegaardFloer.mfderiv_comp_I_eq (hJ p.1 hIcc _) hd (HeegaardFloer.hasDerivAt_stripMap hE) heq
  have hder : ∀ v : ℝ × ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ) M (stripForm u) p v =
      mfderiv 𝓘(ℝ, ℂ) M h w (Complex.equivRealProdCLM.symm v) := by
    intro v
    have hfun : stripForm u = h ∘ Complex.equivRealProdCLM.symm :=
      funext fun q => by simp [hh, stripForm_eq]
    rw [hfun, mfderiv_comp p hhd Complex.equivRealProdCLM.symm.differentiableAt.mdifferentiableAt,
      mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv]
    rfl
  have h10 : Complex.equivRealProdCLM.symm ((1 : ℝ), (0 : ℝ)) = (1 : ℂ) := by
    simp [Complex.equivRealProdCLM_symm_apply]
  have h01 : Complex.equivRealProdCLM.symm ((0 : ℝ), (1 : ℝ)) = Complex.I := by
    simp [Complex.equivRealProdCLM_symm_apply]
  rw [hder, hder, h10, h01, hL, stripForm_eq, ← hw]
  exact (congrArg₂ (· + ·) rfl (hJ p.1 hIcc _ _)).trans (add_neg_cancel _)

/-- A map into a vector space in which the endomorphism `B` reads as `A` carries the equation
`∂f/∂s + B ∂f/∂t = 0` at a point to the same equation for `A`. -/
theorem fderiv_comp_equation {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → X} {p : ℝ × ℝ} (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) M f p) {φ : X → F}
    (hφ : MDifferentiableAt M 𝓘(ℝ, F) φ (f p)) {B : TangentSpace M (f p) →L[ℝ] TangentSpace M (f p)}
    {A : F →L[ℝ] F}
    (hA : ∀ v, mfderiv M 𝓘(ℝ, F) φ (f p) (B v) = A (mfderiv M 𝓘(ℝ, F) φ (f p) v))
    (heq : mfderiv 𝓘(ℝ, ℝ × ℝ) M f p (1, 0) + B (mfderiv 𝓘(ℝ, ℝ × ℝ) M f p (0, 1)) = 0) :
    fderiv ℝ (φ ∘ f) p (1, 0) + A (fderiv ℝ (φ ∘ f) p (0, 1)) = 0 := by
  rw [← mfderiv_eq_fderiv, mfderiv_comp p hφ hf]
  have h := congrArg (mfderiv M 𝓘(ℝ, F) φ (f p)) heq
  rw [map_add, map_zero, hA] at h
  exact h

/-- **The equation in coordinates.** Let `φ` be a smooth map of an open set `W` of the manifold
into a vector space in which the structures `J s` read as `A s`.  Where the strip form `f` of a
holomorphic disc lies in `W`, the map `g = φ ∘ f` satisfies `∂g/∂s + A (s, g) ∂g/∂t = 0`. -/
theorem stripForm_equation [IsManifold M ∞ X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {J : ℝ → ∀ q : X, TangentSpace M q →L[ℝ] TangentSpace M q}
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (q : X) (v : TangentSpace M q), J s q (J s q v) = -v)
    (hu : HeegaardFloer.IsHolomorphicDisk M J u) {φ : X → F} {W : Set X} (hW : IsOpen W)
    (hφ : ContMDiffOn M 𝓘(ℝ, F) ∞ φ W) {A : ℝ → F → F →L[ℝ] F}
    (hA : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ q ∈ W, ∀ v : TangentSpace M q,
      mfderiv M 𝓘(ℝ, F) φ q (J s q v) = A s (φ q) (mfderiv M 𝓘(ℝ, F) φ q v))
    {p : ℝ × ℝ} (hp : p.1 ∈ Ioo (0 : ℝ) 1) (hpW : stripForm u p ∈ W) :
    fderiv ℝ (φ ∘ stripForm u) p (1, 0) +
      A p.1 (φ (stripForm u p)) (fderiv ℝ (φ ∘ stripForm u) p (0, 1)) = 0 :=
  fderiv_comp_equation
    (((contMDiffOn_stripForm hu.1).contMDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hp, trivial⟩)).mdifferentiableAt (by simp))
    ((hφ.contMDiffAt (hW.mem_nhds hpW)).mdifferentiableAt (by simp)) (hA p.1 hp _ hpW)
    (mfderiv_stripForm_equation hJ hu hp)

/-- **From the strip to the disc.** A map of the disc whose strip form is smooth up to the two
edges is smooth up to the boundary away from `±i`. -/
theorem isSmoothUpToBoundary_of_stripForm [IsManifold M ∞ X]
    (h : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) M ∞ (stripForm u) (Icc (0 : ℝ) 1 ×ˢ univ)) :
    IsSmoothUpToBoundary M u := by
  intro z hz
  have key : ∀ g : ℂ → ℂ, ContDiffAt ℝ ∞ g z →
      (∀ z' ∈ Metric.closedBall (0 : ℂ) 1 \ {I, -I},
        (g z').re ∈ Icc (0 : ℝ) 1 ∧ stripMap (g z') = z') →
      ContMDiffWithinAt 𝓘(ℝ, ℂ) M ∞ (diskExtension u) (Metric.closedBall 0 1 \ {I, -I}) z := by
    intro g hg hg'
    have hgp : ContMDiffWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ (Complex.equivRealProdCLM ∘ g)
        (Metric.closedBall 0 1 \ {I, -I}) z :=
      (Complex.equivRealProdCLM.contDiff.contDiffAt.comp z hg).contDiffWithinAt.contMDiffWithinAt
    have hmaps : MapsTo (Complex.equivRealProdCLM ∘ g) (Metric.closedBall 0 1 \ {I, -I})
        (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := fun z' hz' => ⟨by simpa using (hg' z' hz').1, trivial⟩
    refine ((h _ (hmaps hz)).comp z hgp hmaps).congr (fun z' hz' => ?_) ?_
    · show diskExtension u z' = stripForm u (Complex.equivRealProdCLM (g z'))
      rw [stripForm_eq, ContinuousLinearEquiv.symm_apply_apply, (hg' z' hz').2]
    · show diskExtension u z = stripForm u (Complex.equivRealProdCLM (g z))
      rw [stripForm_eq, ContinuousLinearEquiv.symm_apply_apply, (hg' z hz).2]
  have hne : ∀ {z' : ℂ}, z' ∈ Metric.closedBall (0 : ℂ) 1 \ {I, -I} → z' ≠ I ∧ z' ≠ -I := by
    intro z' hz'
    simpa [not_or] using hz'.2
  rcases mem_slitPlane_or_neg (hne hz).1 (hne hz).2 with hs | hs
  · exact key stripInv (contDiffAt_stripInv (hne hz).2 hs) fun z' hz' =>
      ⟨re_stripInv_mem hz'.1, stripMap_stripInv (hne hz').1 (hne hz').2⟩
  · refine key (fun z' => 1 - stripInv (-z')) ?_ fun z' hz' => ⟨?_, ?_⟩
    · exact contDiffAt_const.sub ((contDiffAt_stripInv
        (fun h => (hne hz).1 (neg_inj.1 h)) hs).comp z contDiffAt_id.neg)
    · have h' := re_stripInv_mem (z := -z') (by simpa using hz'.1)
      simp only [sub_re, one_re, mem_Icc]
      exact ⟨by linarith [h'.2], by linarith [h'.1]⟩
    · exact stripMap_one_sub_stripInv_neg hz'.1 (hne hz').1 (hne hz').2

end StripDisc

end FloerAnalysis
