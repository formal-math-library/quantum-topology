/-
The four points of a pencil in the quarters of a straightening chart at a crossing.
-/
import Canon.Lemmas.FloerAnalysis.TRI.CornerFunction
import Canon.Lemmas.FloerAnalysis.CLS.Straightening
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The sides of the axes of a straightening chart

Let `Ψ` straighten the surface near `p`, with derivative of its inverse `L` at `0`, read in the
chart at `p`.  For `κ` a small multiple of the sum of the unit vectors of `L 1` and `L i` the
points `pencilPoint p (i^j κ)` lie in the quarters of `Ψ`, in counterclockwise order, a set that
is the real axis of `Ψ` near `p` has the side `-1` and one that is the imaginary axis the side `1`.

## Main result

* `FloerAnalysis.exists_corner_data`: such `κ` and a radius exist.
-/

noncomputable section

namespace FloerAnalysis

open HeegaardFloer HeegaardFloer.DivisorLift Complex Metric Set Filter
open scoped Topology ComplexConjugate ContDiff

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- A square whose angle against `e²` has a strict sign keeps it along a curve through `0` with
that velocity. -/
theorem eventually_side {γ : ℝ → ℂ} {v e : ℂ} {ν : ℝ} (hγ : HasDerivAt γ v 0) (h0 : γ 0 = 0)
    (h : 0 < ν * (v ^ 2 * conj (e ^ 2)).im) :
    ∀ᶠ t in 𝓝 (0 : ℝ), t ≠ 0 → 0 < ν * (γ t ^ 2 * conj (e ^ 2)).im := by
  have hc : Tendsto (fun t => ν * ((slope γ 0 t) ^ 2 * conj (e ^ 2)).im) (𝓝[≠] 0)
      (𝓝 (ν * (v ^ 2 * conj (e ^ 2)).im)) :=
    ((continuous_im.tendsto _).comp
      ((hγ.tendsto_slope.pow 2).mul_const _)).const_mul ν
  refine (eventually_nhdsWithin_iff.1 (hc.eventually (eventually_gt_nhds h))).mono fun t ht hne => ?_
  have hval : γ t = (t : ℂ) * slope γ 0 t := by
    rw [slope_def_module, h0, sub_zero, sub_zero, Complex.real_smul, ← mul_assoc, ofReal_inv,
      mul_inv_cancel₀ (ofReal_ne_zero.2 hne), one_mul]
  rw [hval, mul_pow, mul_assoc, ← ofReal_pow, im_ofReal_mul]
  have := mul_pos (pow_two_pos_of_ne_zero hne) (ht hne)
  linarith

/-- The sum of the unit vectors of a positive frame bisects it: its square separates their
squares, and its quarter turn is a positive multiple of their difference. -/
theorem exists_bisector {a b : ℂ} (hpos : 0 < (conj a * b).im) :
    ∃ (k : ℝ) (e : ℂ), 0 < k ∧ e ≠ 0 ∧ e = (‖a‖⁻¹ : ℝ) • a + (‖b‖⁻¹ : ℝ) • b ∧
      I * e = k • ((‖b‖⁻¹ : ℝ) • b - (‖a‖⁻¹ : ℝ) • a) ∧
      (a ^ 2 * conj (e ^ 2)).im < 0 ∧ 0 < (b ^ 2 * conj (e ^ 2)).im := by
  have ha0 : a ≠ 0 := fun e => by simp [e] at hpos
  have hb0 : b ≠ 0 := fun e => by simp [e] at hpos
  set A := a * ((‖a‖⁻¹ : ℝ) : ℂ) with hA
  set B := b * ((‖b‖⁻¹ : ℝ) : ℂ) with hB
  have hnA : normSq A = 1 := by
    rw [hA, map_mul, normSq_ofReal, normSq_eq_norm_sq]
    field_simp [norm_ne_zero_iff.2 ha0]
  have hnB : normSq B = 1 := by
    rw [hB, map_mul, normSq_ofReal, normSq_eq_norm_sq]
    field_simp [norm_ne_zero_iff.2 hb0]
  set z := conj A * B with hz
  have hzS : 0 < z.im := by
    have : z = ((‖a‖⁻¹ * ‖b‖⁻¹ : ℝ) : ℂ) * (conj a * b) := by
      rw [hz, hA, hB, map_mul, conj_ofReal]
      push_cast
      ring
    rw [this, im_ofReal_mul]
    positivity
  have hzn : normSq z = 1 := by rw [hz, map_mul, normSq_conj, hnA, hnB, one_mul]
  rw [normSq_apply] at hzn
  have hzC : 0 < 1 + z.re := by nlinarith
  have hBz : B = A * z := by
    rw [hz, ← mul_assoc, Complex.mul_conj, hnA, ofReal_one, one_mul]
  set e := A + B with he
  have hIe : I * e = (((1 + z.re) / z.im : ℝ) : ℂ) * (B - A) := by
    rw [he, hBz, show I * (A + A * z) = A * (I * (1 + z)) by ring,
      show A * z - A = A * (z - 1) by ring,
      show (((1 + z.re) / z.im : ℝ) : ℂ) * (A * (z - 1)) =
        A * ((((1 + z.re) / z.im : ℝ) : ℂ) * (z - 1)) by ring]
    refine congrArg (A * ·) (Complex.ext ?_ ?_)
    · simp only [mul_re, I_re, I_im, add_re, add_im, one_re, one_im, ofReal_re, ofReal_im, sub_re]
      field_simp
      linarith
    · simp only [mul_im, I_re, I_im, add_re, add_im, one_re, one_im, ofReal_re, ofReal_im,
        sub_re, sub_im]
      field_simp
      ring
  have he0 : e ≠ 0 := by
    rw [he, hBz, show A + A * z = A * (1 + z) by ring]
    refine mul_ne_zero (fun e => by simp [e] at hnA) fun e => ?_
    have := congrArg Complex.im e
    simp at this
    linarith
  -- the sides of the velocities
  have hsA : (a ^ 2 * conj (e ^ 2)).im < 0 := by
    have : a ^ 2 * conj (e ^ 2) = ((‖a‖ ^ 2 : ℝ) : ℂ) * conj ((1 + z) ^ 2) := by
      have h1 : a = ((‖a‖ : ℝ) : ℂ) * A := by
        rw [hA]
        push_cast
        field_simp [ofReal_ne_zero.2 (norm_ne_zero_iff.2 ha0)]
      have h2 : A * conj A = 1 := by rw [Complex.mul_conj, hnA, ofReal_one]
      rw [he, hBz, show A + A * z = A * (1 + z) by ring, mul_pow, map_mul, map_pow]
      conv_lhs => rw [h1]
      push_cast
      linear_combination ((‖a‖ : ℂ) ^ 2 * conj ((1 + z) ^ 2) * (A * conj A + 1)) * h2
    rw [this, im_ofReal_mul, conj_im, sq (1 + z), mul_im]
    simp only [add_re, add_im, one_re, one_im, zero_add]
    nlinarith [mul_pos hzC hzS, pow_pos (norm_pos_iff.2 ha0) 2]
  have hsB : 0 < (b ^ 2 * conj (e ^ 2)).im := by
    have : b ^ 2 * conj (e ^ 2) = ((‖b‖ ^ 2 : ℝ) : ℂ) * (z * conj (1 + z)) ^ 2 := by
      have h1 : b = ((‖b‖ : ℝ) : ℂ) * (A * z) := by
        rw [← hBz, hB]
        push_cast
        field_simp [ofReal_ne_zero.2 (norm_ne_zero_iff.2 hb0)]
      have h2 : A * conj A = 1 := by rw [Complex.mul_conj, hnA, ofReal_one]
      rw [he, hBz, show A + A * z = A * (1 + z) by ring, mul_pow, map_mul, map_pow, map_pow]
      conv_lhs => rw [h1]
      push_cast
      linear_combination ((‖b‖ : ℂ) ^ 2 * z ^ 2 * (conj (1 + z)) ^ 2 * (A * conj A + 1)) * h2
    have h3 : z * conj (1 + z) = z + 1 := by
      rw [map_add, map_one, mul_add, mul_one, Complex.mul_conj, normSq_apply, hzn, ofReal_one]
    rw [this, h3, im_ofReal_mul, sq (z + 1), mul_im]
    simp only [add_re, add_im, one_re, one_im, add_zero]
    nlinarith [mul_pos hzC hzS, pow_pos (norm_pos_iff.2 hb0) 2]
  refine ⟨(1 + z.re) / z.im, e, div_pos hzC hzS, he0, ?_, ?_, hsA, hsB⟩
  · rw [he, hA, hB, Complex.real_smul, Complex.real_smul, mul_comm a, mul_comm b]
  · rw [hIe, hA, hB, Complex.real_smul, Complex.real_smul, Complex.real_smul, mul_comm a,
      mul_comm b]

/-- A set on an axis of a chart near `p` has the side of that axis. -/
theorem hasCornerSide_of_axis {p : S} {κ e c : ℂ} {ρ δ η : ℝ} (hκ : κ = (ρ : ℂ) * e) (hρ : 0 < ρ)
    {ν : ℤ} (hν : ν = 1 ∨ ν = -1) {Ψ : OpenPartialHomeomorph S ℂ} {g : ℂ → ℂ}
    (hg : ∀ s, s ∈ Ψ.source → chartAt ℂ p s - chartAt ℂ p p = g (Ψ s) - c)
    (hnear : ∀ s, IsNear p δ s → s ∈ Ψ.source ∧ ‖Ψ s‖ < η) (hself : Ψ p = 0)
    (hmem : p ∈ Ψ.source) {t : ℂ → ℝ} {v : ℂ}
    (hrep : ∀ w : ℂ, t w = 0 → ∃ r : ℝ, (r : ℂ) * v = w ∧ |r| = ‖w‖)
    (hsd : ∀ r : ℝ, |r| < η → r ≠ 0 →
      0 < (ν : ℝ) * ((g ((r : ℂ) * v) - c) ^ 2 * conj (e ^ 2)).im)
    {C : Set S} (hC : ∀ s ∈ C, s ∈ Ψ.source → t (Ψ s) = 0) : HasCornerSide p κ δ C ν := by
  refine ⟨Or.inr hν, fun s hs hn => ⟨by rcases hν with rfl | rfl <;> decide, fun hne => ?_⟩⟩
  obtain ⟨hsrc, hlt⟩ := hnear s hn
  obtain ⟨r, hr, hrn⟩ := hrep _ (hC s hs hsrc)
  have hr0 : r ≠ 0 := fun h0 => hne (Ψ.injOn hsrc hmem (by
    rw [← hr, h0, ofReal_zero, zero_mul, hself]))
  have := hsd r (hrn ▸ hlt) hr0
  rw [hr, ← hg s hsrc] at this
  rw [sqCoord, show conj (κ ^ 2) = ((ρ ^ 2 : ℝ) : ℂ) * conj (e ^ 2) by
    rw [hκ, mul_pow, map_mul, map_pow, conj_ofReal]; push_cast; rfl, mul_left_comm,
    im_ofReal_mul, mul_left_comm]
  exact mul_pos (pow_pos hρ 2) this

/-- A straightening chart at `p` gives a radius and a direction whose pencil points lie in its
four quarters and for which its axes have the sides `-1` and `1`. -/
theorem exists_corner_data {p : S} {n : ℕ∞} (hn : n ≠ 0) {Ψ : OpenPartialHomeomorph S ℂ}
    (hΨ : IsStraightening n p Ψ) :
    ∃ (κ : ℂ) (δ : ℝ), κ ≠ 0 ∧ 0 < δ ∧ δ ≤ radius p ∧ ‖κ‖ * radius p < δ ∧
      (∀ s, IsNear p δ s → s ∈ Ψ.source) ∧
      (∀ C : Set S, (∀ s ∈ C, s ∈ Ψ.source → (Ψ s).im = 0) → HasCornerSide p κ δ C (-1)) ∧
      (∀ C : Set S, (∀ s ∈ C, s ∈ Ψ.source → (Ψ s).re = 0) → HasCornerSide p κ δ C 1) ∧
      (∀ C : Set S, Disjoint C Ψ.source → HasCornerSide p κ δ C 0) ∧
      (pencilPoint p κ ∈ Ψ.source ∧ 0 < (Ψ (pencilPoint p κ)).re ∧
        0 < (Ψ (pencilPoint p κ)).im) ∧
      (pencilPoint p (I * κ) ∈ Ψ.source ∧ (Ψ (pencilPoint p (I * κ))).re < 0 ∧
        0 < (Ψ (pencilPoint p (I * κ))).im) ∧
      (pencilPoint p (-κ) ∈ Ψ.source ∧ (Ψ (pencilPoint p (-κ))).re < 0 ∧
        (Ψ (pencilPoint p (-κ))).im < 0) ∧
      (pencilPoint p (-(I * κ)) ∈ Ψ.source ∧ 0 < (Ψ (pencilPoint p (-(I * κ)))).re ∧
        (Ψ (pencilPoint p (-(I * κ)))).im < 0) := by
  have hn' : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast hn
  set φ := chartAt ℂ p with hφ
  set c := φ p with hcdef
  have h0t : (0 : ℂ) ∈ Ψ.target := hΨ.target_eq ▸ mem_ball_self one_pos
  have hsym0 : Ψ.symm 0 = p := by rw [← hΨ.map_self, Ψ.left_inv hΨ.mem_source]
  -- the change of coordinates and its inverse at the point
  set g : ℂ → ℂ := fun w => φ (Ψ.symm w) with hg
  set h : ℂ → ℂ := fun x => Ψ (φ.symm (c + x)) with hh
  set L := fderiv ℝ g 0 with hL
  have hgd : HasFDerivAt g L 0 := ((hΨ.contDiffOn.contDiffAt
    (isOpen_ball.mem_nhds (mem_ball_self one_pos))).differentiableAt hn').hasFDerivAt
  have hOopen : IsOpen (φ '' Ψ.source) :=
    φ.isOpen_image_of_subset_source Ψ.open_source hΨ.source_subset
  have hOmem : φ '' Ψ.source ∈ 𝓝 c := hOopen.mem_nhds ⟨p, hΨ.mem_source, rfl⟩
  have hφp : φ.symm c = p := φ.left_inv (mem_chart_source ℂ p)
  set D := fderiv ℝ (fun x => Ψ (φ.symm x)) c with hD
  have hΨd : HasFDerivAt (fun x => Ψ (φ.symm x)) D c :=
    ((hΨ.contDiffOn_symm.contDiffAt hOmem).differentiableAt hn').hasFDerivAt
  have hhd : HasFDerivAt h D 0 := by
    have h1 : HasFDerivAt (fun x : ℂ => c + x) (ContinuousLinearMap.id ℝ ℂ) 0 :=
      (hasFDerivAt_id 0).const_add c
    have h2 : HasFDerivAt (fun x => Ψ (φ.symm x)) D (c + 0) := by rwa [add_zero]
    simpa [Function.comp_def] using h2.comp (0 : ℂ) h1
  have hDL : ∀ v, D (L v) = v := fun v => by
    have h2 : HasFDerivAt (fun w => Ψ (φ.symm (g w))) (D.comp L) 0 := by
      refine HasFDerivAt.comp (g := fun x => Ψ (φ.symm x)) (0 : ℂ) ?_ hgd
      rwa [show g 0 = c by simp [hg, hsym0, hcdef]]
    have hev : (fun w => Ψ (φ.symm (g w))) =ᶠ[𝓝 0] id := by
      filter_upwards [Ψ.open_target.mem_nhds h0t] with w hw
      simp [hg, φ.left_inv (hΨ.source_subset (Ψ.map_target hw)), Ψ.right_inv hw]
    exact DFunLike.congr_fun ((h2.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id 0)) v
  -- the bisector of the two axes
  set a := L 1 with ha
  set b := L I with hb
  have hpos : 0 < (conj a * b).im := by
    have hd := hΨ.det_pos 0 (mem_ball_self one_pos)
    change 0 < L.det at hd
    rwa [show L = reCLM.smulRight a + imCLM.smulRight b by
      ext v
      rw [ha, hb]
      conv_lhs => rw [show v = v.re • (1 : ℂ) + v.im • I from by
        simp [Complex.real_smul, Complex.re_add_im]]
      simp only [map_add, map_smul]
      simp, det_reCLM_smulRight_add] at hd
  obtain ⟨k, e, hk0, he0, he, hIe, hsA, hsB⟩ := exists_bisector hpos
  have ha0 : a ≠ 0 := fun h => by simp [h] at hpos
  have hb0 : b ≠ 0 := fun h => by simp [h] at hpos
  -- the radius
  have hax : ∀ (w v : ℂ), v = L w → HasDerivAt (fun t : ℝ => g ((t : ℂ) * w) - c) v 0 := by
    intro w v hv
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * w) w 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const w
    have h2 : HasFDerivAt g L ((fun t : ℝ => (t : ℂ) * w) 0) := by simpa using hgd
    exact ((h2.comp_hasDerivAt (0 : ℝ) h1).sub_const c).congr_deriv hv.symm
  have hside := (eventually_side (e := e) (ν := -1) (hax 1 a (ha ▸ rfl))
      (by simp [hg, hsym0, hcdef]) (by linarith)).and
    (eventually_side (e := e) (ν := 1) (hax I b (hb ▸ rfl)) (by simp [hg, hsym0, hcdef])
      (by linarith))
  obtain ⟨η, hη, hηs⟩ := Metric.eventually_nhds_iff.1 hside
  have hU : φ '' (Ψ.source ∩ Ψ ⁻¹' ball 0 η) ∈ 𝓝 c :=
    (φ.isOpen_image_of_subset_source (Ψ.isOpen_inter_preimage isOpen_ball)
      (inter_subset_left.trans hΨ.source_subset)).mem_nhds
      ⟨p, ⟨hΨ.mem_source, by simpa [hΨ.map_self] using hη⟩, rfl⟩
  obtain ⟨δ₀, hδ₀, hδU⟩ := Metric.mem_nhds_iff.1 hU
  set δ := min δ₀ (radius p) with hδdef
  have hδ : 0 < δ := lt_min hδ₀ (radius_pos p)
  have hnear : ∀ s, IsNear p δ s → s ∈ Ψ.source ∧ ‖Ψ s‖ < η := by
    intro s hs
    obtain ⟨s', ⟨hs', hη'⟩, he'⟩ := hδU (show φ s ∈ ball c δ₀ by
      rw [mem_ball, dist_eq_norm]
      exact hs.2.trans_le (min_le_left _ _))
    obtain rfl : s' = s := φ.injOn (hΨ.source_subset hs') hs.1 he'
    exact ⟨hs', by simpa using hη'⟩
  -- the four points
  have hquad : ∀ w : ℂ, (D w).re ≠ 0 → (D w).im ≠ 0 → ∀ᶠ τ : ℝ in 𝓝[>] 0,
      c + (τ : ℂ) * w ∈ φ '' Ψ.source ∧ 0 < (h ((τ : ℂ) * w)).re * (D w).re ∧
        0 < (h ((τ : ℂ) * w)).im * (D w).im := by
    intro w hre him
    have hd : HasDerivAt (fun τ : ℝ => h ((τ : ℂ) * w)) (D w) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * w) w 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const w
      have h2 : HasFDerivAt h D ((fun t : ℝ => (t : ℂ) * w) 0) := by simpa using hhd
      exact h2.comp_hasDerivAt (0 : ℝ) h1
    have hlim : Tendsto (slope (fun τ : ℝ => h ((τ : ℂ) * w)) 0) (𝓝[>] 0) (𝓝 (D w)) :=
      hd.tendsto_slope.mono_left (nhdsWithin_mono _ fun x hx => ne_of_gt hx)
    have hmem : ∀ᶠ τ : ℝ in 𝓝[>] 0, c + (τ : ℂ) * w ∈ φ '' Ψ.source :=
      ((continuous_const.add (continuous_ofReal.mul continuous_const)).tendsto' 0 c
        (by simp [hcdef])).mono_left nhdsWithin_le_nhds |>.eventually_mem hOmem
    filter_upwards [hmem,
      (((continuous_re.tendsto _).comp hlim).mul_const (D w).re).eventually
        (eventually_gt_nhds (mul_self_pos.2 hre)),
      (((continuous_im.tendsto _).comp hlim).mul_const (D w).im).eventually
        (eventually_gt_nhds (mul_self_pos.2 him)),
      self_mem_nhdsWithin] with τ hm h1 h2 (hτ : 0 < τ)
    have hh0 : h ((0 : ℝ) * w : ℂ) = 0 := by simp [hh, hφp, hΨ.map_self]
    simp only [Function.comp_apply, slope_def_module, hh0, sub_zero, Complex.real_smul,
      re_ofReal_mul, im_ofReal_mul, mul_assoc] at h1 h2
    exact ⟨hm, pos_of_mul_pos_right h1 (by positivity), pos_of_mul_pos_right h2 (by positivity)⟩
  have hDe : D e = ((‖a‖⁻¹ : ℝ) : ℂ) + ((‖b‖⁻¹ : ℝ) : ℂ) * I := by
    rw [he, map_add, map_smul, map_smul, ha, hb, hDL, hDL, Complex.real_smul, Complex.real_smul,
      mul_one]
  have hDIe : D (I * e) = (k : ℂ) * (((‖b‖⁻¹ : ℝ) : ℂ) * I - ((‖a‖⁻¹ : ℝ) : ℂ)) := by
    rw [hIe, map_smul, map_sub, map_smul, map_smul, ha, hb, hDL, hDL, Complex.real_smul,
      Complex.real_smul, Complex.real_smul, mul_one]
  have hna : 0 < ‖a‖⁻¹ := inv_pos.2 (norm_pos_iff.2 ha0)
  have hnb : 0 < ‖b‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hb0)
  have hre0 : (D e).re = ‖a‖⁻¹ := by simp [hDe]
  have him0 : (D e).im = ‖b‖⁻¹ := by simp [hDe]
  have hre1 : (D (I * e)).re = -(k * ‖a‖⁻¹) := by simp [hDIe]
  have him1 : (D (I * e)).im = k * ‖b‖⁻¹ := by simp [hDIe]
  -- the size
  set cc : ℝ → ℝ := fun ρ => ρ * (radius p / (1 + ρ * ‖e‖)) with hcc
  have hcc0 : Tendsto cc (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : ContinuousAt cc 0 := by
        simp only [hcc]
        exact continuousAt_id.mul (continuousAt_const.div (by fun_prop) (by simp))
      simpa [hcc] using this.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
      exact mul_pos hρ (div_pos (radius_pos p) (by positivity))
  have hsmall : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ ∧ ρ * ‖e‖ * radius p < δ :=
    (show ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ from self_mem_nhdsWithin).and
      ((((continuous_id.mul continuous_const).mul continuous_const).tendsto' 0 0
        (by simp)).mono_left nhdsWithin_le_nhds |>.eventually (eventually_lt_nhds hδ))
  obtain ⟨ρ, ⟨hρ, hρδ⟩, q0, q1, q2, q3⟩ := (hsmall.and
    ((hcc0.eventually (hquad e (by rw [hre0]; exact hna.ne') (by rw [him0]; exact hnb.ne'))).and
    ((hcc0.eventually (hquad (I * e) (by rw [hre1]; exact (neg_lt_zero.2 (mul_pos hk0 hna)).ne)
      (by rw [him1]; exact (mul_pos hk0 hnb).ne'))).and
    ((hcc0.eventually (hquad (-e) (by rw [map_neg, neg_re, hre0]; exact (neg_lt_zero.2 hna).ne)
      (by rw [map_neg, neg_im, him0]; exact (neg_lt_zero.2 hnb).ne))).and
    (hcc0.eventually (hquad (-(I * e))
      (by rw [map_neg, neg_re, hre1, neg_neg]; exact (mul_pos hk0 hna).ne')
      (by rw [map_neg, neg_im, him1]; exact (neg_lt_zero.2 (mul_pos hk0 hnb)).ne))))))).exists
  set κ : ℂ := (ρ : ℂ) * e with hκ
  have hnκ : ‖κ‖ = ρ * ‖e‖ := by rw [hκ, norm_mul, Complex.norm_of_nonneg hρ.le]
  have hcoord : ∀ u : ℂ, ‖u‖ = 1 → pencilCoord p (u * κ) = (cc ρ : ℂ) * (u * e) := fun u hu => by
    rw [pencilCoord, norm_mul, hu, one_mul, hnκ, hκ, hcc]
    push_cast
    ring
  have hpoint : ∀ u : ℂ, ‖u‖ = 1 → c + (cc ρ : ℂ) * (u * e) ∈ φ '' Ψ.source →
      pencilPoint p (u * κ) ∈ Ψ.source ∧
        Ψ (pencilPoint p (u * κ)) = h ((cc ρ : ℂ) * (u * e)) := by
    intro u hu hmem
    obtain ⟨s, hs, hse⟩ := hmem
    have : pencilPoint p (u * κ) = s := by
      rw [pencilPoint, ← hφ, ← hcdef, hcoord u hu, ← hse, φ.left_inv (hΨ.source_subset hs)]
    rw [this]
    exact ⟨hs, by simp [hh, ← hse, φ.left_inv (hΨ.source_subset hs)]⟩
  have hg0 : ∀ s, s ∈ Ψ.source → chartAt ℂ p s - chartAt ℂ p p = g (Ψ s) - c := fun s hs => by
    simp [hg, Ψ.left_inv hs, hcdef, hφ]
  have hsides : ∀ (ν : ℤ) (t : ℂ → ℝ) (v : ℂ),
      (∀ w : ℂ, t w = 0 → ∃ r : ℝ, (r : ℂ) * v = w ∧ |r| = ‖w‖) →
      (∀ r : ℝ, |r| < η → r ≠ 0 → 0 < (ν : ℝ) * ((g ((r : ℂ) * v) - c) ^ 2 * conj (e ^ 2)).im) →
      (ν = 1 ∨ ν = -1) → ∀ C : Set S, (∀ s ∈ C, s ∈ Ψ.source → t (Ψ s) = 0) →
        HasCornerSide p κ δ C ν := fun ν t v hrep hsd hν C hC =>
    hasCornerSide_of_axis hκ hρ hν hg0 hnear hΨ.map_self hΨ.mem_source hrep hsd hC
  refine ⟨κ, δ, mul_ne_zero (ofReal_ne_zero.2 hρ.ne') he0, hδ, min_le_right _ _, by rw [hnκ]; exact hρδ,
    fun s hs => (hnear s hs).1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hsides (-1) Complex.im 1 (fun w hw => ⟨w.re, by
      rw [mul_one]; exact Complex.ext (by simp) (by simp [hw]),
      by rw [← abs_re_eq_norm.2 hw]⟩)
      (fun r hr hr0 => by simpa using (hηs (by simpa using hr)).1 hr0) (Or.inr rfl)
  · exact hsides 1 Complex.re I (fun w hw => ⟨w.im, Complex.ext (by simp [hw]) (by simp),
      by rw [← abs_im_eq_norm.2 hw]⟩)
      (fun r hr hr0 => by simpa using (hηs (by simpa using hr)).2 hr0) (Or.inl rfl)
  · exact fun C hC => ⟨Or.inl rfl, fun s hs hn =>
      (Set.disjoint_left.1 hC hs (hnear s hn).1).elim⟩
  · obtain ⟨hm, h1, h2⟩ := q0
    obtain ⟨hs, hv⟩ := hpoint 1 norm_one (by rwa [one_mul])
    rw [one_mul, one_mul] at hv
    rw [one_mul] at hs
    rw [hre0] at h1
    rw [him0] at h2
    rw [hv]
    exact ⟨hs, pos_of_mul_pos_left h1 hna.le, pos_of_mul_pos_left h2 hnb.le⟩
  · obtain ⟨hm, h1, h2⟩ := q1
    obtain ⟨hs, hv⟩ := hpoint I norm_I hm
    rw [hre1] at h1
    rw [him1] at h2
    rw [hv]
    exact ⟨hs, neg_of_mul_pos_left h1 (neg_nonpos.2 (mul_pos hk0 hna).le),
      pos_of_mul_pos_left h2 (mul_pos hk0 hnb).le⟩
  · obtain ⟨hm, h1, h2⟩ := q2
    obtain ⟨hs, hv⟩ := hpoint (-1) (by simp) (by rwa [neg_one_mul])
    rw [neg_one_mul, neg_one_mul] at hv
    rw [neg_one_mul] at hs
    rw [map_neg, neg_re, hre0] at h1
    rw [map_neg, neg_im, him0] at h2
    rw [hv]
    exact ⟨hs, neg_of_mul_pos_left h1 (neg_nonpos.2 hna.le),
      neg_of_mul_pos_left h2 (neg_nonpos.2 hnb.le)⟩
  · obtain ⟨hm, h1, h2⟩ := q3
    obtain ⟨hs, hv⟩ := hpoint (-I) (by simp) (by rwa [neg_mul])
    rw [neg_mul, neg_mul] at hv
    rw [neg_mul] at hs
    rw [map_neg, neg_re, hre1, neg_neg] at h1
    rw [map_neg, neg_im, him1] at h2
    rw [hv]
    exact ⟨hs, pos_of_mul_pos_left h1 (mul_pos hk0 hna).le,
      neg_of_mul_pos_left h2 (neg_nonpos.2 (mul_pos hk0 hnb).le)⟩

end FloerAnalysis
