/-
Two smoothings with the same ends are joined by a cobordism.
-/
import Canon.BarNatan.EmbeddedCob3
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.CurveFunction
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Existence of a cobordism between two smoothings

Let `O` and `O'` be smoothings with the same ends, the zero sets of `g` and `g'`.  Along the unit
circle the two functions have the same simple zeros, so after a change of sign they have the same
sign there.  The zero set of `(1 - χ t) g z + χ t g' z + s t (1 - ‖z‖ ^ 2)` is a cobordism from `O`
to `O'`, if `χ` switches from `0` to `1` while the bump `s` is very high: then the zeros lie close
to the side wall and the function is strictly monotone along the radii; before and after the switch
it is strictly monotone in `t`.

## Main results

* `ComparisonTheorems.WehrliEmbedded.exists_isCobordism`: the cobordism.
* `ComparisonTheorems.WehrliEmbedded.isNeatSurface_of_regular`: the zero set of a function which is
  regular along the boundary of the cylinder too is a smooth surface.
-/

open Set Metric Filter Topology
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded

open BarNatan.CylinderCobordism BarNatan.EmbeddedCob3

/-- Where two functions have the same sign, or vanish with slopes of the same sign, they do so on
an open set. -/
theorem isOpen_setOf_sameSign {u w u' w' : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (u' x) x)
    (hw : ∀ x, HasDerivAt w (w' x) x) (h : ∀ x, u x = 0 → w x = 0) :
    IsOpen {x | 0 < u x * w x ∨ u x = 0 ∧ 0 < u' x * w' x} := by
  refine isOpen_iff_eventually.2 fun x hx => ?_
  rcases hx with hx | ⟨h0, hx⟩
  · filter_upwards [((hu x).continuousAt.mul (hw x).continuousAt).eventually_const_lt hx]
      with y hy using Or.inl hy
  · have h1 := ((hasDerivAt_iff_tendsto_slope.1 (hu x)).mul
      (hasDerivAt_iff_tendsto_slope.1 (hw x))).eventually_const_lt hx
    rw [eventually_nhdsWithin_iff] at h1
    filter_upwards [h1] with y hy
    rcases eq_or_ne y x with rfl | hne
    · exact Or.inr ⟨h0, hx⟩
    · have h2 := hy hne
      rw [slope_def_field, slope_def_field, h0, h x h0, sub_zero, sub_zero, div_mul_div_comm] at h2
      exact Or.inl ((div_pos_iff_of_pos_right (mul_self_pos.2 (sub_ne_zero.2 hne))).1 h2)

/-- Two functions on the line with the same zeros, all of them simple, have the same sign
everywhere or opposite signs everywhere. -/
theorem sameSign_or_oppositeSign {u w u' w' : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (u' x) x)
    (hw : ∀ x, HasDerivAt w (w' x) x) (h : ∀ x, u x = 0 ↔ w x = 0) (hu' : ∀ x, u x = 0 → u' x ≠ 0)
    (hw' : ∀ x, u x = 0 → w' x ≠ 0) :
    (∀ x, 0 < u x * w x ∨ u x = 0 ∧ 0 < u' x * w' x) ∨
      ∀ x, 0 < u x * -w x ∨ u x = 0 ∧ 0 < u' x * -w' x := by
  have h1 := isOpen_setOf_sameSign hu hw fun x => (h x).1
  have h2 := isOpen_setOf_sameSign hu (fun x => (hw x).neg) fun x hx => by simp [(h x).1 hx]
  refine (isPreconnected_univ.subset_or_subset h1 h2 ?_ fun x _ => ?_).imp
    (fun h x => h (mem_univ x)) fun h x => h (mem_univ x)
  · refine disjoint_left.2 fun x hx hx' => ?_
    simp only [Pi.neg_apply, mul_neg, mem_ofPred_eq] at hx hx'
    rcases hx with hx | ⟨h0, hx⟩ <;> rcases hx' with hx' | ⟨h0', hx'⟩
    · linarith
    · simp [h0'] at hx
    · simp [h0] at hx'
    · linarith
  · by_cases h0 : u x = 0
    · rcases (mul_ne_zero (hu' x h0) (hw' x h0)).lt_or_gt with h3 | h3
      · exact Or.inr (Or.inr ⟨h0, by simpa using h3⟩)
      · exact Or.inl (Or.inr ⟨h0, h3⟩)
    · rcases (mul_ne_zero h0 (mt (h x).2 h0)).lt_or_gt with h3 | h3
      · exact Or.inr (Or.inl (by simpa using h3))
      · exact Or.inl (Or.inl h3)

/-- At a point of the unit circle a vector tangent to the circle is a multiple of `i z`. -/
theorem fderiv_I_mul_ne_zero {g : ℂ → ℝ} {z : ℂ} (hz : ‖z‖ = 1)
    (h : ∃ v, IsTangentToDisc z v ∧ fderiv ℝ g z v ≠ 0) : fderiv ℝ g z (Complex.I * z) ≠ 0 := by
  obtain ⟨v, hv, hne⟩ := h
  have h1 : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
  have h2 := hv hz
  have h3 : v = (z.re * v.im - z.im * v.re) • (Complex.I * z) := by
    apply Complex.ext <;> simp
    · linear_combination (-v.re) * h1 + z.re * h2
    · linear_combination (-v.im) * h1 + z.im * h2
  intro h4
  rw [h3, map_smul, h4, smul_zero] at hne
  exact hne rfl

/-- Smoothings with the same ends have functions that agree in sign along the unit circle. -/
theorem exists_functions {B O O' : Set ℂ} (hO : IsSmoothing B O) (hO' : IsSmoothing B O') :
    ∃ g g' : ℂ → ℝ, ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ g' ∧ (∀ z, ‖z‖ ≤ 1 → (z ∈ O ↔ g z = 0)) ∧
      (∀ z, ‖z‖ ≤ 1 → (z ∈ O' ↔ g' z = 0)) ∧ (∀ z ∈ O, fderiv ℝ g z ≠ 0) ∧
      (∀ z ∈ O', fderiv ℝ g' z ≠ 0) ∧ ∀ z, ‖z‖ = 1 → 0 < g z * g' z ∨
        g z = 0 ∧ 0 < fderiv ℝ g z (Complex.I * z) * fderiv ℝ g' z (Complex.I * z) := by
  obtain ⟨g, hg, hgO, hgv⟩ := exists_function hO
  obtain ⟨g', hg', hgO', hgv'⟩ := exists_function hO'
  have hne : ∀ {f : ℂ → ℝ} {z : ℂ}, (∃ v, IsTangentToDisc z v ∧ fderiv ℝ f z v ≠ 0) →
      fderiv ℝ f z ≠ 0 := by
    rintro f z ⟨v, -, hv⟩ h
    exact hv (by rw [h]; rfl)
  have hcirc : ∀ z : ℂ, ‖z‖ = 1 → (g z = 0 ↔ g' z = 0) := fun z hz => by
    have h1 : z ∈ O ↔ z ∈ B := by rw [← hO.2.2.2.2]; simp [hz]
    have h2 : z ∈ O' ↔ z ∈ B := by rw [← hO'.2.2.2.2]; simp [hz]
    rw [← hgO z hz.le, ← hgO' z hz.le, h1, h2]
  set e : ℝ → ℂ := fun x => Complex.exp (x * Complex.I)
  have he : ∀ x, HasDerivAt e (Complex.I * e x) x := fun x => by
    have := ((hasDerivAt_id x).ofReal_comp.mul_const Complex.I).cexp
    simpa [e, mul_comm] using this
  have he1 : ∀ x, ‖e x‖ = 1 := fun x => Complex.norm_exp_ofReal_mul_I x
  have hd : ∀ {f : ℂ → ℝ}, ContDiff ℝ ∞ f → ∀ x, HasDerivAt (fun x => f (e x))
      (fderiv ℝ f (e x) (Complex.I * e x)) x := fun hf x =>
    ((hf.differentiable (by simp) (e x)).hasFDerivAt).comp_hasDerivAt x (he x)
  have hsurj : ∀ z : ℂ, ‖z‖ = 1 → ∃ x, e x = z := fun z hz =>
    ⟨z.arg, by simpa [hz] using Complex.norm_mul_exp_arg_mul_I z⟩
  have hfin : ∀ z, g z = 0 → ‖z‖ = 1 → fderiv ℝ g z (Complex.I * z) ≠ 0 := fun z h hz =>
    fderiv_I_mul_ne_zero hz (hgv z ((hgO z hz.le).2 h))
  have hfin' : ∀ z, g z = 0 → ‖z‖ = 1 → fderiv ℝ g' z (Complex.I * z) ≠ 0 := fun z h hz =>
    fderiv_I_mul_ne_zero hz (hgv' z ((hgO' z hz.le).2 ((hcirc z hz).1 h)))
  rcases sameSign_or_oppositeSign (hd hg) (hd hg') (fun x => hcirc _ (he1 x))
    (fun x hx => hfin _ hx (he1 x)) fun x hx => hfin' _ hx (he1 x) with h | h
  · refine ⟨g, g', hg, hg', hgO, hgO', fun z hz => hne (hgv z hz), fun z hz => hne (hgv' z hz),
      fun z hz => ?_⟩
    obtain ⟨x, rfl⟩ := hsurj z hz
    exact h x
  · refine ⟨g, fun z => -g' z, hg, hg'.neg, hgO, fun z hz => by rw [neg_eq_zero, hgO' z hz],
      fun z hz => hne (hgv z hz), fun z hz => ?_, fun z hz => ?_⟩
    · rw [fderiv_fun_neg, neg_ne_zero]
      exact hne (hgv' z hz)
    · obtain ⟨x, rfl⟩ := hsurj z hz
      rw [fderiv_fun_neg]
      exact h x

/-- The zero set in the solid cylinder of a smooth function which is regular there, along the
boundary too, is a smooth surface. -/
theorem isNeatSurface_of_regular {F : ℂ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (h : ∀ p ∈ solidCylinder, F p = 0 → ∃ V : ℂ × ℝ → ℂ × ℝ, Continuous V ∧
      (∀ᶠ q in 𝓝 p, IsTangentToCylinder q (V q)) ∧ fderiv ℝ F p (V p) ≠ 0) :
    IsNeatSurface {p | p ∈ solidCylinder ∧ F p = 0} := by
  rintro p ⟨hp, h0⟩
  obtain ⟨V, hV, ht, hne⟩ := h p hp h0
  have h1 : ∀ᶠ q in 𝓝 p, fderiv ℝ F q (V q) ≠ 0 :=
    (((hF.continuous_fderiv (by simp)).clm_apply hV).continuousAt).eventually_ne hne
  obtain ⟨U, hU, hUo, hpU⟩ := _root_.eventually_nhds_iff.1 (ht.and h1)
  refine ⟨U, F, hUo, hpU, hF, fun q hq => ⟨V q, hU q hq⟩, ?_⟩
  ext q
  simp only [mem_inter_iff, mem_ofPred_eq]
  tauto

/-- A switch `χ` from `0` to `1` and a bump `s` which is as high as one likes during the switch and
strictly monotone before and after it. -/
theorem exists_switch (M : ℝ) : ∃ χ s : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ s ∧
    (∀ t, χ t ∈ Icc (0 : ℝ) 1) ∧ (∀ t ≤ 1 / 4, χ t = 0 ∧ s t = 0) ∧
    (∀ t, 3 / 4 ≤ t → χ t = 1 ∧ s t = 0) ∧
    ∀ t ∈ Ioo (1 / 4 : ℝ) (3 / 4), M ≤ s t ∨ deriv χ t = 0 ∧ deriv s t ≠ 0 := by
  have hd : ∀ y : ℝ, HasDerivAt expNegInvGlue ((y⁻¹) ^ 2 * expNegInvGlue y) y := fun y => by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 y
  set c : ℝ := expNegInvGlue (1 / 6) * expNegInvGlue (1 / 6)
  have hc : 0 < c := mul_pos (expNegInvGlue.pos_of_pos (by norm_num))
    (expNegInvGlue.pos_of_pos (by norm_num))
  set A : ℝ := max M 1 / c
  have hA : 0 < A := div_pos (lt_max_of_lt_right one_pos) hc
  set χ : ℝ → ℝ := fun t => Real.smoothTransition (6 * t - 5 / 2)
  have hχ0 : ∀ t ≤ 5 / 12, χ t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hχ1 : ∀ t, 7 / 12 ≤ t → χ t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (by linarith)
  refine ⟨χ, fun t => A * (expNegInvGlue (t - 1 / 4) * expNegInvGlue (3 / 4 - t)),
    Real.smoothTransition.contDiff.comp (by fun_prop), ?_,
    fun t => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun t ht => ⟨hχ0 t (by linarith), ?_⟩, fun t ht => ⟨hχ1 t (by linarith), ?_⟩, fun t ht => ?_⟩
  · exact contDiff_const.mul ((expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).mul
      (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)))
  · show A * (expNegInvGlue (t - 1 / 4) * _) = 0
    rw [expNegInvGlue.zero_of_nonpos (x := t - 1 / 4) (by linarith), zero_mul, mul_zero]
  · show A * (_ * expNegInvGlue (3 / 4 - t)) = 0
    rw [expNegInvGlue.zero_of_nonpos (x := 3 / 4 - t) (by linarith), mul_zero, mul_zero]
  · have hs : HasDerivAt (fun t => A * (expNegInvGlue (t - 1 / 4) * expNegInvGlue (3 / 4 - t)))
        (A * (expNegInvGlue (t - 1 / 4) * expNegInvGlue (3 / 4 - t)) *
          (((t - 1 / 4)⁻¹) ^ 2 - ((3 / 4 - t)⁻¹) ^ 2)) t := by
      have h1 := (hd (t - 1 / 4)).comp t ((hasDerivAt_id t).sub_const (1 / 4))
      have h2 := (hd (3 / 4 - t)).comp t ((hasDerivAt_id t).const_sub (3 / 4))
      refine ((h1.mul h2).const_mul A).congr_deriv ?_
      simp only [Function.comp_apply, id]
      ring
    have hpos : 0 < A * (expNegInvGlue (t - 1 / 4) * expNegInvGlue (3 / 4 - t)) :=
      mul_pos hA (mul_pos (expNegInvGlue.pos_of_pos (by linarith [ht.1]))
        (expNegInvGlue.pos_of_pos (by linarith [ht.2])))
    have hne : t ≠ 1 / 2 →
        deriv (fun t => A * (expNegInvGlue (t - 1 / 4) * expNegInvGlue (3 / 4 - t))) t ≠ 0 := by
      intro h
      rw [hs.deriv]
      refine mul_ne_zero hpos.ne' (sub_ne_zero.2 fun h' => h ?_)
      have := (pow_left_inj₀ (inv_pos.2 (by linarith [ht.1])).le
        (inv_pos.2 (by linarith [ht.2])).le two_ne_zero).1 h'
      linarith [inv_inj.1 this]
    rcases lt_or_ge t (5 / 12) with h | h
    · refine Or.inr ⟨?_, hne (by linarith)⟩
      have : χ =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [eventually_lt_nhds h] with y hy using hχ0 y hy.le
      rw [this.deriv_eq, deriv_const]
    rcases lt_or_ge (7 / 12) t with h' | h'
    · refine Or.inr ⟨?_, hne (by linarith)⟩
      have : χ =ᶠ[𝓝 t] fun _ => 1 := by
        filter_upwards [eventually_gt_nhds h'] with y hy using hχ1 y hy.le
      rw [this.deriv_eq, deriv_const]
    · refine Or.inl ?_
      have h1 : c ≤ expNegInvGlue (t - 1 / 4) * expNegInvGlue (3 / 4 - t) :=
        mul_le_mul (expNegInvGlue.monotone (by linarith)) (expNegInvGlue.monotone (by linarith))
          (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)
      calc M ≤ max M 1 := le_max_left _ _
        _ = A * c := by simp only [A]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 hA.le

/-- The derivative of the function that interpolates between `g` and `g'` and is pushed up by a
multiple of `1 - ‖z‖ ^ 2`. -/
theorem fderiv_interpolation {g g' : ℂ → ℝ} {χ s : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hg' : ContDiff ℝ ∞ g') (hχ : ContDiff ℝ ∞ χ) (hs : ContDiff ℝ ∞ s) (p v : ℂ × ℝ) :
    fderiv ℝ (fun p : ℂ × ℝ => g p.1 + χ p.2 * (g' p.1 - g p.1) + s p.2 * (1 - ‖p.1‖ ^ 2)) p v =
      fderiv ℝ g p.1 v.1 + χ p.2 * (fderiv ℝ g' p.1 v.1 - fderiv ℝ g p.1 v.1) -
        2 * s p.2 * inner ℝ p.1 v.1 +
        v.2 * (deriv χ p.2 * (g' p.1 - g p.1) + deriv s p.2 * (1 - ‖p.1‖ ^ 2)) := by
  have h1 : ∀ {f : ℂ → ℝ}, ContDiff ℝ ∞ f → HasFDerivAt (fun p : ℂ × ℝ => f p.1)
      ((fderiv ℝ f p.1).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) p := fun hf =>
    ((hf.differentiable (by simp) p.1).hasFDerivAt).comp p hasFDerivAt_fst
  have h2 : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → HasFDerivAt (fun p : ℂ × ℝ => f p.2)
      (deriv f p.2 • ContinuousLinearMap.snd ℝ ℂ ℝ) p := fun hf =>
    ((hf.differentiable (by simp) p.2).hasDerivAt).comp_hasFDerivAt p hasFDerivAt_snd
  have h3 : HasFDerivAt (fun p : ℂ × ℝ => ‖p.1‖ ^ 2) _ p :=
    ((hasStrictFDerivAt_norm_sq p.1).hasFDerivAt).comp p hasFDerivAt_fst
  refine (DFunLike.congr_fun (((h1 hg).add ((h2 hχ).mul ((h1 hg').sub (h1 hg)))).add
    ((h2 hs).mul (h3.const_sub 1))).fderiv v).trans ?_
  simp
  ring

/-- **Existence.** Smoothings with the same ends are joined by a cobordism which is vertical near
the two discs. -/
theorem exists_isCobordism {B O O' : Set ℂ} (hO : IsSmoothing B O) (hO' : IsSmoothing B O') :
    ∃ C, IsCobordism B O O' C ∧ IsVertical C := by
  obtain ⟨g, g', hg, hg', hgO, hgO', hdg, hdg', hsign⟩ := exists_functions hO hO'
  -- bounds on the disc
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ z : ℂ, ‖z‖ ≤ 1 → |g z| ≤ M ∧ |g' z| ≤ M ∧ |fderiv ℝ g z z| ≤ M ∧
      |fderiv ℝ g' z z| ≤ M := by
    have hb : ∀ f : ℂ → ℝ, Continuous f → ∀ᶠ M in atTop, ∀ z : ℂ, ‖z‖ ≤ 1 → |f z| ≤ M :=
      fun f hf => by
        obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
          hf.continuousOn
        filter_upwards [eventually_ge_atTop M] with M' hM' z hz using
          (hM z (mem_closedBall_zero_iff.2 hz)).trans hM'
    obtain ⟨M, h1, h2, h3, h4⟩ := ((hb g hg.continuous).and ((hb g' hg'.continuous).and
      ((hb _ ((hg.continuous_fderiv (by simp)).clm_apply continuous_id)).and
        (hb _ ((hg'.continuous_fderiv (by simp)).clm_apply continuous_id))))).exists
    exact ⟨M, fun z hz => ⟨h1 z hz, h2 z hz, h3 z hz, h4 z hz⟩⟩
  obtain ⟨χ, s, hχ, hs, hχ1, hlow, hup, hmid⟩ := exists_switch (2 * M + 1)
  set F : ℂ × ℝ → ℝ := fun p => g p.1 + χ p.2 * (g' p.1 - g p.1) + s p.2 * (1 - ‖p.1‖ ^ 2)
  have hF : ContDiff ℝ ∞ F := ((hg.comp contDiff_fst).add ((hχ.comp contDiff_snd).mul
    ((hg'.comp contDiff_fst).sub (hg.comp contDiff_fst)))).add ((hs.comp contDiff_snd).mul
      (contDiff_const.sub ((contDiff_norm_sq ℝ).comp contDiff_fst)))
  have hd := fderiv_interpolation hg hg' hχ hs
  -- convex combinations of two numbers of the same sign
  have hconv : ∀ {a b c : ℝ}, c ∈ Icc (0 : ℝ) 1 → 0 < a * b → a + c * (b - a) ≠ 0 :=
    fun {a b c} hc hab h => by
      have h1 : a * (a + c * (b - a)) = (1 - c) * a ^ 2 + c * (a * b) := by ring
      have ha : 0 < a ^ 2 := by
        have : a ≠ 0 := fun h => by simp [h] at hab
        positivity
      rw [h, mul_zero] at h1
      rcases hc.1.eq_or_lt with h2 | h2
      · rw [← h2] at h1
        linarith
      · nlinarith [mul_pos h2 hab, mul_nonneg (sub_nonneg.2 hc.2) ha.le]
  have hwall : ∀ (z : ℂ) (t : ℝ), ‖z‖ = 1 → (F (z, t) = 0 ↔ z ∈ B) := fun z t hz => by
    have h1 : z ∈ B ↔ g z = 0 := by
      rw [← hgO z hz.le, ← hO.2.2.2.2]
      simp [hz]
    have h2 : g z = 0 → g' z = 0 := fun h => by
      rw [← hgO' z hz.le]
      rw [← h1, ← hO'.2.2.2.2] at h
      exact h.1
    have h3 : F (z, t) = g z + χ t * (g' z - g z) := by simp [F, hz]
    rw [h1, h3]
    refine ⟨fun h => ?_, fun h => by rw [h, h2 h]; ring⟩
    exact (hsign z hz).elim (fun h' => absurd h (hconv (hχ1 t) h')) fun h' => h'.1
  have hbot : ∀ (z : ℂ) (t : ℝ), t ≤ 1 / 4 → F (z, t) = g z := fun z t ht => by
    simp [F, hlow t ht]
  have htop : ∀ (z : ℂ) (t : ℝ), 3 / 4 ≤ t → F (z, t) = g' z := fun z t ht => by
    simp [F, hup t ht]
  refine ⟨{p | p ∈ solidCylinder ∧ F p = 0}, ⟨hO, hO', ?_, fun p hp => hp.1,
    isNeatSurface_of_regular hF fun p hp h0 => ?_, fun z => ?_, fun z => ?_, fun z t hz => ?_⟩, ?_⟩
  · exact ((isCompact_closedBall _ _).prod isCompact_Icc).inter_right
      (isClosed_singleton.preimage hF.continuous)
  · obtain ⟨z, t⟩ := p
    obtain ⟨hz, ht⟩ := mem_solidCylinder.1 hp
    rcases hz.eq_or_lt with hz | hz
    · refine ⟨fun q => (Complex.I * q.1, 0), by fun_prop, Eventually.of_forall fun q =>
        ⟨fun _ => by simp; ring, fun _ => rfl⟩, ?_⟩
      have h1 : g z = 0 := (hgO z hz.le).1 (hO.2.2.2.2.symm ▸ (hwall z t hz).1 h0 : z ∈ O ∩ _).1
      have h2 := (hsign z hz).resolve_left fun h => by simp [h1] at h
      rw [hd]
      simpa [Complex.inner, mul_comm] using hconv (hχ1 t) h2.2
    · have hV : ∀ v : ℂ × ℝ, (0 < t ∧ t < 1 ∨ v.2 = 0) →
          ∀ᶠ q : ℂ × ℝ in 𝓝 (z, t), IsTangentToCylinder q v := fun v hv => by
        have h1 : ∀ᶠ q : ℂ × ℝ in 𝓝 (z, t), ‖q.1‖ < 1 :=
          (continuous_fst.norm.continuousAt (x := (z, t))).eventually_lt_const hz
        have h2 : ∀ᶠ q : ℂ × ℝ in 𝓝 (z, t), 0 < q.2 ∧ q.2 < 1 ∨ v.2 = 0 := by
          rcases hv with hv | hv
          · filter_upwards [(continuous_snd.continuousAt (x := (z, t))).eventually_const_lt hv.1,
              (continuous_snd.continuousAt (x := (z, t))).eventually_lt_const hv.2] with q h h'
              using Or.inl ⟨h, h'⟩
          · exact Eventually.of_forall fun _ => Or.inr hv
        filter_upwards [h1, h2] with q h h'
        exact ⟨fun h1 => absurd h1 h.ne, fun h1 => h'.resolve_left fun h2 =>
          h1.elim (fun h3 => h2.1.ne' h3) fun h3 => h2.2.ne h3⟩
      rcases le_or_gt t (1 / 4) with h1 | h1
      · obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ g z v ≠ 0 := by
          by_contra! h
          exact hdg z ((hgO z hz.le).2 (by rw [← hbot z t h1, h0])) (ContinuousLinearMap.ext h)
        refine ⟨fun _ => (v, 0), continuous_const, hV _ (Or.inr rfl), ?_⟩
        rw [hd]
        simpa [hlow t h1] using hv
      rcases le_or_gt (3 / 4) t with h2 | h2
      · obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ g' z v ≠ 0 := by
          by_contra! h
          exact hdg' z ((hgO' z hz.le).2 (by rw [← htop z t h2, h0])) (ContinuousLinearMap.ext h)
        refine ⟨fun _ => (v, 0), continuous_const, hV _ (Or.inr rfl), ?_⟩
        rw [hd]
        simpa [hup t h2] using hv
      rcases hmid t ⟨h1, h2⟩ with h3 | ⟨h3, h4⟩
      · refine ⟨fun _ => (z, 0), continuous_const, hV _ (Or.inr rfl), fun h => ?_⟩
        rw [hd] at h
        have h5 : g z + χ t * (g' z - g z) + s t * (1 - ‖z‖ ^ 2) = 0 := h0
        obtain ⟨b1, b2, b3, b4⟩ := hM z hz.le
        obtain ⟨c1, c2⟩ := hχ1 t
        simp only [real_inner_self_eq_norm_sq, zero_mul, add_zero] at h
        have c3 : ∀ {a b : ℝ}, |a| ≤ M → |b| ≤ M → |a + χ t * (b - a)| ≤ M := fun {a b} ha hb => by
          rw [abs_le] at ha hb ⊢
          constructor <;> nlinarith
        have c4 := (abs_le.1 (c3 b1 b2)).1
        have c5 := (abs_le.1 (c3 b3 b4)).2
        have c6 := (abs_nonneg _).trans b1
        linarith
      · refine ⟨fun _ => (0, 1), continuous_const, hV _ (Or.inl ⟨by linarith, by linarith⟩), ?_⟩
        rw [hd]
        have h5 : 1 - ‖z‖ ^ 2 ≠ 0 := by
          have := norm_nonneg z
          nlinarith
        simpa [h3] using ⟨h4, h5⟩
  · show (z, (0 : ℝ)) ∈ solidCylinder ∧ F (z, 0) = 0 ↔ _
    rw [mem_solidCylinder, hbot z 0 (by norm_num)]
    refine ⟨fun h => (hgO z h.1.1).2 h.2, fun h => ?_⟩
    have hz := mem_closedBall_zero_iff.1 (hO.2.2.1 h)
    exact ⟨⟨hz, le_rfl, zero_le_one⟩, (hgO z hz).1 h⟩
  · show (z, (1 : ℝ)) ∈ solidCylinder ∧ F (z, 1) = 0 ↔ _
    rw [mem_solidCylinder, htop z 1 (by norm_num)]
    refine ⟨fun h => (hgO' z h.1.1).2 h.2, fun h => ?_⟩
    have hz := mem_closedBall_zero_iff.1 (hO'.2.2.1 h)
    exact ⟨⟨hz, zero_le_one, le_rfl⟩, (hgO' z hz).1 h⟩
  · show (z, t) ∈ solidCylinder ∧ F (z, t) = 0 ↔ _
    rw [mem_solidCylinder, hwall z t hz]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hz.le, h.2⟩, h.1⟩⟩
  · refine ⟨1 / 4, by norm_num, fun z t => ⟨fun h0 h1 => ?_, fun h0 h1 => ?_⟩⟩
    · show (z, t) ∈ solidCylinder ∧ F (z, t) = 0 ↔ (z, (0 : ℝ)) ∈ solidCylinder ∧ F (z, 0) = 0
      rw [mem_solidCylinder, mem_solidCylinder, hbot z t h1.le, hbot z 0 (by norm_num)]
      have : t ≤ 1 := by linarith
      simp [h0, this]
    · show (z, t) ∈ solidCylinder ∧ F (z, t) = 0 ↔ (z, (1 : ℝ)) ∈ solidCylinder ∧ F (z, 1) = 0
      rw [mem_solidCylinder, mem_solidCylinder, htop z t (by linarith), htop z 1 (by norm_num)]
      have : 0 ≤ t := by linarith
      simp [h1, this]

end ComparisonTheorems.WehrliEmbedded
