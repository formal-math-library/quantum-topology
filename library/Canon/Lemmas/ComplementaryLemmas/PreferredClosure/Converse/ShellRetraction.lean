/-
The exterior of a tube retracts to the parts of its boundary torus beside two meridians.
-/
import Canon.Lemmas.GaugeAnalysis.KnotExterior.Sutures
import Canon.Lemmas.GaugeAnalysis.SeifertMap.Collapse
import Mathlib.Topology.TietzeExtension

/-!
# Retractions of the exterior of a tube to the parts of its boundary

A map of the exterior of a knot to the circle that turns once round the meridians is, up to
homotopy, the coordinate along the meridians on the boundary torus.  So the exterior with two
meridional sutures retracts to the annulus on each side of the sutures.

## Main result

* `ComplementaryLemmas.PreferredClosure.exists_retractions_shell`: the retractions.
-/

open Set Topology
open scoped Manifold ContDiff ComplexConjugate Real
open GaugeAnalysis GaugeAnalysis.KnotExterior

noncomputable section

namespace ComplementaryLemmas.PreferredClosure

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ finrank_real_complex_fact'

/-- An angle whose sine has the sign `σ` is determined by its cosine. -/
private theorem exp_mul_arccos {σ t : ℝ} (hσ : σ = 1 ∨ σ = -1) (ht : 0 ≤ σ * Real.sin t) :
    Circle.exp (σ * Real.arccos (Real.cos t)) = Circle.exp t := by
  have h1 : Real.sin (Real.arccos (Real.cos t)) = σ * Real.sin t := by
    rw [Real.sin_arccos, ← Real.sin_sq, ← Real.sqrt_sq ht, mul_pow]
    rcases hσ with rfl | rfl <;> norm_num
  have h2 := Real.cos_arccos (Real.neg_one_le_cos t) (Real.cos_le_one t)
  refine Circle.ext (Complex.ext ?_ ?_)
  · rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re]
    rcases hσ with rfl | rfl <;> simp [h2]
  · rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im]
    rcases hσ with rfl | rfl <;> simp [h1]

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] [T2Space Z] [CompactSpace Z] {K : Knot.Link (𝓡 3) Z 1} {T : Knot.Tube K}

/-- The coordinate along the meridians extends to the exterior. -/
private theorem exists_angle {δ : ℝ} {θ : Z → ℂ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hθ : ContinuousOn θ K.carrierᶜ) (hn : ∀ y ∉ K.carrier, ‖θ y‖ = 1)
    (hT : ∀ t (w : ℂ), ‖w‖ = 1 → θ (T 0 (t, w)) = collapse δ w) :
    ∃ W : C(Shell T, Circle), ∀ x t (w : Circle), Shell.val x = T 0 (t, (w : ℂ)) → W x = w := by
  have hK (x : Shell T) : x.val ∉ K.carrier := fun h => by
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 h
    obtain rfl := Fin.eq_zero i
    have h1 : T 0 (t, 0) ∈ T.exterior := (T.core 0 t).trans ht ▸ (x : ↥T.exterior).2
    exact absurd (T.apply_mem_exterior_iff.1 h1) (by norm_num)
  have hd (x : (𝓡∂ 3).boundary (Shell T)) : ‖discCoord T x.1.val‖ = 1 := by
    obtain ⟨t, w, hw, h⟩ := (levelFn_eq_zero_iff T _).1 ((Shell.mem_boundary_iff _).1 x.2)
    rw [← h, discCoord_apply, hw]
  let f (x : (𝓡∂ 3).boundary (Shell T)) : ℝ :=
    (collapse δ (discCoord T x.1.val) * conj (discCoord T x.1.val)).arg
  have hf : Continuous f := continuous_iff_continuousAt.2 fun x => by
    have h1 : ContinuousAt (fun y : (𝓡∂ 3).boundary (Shell T) => discCoord T y.1.val) x :=
      (contMDiffAt_discCoord T (mem_range_of_boundary x.2)).continuousAt.comp
        (f := fun y : (𝓡∂ 3).boundary (Shell T) => y.1.val)
        (Shell.contMDiff_val.continuous.comp continuous_subtype_val).continuousAt
    exact (Complex.continuousAt_arg (collapse_mul_conj_mem_slitPlane hδ hδ1 (hd x))).comp
      (f := fun y : (𝓡∂ 3).boundary (Shell T) =>
        collapse δ (discCoord T y.1.val) * conj (discCoord T y.1.val))
      (((contDiffAt_collapse hδ hδ1 (hd x)).continuousAt.comp
          (f := fun y : (𝓡∂ 3).boundary (Shell T) => discCoord T y.1.val) h1).mul
        (Complex.continuous_conj.continuousAt.comp
          (f := fun y : (𝓡∂ 3).boundary (Shell T) => discCoord T y.1.val) h1))
  obtain ⟨L, hL⟩ := ContinuousMap.exists_restrict_eq (isClosed_boundary (T := T)) ⟨f, hf⟩
  refine ⟨⟨fun x => ⟨θ x.val, mem_sphere_zero_iff_norm.2 (hn _ (hK x))⟩ * Circle.exp (-L x), ?_⟩,
    fun x t w hx => ?_⟩
  · refine (Continuous.subtype_mk ?_ _).mul (Circle.exp.continuous.comp L.continuous.neg)
    exact hθ.comp_continuous Shell.contMDiff_val.continuous hK
  · have hxB : x ∈ (𝓡∂ 3).boundary (Shell T) :=
      (Shell.mem_boundary_iff _).2 ((levelFn_eq_zero_iff T _).2 ⟨t, w, w.norm_coe, hx.symm⟩)
    have h1 : L x = (collapse δ w * conj (w : ℂ)).arg := by
      rw [show L x = f ⟨x, hxB⟩ from DFunLike.congr_fun hL ⟨x, hxB⟩]
      simp only [f, hx, discCoord_apply]
    have h2 : ‖collapse δ w * conj (w : ℂ)‖ = 1 := by
      rw [norm_mul, norm_collapse hδ hδ1 w.norm_coe, Complex.norm_conj, w.norm_coe, one_mul]
    have h3 := Complex.norm_mul_exp_arg_mul_I (collapse δ w * conj (w : ℂ))
    rw [h2, Complex.ofReal_one, one_mul, ← h1, ← Circle.coe_exp] at h3
    refine Circle.ext ?_
    show θ x.val * (Circle.exp (-L x) : ℂ) = w
    rw [Circle.exp_neg, Circle.coe_inv_eq_conj, h3, hx, hT t w w.norm_coe, map_mul,
      Complex.conj_conj, ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      norm_collapse hδ hδ1 w.norm_coe]
    simp

variable {oZ : Manifold.Orientation (𝓡 3) Z}

/-- The retraction of the exterior to one side of the sutures. -/
private theorem exists_retraction (W : C(Shell T, Circle))
    (hW : ∀ x t (w : Circle), Shell.val x = T 0 (t, (w : ℂ)) → W x = w) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) : ∃ r : C(Shell T, Shell T),
      (∀ x, r x ∈ (𝓡∂ 3).boundary (Shell T) ∧ Real.sin (π / 4) ≤ σ * heightFn (r x)) ∧
        (∀ x ∈ (𝓡∂ 3).boundary (Shell T), Real.sin (π / 4) ≤ σ * heightFn x → r x = x) ∧
          ∀ i z, ∀ s ∈ Icc (-1 : ℝ) 1, r (collar i (z, s)) = collar i (z, σ) := by
  let κ := Real.cos (π / 4)
  have hκ : 0 < κ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hs : 0 < Real.sin (π / 4) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by linarith [Real.pi_pos])
  -- the cosine of the angle along the knot extends to the exterior
  obtain ⟨C, hC⟩ : ∃ C : C(Shell T, ℝ), ∀ x t (w : Circle), Shell.val x = T 0 (t, (w : ℂ)) →
      C x = Real.cos t := by
    obtain ⟨C, hC⟩ := ContinuousMap.exists_restrict_eq (isClosed_boundary (T := T))
      ⟨fun x => sideFn x.1, continuous_iff_continuousAt.2 fun x =>
        Complex.continuous_re.continuousAt.comp ((continuousAt_angle x.2).comp
          (f := fun y : (𝓡∂ 3).boundary (Shell T) => y.1) continuous_subtype_val.continuousAt)⟩
    refine ⟨C, fun x t w hx => ?_⟩
    have hxB : x ∈ (𝓡∂ 3).boundary (Shell T) :=
      (Shell.mem_boundary_iff _).2 ((levelFn_eq_zero_iff T _).2 ⟨t, w, w.norm_coe, hx.symm⟩)
    rw [show C x = sideFn x from DFunLike.congr_fun hC ⟨x, hxB⟩, sideFn, hx, angleCoord_apply,
      Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  let c (x : Shell T) : ℝ := max (-κ) (min κ (C x))
  let r (x : Shell T) : Shell T :=
    (⟨T 0 (σ * Real.arccos (c x), (W x : ℂ)), T.apply_mem_exterior_iff.2 (W x).norm_coe.ge⟩ :
      ↥T.exterior)
  have hr : Continuous r := ((T.contMDiff 0).continuous.comp ((continuous_const.mul
    (Real.continuous_arccos.comp (continuous_const.max (continuous_const.min C.continuous)))).prodMk
      (continuous_subtype_val.comp W.continuous))).subtype_mk _
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hrT {x : Shell T} {t : ℝ} {w : Circle} (hw : W x = w) (hc : c x = Real.cos t)
      (ht : 0 ≤ σ * Real.sin t) : (r x).val = T 0 (t, (w : ℂ)) := by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (exp_mul_arccos hσ ht)
    show T 0 (σ * Real.arccos (c x), (W x : ℂ)) = _
    rw [hw, hc]
    exact T.apply_eq_iff.2 ⟨rfl, rfl, m, by linarith⟩
  have hκs : κ ^ 2 = 1 - Real.sin (π / 4) ^ 2 := Real.cos_sq' _
  refine ⟨⟨r, hr⟩, fun x => ⟨(Shell.mem_boundary_iff _).2 ((levelFn_eq_zero_iff T _).2
    ⟨_, _, (W x).norm_coe, rfl⟩), ?_⟩, fun x hx h => ?_, fun i z s h => ?_⟩
  · have h1 : heightFn (r x) = σ * √(1 - c x ^ 2) := by
      show ((angleCoord T (T 0 (σ * Real.arccos (c x), (W x : ℂ))) : Circle) : ℂ).im = _
      rw [angleCoord_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, ← Real.sin_arccos]
      rcases hσ with rfl | rfl <;> simp
    have h2 : c x ^ 2 ≤ κ ^ 2 :=
      sq_le_sq' (le_max_left _ _) (max_le (by linarith) (min_le_left _ _))
    show _ ≤ σ * heightFn (r x)
    rw [h1, ← mul_assoc, hσσ, one_mul]
    exact Real.le_sqrt_of_sq_le (by linarith)
  · obtain ⟨t, w, hw, hxt⟩ := (levelFn_eq_zero_iff T _).1 ((Shell.mem_boundary_iff _).1 hx)
    have h1 : heightFn x = Real.sin t := by
      rw [heightFn, ← hxt, angleCoord_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    rw [h1] at h
    let w' : Circle := ⟨w, mem_sphere_zero_iff_norm.2 hw⟩
    have h2 : Real.cos t ^ 2 ≤ κ ^ 2 := by
      have : Real.sin (π / 4) ^ 2 ≤ (σ * Real.sin t) ^ 2 := pow_le_pow_left₀ hs.le h 2
      rw [mul_pow, sq σ, hσσ, one_mul] at this
      rw [hκs, Real.cos_sq']
      linarith
    obtain ⟨h3, h4⟩ := abs_le.1 (abs_le_of_sq_le_sq h2 hκ.le)
    refine Subtype.ext ((hrT (w := w') (hW x t w' hxt.symm) ?_ (hs.le.trans h)).trans hxt)
    rw [← hC x t w' hxt.symm] at h3 h4 ⊢
    exact (congrArg _ (min_eq_right h4)).trans (max_eq_right h3)
  · let w : Circle := ⟨discPoint i z, mem_sphere_zero_iff_norm.2 (norm_collarParam i (z, s))⟩
    have h1 : (collar (T := T) i (z, s)).val = T 0 (annulusParam i s, (w : ℂ)) :=
      val_collar i (z, s)
    refine Subtype.ext ((hrT (w := w) (hW _ _ w h1) ?_ ?_).trans (val_collar i (z, σ)).symm)
    · have h2 : κ ≤ Real.cos (Real.arctan s) := by
        show Real.cos (π / 4) ≤ _
        rw [← Real.arctan_one, Real.cos_arctan, Real.cos_arctan]
        exact one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt (by nlinarith [h.1, h.2]))
      have h3 : Real.cos (Real.arctan σ) = κ := by
        rcases hσ with rfl | rfl <;> simp [Real.arctan_one, Real.arctan_neg, κ]
      show max (-κ) (min κ (C _)) = _
      rw [hC _ _ w h1, cos_annulusParam, cos_annulusParam, h3]
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · rw [show sideSign 0 = 1 from rfl, one_mul, one_mul, min_eq_left h2,
          max_eq_right (by linarith)]
      · rw [show sideSign 1 = -1 from rfl, neg_one_mul, neg_one_mul, min_eq_right (by linarith),
          max_eq_left (by linarith)]
    · rw [sin_annulusParam]
      rcases hσ with rfl | rfl <;>
        simp only [Real.arctan_neg, Real.arctan_one, Real.sin_neg, one_mul, neg_mul_neg, hs.le]

/-- **The exterior of a tube retracts to the annulus on each side of two meridians**, and the annuli
between these shrink to their edges: the map to the circle `θ` turns once round the meridians. -/
theorem exists_retractions_shell (hT : T.PreservesOrientation oZ) {δ : ℝ} {θ : Z → ℂ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hθ : ContinuousOn θ K.carrierᶜ) (hn : ∀ y ∉ K.carrier, ‖θ y‖ = 1)
    (hθT : ∀ t (w : ℂ), ‖w‖ = 1 → θ (T 0 (t, w)) = collapse δ w) :
    let γ := meridianSutures T oZ hT
    ∃ a b : C(Shell T, Shell T), (∀ x, a x ∈ γ.rPlus) ∧ (∀ x ∈ γ.rPlus, a x = x) ∧
      (∀ i z, ∀ s ∈ Icc (-1 : ℝ) 1, a (γ.collar i (z, s)) = γ.collar i (z, 1)) ∧
      (∀ x, b x ∈ γ.rMinus) ∧ (∀ x ∈ γ.rMinus, b x = x) ∧
        ∀ i z, ∀ s ∈ Icc (-1 : ℝ) 1, b (γ.collar i (z, s)) = γ.collar i (z, -1) := by
  obtain ⟨W, hW⟩ := exists_angle hδ hδ1 hθ hn hθT
  obtain ⟨a, ha, ha', hac⟩ := exists_retraction W hW (.inl rfl)
  obtain ⟨b, hb, hb', hbc⟩ := exists_retraction W hW (.inr rfl)
  simp only [one_mul, neg_one_mul, le_neg] at ha ha' hb hb'
  exact ⟨a, b, ha, fun x hx => ha' x hx.1 hx.2, hac, hb, fun x hx => hb' x hx.1 hx.2, hbc⟩

end ComplementaryLemmas.PreferredClosure
