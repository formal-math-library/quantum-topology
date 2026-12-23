/-
Holomorphic curves in the cotangent bundle of a solid torus.
-/
import Canon.Lemmas.BareCurves.HolomorphicFunctions

/-!
# The curves of a model

The product of the punctured plane and the complex plane of dimension two contains three
Lagrangians: the product of the unit circle and the real plane, the product of a smaller circle and
the imaginary plane, and the product of the positive half line and the vectors `ζ = x + i y` where
`x` has length `r` and `y` has the part `t` tangent to the circle. This file finds the compact
holomorphic curves with boundary on them, as pairs `(f, ζ)` of functions on a surface.

## Main definition

* `BareCurves.IsOnMeridian`: the condition on `ζ` for the third Lagrangian.

## Main results

* `BareCurves.sq_add_sq_eq`: the function `ζ₀² + ζ₁²` is locally constant.
* `BareCurves.exists_modelCurve`: the curves for `r ≠ t`.
* `BareCurves.norm_le_modelCurve`: bounds for `r = t`.
-/

open Complex Filter Manifold Set SkeinCount Topology
open FurtherProofs.OoguriVafa
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- The vectors `ζ = x + i y` in `ℂ²` where `x` has length `r`, and the component of `y` tangent to
the circle is `t`. -/
def IsOnMeridian (r t : ℝ) (ζ : Fin 2 → ℂ) : Prop :=
  (ζ 0).re ^ 2 + (ζ 1).re ^ 2 = r ^ 2 ∧ (ζ 0).re * (ζ 1).im - (ζ 1).re * (ζ 0).im = r * t

section Plane

variable {r t : ℝ} {z : Fin 2 → ℂ}

/-- The length of `ζ₀ ± i ζ₁` is a function of `ζ₀² + ζ₁²`, and this number is on a parabola. -/
theorem IsOnMeridian.norm_sq (h : IsOnMeridian r t z) (hr : 0 < r) :
    ‖z 0 + I * z 1‖ ^ 2 = 2 * r ^ 2 - 2 * r * t - (z 0 ^ 2 + z 1 ^ 2).re ∧
      ‖z 0 - I * z 1‖ ^ 2 = 2 * r ^ 2 + 2 * r * t - (z 0 ^ 2 + z 1 ^ 2).re ∧
        (z 0 ^ 2 + z 1 ^ 2).re + (4 * r ^ 2)⁻¹ * (z 0 ^ 2 + z 1 ^ 2).im ^ 2 = r ^ 2 - t ^ 2 := by
  obtain ⟨h1, h2⟩ := h
  simp only [← normSq_eq_norm_sq, normSq_apply]
  refine ⟨?_, ?_, ?_⟩
  · simp [sq]
    linear_combination 2 * h1 - 2 * h2
  · simp [sq]
    linear_combination 2 * h1 + 2 * h2
  · simp only [sq, add_re, mul_re, add_im, mul_im]
    field_simp
    linear_combination (4 * r ^ 2 + 4 * ((z 0).im ^ 2 + (z 1).im ^ 2)) * h1 -
      4 * ((z 0).re * (z 1).im - (z 1).re * (z 0).im + r * t) * h2

theorem norm_sq_of_im_eq_zero (h : ∀ j, (z j).im = 0) :
    ‖z 0 + I * z 1‖ ^ 2 = (z 0 ^ 2 + z 1 ^ 2).re ∧ ‖z 0 - I * z 1‖ ^ 2 = (z 0 ^ 2 + z 1 ^ 2).re ∧
      (z 0 ^ 2 + z 1 ^ 2).im = 0 := by
  simp only [← normSq_eq_norm_sq, normSq_apply]
  refine ⟨?_, ?_, ?_⟩ <;> simp [sq, h]

theorem norm_sq_of_re_eq_zero (h : ∀ j, (z j).re = 0) :
    ‖z 0 + I * z 1‖ ^ 2 = -(z 0 ^ 2 + z 1 ^ 2).re ∧ ‖z 0 - I * z 1‖ ^ 2 = -(z 0 ^ 2 + z 1 ^ 2).re ∧
      (z 0 ^ 2 + z 1 ^ 2).im = 0 := by
  simp only [← normSq_eq_norm_sq, normSq_apply]
  refine ⟨?_, ?_, ?_⟩ <;> simp [sq, h]

end Plane

private theorem eq_of_forall {X V : Type*} [TopologicalSpace X] [ConnectedSpace X] {g : X → V}
    (h : ∀ p, ∀ q ∈ connectedComponent p, g q = g p) (p q : X) : g p = g q :=
  h q p (PreconnectedSpace.connectedComponent_eq_univ q ▸ mem_univ p)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S] {f : S → ℂ}

/-- **The quadric**: `ζ₀² + ζ₁²` is locally constant. -/
theorem sq_add_sq_eq {ζ : S → Fin 2 → ℂ} (hζ : ∀ j, IsHolomorphicFunction fun p => ζ p j) {r t : ℝ}
    (hr : 0 < r) (hb : ∀ p ∈ (𝓡∂ 2).boundary S,
      (∀ᶠ q in 𝓝[(𝓡∂ 2).boundary S] p, ∀ j, (ζ q j).im = 0) ∨
      (∀ᶠ q in 𝓝[(𝓡∂ 2).boundary S] p, ∀ j, (ζ q j).re = 0) ∨ IsOnMeridian r t (ζ p)) (p : S) :
    ∀ q ∈ connectedComponent p, ζ q 0 ^ 2 + ζ q 1 ^ 2 = ζ p 0 ^ 2 + ζ p 1 ^ 2 := by
  have h1 := ((hζ 0).mul (hζ 0)).add ((hζ 1).mul (hζ 1))
  simp only [← sq] at h1
  refine h1.eq_of_mem isOpen_univ (fun q _ => h1.partialDeriv_eq_zero (4 * r ^ 2)⁻¹ (r ^ 2 - t ^ 2)
    (fun p hp => ?_) q) (mem_univ _)
  rcases hb p hp with h2 | h2 | h2
  · have h3 := h2.self_of_nhdsWithin hp
    exact .inl (h2.mono fun q hq => by simp [sq, hq, h3])
  · have h3 := h2.self_of_nhdsWithin hp
    exact .inl (h2.mono fun q hq => by simp [sq, hq, h3])
  · exact .inr (h2.norm_sq hr).2.2

section Model

variable [ConnectedSpace S] {ζ : S → Fin 2 → ℂ} {r₁ r t : ℝ}

/-- A holomorphic function without zeros whose boundary values are on two circles has its values
between them, or is constant. -/
private theorem norm_mem_Icc_or_const (hf : IsHolomorphicFunction f) (h0 : ∀ p, f p ≠ 0) {m M : ℝ}
    (hm : 0 < m) (hmM : m ≤ M) (hb : ∀ p ∈ (𝓡∂ 2).boundary S, ‖f p‖ = M ∨ ‖f p‖ = m) :
    (∀ p, ‖f p‖ ∈ Icc m M) ∨ ∀ p q, f p = f q := by
  have hM := hm.trans_le hmM
  have h1 : IsHolomorphicFunction fun p => (M⁻¹ : ℝ) * f p :=
    hf.comp (A := fun z => (M⁻¹ : ℝ) * z) fun p => contDiffAt_const.mul contDiffAt_id
  have h2 (p : S) : ‖(M⁻¹ : ℝ) * f p‖ = ‖f p‖ / M := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg (inv_nonneg.2 hM.le), inv_mul_eq_div]
  have hM0 : ((M⁻¹ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (inv_ne_zero hM.ne')
  refine or_iff_not_imp_right.2 fun h p => ?_
  have h3 := (norm_mem_Icc_or_eq h1 (fun p => mul_ne_zero hM0 (h0 p)) (div_pos hm hM)
    ((div_le_one hM).2 hmM) (fun p hp => by
      rw [h2]
      rcases hb p hp with h3 | h3
      · exact .inl (by rw [h3, div_self hM.ne'])
      · exact .inr (.inl (by rw [h3]))) p).resolve_right fun h4 => h fun q q' => ?_
  · rw [h2] at h3
    exact ⟨(div_le_div_iff_of_pos_right hM).1 h3.1, (div_le_one hM).1 h3.2⟩
  · have h5 (q : S) : f q = f p := mul_left_cancel₀ hM0
      (h4 q (PreconnectedSpace.connectedComponent_eq_univ p ▸ mem_univ q))
    rw [h5, h5 q']

/-- The curves without boundary on the third Lagrangian. -/
private theorem eq_zero_of_forall (hf : IsHolomorphicFunction f) (h0 : ∀ p, f p ≠ 0)
    (hζ : ∀ j, IsHolomorphicFunction fun p => ζ p j) (hr₁ : r₁ ∈ Ioo 0 1)
    (hb : ∀ p ∈ (𝓡∂ 2).boundary S, (‖f p‖ = 1 ∧ ∀ j, (ζ p j).im = 0) ∨
      (‖f p‖ = r₁ ∧ ∀ j, (ζ p j).re = 0))
    (hne : ∃ p q, f p ≠ f q ∨ ζ p ≠ ζ q) (p : S) : ζ p = 0 ∧ ‖f p‖ ∈ Icc r₁ 1 := by
  have h1 (j : Fin 2) (p q : S) : ζ p j = ζ q j := by
    have h2 := (hζ j).mul (hζ j)
    have h3 := eq_of_forall (eq_of_im_eq_zero h2 fun p hp => by
      rcases hb p hp with h | h <;> simp [h.2 j])
    rcases eq_or_ne (ζ q j) 0 with h4 | h4
    · rw [h4, ← mul_self_eq_zero, h3 p q, h4, mul_zero]
    · have h5 (p : S) : ‖ζ p j‖ = ‖ζ q j‖ := by
        rw [← mul_self_inj (norm_nonneg _) (norm_nonneg _), ← norm_mul, ← norm_mul, h3 p q]
      exact eq_of_forall (eq_of_norm_eq (hζ j) (fun p => norm_ne_zero_iff.1
        (by rw [h5]; exact norm_ne_zero_iff.2 h4)) fun p _ => .inl (h5 p)) p q
  have h2 : ¬∀ p q, f p = f q := by
    obtain ⟨p, q, h | h⟩ := hne
    · exact fun h2 => h (h2 p q)
    · exact (h (funext fun j => h1 j p q)).elim
  refine ⟨funext fun j => by_contra fun h3 => ?_,
    (norm_mem_Icc_or_const hf h0 hr₁.1 hr₁.2.le fun p hp =>
      (hb p hp).imp And.left And.left).resolve_right h2 p⟩
  by_cases h4 : (ζ p j).im = 0
  · have h5 : (ζ p j).re ≠ 0 := fun h5 => h3 (Complex.ext h5 h4)
    exact h2 (eq_of_forall (eq_of_norm_eq hf h0 (c := 1) fun q hq => .inl
      ((hb q hq).resolve_right fun h6 => h5 (by rw [h1 j p q, h6.2])).1))
  · exact h2 (eq_of_forall (eq_of_norm_eq hf h0 (c := r₁) fun q hq => .inl
      ((hb q hq).resolve_left fun h6 => h4 (by rw [h1 j p q, h6.2])).1))

variable (hf : IsHolomorphicFunction f) (h0 : ∀ p, f p ≠ 0)
  (hζ : ∀ j, IsHolomorphicFunction fun p => ζ p j) (hr₁ : r₁ ∈ Ioo 0 1) (hr : 0 < r)
  (hb : ∀ p ∈ (𝓡∂ 2).boundary S,
    (∀ᶠ q in 𝓝[(𝓡∂ 2).boundary S] p, ‖f q‖ = 1 ∧ ∀ j, (ζ q j).im = 0) ∨
    (∀ᶠ q in 𝓝[(𝓡∂ 2).boundary S] p, ‖f q‖ = r₁ ∧ ∀ j, (ζ q j).re = 0) ∨
    ∀ᶠ q in 𝓝[(𝓡∂ 2).boundary S] p, (f q).im = 0 ∧ 0 < (f q).re ∧ IsOnMeridian r t (ζ q))
  (hne : ∃ p q, f p ≠ f q ∨ ζ p ≠ ζ q)

omit [BorderedRiemannSurface S] [CompactSpace S] [ConnectedSpace S] in
include hζ in
private theorem isHolomorphicFunction_add_sub :
    (IsHolomorphicFunction fun p => ζ p 0 + I * ζ p 1) ∧
      IsHolomorphicFunction fun p => ζ p 0 - I * ζ p 1 := by
  refine ⟨(hζ 0).add ((hζ 1).comp (A := fun z => I * z)
    fun p => contDiffAt_const.mul contDiffAt_id), ?_⟩
  simpa only [sub_eq_add_neg] using (hζ 0).add ((hζ 1).comp (A := fun z => -(I * z))
    fun p => (contDiffAt_const.mul contDiffAt_id).neg)

/-- The functions `ζ₀ ± i ζ₁` determine `ζ`. -/
private theorem eq_of_add_sub {z w : Fin 2 → ℂ} (h1 : z 0 + I * z 1 = w 0 + I * w 1)
    (h2 : z 0 - I * z 1 = w 0 - I * w 1) : z = w := by
  refine funext fun j => ?_
  fin_cases j
  · simp only [Fin.zero_eta]
    linear_combination h1 / 2 + h2 / 2
  · simp only [Fin.mk_one]
    linear_combination -I * h1 / 2 + I * h2 / 2 + (z 1 - w 1) * I_sq

include hζ hr hb in
private theorem quadric_eq (p q : S) : ζ p 0 ^ 2 + ζ p 1 ^ 2 = ζ q 0 ^ 2 + ζ q 1 ^ 2 :=
  eq_of_forall (sq_add_sq_eq hζ (r := r) (t := t) hr fun p hp => (hb p hp).imp
    (fun h => h.mono fun _ h => h.2) (Or.imp (fun h => h.mono fun _ h => h.2)
      fun h => (h.self_of_nhdsWithin hp).2.2)) p q

include hf hζ hr hb hne in
/-- If all boundary points are on the third Lagrangian, the quadric is the cone. -/
private theorem quadric_eq_zero
    (hC : ∀ p ∈ (𝓡∂ 2).boundary S, (f p).im = 0 ∧ IsOnMeridian r t (ζ p)) (p : S) :
    ζ p 0 ^ 2 + ζ p 1 ^ 2 = 0 := by
  by_contra h1
  have hQ := quadric_eq hζ hr hb
  obtain ⟨ha, ha'⟩ := isHolomorphicFunction_add_sub hζ
  have h2 (q : S) : (ζ q 0 + I * ζ q 1) * (ζ q 0 - I * ζ q 1) = ζ p 0 ^ 2 + ζ p 1 ^ 2 := by
    rw [← hQ q p]
    linear_combination -ζ q 1 ^ 2 * I_sq
  have h3 (q : S) := mul_ne_zero_iff.1 ((h2 q).symm ▸ h1)
  have h4 := eq_of_forall (eq_of_norm_eq ha (fun q => (h3 q).1)
    (c := √(2 * r ^ 2 - 2 * r * t - (ζ p 0 ^ 2 + ζ p 1 ^ 2).re)) fun q hq => .inl (by
      rw [hQ p q, ← ((hC q hq).2.norm_sq hr).1, Real.sqrt_sq (norm_nonneg _)]))
  have h5 := eq_of_forall (eq_of_norm_eq ha' (fun q => (h3 q).2)
    (c := √(2 * r ^ 2 + 2 * r * t - (ζ p 0 ^ 2 + ζ p 1 ^ 2).re)) fun q hq => .inl (by
      rw [hQ p q, ← ((hC q hq).2.norm_sq hr).2.1, Real.sqrt_sq (norm_nonneg _)]))
  obtain ⟨q, q', h6 | h6⟩ := hne
  · exact h6 (eq_of_forall (eq_of_im_eq_zero hf fun q hq => (hC q hq).1) q q')
  · exact h6 (eq_of_add_sub (h4 q q') (h5 q q'))

include hf hζ hr hb hne in
/-- The value of the quadric, if there are boundary points on the third Lagrangian. -/
private theorem quadric_eq_sub {p₀ : S} (hp₀ : IsOnMeridian r t (ζ p₀)) (p : S) :
    ζ p 0 ^ 2 + ζ p 1 ^ 2 = (r ^ 2 - t ^ 2 : ℝ) := by
  have hQ := quadric_eq hζ hr hb
  have h1 : (ζ p 0 ^ 2 + ζ p 1 ^ 2).im = 0 := by
    by_contra h1
    refine h1 ?_
    rw [quadric_eq_zero hf hζ hr hb hne _ p, zero_im]
    intro q hq
    rcases hb q hq with h2 | h2 | h2
    · exact (h1 (by rw [hQ p q, (norm_sq_of_im_eq_zero (h2.self_of_nhdsWithin hq).2).2.2])).elim
    · exact (h1 (by rw [hQ p q, (norm_sq_of_re_eq_zero (h2.self_of_nhdsWithin hq).2).2.2])).elim
    · exact ⟨(h2.self_of_nhdsWithin hq).1, (h2.self_of_nhdsWithin hq).2.2⟩
  have h2 := (hp₀.norm_sq hr).2.2
  rw [hQ p₀ p, h1] at h2
  refine Complex.ext (by rw [ofReal_re]; linarith) (by rw [h1, ofReal_im])

end Model

/-- **All curves of the model** for `r ≠ t`: they have `ζ = 0`, or `f` is constant and `ζ` is on a
quadric. -/
theorem exists_modelCurve [ConnectedSpace S] {f : S → ℂ} (hf : IsHolomorphicFunction f)
    (h0 : ∀ p, f p ≠ 0) {ζ : S → Fin 2 → ℂ} (hζ : ∀ j, IsHolomorphicFunction fun p => ζ p j)
    {r₁ r t : ℝ} (hr₁ : r₁ ∈ Ioo 0 1) (hr : 0 < r) (ht : 0 < t) (hrt : r ≠ t)
    (hb : ∀ p ∈ (𝓡∂ 2).boundary S,
      (∀ᶠ q in 𝓝[(𝓡∂ 2).boundary S] p, ‖f q‖ = 1 ∧ ∀ j, (ζ q j).im = 0) ∨
      (∀ᶠ q in 𝓝[(𝓡∂ 2).boundary S] p, ‖f q‖ = r₁ ∧ ∀ j, (ζ q j).re = 0) ∨
      ∀ᶠ q in 𝓝[(𝓡∂ 2).boundary S] p, (f q).im = 0 ∧ 0 < (f q).re ∧ IsOnMeridian r t (ζ q))
    (hne : ∃ p q, f p ≠ f q ∨ ζ p ≠ ζ q) :
    (∀ p, ζ p = 0 ∧ ‖f p‖ ∈ Icc r₁ 1) ∨
    (t < r ∧ ∀ p, f p = 1 ∧ ζ p 0 ^ 2 + ζ p 1 ^ 2 = (r ^ 2 - t ^ 2 : ℝ) ∧
      ‖ζ p 0 + I * ζ p 1‖ ∈ Icc (r - t) √(r ^ 2 - t ^ 2)) ∨
    (r < t ∧ ∀ p, f p = r₁ ∧ ζ p 0 ^ 2 + ζ p 1 ^ 2 = (r ^ 2 - t ^ 2 : ℝ) ∧
      ‖ζ p 0 + I * ζ p 1‖ ∈ Icc (t - r) √(t ^ 2 - r ^ 2)) := by
  by_cases hC : ∃ p ∈ (𝓡∂ 2).boundary S, (f p).im = 0 ∧ 0 < (f p).re ∧ IsOnMeridian r t (ζ p)
  swap
  · refine .inl (eq_zero_of_forall hf h0 hζ hr₁ (fun p hp => ?_) hne)
    rcases hb p hp with h | h | h
    · exact .inl (h.self_of_nhdsWithin hp)
    · exact .inr (h.self_of_nhdsWithin hp)
    · exact (hC ⟨p, hp, h.self_of_nhdsWithin hp⟩).elim
  obtain ⟨p₀, hp₀, h1, h2, h3⟩ := hC
  have hQ := quadric_eq_sub hf hζ hr hb hne h3
  have hQr (p : S) : (ζ p 0 ^ 2 + ζ p 1 ^ 2).re = r ^ 2 - t ^ 2 := by rw [hQ, ofReal_re]
  have hQ0 : r ^ 2 - t ^ 2 ≠ 0 := sub_ne_zero.2 fun h =>
    hrt ((pow_left_inj₀ hr.le ht.le two_ne_zero).1 h)
  have hA (p : S) (h : ∀ j, (ζ p j).im = 0) : 0 < r ^ 2 - t ^ 2 := by
    have h4 := (norm_sq_of_im_eq_zero h).1
    rw [hQr] at h4
    exact lt_of_le_of_ne (h4 ▸ sq_nonneg _) hQ0.symm
  have hB (p : S) (h : ∀ j, (ζ p j).re = 0) : r ^ 2 - t ^ 2 < 0 := by
    have h4 := (norm_sq_of_re_eq_zero h).1
    rw [hQr] at h4
    exact lt_of_le_of_ne (neg_nonneg.1 (h4 ▸ sq_nonneg _)) hQ0
  have hfc : ∀ p q, f p = f q := by
    rcases lt_or_gt_of_ne hQ0 with h4 | h4
    · refine eq_of_forall (eq_of_norm_eq hf h0 (c := r₁) fun p hp => ?_)
      rcases hb p hp with h | h | h
      · exact (h4.not_gt (hA p (h.self_of_nhdsWithin hp).2)).elim
      · exact .inl (h.self_of_nhdsWithin hp).1
      · exact .inr (h.mono fun q h => h.1)
    · refine eq_of_forall (eq_of_norm_eq hf h0 (c := 1) fun p hp => ?_)
      rcases hb p hp with h | h | h
      · exact .inl (h.self_of_nhdsWithin hp).1
      · exact (h4.not_gt (hB p (h.self_of_nhdsWithin hp).2)).elim
      · exact .inr (h.mono fun q h => h.1)
  have hfn (p : S) : f p = ‖f p‖ := by
    rw [hfc p p₀]
    refine Complex.ext ?_ (by rw [h1, ofReal_im])
    rw [ofReal_re, ← re_add_im (f p₀), h1, ofReal_zero, zero_mul, add_zero, norm_real,
      Real.norm_of_nonneg h2.le, ofReal_re]
  obtain ⟨ha, -⟩ := isHolomorphicFunction_add_sub hζ
  have h4 (q : S) : (ζ q 0 + I * ζ q 1) * (ζ q 0 - I * ζ q 1) = (r ^ 2 - t ^ 2 : ℝ) := by
    rw [← hQ q]
    linear_combination -ζ q 1 ^ 2 * I_sq
  have h5 (q : S) := mul_ne_zero_iff.1 ((h4 q).symm ▸ ofReal_ne_zero.2 hQ0)
  have h6 : |r - t| ≤ √|r ^ 2 - t ^ 2| := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq_sub_sq, abs_mul, sq, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith [le_abs_self (r + t)],
      by linarith [le_abs_self (r + t)]⟩) (abs_nonneg _)
  have h7 := (norm_mem_Icc_or_const ha (fun q => (h5 q).1) (abs_pos.2 (sub_ne_zero.2 hrt)) h6
    fun p hp => ?_).resolve_right fun h7 => ?_
  · have h8 : ∃ p ∈ (𝓡∂ 2).boundary S, (‖f p‖ = 1 ∧ ∀ j, (ζ p j).im = 0) ∨
        (‖f p‖ = r₁ ∧ ∀ j, (ζ p j).re = 0) := by
      by_contra h8
      refine hQ0 (ofReal_eq_zero.1 ((hQ p₀).symm.trans
        (quadric_eq_zero hf hζ hr hb hne (fun p hp => ?_) p₀)))
      rcases hb p hp with h | h | h
      · exact (h8 ⟨p, hp, .inl (h.self_of_nhdsWithin hp)⟩).elim
      · exact (h8 ⟨p, hp, .inr (h.self_of_nhdsWithin hp)⟩).elim
      · exact ⟨(h.self_of_nhdsWithin hp).1, (h.self_of_nhdsWithin hp).2.2⟩
    obtain ⟨p₁, -, ⟨h8, h9⟩ | ⟨h8, h9⟩⟩ := h8
    · have h10 := hA p₁ h9
      have h11 : t < r := lt_of_pow_lt_pow_left₀ 2 hr.le (sub_pos.1 h10)
      rw [abs_of_pos h10, abs_of_pos (sub_pos.2 h11)] at h7
      exact .inr (.inl ⟨h11, fun p => ⟨by rw [hfc p p₁, hfn, h8, ofReal_one], hQ p, h7 p⟩⟩)
    · have h10 := hB p₁ h9
      have h11 : r < t := lt_of_pow_lt_pow_left₀ 2 ht.le (sub_neg.1 h10)
      rw [abs_of_neg h10, abs_of_neg (sub_neg.2 h11), neg_sub, neg_sub] at h7
      exact .inr (.inr ⟨h11, fun p => ⟨by rw [hfc p p₁, hfn, h8], hQ p, h7 p⟩⟩)
  · rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
      ← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), Real.sq_sqrt (abs_nonneg _), sq_abs]
    rcases hb p hp with h | h | h
    · have h8 := (h.self_of_nhdsWithin hp).2
      rw [(norm_sq_of_im_eq_zero h8).1, hQr, abs_of_pos (hA p h8)]
      exact .inl rfl
    · have h8 := (h.self_of_nhdsWithin hp).2
      rw [(norm_sq_of_re_eq_zero h8).1, hQr, abs_of_neg (hB p h8)]
      exact .inl rfl
    · rw [((h.self_of_nhdsWithin hp).2.2.norm_sq hr).1, hQr]
      exact .inr (by ring)
  · obtain ⟨q, q', h8 | h8⟩ := hne
    · exact h8 (hfc q q')
    · refine h8 (eq_of_add_sub (h7 q q') (mul_left_cancel₀ (h5 q).1 ?_))
      rw [h4, h7 q q', h4]

/-- **The curves of the model** for `r = t`. -/
theorem norm_le_modelCurve [ConnectedSpace S] (hf : IsHolomorphicFunction f)
    (h0 : ∀ p, f p ≠ 0) {ζ : S → Fin 2 → ℂ} (hζ : ∀ j, IsHolomorphicFunction fun p => ζ p j)
    {r₁ r : ℝ} (hr₁ : r₁ ∈ Ioo 0 1) (hr : 0 < r)
    (hb : ∀ p ∈ (𝓡∂ 2).boundary S,
      (∀ᶠ q in 𝓝[(𝓡∂ 2).boundary S] p, ‖f q‖ = 1 ∧ ∀ j, (ζ q j).im = 0) ∨
      (∀ᶠ q in 𝓝[(𝓡∂ 2).boundary S] p, ‖f q‖ = r₁ ∧ ∀ j, (ζ q j).re = 0) ∨
      ∀ᶠ q in 𝓝[(𝓡∂ 2).boundary S] p, (f q).im = 0 ∧ 0 < (f q).re ∧ IsOnMeridian r r (ζ q))
    (hne : ∃ p q, f p ≠ f q ∨ ζ p ≠ ζ q) (p : S) :
    (‖f p‖ ∈ Icc r₁ 1 ∨ ((f p).im = 0 ∧ 0 < (f p).re ∧ ∀ q, f q = f p)) ∧
      ‖ζ p 0 + I * ζ p 1‖ ≤ 2 * r ∧ ‖ζ p 0 - I * ζ p 1‖ ≤ 2 * r := by
  by_cases hC : ∃ p ∈ (𝓡∂ 2).boundary S, (f p).im = 0 ∧ 0 < (f p).re ∧ IsOnMeridian r r (ζ p)
  swap
  · obtain ⟨h1, h2⟩ := eq_zero_of_forall hf h0 hζ hr₁ (fun p hp => by
      rcases hb p hp with h | h | h
      · exact .inl (h.self_of_nhdsWithin hp)
      · exact .inr (h.self_of_nhdsWithin hp)
      · exact (hC ⟨p, hp, h.self_of_nhdsWithin hp⟩).elim) hne p
    refine ⟨.inl h2, ?_, ?_⟩ <;> simp [h1, hr.le]
  obtain ⟨p₀, hp₀, h1, h2, h3⟩ := hC
  have hQ := quadric_eq_sub hf hζ hr hb hne h3
  simp only [sub_self, ofReal_zero] at hQ
  obtain ⟨ha, ha'⟩ := isHolomorphicFunction_add_sub hζ
  have h4 : ∀ p ∈ (𝓡∂ 2).boundary S,
      ‖ζ p 0 + I * ζ p 1‖ ≤ 2 * r ∧ ‖ζ p 0 - I * ζ p 1‖ ≤ 2 * r := fun p hp => by
    have h5 : ‖ζ p 0 + I * ζ p 1‖ ^ 2 ≤ (2 * r) ^ 2 ∧ ‖ζ p 0 - I * ζ p 1‖ ^ 2 ≤ (2 * r) ^ 2 := by
      rcases hb p hp with h | h | h
      · obtain ⟨h6, h7, -⟩ := norm_sq_of_im_eq_zero (h.self_of_nhdsWithin hp).2
        rw [h6, h7, hQ, zero_re]
        exact ⟨sq_nonneg _, sq_nonneg _⟩
      · obtain ⟨h6, h7, -⟩ := norm_sq_of_re_eq_zero (h.self_of_nhdsWithin hp).2
        rw [h6, h7, hQ, zero_re, neg_zero]
        exact ⟨sq_nonneg _, sq_nonneg _⟩
      · obtain ⟨h6, h7, -⟩ := (h.self_of_nhdsWithin hp).2.2.norm_sq hr
        rw [h6, h7, hQ, zero_re]
        constructor <;> nlinarith
    exact ⟨(pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h5.1,
      (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h5.2⟩
  have h5 {g : S → ℂ} (hg : IsHolomorphicFunction g)
      (h : ∀ p ∈ (𝓡∂ 2).boundary S, ‖g p‖ ≤ 2 * r) : ‖g p‖ ≤ 2 * r := by
    rcases norm_le_or_eq hg (by positivity) h p with h6 | h6
    · exact h6
    · rw [← h6 p₀ (PreconnectedSpace.connectedComponent_eq_univ p ▸ mem_univ p₀)]
      exact h p₀ hp₀
  refine ⟨?_, h5 ha fun p hp => (h4 p hp).1, h5 ha' fun p hp => (h4 p hp).2⟩
  refine (norm_mem_Icc_or_eq hf h0 hr₁.1 hr₁.2.le (fun p hp => ?_) p).imp_right fun h6 => ?_
  · rcases hb p hp with h | h | h
    · exact .inl (h.self_of_nhdsWithin hp).1
    · exact .inr (.inl (h.self_of_nhdsWithin hp).1)
    · exact .inr (.inr (h.mono fun q h => h.1))
  · have h7 (q : S) : f q = f p :=
      h6 q (PreconnectedSpace.connectedComponent_eq_univ p ▸ mem_univ q)
    exact ⟨h7 p₀ ▸ h1, h7 p₀ ▸ h2, h7⟩

/-- **The discs of the model** for `r = t`, in fibres without points of the first two
Lagrangians. -/
theorem modelCurve_eq_zero [ConnectedSpace S] (hf : IsHolomorphicFunction f) {ζ : S → Fin 2 → ℂ}
    (hζ : ∀ j, IsHolomorphicFunction fun p => ζ p j) {r₁ r : ℝ} (hr₁ : r₁ ∈ Ioo 0 1) (hr : 0 < r)
    (hb : ∀ p ∈ (𝓡∂ 2).boundary S,
      (∀ᶠ q in 𝓝[(𝓡∂ 2).boundary S] p, ‖f q‖ = 1 ∧ ∀ j, (ζ q j).im = 0) ∨
      (∀ᶠ q in 𝓝[(𝓡∂ 2).boundary S] p, ‖f q‖ = r₁ ∧ ∀ j, (ζ q j).re = 0) ∨
      ∀ᶠ q in 𝓝[(𝓡∂ 2).boundary S] p, (f q).im = 0 ∧ 0 < (f q).re ∧ IsOnMeridian r r (ζ q))
    (hne : ∃ p q, f p ≠ f q ∨ ζ p ≠ ζ q) (h : ∀ p, ‖f p‖ ∉ Icc r₁ 1) (p : S) :
    ζ p 0 ^ 2 + ζ p 1 ^ 2 = 0 ∧ ζ p 0 + I * ζ p 1 = 0 := by
  have hC : ∀ p ∈ (𝓡∂ 2).boundary S, (f p).im = 0 ∧ IsOnMeridian r r (ζ p) := fun p hp => by
    rcases hb p hp with h1 | h1 | h1
    · exact (h p (by rw [(h1.self_of_nhdsWithin hp).1]; exact ⟨hr₁.2.le, le_rfl⟩)).elim
    · exact (h p (by rw [(h1.self_of_nhdsWithin hp).1]; exact ⟨le_rfl, hr₁.2.le⟩)).elim
    · exact ⟨(h1.self_of_nhdsWithin hp).1, (h1.self_of_nhdsWithin hp).2.2⟩
  have hQ := quadric_eq_zero hf hζ hr hb hne hC
  have ha := (isHolomorphicFunction_add_sub hζ).1
  refine ⟨hQ p, (norm_le_or_eq ha le_rfl (fun p hp => ?_) p).elim norm_le_zero_iff.1 fun h1 => ?_⟩
  · have h1 := ((hC p hp).2.norm_sq hr).1
    rw [hQ, zero_re] at h1
    exact (pow_eq_zero_iff two_ne_zero).1 (h1.trans (by ring)) |>.le
  · by_contra h2
    have h3 (q : S) : ζ q 0 + I * ζ q 1 = ζ p 0 + I * ζ p 1 :=
      h1 q (PreconnectedSpace.connectedComponent_eq_univ p ▸ mem_univ q)
    have h4 (q : S) : ζ q 0 - I * ζ q 1 = 0 := by
      refine (mul_eq_zero.1 ?_).resolve_left (h3 q ▸ h2)
      linear_combination hQ q - ζ q 1 ^ 2 * I_sq
    obtain ⟨q, q', h5 | h5⟩ := hne
    · exact h5 (eq_of_forall (eq_of_im_eq_zero hf fun q hq => (hC q hq).1) q q')
    · exact h5 (eq_of_add_sub ((h3 q).trans (h3 q').symm) ((h4 q).trans (h4 q').symm))

end BareCurves
