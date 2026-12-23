/-
The straight and the half-twisted strip as pieces of surfaces with planar models.
-/
import Canon.Clasper.TwistWindow
import Canon.Lemmas.ComplementaryLemmas.Clasper.CrossingSign
import Canon.Lemmas.Manifold.SupportedFamilyConj

/-!
# The straight and the half-twisted strip

The two strips in the window of a half-twist are parametrised by the same rectangle of the plane.  The
two parametrisations agree at one end of the strips and differ by a reflection at the other end.

## Main results

* `ComplementaryLemmas.Clasper.IsPlanarModel.immersion`: an immersed piece of the plane in a surface, seen in
  a planar model of the surface.
* `ComplementaryLemmas.Clasper.twistedPoint_of_le`, `ComplementaryLemmas.Clasper.twistedPoint_of_ge`: the two
  parametrisations agree at the first end of the strips and differ by a reflection at the second.
-/

namespace ComplementaryLemmas.Clasper

open Set _root_.Clasper
open scoped Manifold ContDiff Topology

/-- **An immersed piece of the plane in a planar model.**  If `k` maps the open set `O` of the plane
smoothly and with injective differentials into a surface `S` with the planar model `Φ`, undone by `Ψ`,
then `Ψ ∘ k` is smooth on `O`, takes its values in the interior of the region, and its Jacobian
determinant vanishes nowhere. -/
theorem IsPlanarModel.immersion {S : Set (ℝ × ℂ)} {R : Set ℂ} {Φ : ℂ → ℝ × ℂ} {Ψ : ℝ × ℂ → ℂ}
    (P : IsPlanarModel S R Φ Ψ) {O : Set ℂ} (hO : IsOpen O) {k : ℂ → ℝ × ℂ}
    (hk : ContDiffOn ℝ ∞ k O) (hkS : ∀ w ∈ O, k w ∈ S)
    (hki : ∀ w ∈ O, Function.Injective (fderiv ℝ k w)) :
    ContDiffOn ℝ ∞ (fun w => Ψ (k w)) O ∧ ∀ w ∈ O, Ψ (k w) ∈ interior R ∧
      (fderiv ℝ (fun w => Ψ (k w)) w).det ≠ 0 := by
  have hA : ContDiffOn ℝ ∞ (fun w => Ψ (k w)) O := P.contDiffOn_inv.comp hk hkS
  refine ⟨hA, fun w hw => ?_⟩
  have hmap : ∀ w ∈ O, Ψ (k w) ∈ R := fun w hw => (P.mem_inv _ (hkS w hw)).1
  have hs : HasStrictFDerivAt (fun w => Ψ (k w)) (fderiv ℝ (fun w => Ψ (k w)) w) w :=
    (hA.contDiffAt (hO.mem_nhds hw)).hasStrictFDerivAt (by simp)
  obtain ⟨L, hL⟩ : ∃ L : ℂ →L[ℝ] ℝ × ℂ, HasFDerivWithinAt Φ L R ((fun w => Ψ (k w)) w) :=
    ⟨_, ((P.contDiffOn _ (hmap w hw)).differentiableWithinAt (by simp)).hasFDerivWithinAt⟩
  have hc : HasFDerivWithinAt (Φ ∘ fun w => Ψ (k w)) (L.comp (fderiv ℝ (fun w => Ψ (k w)) w)) O w :=
    hL.comp w hs.hasFDerivAt.hasFDerivWithinAt hmap
  have hc' : HasFDerivAt k (L.comp (fderiv ℝ (fun w => Ψ (k w)) w)) w := by
    refine (hc.hasFDerivAt (hO.mem_nhds hw)).congr_of_eventuallyEq ?_
    filter_upwards [hO.mem_nhds hw] with v hv
    exact (P.mem_inv _ (hkS v hv)).2.symm
  have hi : Function.Injective (fderiv ℝ (fun w => Ψ (k w)) w : ℂ →ₗ[ℝ] ℂ) := by
    have h1 := hki w hw
    rw [hc'.fderiv] at h1
    exact Function.Injective.of_comp (f := L) h1
  have hsurj := LinearMap.injective_iff_surjective.1 hi
  refine ⟨?_, det_ne_zero_of_surjective hsurj⟩
  have hn := hs.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 hsurj)
  rw [mem_interior_iff_mem_nhds, ← hn]
  exact Filter.mem_map.2 (Filter.mem_of_superset (hO.mem_nhds hw) hmap)

/-- The parametrisation of a planar model has injective differentials at interior points. -/
theorem IsPlanarModel.injective_fderiv {S : Set (ℝ × ℂ)} {R : Set ℂ} {Φ : ℂ → ℝ × ℂ}
    {Ψ : ℝ × ℂ → ℂ} (P : IsPlanarModel S R Φ Ψ) {z : ℂ} (hz : z ∈ interior R) :
    Function.Injective (fderiv ℝ Φ z) := by
  have hzR := interior_subset hz
  have hzn : R ∈ 𝓝 z := mem_interior_iff_mem_nhds.1 hz
  have h1 : HasFDerivAt Φ (fderiv ℝ Φ z) z :=
    ((P.contDiffOn.contDiffAt hzn).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨L, hL⟩ : ∃ L : ℝ × ℂ →L[ℝ] ℂ, HasFDerivWithinAt Ψ L S (Φ z) :=
    ⟨_, ((P.contDiffOn_inv _ (P.mem z hzR).1).differentiableWithinAt (by simp)).hasFDerivWithinAt⟩
  have h2 : HasFDerivWithinAt (Ψ ∘ Φ) (L.comp (fderiv ℝ Φ z)) R z :=
    hL.comp z h1.hasFDerivWithinAt fun w hw => (P.mem w hw).1
  have h3 : HasFDerivAt (Ψ ∘ Φ) (ContinuousLinearMap.id ℝ ℂ) z := by
    refine (hasFDerivAt_id (𝕜 := ℝ) z).congr_of_eventuallyEq ?_
    filter_upwards [hzn] with w hw
    exact (P.mem w hw).2
  have h4 := (h2.hasFDerivAt hzn).unique h3
  intro v w hvw
  have h5 := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) h4
  have h6 := congrArg (fun L : ℂ →L[ℝ] ℂ => L w) h4
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h5 h6
  rw [← h5, ← h6, hvw]

/-- The straight strip, parametrised by the plane. -/
noncomputable def stripPoint (w : ℂ) : ℝ × ℂ := (w.re, ((w.im : ℝ) : ℂ))

/-- The half-twisted strip, parametrised by the plane. -/
noncomputable def twistedPoint (w : ℂ) : ℝ × ℂ :=
  (w.re, ((w.im : ℝ) : ℂ) *
    Complex.exp ((Real.pi * Real.smoothTransition (w.re + 1 / 2) : ℝ) * Complex.I))

/-- The open rectangle that parametrises the inner part of the two strips. -/
def stripDomain : Set ℂ := {w | |w.re| < 1 ∧ |w.im| < 1 / 2}

/-- The rectangle is open. -/
theorem isOpen_stripDomain : IsOpen stripDomain :=
  (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
    (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)

/-- The rectangle is convex. -/
theorem convex_stripDomain : Convex ℝ stripDomain := by
  have e : stripDomain = Complex.reCLM ⁻¹' Ioo (-1) 1 ∩ Complex.imCLM ⁻¹' Ioo (-(1 / 2)) (1 / 2) := by
    ext w
    simp only [stripDomain, mem_ofPred_eq, abs_lt, mem_inter_iff, mem_preimage, mem_Ioo,
      Complex.reCLM_apply, Complex.imCLM_apply]
  rw [e]
  exact ((convex_Ioo _ _).linear_preimage Complex.reCLM.toLinearMap).inter
    ((convex_Ioo _ _).linear_preimage Complex.imCLM.toLinearMap)

/-- The straight strip lies in the window. -/
theorem straightStrip_subset_twistWindow : straightStrip ⊆ twistWindow := by
  rintro q ⟨h1, h2, h3⟩
  refine ⟨h1, ?_⟩
  have e : q.2 = ((q.2.re : ℝ) : ℂ) := Complex.ext rfl h2
  rw [e, Complex.norm_real, Real.norm_eq_abs]
  linarith

/-- The half-twisted strip lies in the window. -/
theorem twistedStrip_subset_twistWindow : twistedStrip ⊆ twistWindow := by
  rintro q ⟨h1, r, hr, hq⟩
  refine ⟨h1, ?_⟩
  rw [hq, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  linarith

/-- The parametrisation of the straight strip. -/
theorem stripPoint_mem {w : ℂ} (hw : w ∈ stripDomain) : stripPoint w ∈ straightStrip :=
  ⟨hw.1, Complex.ofReal_im _, by
    show |((w.im : ℝ) : ℂ).re| ≤ 1 / 2
    rw [Complex.ofReal_re]
    exact hw.2.le⟩

/-- The parametrisation of the half-twisted strip. -/
theorem twistedPoint_mem {w : ℂ} (hw : w ∈ stripDomain) : twistedPoint w ∈ twistedStrip :=
  ⟨hw.1, w.im, hw.2.le, rfl⟩

/-- The parametrisation of the straight strip is smooth. -/
theorem contDiff_stripPoint : ContDiff ℝ ∞ stripPoint :=
  Complex.reCLM.contDiff.prodMk (Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff)

/-- The parametrisation of the half-twisted strip is smooth. -/
theorem contDiff_twistedPoint : ContDiff ℝ ∞ twistedPoint := by
  have h1 : ContDiff ℝ ∞ fun w : ℂ =>
      ((Real.pi * Real.smoothTransition (w.re + 1 / 2) : ℝ) : ℂ) * Complex.I :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (Complex.reCLM.contDiff.add contDiff_const)))).mul contDiff_const
  exact Complex.reCLM.contDiff.prodMk
    ((Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).mul h1.cexp)

/-- A linear map that another one undoes at the level of maps is injective: if `g ∘ f` is the identity
near `w`, with `g` differentiable at `f w`, then the differential of `f` at `w` is injective. -/
theorem injective_fderiv_of_comp {f : ℂ → ℝ × ℂ} {g : ℝ × ℂ → ℂ} {w : ℂ}
    (hf : DifferentiableAt ℝ f w) (hg : DifferentiableAt ℝ g (f w)) (h : ∀ v, g (f v) = v) :
    Function.Injective (fderiv ℝ f w) := by
  have h1 := hg.hasFDerivAt.comp w hf.hasFDerivAt
  have h2 : g ∘ f = id := funext h
  rw [h2] at h1
  have h3 := h1.unique (hasFDerivAt_id (𝕜 := ℝ) w)
  intro v u hvu
  have h5 := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) h3
  have h6 := congrArg (fun L : ℂ →L[ℝ] ℂ => L u) h3
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h5 h6
  rw [← h5, ← h6, hvu]

/-- The parametrisation of the straight strip has injective differentials. -/
theorem injective_fderiv_stripPoint (w : ℂ) : Function.Injective (fderiv ℝ stripPoint w) := by
  have hg : ContDiff ℝ ∞ fun p : ℝ × ℂ => (p.1 : ℂ) + ((p.2.re : ℝ) : ℂ) * Complex.I :=
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).add
      ((Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp contDiff_snd)).mul contDiff_const)
  refine injective_fderiv_of_comp (contDiff_stripPoint.differentiable (by simp) w)
    (hg.differentiable (by simp) _) fun v => ?_
  show ((v.re : ℝ) : ℂ) + ((((v.im : ℝ) : ℂ).re : ℝ) : ℂ) * Complex.I = v
  rw [Complex.ofReal_re, Complex.re_add_im]

/-- The parametrisation of the half-twisted strip has injective differentials. -/
theorem injective_fderiv_twistedPoint (w : ℂ) : Function.Injective (fderiv ℝ twistedPoint w) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ =>
      ((-(Real.pi * Real.smoothTransition (p.1 + 1 / 2)) : ℝ) : ℂ) * Complex.I :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (contDiff_fst.add contDiff_const))).neg).mul contDiff_const
  have hg : ContDiff ℝ ∞ fun p : ℝ × ℂ => (p.1 : ℂ) + (((p.2 * Complex.exp
      (((-(Real.pi * Real.smoothTransition (p.1 + 1 / 2)) : ℝ) : ℂ) * Complex.I)).re : ℝ) : ℂ) *
        Complex.I :=
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).add
      ((Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp
        (contDiff_snd.mul h1.cexp))).mul contDiff_const)
  refine injective_fderiv_of_comp (contDiff_twistedPoint.differentiable (by simp) w)
    (hg.differentiable (by simp) _) fun v => ?_
  have e : ((v.im : ℝ) : ℂ) *
      Complex.exp ((Real.pi * Real.smoothTransition (v.re + 1 / 2) : ℝ) * Complex.I) *
      Complex.exp (((-(Real.pi * Real.smoothTransition (v.re + 1 / 2)) : ℝ) : ℂ) * Complex.I) =
        ((v.im : ℝ) : ℂ) := by
    rw [mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, add_neg_cancel,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  show ((v.re : ℝ) : ℂ) + (((((v.im : ℝ) : ℂ) *
      Complex.exp ((Real.pi * Real.smoothTransition (v.re + 1 / 2) : ℝ) * Complex.I) *
      Complex.exp (((-(Real.pi * Real.smoothTransition (v.re + 1 / 2)) : ℝ) : ℂ) *
        Complex.I)).re : ℝ) : ℂ) * Complex.I = v
  rw [e, Complex.ofReal_re, Complex.re_add_im]

/-- On the first quarter of the window the two strips have the same parametrisation. -/
theorem twistedPoint_of_le {w : ℂ} (h : w.re ≤ -(1 / 2)) : twistedPoint w = stripPoint w := by
  unfold twistedPoint stripPoint
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, mul_one]

/-- On the last quarter of the window the two parametrisations differ by a reflection. -/
theorem twistedPoint_of_ge {w : ℂ} (h : 1 / 2 ≤ w.re) :
    twistedPoint w = stripPoint ((starRingEnd ℂ) w) := by
  unfold twistedPoint stripPoint
  rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one, Complex.exp_pi_mul_I,
    Complex.conj_re, Complex.conj_im, mul_neg, mul_one, Complex.ofReal_neg]

end ComplementaryLemmas.Clasper
