/-
Continuous vector fields and quartic sections on a Riemann surface, read in charts.
-/
import Canon.Lemmas.FloerAnalysis.IND.RegionDefining

/-!
# Fields and quartic sections

A vector field is given by its component in the chart at each point; in a chart it is multiplied
by the derivative of the change of charts, and a section of the fourth power of the tangent
bundle by the fourth power of that derivative.  Gradients of smooth functions are such fields,
two fields that are independent on a connected set have one orientation there, and so have the
two coordinates of a real chart.

## Main results

* `FloerAnalysis.RegionIndex.isField_gradient`: gradients are continuous fields.
* `FloerAnalysis.RegionIndex.exists_sign`: independent fields have one orientation.
* `FloerAnalysis.RegionIndex.im_conj_chartGradient_ne_zero`: the coordinates of a real chart are
  independent.
-/

noncomputable section

namespace FloerAnalysis

namespace RegionIndex

open Set Filter
open scoped Manifold ContDiff Topology ComplexConjugate

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The components `v` form a continuous vector field on `O`. -/
def IsField (v : S → ℂ) (O : Set S) : Prop :=
  ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
    ContinuousOn (fun p => toChart φ p * v p) (φ.source ∩ O)

/-- The components `σ` form a continuous section of the fourth power of the tangent bundle on
`O`. -/
def IsQuartic (σ : S → ℂ) (O : Set S) : Prop :=
  ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
    ContinuousOn (fun p => toChart φ p ^ 4 * σ p) (φ.source ∩ O)

/-- A field restricts. -/
theorem IsField.mono {v : S → ℂ} {O O' : Set S} (h : IsField v O) (hO : O' ⊆ O) :
    IsField v O' :=
  fun φ hφ => (h φ hφ).mono (inter_subset_inter_right _ hO)

/-- The product of a field with a continuous real function is a field. -/
theorem IsField.real_mul {v : S → ℂ} {O : Set S} (h : IsField v O) {f : S → ℝ}
    (hf : ContinuousOn f O) : IsField (fun p => (f p : ℂ) * v p) O := fun φ hφ =>
  (((Complex.continuous_ofReal.comp_continuousOn hf).mono inter_subset_right).mul
    (h φ hφ)).congr fun p _ => by simp only [Pi.mul_apply, Function.comp_apply]; ring

/-- Sums of fields are fields. -/
theorem IsField.add {v v' : S → ℂ} {O : Set S} (h : IsField v O) (h' : IsField v' O) :
    IsField (fun p => v p + v' p) O := fun φ hφ =>
  ((h φ hφ).add (h' φ hφ)).congr fun p _ => by simp only [Pi.add_apply]; ring

/-- The fourth power of a field, times a continuous real function, is a quartic section. -/
theorem IsField.quartic {v : S → ℂ} {O : Set S} (h : IsField v O) {f : S → ℝ}
    (hf : ContinuousOn f O) : IsQuartic (fun p => (f p : ℂ) * v p ^ 4) O := fun φ hφ =>
  (((Complex.continuous_ofReal.comp_continuousOn hf).mono inter_subset_right).mul
    ((h φ hφ).pow 4)).congr fun p _ => by
      simp only [Pi.mul_apply, Pi.pow_apply, Function.comp_apply]; ring

/-- Quartic sections are determined by their components. -/
theorem IsQuartic.congr {σ σ' : S → ℂ} {O : Set S} (h : IsQuartic σ O)
    (he : ∀ p ∈ O, σ' p = σ p) : IsQuartic σ' O := fun φ hφ =>
  (h φ hφ).congr fun p hp => by simp only [he p hp.2]

/-- A section that agrees with a quartic section near each point of `O` is one on `O`. -/
theorem isQuartic_of_forall_exists {σ : S → ℂ} {O : Set S}
    (h : ∀ p ∈ O, ∃ V, IsOpen V ∧ p ∈ V ∧ IsQuartic σ V) : IsQuartic σ O := fun φ hφ p hp => by
  obtain ⟨V, hV, hpV, hσ⟩ := h p hp.2
  exact ((hσ φ hφ).continuousAt ((φ.open_source.inter hV).mem_nhds ⟨hp.1, hpV⟩))
    |>.continuousWithinAt

variable [RiemannSurface S]

/-- The gradient of a continuously differentiable function is a field. -/
theorem isField_gradient {k f : S → ℝ} (hk : IsConformalFactor k) {U : Set S} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 f U) : IsField (gradient k f) U :=
  fun _ hφ => continuousOn_gradient hk hU hf hφ

/-- The rule for the gradient of a product. -/
theorem gradient_mul {k f g : S → ℝ} {p : S} (hf : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 f p)
    (hg : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 g p) :
    gradient k (fun x => f x * g x) p = f p * gradient k g p + g p * gradient k f p := by
  have hdf := differentiableAt_comp_symm hf (chartAt_mem p) (mem_chart_source ℂ p)
  have hdg := differentiableAt_comp_symm hg (chartAt_mem p) (mem_chart_source ℂ p)
  have h : chartGradient (fun x => f x * g x) p =
      f p * chartGradient g p + g p * chartGradient f p := by
    refine eq_dualVector fun v => ?_
    rw [show (fun x => f x * g x) ∘ (chartAt ℂ p).symm =
      fun z => (f ∘ (chartAt ℂ p).symm) z * (g ∘ (chartAt ℂ p).symm) z from rfl,
      (hdf.hasFDerivAt.fun_mul hdg.hasFDerivAt).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, chartGradient, Function.comp_apply,
      (chartAt ℂ p).left_inv (mem_chart_source ℂ p), apply_eq_re, map_add, map_mul,
      Complex.conj_ofReal, add_mul, Complex.add_re, mul_assoc, Complex.re_ofReal_mul]
  rw [gradient, h, gradient, gradient]
  ring

omit [RiemannSurface S] in
/-- The gradient is the conformal factor times the flat gradient, so a real factor between two
gradients is one between the flat gradients. -/
theorem im_conj_gradient (k f g : S → ℝ) (p : S) :
    (conj (gradient k f p) * gradient k g p).im =
      k p ^ 2 * (conj (chartGradient f p) * chartGradient g p).im := by
  simp only [gradient, map_mul, Complex.conj_ofReal]
  rw [show (k p : ℂ) * conj (chartGradient f p) * ((k p : ℂ) * chartGradient g p) =
    ((k p ^ 2 : ℝ) : ℂ) * (conj (chartGradient f p) * chartGradient g p) by push_cast; ring,
    Complex.im_ofReal_mul]

/-- Two fields that are independent at every point of a connected set have one orientation
there. -/
theorem exists_sign {A B : S → ℂ} {O D : Set S} (hA : IsField A O) (hB : IsField B O)
    (hO : IsOpen O) (hDO : D ⊆ O) (hD : IsPreconnected D)
    (h : ∀ p ∈ D, (conj (A p) * B p).im ≠ 0) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ p ∈ D, 0 < e * (conj (A p) * B p).im := by
  set pos : ℝ → Set S := fun e => {p | p ∈ O ∧ 0 < e * (conj (A p) * B p).im} with hpos
  have hopen : ∀ e, IsOpen (pos e) := fun e => isOpen_iff_mem_nhds.2 fun p ⟨hpO, hp⟩ => by
    set φ := chartAt ℂ p with hφ
    have hmem : φ.source ∩ O ∈ 𝓝 p :=
      (φ.open_source.inter hO).mem_nhds ⟨mem_chart_source ℂ p, hpO⟩
    have hkey : ∀ q, (conj (toChart φ q * A q) * (toChart φ q * B q)).im =
        Complex.normSq (toChart φ q) * (conj (A q) * B q).im := fun q => by
      rw [map_mul, show conj (toChart φ q) * conj (A q) * (toChart φ q * B q) =
        conj (toChart φ q) * toChart φ q * (conj (A q) * B q) by ring,
        ← Complex.normSq_eq_conj_mul_self, Complex.im_ofReal_mul]
    have hc : ContinuousOn (fun q => e * (conj (toChart φ q * A q) * (toChart φ q * B q)).im)
        (φ.source ∩ O) :=
      continuousOn_const.mul (Complex.continuous_im.comp_continuousOn
        ((Complex.continuous_conj.comp_continuousOn (hA φ (chartAt_mem p))).mul
          (hB φ (chartAt_mem p))))
    have h0 : 0 < e * (conj (toChart φ p * A p) * (toChart φ p * B p)).im := by
      rw [hkey, mul_left_comm]
      exact mul_pos (Complex.normSq_pos.2
        (toChart_ne_zero (chartAt_mem p) (mem_chart_source ℂ p))) hp
    filter_upwards [hmem, (hc.continuousAt hmem).eventually (lt_mem_nhds h0)] with q hq hlt
    rw [hkey, mul_left_comm] at hlt
    exact ⟨hq.2, pos_of_mul_pos_right hlt (Complex.normSq_nonneg _)⟩
  by_cases hne : (D ∩ pos 1).Nonempty
  · refine ⟨1, Or.inl rfl, fun p hp => (hD.subset_left_of_subset_union (hopen 1) (hopen (-1))
      (disjoint_left.2 fun q hq hq' => ?_) (fun q hq => ?_) hne hp).2⟩
    · linarith [hq.2, hq'.2]
    · rcases lt_or_gt_of_ne (h q hq) with hlt | hlt
      · exact Or.inr ⟨hDO hq, by linarith⟩
      · exact Or.inl ⟨hDO hq, by linarith⟩
  · refine ⟨-1, Or.inr rfl, fun p hp => ?_⟩
    rcases lt_or_gt_of_ne (h p hp) with hlt | hlt
    · linarith
    · exact absurd ⟨p, hp, hDO hp, by linarith⟩ hne

/-- The differential of a real chart is, in the chart at the point, injective. -/
theorem injective_fderiv_chart {w : OpenPartialHomeomorph S ℂ}
    (hw : w ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S) {p : S} (hp : p ∈ w.source) :
    DifferentiableAt ℝ (w ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) ∧
      Function.Injective (fderiv ℝ (w ∘ (chartAt ℂ p).symm) (chartAt ℂ p p)) := by
  set φ := chartAt ℂ p with hφ
  have hps := mem_chart_source ℂ p
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (w ∘ φ.symm) (φ p) := by
    refine ContMDiffAt.comp (φ p) ?_ ((contMDiffOn_chart_symm (x := p)).contMDiffAt
      (φ.open_target.mem_nhds (φ.map_source hps)))
    rw [φ.left_inv hps]
    exact (contMDiffAt_of_mem_maximalAtlas hw hp).of_le (by simp)
  have hd : DifferentiableAt ℝ (w ∘ φ.symm) (φ p) :=
    (contMDiffAt_iff_contDiffAt.1 h1).differentiableAt one_ne_zero
  have hval : (w ∘ φ.symm) (φ p) = w p := by simp [φ.left_inv hps]
  have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (φ ∘ w.symm) (w p) := by
    refine ContMDiffAt.comp (w p) ?_
      ((contMDiffAt_symm_of_mem_maximalAtlas hw (w.map_source hp)).of_le (by simp))
    rw [w.left_inv hp]
    exact (contMDiffOn_chart (x := p)).contMDiffAt (φ.open_source.mem_nhds hps)
  have hd2 : DifferentiableAt ℝ (φ ∘ w.symm) (w p) :=
    (contMDiffAt_iff_contDiffAt.1 h2).differentiableAt one_ne_zero
  have hid : (φ ∘ w.symm) ∘ (w ∘ φ.symm) =ᶠ[𝓝 (φ p)] id := by
    filter_upwards [φ.open_target.mem_nhds (φ.map_source hps),
      (φ.continuousAt_symm (φ.map_source hps)).preimage_mem_nhds
        (w.open_source.mem_nhds (by rwa [φ.left_inv hps]))] with z hz hzw
    simp [w.left_inv hzw, φ.right_inv hz]
  have hcomp : HasFDerivAt ((φ ∘ w.symm) ∘ (w ∘ φ.symm))
      ((fderiv ℝ (φ ∘ w.symm) (w p)).comp (fderiv ℝ (w ∘ φ.symm) (φ p))) (φ p) := by
    refine HasFDerivAt.comp (φ p) ?_ hd.hasFDerivAt
    rw [hval]
    exact hd2.hasFDerivAt
  have heq := (hid.hasFDerivAt_iff.1 hcomp).unique (hasFDerivAt_id (φ p))
  refine ⟨hd, fun u v huv => ?_⟩
  have hu := DFunLike.congr_fun heq u
  have hv := DFunLike.congr_fun heq v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hu hv
  rw [← hu, huv, hv]

/-- The flat gradient of a coordinate of a real chart. -/
theorem apply_chartGradient {w : OpenPartialHomeomorph S ℂ}
    (hw : w ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S) {p : S} (hp : p ∈ w.source) (v : ℂ) :
    (conj (chartGradient (fun q => (w q).re) p) * v).re =
        (fderiv ℝ (w ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) v).re ∧
      (conj (chartGradient (fun q => (w q).im) p) * v).re =
        (fderiv ℝ (w ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) v).im := by
  have h := (injective_fderiv_chart hw hp).1.hasFDerivAt
  have hre := (Complex.reCLM.hasFDerivAt (x := (w ∘ (chartAt ℂ p).symm) (chartAt ℂ p p))).comp
    (chartAt ℂ p p) h
  have him := (Complex.imCLM.hasFDerivAt (x := (w ∘ (chartAt ℂ p).symm) (chartAt ℂ p p))).comp
    (chartAt ℂ p p) h
  constructor <;> rw [chartGradient, ← apply_eq_re]
  · rw [show (fun q => (w q).re) ∘ (chartAt ℂ p).symm =
      Complex.reCLM ∘ (w ∘ (chartAt ℂ p).symm) from rfl, hre.fderiv]
    rfl
  · rw [show (fun q => (w q).im) ∘ (chartAt ℂ p).symm =
      Complex.imCLM ∘ (w ∘ (chartAt ℂ p).symm) from rfl, him.fderiv]
    rfl

/-- The flat gradients of the two coordinates of a real chart are independent. -/
theorem im_conj_chartGradient_ne_zero {w : OpenPartialHomeomorph S ℂ}
    (hw : w ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S) {p : S} (hp : p ∈ w.source) :
    (conj (chartGradient (fun q => (w q).re) p) * chartGradient (fun q => (w q).im) p).im ≠ 0 := by
  intro h0
  set gx := chartGradient (fun q => (w q).re) p with hgx
  set gy := chartGradient (fun q => (w q).im) p with hgy
  obtain ⟨v, hv, h1, h2⟩ : ∃ v : ℂ, v ≠ 0 ∧ (conj gx * v).re = 0 ∧ (conj gy * v).re = 0 := by
    by_cases hx : gx = 0
    · by_cases hy : gy = 0
      · exact ⟨1, one_ne_zero, by simp [hx], by simp [hy]⟩
      · exact ⟨Complex.I * gy, mul_ne_zero Complex.I_ne_zero hy, by simp [hx],
          by simp [Complex.mul_re]; ring⟩
    · refine ⟨Complex.I * gx, mul_ne_zero Complex.I_ne_zero hx, by simp [Complex.mul_re]; ring, ?_⟩
      simp [Complex.mul_im] at h0
      simp [Complex.mul_re]
      linarith
  obtain ⟨hre, him⟩ := apply_chartGradient hw hp v
  refine hv ((injective_fderiv_chart hw hp).2 ?_)
  rw [map_zero]
  exact Complex.ext (by rw [← hre]; exact h1) (by rw [← him]; exact h2)

omit [RiemannSurface S] in
/-- The coordinates of a real chart are smooth on its source. -/
theorem contMDiffOn_coordinates {w : OpenPartialHomeomorph S ℂ}
    (hw : w ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun q => (w q).re) w.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun q => (w q).im) w.source :=
  ⟨Complex.reCLM.contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas hw),
    Complex.imCLM.contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas hw)⟩

end RegionIndex

end FloerAnalysis

end
