/-
Tests for orbifold metrics with cone angle `π` and for the orbifold cylinder.
-/
import Canon.InstantonFloer.OrbifoldCylinder
import Canon.Knot.Sphere
import Canon.Knot.Standard
import Canon.Lemmas.Knot.SphereBridge
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Tests for the orbifold cylinder

On `ℝ × ℂ` the metric `dt² + |dz|² / (4 |z|)` has cone angle `π` along `ℝ × 0`: pulled back by
`z = w²` it is the Euclidean metric.  The Euclidean metric of `ℝ × ℂ` has not, since its pullback
degenerates at `w = 0`.  The product of a cone metric with the line has cone angle `π` along
`ℝ × K`, which makes the cylinder an orbifold of the same kind one dimension up.
-/


noncomputable section

namespace InstantonFloer

namespace OrbifoldCylinderSanity

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Filter

/-- The axis `ℝ × 0` in `ℝ × ℂ`. -/
def axis : Set (ℝ × ℂ) :=
  {p | p.2 = 0}

/-- The Euclidean form on `ℝ × ℂ`, with the part along `ℂ` multiplied by `c`. -/
def scaledForm (c : ℝ) : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.fst ℝ ℝ ℂ)
      (ContinuousLinearMap.fst ℝ ℝ ℂ) +
    c • (show ℂ →L[ℝ] ℂ →L[ℝ] ℝ from innerSL ℝ).bilinearComp (ContinuousLinearMap.snd ℝ ℝ ℂ)
      (ContinuousLinearMap.snd ℝ ℝ ℂ)

/-- The values of the scaled form. -/
theorem scaledForm_apply (c : ℝ) (v w : ℝ × ℂ) :
    scaledForm c v w = v.1 * w.1 + c * ⟪v.2, w.2⟫ := rfl

/-- The scaled forms are positive definite for positive factors. -/
theorem scaledForm_pos {c : ℝ} (hc : 0 < c) {v : ℝ × ℂ} (hv : v ≠ 0) : 0 < scaledForm c v v := by
  rw [scaledForm_apply, real_inner_self_eq_norm_sq]
  rcases eq_or_ne v.2 0 with h | h
  · have h1 : v.1 ≠ 0 := fun h1 => hv (Prod.ext h1 h)
    have := mul_self_pos.2 h1
    nlinarith [sq_nonneg ‖v.2‖]
  · have := norm_pos_iff.2 h
    nlinarith [mul_self_nonneg v.1, mul_pos hc (pow_pos this 2)]

/-- The scaled forms are symmetric. -/
theorem scaledForm_comm (c : ℝ) (v w : ℝ × ℂ) : scaledForm c v w = scaledForm c w v := by
  rw [scaledForm_apply, scaledForm_apply, real_inner_comm, mul_comm v.1]

/-- The cone metric `dt² + |dz|² / (4 |z|)` of `ℝ × ℂ`. -/
def coneForm (p : ℝ × ℂ) :
    TangentSpace 𝓘(ℝ, ℝ × ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℂ) p →L[ℝ] ℝ :=
  scaledForm (4 * ‖p.2‖)⁻¹

/-- The derivative of `(t, w) ↦ (t, w²)`. -/
theorem hasFDerivAt_squareSnd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (q : F × ℂ) :
    HasFDerivAt (squareSnd F)
      ((ContinuousLinearMap.fst ℝ F ℂ).prod
        ((2 * q.2) • ContinuousLinearMap.snd ℝ F ℂ)) q := by
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).prodMk
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).pow 2)
  refine h.congr_fderiv ?_
  ext v <;> simp [two_mul, add_mul]

/-- The map `(t, w) ↦ (t, w²)` is smooth. -/
theorem contDiff_squareSnd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ContDiff ℝ ∞ (squareSnd F) :=
  contDiff_fst.prodMk (contDiff_snd.pow 2)

/-- The map `(t, w) ↦ (t, w²)` is invariant under the involution `w ↦ -w` of the double
cover. -/
theorem squareSnd_neg {F : Type*} (t : F) (w : ℂ) : squareSnd F (t, -w) = squareSnd F (t, w) :=
  Prod.ext rfl (neg_sq w)

/-- Near each point the identity is a chart. -/
theorem isSmoothChart_refl {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {s : Set V}
    (hs : IsOpen s) :
    IsSmoothChart 𝓘(ℝ, V) ((OpenPartialHomeomorph.refl V).restrOpen s hs) := by
  constructor
  · exact contMDiffOn_id.congr fun _ _ => rfl
  · exact contMDiffOn_id.congr fun _ _ => rfl

/-- A pullback by a map between normed spaces, in terms of the Fréchet derivative. -/
theorem pullbackForm_apply {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (g : ∀ x : W, TangentSpace 𝓘(ℝ, W) x →L[ℝ] TangentSpace 𝓘(ℝ, W) x →L[ℝ] ℝ) (ψ : V → W)
    (q : V) :
    pullbackForm 𝓘(ℝ, W) g ψ q =
      (show W →L[ℝ] W →L[ℝ] ℝ from g (ψ q)).bilinearComp (fderiv ℝ ψ q) (fderiv ℝ ψ q) := by
  rw [pullbackForm, mfderiv_eq_fderiv]

/-- Pulled back by `(t, w) ↦ (t, w²)` off `w = 0`, the cone metric is Euclidean. -/
theorem pullbackForm_coneForm {q : ℝ × ℂ} (hq : q.2 ≠ 0) :
    pullbackForm 𝓘(ℝ, ℝ × ℂ) coneForm (squareSnd ℝ) q = scaledForm 1 := by
  rw [pullbackForm_apply, (hasFDerivAt_squareSnd q).fderiv]
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  show scaledForm (4 * ‖(squareSnd ℝ q).2‖)⁻¹ (v.1, (2 * q.2) • v.2) (w.1, (2 * q.2) • w.2) = _
  rw [scaledForm_apply, scaledForm_apply, smul_eq_mul, smul_eq_mul]
  have hn : 0 < ‖q.2‖ := norm_pos_iff.2 hq
  have h1 : ⟪2 * q.2 * v.2, 2 * q.2 * w.2⟫ = 4 * ‖q.2‖ ^ 2 * ⟪v.2, w.2⟫ := by
    simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [h1, squareSnd, norm_pow]
  field_simp

/-- The cone metric of `ℝ × ℂ` is an orbifold metric of cone angle `π` along the axis. -/
theorem isOrbifoldMetric_coneForm : IsOrbifoldMetric 𝓘(ℝ, ℝ × ℂ) ℝ axis coneForm := by
  have hclosed : IsClosed axis := isClosed_eq continuous_snd continuous_const
  refine ⟨hclosed, fun x hx => ⟨fun v w => ?_, fun v hv => ?_⟩, fun x hx => ?_, fun x hx => ?_⟩
  · exact scaledForm_comm _ v w
  · exact scaledForm_pos (inv_pos.2 (mul_pos four_pos (norm_pos_iff.2 hx))) hv
  · refine ⟨(OpenPartialHomeomorph.refl _).restrOpen axisᶜ hclosed.isOpen_compl,
      isSmoothChart_refl hclosed.isOpen_compl, by simpa using hx, by simp, ?_⟩
    have hfun : ∀ q ∈ axisᶜ, pullbackForm 𝓘(ℝ, ℝ × ℂ) coneForm id q =
        scaledForm (4 * ‖q.2‖)⁻¹ := fun q _ => by
      rw [pullbackForm_apply, fderiv_id]
      rfl
    refine ContDiffOn.congr ?_ fun q hq => hfun q (by simpa using hq)
    have hc : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => (4 * ‖q.2‖)⁻¹) axisᶜ := fun q hq =>
      (((contDiffAt_const.mul ((contDiffAt_norm ℝ hq).comp q contDiffAt_snd)).inv
        (mul_ne_zero four_ne_zero (norm_ne_zero_iff.2 hq)))).contDiffWithinAt
    have hs : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => scaledForm (4 * ‖q.2‖)⁻¹) axisᶜ :=
      contDiffOn_const.add
        (ContDiffOn.congr (((ContinuousLinearMap.id ℝ ℝ).smulRight
          ((show ℂ →L[ℝ] ℂ →L[ℝ] ℝ from innerSL ℝ).bilinearComp (ContinuousLinearMap.snd ℝ ℝ ℂ)
            (ContinuousLinearMap.snd ℝ ℝ ℂ))).contDiff.comp_contDiffOn hc) fun _ _ => rfl)
    exact hs.mono (by simp)
  · refine ⟨OpenPartialHomeomorph.refl _, ⟨contMDiffOn_id, contMDiffOn_id⟩, Set.mem_univ _,
      fun _ _ => Iff.rfl, fun _ => scaledForm 1, contDiffOn_const, fun q _ => ?_⟩
    exact ⟨fun v hv => scaledForm_pos one_pos hv, fun hq => (pullbackForm_coneForm hq).symm⟩

/-- The Euclidean metric of `ℝ × ℂ` is not an orbifold metric of cone angle `π` along the axis:
its pullback under the double cover degenerates at the axis. -/
theorem not_isOrbifoldMetric_euclidean :
    ¬ IsOrbifoldMetric 𝓘(ℝ, ℝ × ℂ) ℝ axis (fun _ => scaledForm 1) := by
  rintro ⟨-, -, -, h⟩
  obtain ⟨φ, ⟨hφ, -⟩, hx, hK, Q, hQ, hQW⟩ := h (0, 0) rfl
  set q₀ := φ.symm (0, 0) with hq₀
  have hs : q₀ ∈ φ.source := φ.map_target hx
  have hw : q₀.2 = 0 := (hK q₀ hs).1 (by rw [hq₀, φ.right_inv hx]; rfl)
  have hsq : squareSnd ℝ q₀ = q₀ := Prod.ext rfl (by simp [squareSnd, hw])
  set W := squareSnd ℝ ⁻¹' φ.source with hW
  have hWo : IsOpen W := φ.open_source.preimage contDiff_squareSnd.continuous
  have hqW : q₀ ∈ W := by simpa [hW, hsq] using hs
  have hφ' : ContDiffOn ℝ ∞ φ φ.source := contMDiffOn_iff_contDiffOn.1 hφ
  have hc : ContDiffOn ℝ ∞ (φ ∘ squareSnd ℝ) W :=
    hφ'.comp contDiff_squareSnd.contDiffOn fun _ h => h
  have hD : ContinuousOn (fderiv ℝ (φ ∘ squareSnd ℝ)) W :=
    hc.continuousOn_fderiv_of_isOpen hWo (by simp)
  set v : ℝ × ℂ := (0, 1)
  set D := fderiv ℝ (φ ∘ squareSnd ℝ) with hDdef
  have hD0 : D q₀ v = 0 := by
    have h1 : DifferentiableAt ℝ φ (squareSnd ℝ q₀) :=
      ((hφ'.differentiableOn (by simp)) _ hqW).differentiableAt (φ.open_source.mem_nhds hqW)
    rw [hDdef, fderiv_comp q₀ h1 (hasFDerivAt_squareSnd q₀).differentiableAt,
      (hasFDerivAt_squareSnd q₀).fderiv]
    simp [v, hw, Prod.mk_zero_zero]
  have hlim : Tendsto (fun s : ℝ => (q₀.1, (s : ℂ))) (𝓝[>] 0) (𝓝 q₀) := by
    have : Tendsto (fun s : ℝ => (q₀.1, (s : ℂ))) (𝓝 0) (𝓝 (q₀.1, ((0 : ℝ) : ℂ))) :=
      (continuous_const.prodMk Complex.continuous_ofReal).tendsto 0
    rw [Complex.ofReal_zero, ← hw] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ s : ℝ in 𝓝[>] 0, Q (q₀.1, (s : ℂ)) v v =
      scaledForm 1 (D (q₀.1, (s : ℂ)) v) (D (q₀.1, (s : ℂ)) v) := by
    filter_upwards [hlim (hWo.mem_nhds hqW), self_mem_nhdsWithin] with s hs hpos
    rw [(hQW _ hs).2 (by simpa using (ne_of_gt hpos))]
    exact congrArg (fun T => T v v)
      (pullbackForm_apply (fun _ => scaledForm 1) (φ ∘ squareSnd ℝ) (q₀.1, (s : ℂ)))
  have hQc : ContinuousAt Q q₀ := hQ.continuousOn.continuousAt (hWo.mem_nhds hqW)
  have hl : Tendsto (fun s : ℝ => Q (q₀.1, (s : ℂ)) v v) (𝓝[>] 0) (𝓝 (Q q₀ v v)) :=
    ((hQc.clm_apply continuousAt_const).clm_apply continuousAt_const).tendsto.comp hlim
  have hDc : ContinuousAt (fun q => scaledForm 1 (D q v) (D q v)) q₀ := by
    have h2 := (hD.continuousAt (hWo.mem_nhds hqW)).clm_apply (continuousAt_const (y := v))
    exact ((scaledForm 1).continuous.continuousAt.comp h2).clm_apply h2
  have hr := hDc.tendsto.comp hlim
  have heq := tendsto_nhds_unique_of_eventuallyEq hl hr hev
  have hpos := (hQW q₀ hqW).1 v (by simp [v])
  rw [heq, hD0] at hpos
  simp at hpos

/-- Composing a smooth field of bilinear forms with fixed linear maps keeps it smooth. -/
theorem contDiffOn_bilinearComp {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {s : Set U} {T : U → W →L[ℝ] W →L[ℝ] ℝ} (hT : ContDiffOn ℝ ∞ T s) (a : V →L[ℝ] W) :
    ContDiffOn ℝ ∞ (fun q => (T q).bilinearComp a a) s := by
  have h : ∀ q, (T q).bilinearComp a a =
      ((ContinuousLinearMap.compL ℝ V W ℝ).flip a).comp ((T q).comp a) := fun q => rfl
  simp_rw [h]
  exact contDiffOn_const.clm_comp (hT.clm_comp contDiffOn_const)

section Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set X}
  {g : ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}

/-- The values of the product metric. -/
theorem cylinderMetric_apply (p : ℝ × X) (v w : ℝ × E) :
    cylinderMetric I g p v w = v.1 * w.1 + g p.2 v.2 w.2 := rfl

/-- The line is orthogonal to the slices and the unit time vector has length one. -/
theorem cylinderMetric_time (p : ℝ × X) (v : E) :
    cylinderMetric I g p ((1, 0) : ℝ × E) ((1, 0) : ℝ × E) = 1 ∧
      cylinderMetric I g p ((1, 0) : ℝ × E) ((0, v) : ℝ × E) = 0 := by
  constructor
  · refine (cylinderMetric_apply p _ _).trans ?_
    show (1 : ℝ) * 1 + g p.2 0 0 = 1
    simp
  · refine (cylinderMetric_apply p _ _).trans ?_
    show (1 : ℝ) * 0 + g p.2 0 v = 0
    rw [map_zero, mul_zero, zero_add]
    rfl

omit [TopologicalSpace X] in
/-- The surface of the cylinder consists of all the translates of `K`. -/
theorem mem_cylinderSurface_iff (t : ℝ) (x : X) : (t, x) ∈ cylinderSurface K ↔ x ∈ K := by
  simp [cylinderSurface]

/-- A product orbifold is unchanged by translations of the line. -/
theorem translate {gZ : ∀ p : ℝ × X,
      TangentSpace (𝓘(ℝ, ℝ).prod I) p →L[ℝ] TangentSpace (𝓘(ℝ, ℝ).prod I) p →L[ℝ] ℝ}
    (h : IsProductOrbifold I F K g gZ) {x : X} (hx : x ∉ K) (s t : ℝ) (v w : ℝ × E) :
    gZ (s, x) v w = gZ (t, x) v w := by
  rw [h.2 _ (mt (mem_cylinderSurface_iff s x).1 hx), h.2 _ (mt (mem_cylinderSurface_iff t x).1 hx)]
  rfl

variable (F) in
/-- The projection `(ℝ × F) × ℂ → F × ℂ` that forgets the time. -/
def forgetTime : ((ℝ × F) × ℂ) →L[ℝ] F × ℂ :=
  ((ContinuousLinearMap.snd ℝ ℝ F).comp (ContinuousLinearMap.fst ℝ (ℝ × F) ℂ)).prod
    (ContinuousLinearMap.snd ℝ (ℝ × F) ℂ)

/-- The time coordinate `(ℝ × F) × ℂ → ℝ`. -/
def timePart : ((ℝ × F) × ℂ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ F).comp (ContinuousLinearMap.fst ℝ (ℝ × F) ℂ)

/-- The product of the line with a chart of `X` modelled on `F × ℂ`. -/
def timesLine (φ : OpenPartialHomeomorph (F × ℂ) X) :
    OpenPartialHomeomorph ((ℝ × F) × ℂ) (ℝ × X) :=
  (Homeomorph.prodAssoc ℝ F ℂ).toOpenPartialHomeomorph.trans
    ((OpenPartialHomeomorph.refl ℝ).prod φ)

omit [NormedSpace ℝ F] in
/-- Where the product chart is defined. -/
theorem mem_timesLine_source (φ : OpenPartialHomeomorph (F × ℂ) X) (q : (ℝ × F) × ℂ) :
    q ∈ (timesLine φ).source ↔ (q.1.2, q.2) ∈ φ.source := by
  simp [timesLine, Homeomorph.prodAssoc, Equiv.prodAssoc]

/-- The product chart is a chart of the cylinder. -/
theorem isSmoothChart_timesLine {φ : OpenPartialHomeomorph (F × ℂ) X}
    (h : IsSmoothChart I φ) : IsSmoothChart (𝓘(ℝ, ℝ).prod I) (timesLine φ) := by
  constructor
  · have h1 : ContMDiffOn 𝓘(ℝ, (ℝ × F) × ℂ) 𝓘(ℝ, ℝ) ∞ timePart (timesLine φ).source :=
      (timePart (F := F)).contMDiff.contMDiffOn
    have h2 : ContMDiffOn 𝓘(ℝ, (ℝ × F) × ℂ) I ∞ (φ ∘ forgetTime F) (timesLine φ).source :=
      h.1.comp (forgetTime F).contMDiff.contMDiffOn fun q hq => (mem_timesLine_source φ q).1 hq
    exact h1.prodMk h2
  · have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, F × ℂ) ∞ (φ.symm ∘ Prod.snd)
        (timesLine φ).target :=
      h.2.comp contMDiff_snd.contMDiffOn fun p hp => by
        simpa [timesLine] using hp
    have h3 := (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := I) (n := ∞) (M := ℝ) (N := X)).contMDiffOn
      (s := (timesLine φ).target)
    have hL : ContDiff ℝ ∞ fun p : ℝ × (F × ℂ) => ((p.1, p.2.1), p.2.2) := by fun_prop
    exact hL.contMDiff.comp_contMDiffOn (h3.prodMk_space h2)

/-- The pullback of the product metric by a map with time part `a`. -/
theorem pullbackForm_cylinderMetric {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : V →L[ℝ] ℝ) {ψ : V → X} {q : V} (hψ : MDifferentiableAt 𝓘(ℝ, V) I ψ q) :
    pullbackForm (𝓘(ℝ, ℝ).prod I) (cylinderMetric I g) (fun p => (a p, ψ p)) q =
      (ContinuousLinearMap.mul ℝ ℝ).bilinearComp a a + pullbackForm I g ψ q := by
  have hd := ((a.hasMFDerivAt (x := q)).prodMk hψ.hasMFDerivAt).mfderiv
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  rw [pullbackForm, hd]
  rfl

/-- The pullback by a map composed with a linear map. -/
theorem pullbackForm_comp {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {ψ : W → X} (L : V →L[ℝ] W) (q : V)
    (hψ : MDifferentiableAt 𝓘(ℝ, W) I ψ (L q)) :
    pullbackForm I g (ψ ∘ L) q = (pullbackForm I g ψ (L q)).bilinearComp L L := by
  have h : mfderiv 𝓘(ℝ, V) I (ψ ∘ L) q = (mfderiv 𝓘(ℝ, W) I ψ (L q)).comp L :=
    (hψ.hasMFDerivAt.comp q (L.hasMFDerivAt (x := q))).mfderiv
  rw [pullbackForm, h]
  rfl

/-- The pullback of the product metric by a map that is linear in the time and factors through
a linear map. -/
theorem pullbackForm_cylinderMetric_comp {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {ψ : W → X} (a : V →L[ℝ] ℝ) (L : V →L[ℝ] W) (q : V)
    (hψ : MDifferentiableAt 𝓘(ℝ, W) I ψ (L q)) {T : W →L[ℝ] W →L[ℝ] ℝ}
    (hT : T = pullbackForm I g ψ (L q)) :
    pullbackForm (𝓘(ℝ, ℝ).prod I) (cylinderMetric I g) (fun p => (a p, ψ (L p))) q =
      (ContinuousLinearMap.mul ℝ ℝ).bilinearComp a a + T.bilinearComp L L := by
  rw [hT, ← pullbackForm_comp L q hψ]
  exact pullbackForm_cylinderMetric a
    (hψ.comp q L.differentiableAt.mdifferentiableAt)

/-- The cylinder over an orbifold of cone angle `π` along `K`, with the product metric, is an
orbifold of cone angle `π` along the surface `ℝ × K`. -/
theorem isOrbifoldMetric_cylinderMetric (h : IsOrbifoldMetric I F K g) :
    IsOrbifoldMetric (𝓘(ℝ, ℝ).prod I) (ℝ × F) (cylinderSurface K) (cylinderMetric I g) := by
  obtain ⟨hc, hpos, hoff, hon⟩ := h
  refine ⟨isClosed_univ.prod hc, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · have hx : p.2 ∉ K := mt (mem_cylinderSurface_iff p.1 p.2).2 hp
    refine ⟨fun v w => ?_, fun v hv => ?_⟩
    · refine (cylinderMetric_apply p v w).trans (Eq.trans ?_ (cylinderMetric_apply p w v).symm)
      exact congrArg₂ (· + ·) (mul_comm _ _) ((hpos _ hx).1 _ _)
    · refine lt_of_lt_of_eq ?_ (cylinderMetric_apply p v v).symm
      rcases eq_or_ne v.2 0 with h2 | h2
      · have h1 : v.1 ≠ 0 := fun h1 => hv (Prod.ext h1 h2)
        have h3 : g p.2 v.2 v.2 = 0 :=
          (congrArg (fun u => g p.2 v.2 u) h2).trans (map_zero (g p.2 v.2))
        exact lt_of_lt_of_eq (mul_self_pos.2 h1) (by rw [h3, add_zero])
      · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) ((hpos _ hx).2 _ h2)
  · have hx : p.2 ∉ K := mt (mem_cylinderSurface_iff p.1 p.2).2 hp
    obtain ⟨φ, hφ, hpt, hsub, hsm⟩ := hoff _ hx
    refine ⟨(OpenPartialHomeomorph.refl ℝ).prod φ, ⟨?_, ?_⟩, by simp [hpt], ?_, ?_⟩
    · have h1 := (ContinuousLinearMap.fst ℝ ℝ E).contMDiff (n := ∞)
      have h2 : ContMDiffOn 𝓘(ℝ, ℝ × E) I ∞ (φ ∘ Prod.snd)
          ((OpenPartialHomeomorph.refl ℝ).prod φ).source :=
        hφ.1.comp (ContinuousLinearMap.snd ℝ ℝ E).contMDiff.contMDiffOn fun q hq => by
          simpa using hq
      exact h1.contMDiffOn.prodMk h2
    · have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E) ∞ (φ.symm ∘ Prod.snd)
          ((OpenPartialHomeomorph.refl ℝ).prod φ).target :=
        hφ.2.comp contMDiff_snd.contMDiffOn fun q hq => by simpa using hq
      exact contMDiff_fst.contMDiffOn.prodMk_space h2
    · rintro q hq hqS
      exact hsub (show q.2 ∈ φ.target by simpa using hq) hqS.2
    · have hfst : ContDiffOn ℝ ∞ (fun _ : ℝ × E =>
          (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.fst ℝ ℝ E)
            (ContinuousLinearMap.fst ℝ ℝ E)) (Set.univ ×ˢ φ.source) := contDiffOn_const
      have hsnd : ContDiffOn ℝ ∞ (fun q : ℝ × E => (pullbackForm I g φ q.2).bilinearComp
          (ContinuousLinearMap.snd ℝ ℝ E) (ContinuousLinearMap.snd ℝ ℝ E))
          (Set.univ ×ˢ φ.source) := by
        have := hsm.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := E) (n := ∞)).contDiffOn
          fun q (hq : q ∈ Set.univ ×ˢ φ.source) => hq.2
        exact contDiffOn_bilinearComp this _
      refine ((hfst.add hsnd).congr fun q hq => ?_).mono (by simp)
      have hd : MDifferentiableAt 𝓘(ℝ, E) I φ q.2 :=
        (hφ.1.contMDiffAt (φ.open_source.mem_nhds hq.2)).mdifferentiableAt (by simp)
      have hd' : MDifferentiableAt 𝓘(ℝ, ℝ × E) I (φ ∘ Prod.snd) q :=
        hd.comp q (ContinuousLinearMap.snd ℝ ℝ E).differentiableAt.mdifferentiableAt
      refine (pullbackForm_cylinderMetric (g := g) (ContinuousLinearMap.fst ℝ ℝ E) hd').trans ?_
      exact congrArg (HAdd.hAdd ((ContinuousLinearMap.mul ℝ ℝ).bilinearComp
        (ContinuousLinearMap.fst ℝ ℝ E) (ContinuousLinearMap.fst ℝ ℝ E)))
        (pullbackForm_comp (g := g) (ContinuousLinearMap.snd ℝ ℝ E) q hd)
  · obtain ⟨φ, hφ, hpt, hK, Q, hQ, hQW⟩ := hon p.2 hp.2
    refine ⟨timesLine φ, isSmoothChart_timesLine hφ, by simp [timesLine, hpt], fun q hq => ?_,
      fun q => (ContinuousLinearMap.mul ℝ ℝ).bilinearComp timePart timePart +
        (Q (forgetTime F q)).bilinearComp (forgetTime F) (forgetTime F), ?_, fun q hq => ?_⟩
    · exact (mem_cylinderSurface_iff _ _).trans (hK _ ((mem_timesLine_source φ q).1 hq))
    · have := hQ.comp (forgetTime F).contDiff.contDiffOn
        fun q (hq : q ∈ squareSnd (ℝ × F) ⁻¹' (timesLine φ).source) =>
          (mem_timesLine_source φ _).1 hq
      exact contDiffOn_const.add (contDiffOn_bilinearComp this _)
    · have hq' : squareSnd F (forgetTime F q) ∈ φ.source :=
        (mem_timesLine_source φ (squareSnd (ℝ × F) q)).1 hq
      refine ⟨fun v hv => ?_, fun hw => ?_⟩
      · show 0 < timePart v * timePart v + Q (forgetTime F q) (forgetTime F v) (forgetTime F v)
        rcases eq_or_ne (forgetTime F v) 0 with h2 | h2
        · have h1 : timePart v ≠ 0 := fun h1 =>
            hv (Prod.ext (Prod.ext h1 (congrArg (fun z : F × ℂ => z.1) h2))
              (congrArg (fun z : F × ℂ => z.2) h2))
          simpa [h2] using mul_self_pos.2 h1
        · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) ((hQW _ hq').1 _ h2)
      · have hd : MDifferentiableAt 𝓘(ℝ, F × ℂ) I (φ ∘ squareSnd F) (forgetTime F q) :=
          ((hφ.1.contMDiffAt (φ.open_source.mem_nhds hq')).mdifferentiableAt (by simp)).comp _
            (hasFDerivAt_squareSnd _).differentiableAt.mdifferentiableAt
        have hmap : (fun p => (timePart p, (φ ∘ squareSnd F) (forgetTime F p))) =
            (timesLine φ : (ℝ × F) × ℂ → ℝ × X) ∘ squareSnd (ℝ × F) := funext fun _ => rfl
        have key := pullbackForm_cylinderMetric_comp (g := g) (timePart (F := F)) (forgetTime F) q
          hd ((hQW (forgetTime F q) hq').2 hw)
        rw [hmap] at key
        exact key.symm

/-- With the product metric the cylinder is the product orbifold, and every product orbifold has
cone angle `π` along the surface. -/
theorem isProductOrbifold_cylinderMetric (h : IsOrbifoldMetric I F K g) :
    IsProductOrbifold I F K g (cylinderMetric I g) :=
  ⟨h, fun _ _ => rfl⟩

end Cylinder

/-- The cylinder over the local model is a product orbifold and an orbifold one dimension up. -/
theorem coneForm_cylinder :
    IsProductOrbifold 𝓘(ℝ, ℝ × ℂ) ℝ axis coneForm (cylinderMetric 𝓘(ℝ, ℝ × ℂ) coneForm) ∧
      IsOrbifoldMetric (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℂ)) (ℝ × ℝ) (cylinderSurface axis)
        (cylinderMetric 𝓘(ℝ, ℝ × ℂ) coneForm) :=
  ⟨isProductOrbifold_cylinderMetric isOrbifoldMetric_coneForm,
    isOrbifoldMetric_cylinderMetric isOrbifoldMetric_coneForm⟩

/-- The Euclidean cylinder is the product orbifold of no cone metric along the axis. -/
theorem not_isProductOrbifold_euclidean :
    ¬ IsProductOrbifold 𝓘(ℝ, ℝ × ℂ) ℝ axis (fun _ => scaledForm 1)
      (cylinderMetric 𝓘(ℝ, ℝ × ℂ) fun _ => scaledForm 1) :=
  fun h => not_isOrbifoldMetric_euclidean h.1

/-! ### The surface of the cylinder -/

section CylinderSurface

variable {Y : Type}

/-- The slice of `S = ℝ × K` at every time `t` is `K`. -/
theorem preimage_mk_cylinderSurface (K : Set Y) (t : ℝ) :
    (fun y => (t, y)) ⁻¹' cylinderSurface K = K := by
  ext y
  simp [cylinderSurface]

/-- `S` is invariant under the translations of the line. -/
theorem preimage_translate_cylinderSurface (K : Set Y) (s : ℝ) :
    (fun p : ℝ × Y => (p.1 + s, p.2)) ⁻¹' cylinderSurface K = cylinderSurface K := by
  ext p
  simp [cylinderSurface]

variable [TopologicalSpace Y]

/-- `S = ℝ × K` as a space: the surface is the product of the line with `K`. -/
def cylinderSurfaceHomeomorph (K : Set Y) : cylinderSurface K ≃ₜ ℝ × K :=
  (Homeomorph.Set.prod Set.univ K).trans ((Homeomorph.Set.univ ℝ).prodCongr (Homeomorph.refl K))

/-- The homeomorphism `S ≃ ℝ × K` sends `(t, y)` to `(t, y)`. -/
theorem cylinderSurfaceHomeomorph_apply (K : Set Y) (x : cylinderSurface K) :
    cylinderSurfaceHomeomorph K x = (x.1.1, ⟨x.1.2, x.2.2⟩) :=
  rfl

/-- `S` is closed in `Z = ℝ × Y` exactly when `K` is closed in `Y`. -/
theorem isClosed_cylinderSurface_iff (K : Set Y) : IsClosed (cylinderSurface K) ↔ IsClosed K := by
  constructor
  · intro h
    rw [← preimage_mk_cylinderSurface K 0]
    exact h.preimage (Continuous.prodMk_right 0)
  · intro h
    exact isClosed_univ.prod h

/-- `S` is not compact when `K` is not empty: the cylinder is not a closed pair. -/
theorem not_isCompact_cylinderSurface {K : Set Y} (hK : K.Nonempty) :
    ¬ IsCompact (cylinderSurface K) := by
  intro h
  obtain ⟨y, hy⟩ := hK
  have h1 : IsCompact (Prod.fst '' cylinderSurface K) := h.image continuous_fst
  have h2 : Prod.fst '' cylinderSurface K = (Set.univ : Set ℝ) := by
    ext t
    simp only [Set.mem_image, Set.mem_univ, iff_true]
    exact ⟨(t, y), ⟨Set.mem_univ _, hy⟩, rfl⟩
  rw [h2] at h1
  exact noncompact_univ ℝ h1

end CylinderSurface

section Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y] {n : ℕ}

/-- The source's case: for a link `K` in a manifold `Y`, the surface `S` is swept out by the
components of the link, `S = {(s, K_i(t))}`. -/
theorem cylinderSurface_carrier (L : Knot.Link I Y n) :
    cylinderSurface L.carrier = Set.range fun q : ℝ × Fin n × ℝ => (q.1, L q.2.1 q.2.2) := by
  ext p
  simp only [cylinderSurface, Knot.Link.carrier, Set.mem_prod, Set.mem_univ, true_and,
    Set.mem_iUnion, Set.mem_range, Prod.exists]
  constructor
  · rintro ⟨i, t, h⟩
    exact ⟨p.1, i, t, Prod.ext rfl h⟩
  · rintro ⟨s, i, t, h⟩
    exact ⟨i, t, congrArg Prod.snd h⟩

/-- The image of a link is compact. -/
theorem isCompact_carrier (L : Knot.Link I Y n) : IsCompact L.carrier := by
  have h : L.carrier = ⋃ i, L i '' Set.Icc 0 (2 * Real.pi) := by
    ext y
    simp only [Knot.Link.carrier, Set.mem_iUnion, Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨i, t, rfl⟩
      obtain ⟨u, hu, hut⟩ := (L.periodic i).exists_mem_Ico₀ (by positivity) t
      exact ⟨i, u, ⟨hu.1, hu.2.le⟩, hut.symm⟩
    · rintro ⟨i, t, -, rfl⟩
      exact ⟨i, t, rfl⟩
  rw [h]
  exact isCompact_iUnion fun i => isCompact_Icc.image (L.contMDiff i).continuous

/-- For a link in a Hausdorff manifold the surface `S = ℝ × K` is closed in `Z = ℝ × Y`. -/
theorem isClosed_cylinderSurface_carrier [T2Space Y] (L : Knot.Link I Y n) :
    IsClosed (cylinderSurface L.carrier) :=
  (isClosed_cylinderSurface_iff _).mpr (isCompact_carrier L).isClosed

/-- The image of a knot in a Hausdorff manifold is a circle. -/
theorem nonempty_carrier_homeomorph_addCircle [T2Space Y] (L : Knot.Link I Y 1) :
    Nonempty (L.carrier ≃ₜ AddCircle (2 * Real.pi)) := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let f : AddCircle (2 * Real.pi) → Y := (L.periodic 0).lift
  have hf : Continuous f := continuous_quot_lift _ (L.contMDiff 0).continuous
  have hinj : Function.Injective f := by
    intro a b hab
    induction a using QuotientAddGroup.induction_on with | _ s => ?_
    induction b using QuotientAddGroup.induction_on with | _ t => ?_
    obtain ⟨-, k, hk⟩ := L.injective (i := 0) (j := 0) (s := s) (t := t) hab
    refine (QuotientAddGroup.eq_iff_sub_mem).mpr ?_
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, by rw [hk, zsmul_eq_mul]⟩
  have hrange : Set.range f = L.carrier := by
    ext y
    simp only [Knot.Link.carrier, Set.mem_range, Set.mem_iUnion]
    constructor
    · rintro ⟨a, rfl⟩
      induction a using QuotientAddGroup.induction_on with | _ s => ?_
      exact ⟨0, s, rfl⟩
    · rintro ⟨i, s, rfl⟩
      exact ⟨(s : AddCircle (2 * Real.pi)), by rw [Subsingleton.elim i 0]; rfl⟩
  exact ⟨((hf.isClosedEmbedding hinj).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hrange)).symm⟩

/-- For a knot `K` in a Hausdorff manifold, the surface `S = ℝ × K` is an open cylinder: it is
homeomorphic to the product of the line with a circle. -/
theorem nonempty_cylinderSurface_homeomorph [T2Space Y] (L : Knot.Link I Y 1) :
    Nonempty (cylinderSurface L.carrier ≃ₜ ℝ × AddCircle (2 * Real.pi)) := by
  obtain ⟨e⟩ := nonempty_carrier_homeomorph_addCircle L
  exact ⟨(cylinderSurfaceHomeomorph L.carrier).trans ((Homeomorph.refl ℝ).prodCongr e)⟩

end Link

/-- The unknot in the closed 3-manifold `S³ = ℝ³ ∪ {∞}`: the surface `S = ℝ × K` of the cylinder
`ℝ × (S³, K)` is a closed subset of `ℝ × S³`, an open cylinder `ℝ × S¹`, and not compact. -/
theorem cylinderSurface_unknot :
    IsClosed (cylinderSurface Knot.unknot.toSphere.carrier) ∧
      ¬ IsCompact (cylinderSurface Knot.unknot.toSphere.carrier) ∧
      Nonempty (cylinderSurface Knot.unknot.toSphere.carrier ≃ₜ ℝ × AddCircle (2 * Real.pi)) :=
  ⟨isClosed_cylinderSurface_carrier _,
    not_isCompact_cylinderSurface ⟨_, Set.mem_iUnion.mpr ⟨0, 0, rfl⟩⟩,
    nonempty_cylinderSurface_homeomorph _⟩

/-- The pole of the 3-sphere does not lie on the unknot of `S³ = ℝ³ ∪ {∞}`: no point of the line
`ℝ × {∞}` lies on the surface `S`, while the whole line over a point of the knot does. -/
theorem cylinderSurface_unknot_mem (t : ℝ) :
    (t, Knot.spherePole) ∉ cylinderSurface Knot.unknot.toSphere.carrier ∧
      (t, Knot.unknot.toSphere 0 0) ∈ cylinderSurface Knot.unknot.toSphere.carrier := by
  refine ⟨fun h => ?_, Set.mem_univ _, Set.mem_iUnion.mpr ⟨0, 0, rfl⟩⟩
  have h1 : Knot.spherePole ∈ Knot.unknot.toSphere.carrier := h.2
  simp only [Knot.Link.carrier, Set.mem_iUnion, Set.mem_range, Knot.Link.toSphere_apply] at h1
  obtain ⟨i, s, hs⟩ := h1
  have h2 : Knot.spherePole ∈ Set.range Knot.stereoInv := ⟨_, hs⟩
  rw [Knot.range_stereoInv_eq_compl_pole] at h2
  exact h2 rfl

end OrbifoldCylinderSanity

end InstantonFloer

end
