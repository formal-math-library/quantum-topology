import Canon.Lemmas.FurtherTheorems.HyperkahlerWeights.CurvatureWeights
import Canon.Lemmas.FurtherTheorems.HyperkahlerWeights.CurvedWeights
import Canon.Lemmas.FurtherTheorems.HyperkahlerWeights.ThetaGraph
import Canon.Lemmas.RozanskyWitten.Bivector
import Canon.Lemmas.RozanskyWitten.ProductWeightSystem
import Canon.FurtherTheorems.HyperkahlerWeights
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Tests for hyper-Kähler metrics and the weights of their curvature

The flat metric of a complex torus of dimension two, and a metric on a half-space of `ℂ²` that is
not flat, are hyper-Kähler with the form `dz₁ ∧ dz₂`; the Kähler metric `exp |z₁|² |dz₁|² + |dz₂|²`
is not hyper-Kähler. The complex dimension is even, the form is holomorphic symplectic, the second
complex structure is determined by the metric and the form, and there is a sphere of parallel
complex structures. The lowered curvature is unique and totally symmetric, zero for the torus and
not zero for the half-space. Every diagram has exactly one form; it is closed, and it changes its
sign when two half-edges at a vertex are exchanged. The form of the theta graph is not zero for the
half-space. The curvature of every hyper-Kähler metric has exactly one weight system, and it is that
of the Atiyah class, because the lowered curvature represents this class.
-/

noncomputable section

namespace FurtherTheorems.HyperkahlerWeightsSanity

open Bundle Manifold Riemannian RozanskyWitten HyperkahlerWeights HyperkahlerWeights.SemiFlat
open Complex (I)
open scoped Manifold ContDiff DirectSum ComplexConjugate Topology

set_option maxSynthPendingDepth 3

/-- On a manifold whose changes of coordinates are translations a field of endomorphisms in
coordinates is the field itself. -/
theorem endomorphismInChart_eventuallyEq {X : Type*} [TopologicalSpace X] [ChartedSpace (Coord 2) X]
    [IsManifold 𝓘(ℂ, Coord 2) ω X] (hX : HasTranslationAtlas X) (A : X → Coord 2 →L[ℝ] Coord 2)
    (x : X) : endomorphismInChart A x =ᶠ[𝓝 (chartAt (Coord 2) x x)] fun z =>
      A ((chartAt (Coord 2) x).symm z) :=
  hX.endomorphism_eventuallyEq A x

/-! ### Examples of hyper-Kähler metrics -/

section Examples

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Coord 2) X] [IsManifold 𝓘(ℂ, Coord 2) ω X]
  {p q r : X → ℝ} {t : X → Fin 4 → ℝ} {s : X → Fin 5 → ℝ}

/-- The metrics `p |dz₁|² + 2 q Re (dz₁ dz̄₂) + r |dz₂|²` whose coefficients are the second
derivatives of a function of the real parts of the coordinates, with determinant `1`, are
hyper-Kähler with holomorphic symplectic form `dz₁ ∧ dz₂`. -/
theorem isHyperkahler_semiFlat (hX : HasTranslationAtlas X) (h : IsSemiFlat p q r t s) :
    IsHyperkahler (metric hX h) (fun x => turn (p x) (q x) (r x)) fun _ => areaForm where
  isAlmostComplexStructure :=
    { comp_self x := ContinuousLinearMap.ext fun v => turn_turn (h.det x) v
      contMDiff := hX.contMDiff_endomorphism fun e he =>
        (((h.smooth_p e he).smul contDiffOn_const).add
          ((h.smooth_q e he).smul contDiffOn_const)).sub ((h.smooth_r e he).smul contDiffOn_const) }
  map_I_smul _ _ := turn_I_smul _ _ _ _
  inner_I_smul x u v := by
    rw [metric_apply, metric_apply]
    exact form_I_smul _ _ _ _ _
  inner_map x u v := by
    rw [metric_apply, metric_apply]
    exact form_turn (h.det x) _ _
  isParallel_I x u v := by
    simp only [(endomorphismInChart_eventuallyEq hX _ x).fderiv_eq, metricInChart,
      christoffel_metric]
    simp
  isParallel x u v := by
    simp only [(endomorphismInChart_eventuallyEq hX _ x).fderiv_eq, metricInChart,
      christoffel_metric]
    have := (h.at_chartAt x).parallel u v
    simpa [(chartAt (Coord 2) x).left_inv (mem_chart_source (Coord 2) x)] using this
  form_apply x u v := by
    rw [metric_apply, metric_apply]
    exact areaForm_eq_form (h.det x) u v

/-- The lowered curvature of these metrics. -/
theorem isCurvatureForm_semiFlat (hX : HasTranslationAtlas X) (h : IsSemiFlat p q r t s) :
    IsCurvatureForm (metric hX h) (fun _ => areaForm) fun x =>
      curvatureTensor (p x) (q x) (r x) (t x) (s x) :=
  ⟨⟨_, isHyperkahler_semiFlat hX h⟩, fun x u a => (curvature_metric_oneOne hX h x u a).symm⟩

end Examples

/-- A compact example: the metric `|dz₁|² + |dz₂|²` of a complex torus, with the second complex
structure `(z₁, z₂) ↦ (-z̄₂, z̄₁)` and the form `dz₁ ∧ dz₂`. -/
theorem isHyperkahler_torus :
    IsHyperkahler (metric hasTranslationAtlas_torus isSemiFlat_torus) (fun _ => turn 1 0 1)
      fun _ => areaForm :=
  isHyperkahler_semiFlat hasTranslationAtlas_torus isSemiFlat_torus

/-- An example that is not flat, with a second complex structure that depends on the point: the
metric of `x² / (2 y) + y³ / 6` on the half-space `Re z₂ > 0`. -/
theorem isHyperkahler_halfSpace :
    IsHyperkahler (metric (hasTranslationAtlas_opens halfSpace) isSemiFlat_halfSpace)
      (fun x => turn (halfSpaceP x) (halfSpaceQ x) (halfSpaceR x)) fun _ => areaForm :=
  isHyperkahler_semiFlat (hasTranslationAtlas_opens halfSpace) isSemiFlat_halfSpace

/-! ### A metric that is not hyper-Kähler -/

/-- The metric `exp |z₁|² |dz₁|² + |dz₂|²` of the plane is Kähler, as multiplication by `i` is a
parallel isometry, but it is not hyper-Kähler. -/
theorem not_isHyperkahler_bump :
    (∀ (x : plane) (u v : Coord 2), bumpMetric.inner x (I • u : Coord 2) (I • v : Coord 2) =
        bumpMetric.inner x u v) ∧
      IsParallel bumpMetric (fun _ => (I • ContinuousLinearMap.id ℂ (Coord 2)).restrictScalars ℝ) ∧
      ∀ (J : plane → Coord 2 →L[ℝ] Coord 2)
        (σ : (x : plane) → TangentSpace 𝓘(ℂ, Coord 2) x [⋀^Fin 2]→L[ℂ] ℂ),
        ¬ IsHyperkahler bumpMetric J σ := by
  refine ⟨fun x u v => ?_, fun x u v => ?_, fun J σ h => ?_⟩
  · rw [bumpMetric_apply, bumpMetric_apply]
    exact form_I_smul _ _ _ _ _
  · simp only [(endomorphismInChart_eventuallyEq (hasTranslationAtlas_opens plane) _ x).fderiv_eq,
      metricInChart, christoffel_bumpMetric]
    simp [smul_comm I]
  let pt : Coord 2 → plane := fun z => ⟨z, trivial⟩
  let e : Fin 2 → Coord 2 := fun i => EuclideanSpace.single i 1
  let f : Coord 2 → ℂ := fun z => conj (J (pt z) (e 0) 1)
  have hJI : ∀ (x : plane) (c : ℂ) (v : Coord 2), J x (c • v) = conj c • J x v := fun x c v => by
    have h1 : c • v = c.re • v + c.im • (I • v) := by
      rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
    have h2 : J x (I • v) = -(I • J x v) := h.map_I_smul x v
    rw [h1, map_add, map_smul, map_smul, h2]
    have h3 : conj c = c.re - c.im * I := by apply Complex.ext <;> simp
    rw [h3, sub_smul, mul_smul, Complex.coe_smul, Complex.coe_smul, smul_neg, sub_eq_add_neg]
  have hf : ∀ z, HasFDerivAt f
      ((f z * conj (z 0)) • (EuclideanSpace.proj 0 : Coord 2 →L[ℂ] ℂ).restrictScalars ℝ) z := by
    intro z
    have hc := chart_eq_of_opens (chart_mem_atlas (Coord 2) (pt z))
    have hz : chartAt (Coord 2) (pt z) (pt z) = z := hc.1 _
    have hd := differentiableAt_endomorphismInChart h.isAlmostComplexStructure.contMDiff (pt z)
    have hev : endomorphismInChart J (pt z) =ᶠ[𝓝 z] fun w => J (pt w) := by
      have h1 := endomorphismInChart_eventuallyEq (hasTranslationAtlas_opens plane) J (pt z)
      have h2 := (chartAt (Coord 2) (pt z)).open_target.mem_nhds (mem_chart_target (Coord 2) (pt z))
      rw [hz] at h1 h2
      filter_upwards [h1, h2] with w hw hw2
      exact hw.trans (congrArg J (Subtype.ext (hc.2 w hw2).1))
    rw [hz] at hd
    let L : (Coord 2 →L[ℝ] Coord 2) →L[ℝ] ℂ := (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp
      (((EuclideanSpace.proj 1 : Coord 2 →L[ℂ] ℂ).restrictScalars ℝ).comp
        (ContinuousLinearMap.apply ℝ (Coord 2) (e 0)))
    have h3 : HasFDerivAt f _ z :=
      (L.hasFDerivAt.comp z hd.hasFDerivAt).congr_of_eventuallyEq (hev.mono fun w hw =>
        (congrArg L hw).symm)
    refine h3.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    have h4 := h.isParallel (pt z) w (e 0)
    simp only [metricInChart, christoffel_bumpMetric] at h4
    rw [hz] at h4
    have h5 : (fderiv ℝ (endomorphismInChart J (pt z)) z) w (e 0) =
        J (pt z) (conj (z 0) • basisMap 0 0 0 w (e 0)) -
          conj (z 0) • basisMap 0 0 0 w (J (pt z) (e 0)) :=
      eq_sub_of_add_eq (sub_eq_zero.1 h4)
    have h6 : basisMap 0 0 0 w (e 0) = w 0 • e 0 := by simp [basisMap, e]
    show conj ((fderiv ℝ (endomorphismInChart J (pt z)) z) w (e 0) 1) = _
    rw [h5, h6, smul_smul, hJI]
    simp [basisMap, f]
    ring
  have hc : HasFDerivAt (fun z : Coord 2 => conj (z 0)) (conjCoord 0) 0 := (conjCoord 0).hasFDerivAt
  have h2 : HasFDerivAt (fun z => (f z * conj (z 0)) •
      (EuclideanSpace.proj 0 : Coord 2 →L[ℂ] ℂ).restrictScalars ℝ) _ 0 :=
    ((hf 0).mul hc).smul_const _
  have h3 := second_derivative_symmetric hf h2 (e 0) (I • e 0)
  have h0 : f 0 = 0 := by
    simp [e, conjCoord] at h3
    have h4 : f 0 * I = 0 := by linear_combination h3 / 2
    exact (mul_eq_zero.1 h4).resolve_right Complex.I_ne_zero
  have h4 : J (pt 0) (e 0) 1 = 0 := by simpa [f] using h0
  have h5 : J (pt 0) (e 0) = J (pt 0) (e 0) 0 • e 0 := by
    ext i
    fin_cases i
    · simp [e]
    · simpa [e] using h4
  have h6 : J (pt 0) (J (pt 0) (e 0)) = -e 0 :=
    congrArg (fun L : Coord 2 →L[ℝ] Coord 2 => L (e 0))
      (h.isAlmostComplexStructure.comp_self (pt 0))
  rw [h5, hJI, h5] at h6
  have h7 := congrArg (fun v : Coord 2 => v 0) h6
  simp [e] at h7
  have h8 := congrArg Complex.re h7
  simp at h8
  nlinarith

/-! ### Properties of hyper-Kähler metrics -/

section Rotate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {Y : Type*}

/-- The field `a i + b J + c i J`. -/
def rotate (J : Y → E →L[ℝ] E) (a b c : ℝ) (x : Y) : E →L[ℝ] E :=
  a • (I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ + b • J x +
    c • ((I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ).comp (J x)

theorem rotate_apply (J : Y → E →L[ℝ] E) (a b c : ℝ) (x : Y) (v : E) :
    rotate J a b c x v = a • I • v + b • J x v + c • I • J x v := rfl

theorem endomorphismInChart_rotate [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]
    (J : Y → E →L[ℝ] E) (a b c : ℝ) (x : Y) :
    endomorphismInChart (rotate J a b c) x =ᶠ[𝓝 (chartAt E x x)] fun z =>
      a • (I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ + b • endomorphismInChart J x z +
        c • ((I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ).comp
          (endomorphismInChart J x z) := by
  filter_upwards [(chartAt E x).open_target.mem_nhds (mem_chart_target E x)] with z hz
  refine ContinuousLinearMap.ext fun v => ?_
  rw [endomorphismInChart_apply hz, rotate_apply]
  simp only [map_add, tangentCoordChange_inv hz, ContinuousLinearMap.map_smul_of_tower, map_smul]
  simp [endomorphismInChart_apply hz]

theorem christoffel_combination (G : E → E →L[ℝ] E →L[ℝ] ℝ) (y u v w v' : E) (a b c : ℝ) :
    christoffel G y u (a • v + b • w + c • v') =
      a • christoffel G y u v + b • christoffel G y u w + c • christoffel G y u v' := by
  have h : christoffelLower G y u (a • v + b • w + c • v') =
      a • christoffelLower G y u v + b • christoffelLower G y u w +
        c • christoffelLower G y u v' := by
    ext x
    simp [christoffelLower]
    ring
  simp only [christoffel, h, map_add, map_smul]

end Rotate

section General

variable {m : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord m) Y]
  [IsManifold 𝓘(ℂ, Coord m) ω Y]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, Coord m) ∞ (Coord m)
    fun y : Y => TangentSpace 𝓘(ℝ, Coord m) y}
  {J J' : Y → Coord m →L[ℝ] Coord m}
  {σ : (y : Y) → TangentSpace 𝓘(ℂ, Coord m) y [⋀^Fin 2]→L[ℂ] ℂ}

/-- The form of a hyper-Kähler metric is a holomorphic symplectic form. -/
theorem isHolomorphicSymplecticForm_of_isHyperkahler (h : IsHyperkahler g J σ) :
    IsHolomorphicSymplecticForm σ :=
  h.isHolomorphicSymplecticForm

/-- The complex dimension of a hyper-Kähler manifold with a point is even. -/
theorem even_of_isHyperkahler [Nonempty Y] (h : IsHyperkahler g J σ) : Even m := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  let s : Coord m [⋀^Fin 2]→L[ℂ] ℂ := σ y
  have h1 : IsUnit (twoFormMatrix s).det := isUnit_det_twoFormMatrix (h.nondegenerate y)
  have h3 := congrArg Matrix.det (transpose_twoFormMatrix s)
  rw [Matrix.det_transpose, Matrix.det_neg, Fintype.card_fin] at h3
  by_contra h4
  rw [(Nat.not_even_iff_odd.1 h4).neg_one_pow] at h3
  exact h1.ne_zero (by linear_combination h3 / 2)

/-- The second complex structure of a hyper-Kähler metric is determined by the holomorphic
symplectic form. -/
theorem isHyperkahler_unique (h : IsHyperkahler g J σ) (h' : IsHyperkahler g J' σ) : J = J' := by
  funext x
  refine ContinuousLinearMap.ext fun u => ?_
  have key : ∀ v : Coord m, g.inner x (J x u) v = g.inner x (J' x u) v := fun v => by
    have h1 := congrArg Complex.re ((h.form_apply x u v).symm.trans (h'.form_apply x u v))
    simpa using h1
  by_contra hne
  have h2 : (J x u - J' x u : Coord m) ≠ 0 := sub_ne_zero.2 hne
  have h3 := g.pos x (J x u - J' x u : Coord m) h2
  have h4 : g.inner x (J x u - J' x u : Coord m) (J x u - J' x u : Coord m) = 0 := by
    have h5 : ∀ a b c : Coord m, g.inner x (a - b : Coord m) c = g.inner x a c - g.inner x b c :=
      fun a b c => congrArg (fun L : Coord m →L[ℝ] ℝ => L c) (map_sub (g.inner x) a b)
    rw [h5, key, sub_self]
  exact h3.ne' h4

theorem isParallel_rotate (h : IsHyperkahler g J σ) (a b c : ℝ) :
    IsParallel g (rotate J a b c) := by
  intro x u v
  let i : Coord m →L[ℝ] Coord m := (I • ContinuousLinearMap.id ℂ (Coord m)).restrictScalars ℝ
  have hd :=
    (differentiableAt_endomorphismInChart h.isAlmostComplexStructure.contMDiff x).hasFDerivAt
  have hi : fderiv ℝ (endomorphismInChart (fun _ : Y => i) x) (chartAt (Coord m) x x) = 0 := by
    have h1 : (fun _ : Y => i) = rotate J 1 0 0 := by
      funext y
      simp [rotate, i]
    have h2 := endomorphismInChart_rotate J 1 0 0 x
    rw [h1, h2.fderiv_eq]
    simp
  have h0 : ∀ w : Coord m, christoffel (metricInChart g x) (chartAt (Coord m) x x) u (I • w) =
      I • christoffel (metricInChart g x) (chartAt (Coord m) x x) u w := fun w => by
    have h1 : fderiv ℝ (endomorphismInChart (fun _ : Y => i) x) (chartAt (Coord m) x x) u w +
        christoffel (metricInChart g x) (chartAt (Coord m) x x) u (I • w) -
      I • christoffel (metricInChart g x) (chartAt (Coord m) x x) u w = 0 := h.isParallel_I x u w
    rwa [hi, zero_apply, zero_apply, zero_add, sub_eq_zero] at h1
  have h1 := h.isParallel x u v
  have h3 : HasFDerivAt (fun z => a • i + b • endomorphismInChart J x z +
      c • i.comp (endomorphismInChart J x z)) _ (chartAt (Coord m) x x) :=
    ((hd.const_smul b).const_add (a • i)).add
      (((ContinuousLinearMap.compL ℝ (Coord m) (Coord m) (Coord m) i).hasFDerivAt.comp _
        hd).const_smul c)
  simp only [(endomorphismInChart_rotate J a b c x).fderiv_eq]
  rw [h3.fderiv]
  simp only [rotate_apply, christoffel_combination, h0]
  have h4 : fderiv ℝ (endomorphismInChart J x) (chartAt (Coord m) x x) u v =
      J x (christoffel (metricInChart g x) (chartAt (Coord m) x x) u v) -
        christoffel (metricInChart g x) (chartAt (Coord m) x x) u (J x v) :=
    eq_sub_of_add_eq (sub_eq_zero.1 h1)
  simp [h4, i, smul_sub]
  abel

/-- A hyper-Kähler metric is Kähler for a sphere of complex structures: if `a² + b² + c² = 1`, then
`a i + b J + c i J` is a parallel isometry of square `-1`. -/
theorem isHyperkahler_sphere (h : IsHyperkahler g J σ) {a b c : ℝ}
    (habc : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    (∀ (x : Y) (v : Coord m), rotate J a b c x (rotate J a b c x v) = -v) ∧
      (∀ (x : Y) (u v : Coord m),
        g.inner x (rotate J a b c x u) (rotate J a b c x v) = g.inner x u v) ∧
      IsParallel g (rotate J a b c) := by
  have hJ : ∀ (x : Y) (v : Coord m), J x (J x v) = -v := fun x v =>
    congrArg (fun L : Coord m →L[ℝ] Coord m => L v) (h.isAlmostComplexStructure.comp_self x)
  have hII : ∀ v : Coord m, I • I • v = -v := fun v => by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have h1 : ∀ (x : Y) (v : Coord m), rotate J a b c x (rotate J a b c x v) = -v := fun x v => by
    have h1 : rotate J a b c x (rotate J a b c x v) = (-(a ^ 2 + b ^ 2 + c ^ 2)) • v := by
      simp only [rotate_apply, map_add, map_smul, smul_add, hJ, hII, h.map_I_smul, smul_neg]
      module
    rw [h1, habc, neg_smul, one_smul]
  refine ⟨h1, fun x u v => ?_, isParallel_rotate h a b c⟩
  let B : Coord m →L[ℝ] Coord m →L[ℝ] ℝ := g.inner x
  have hi : ∀ u v, B (I • u) v = -B u (I • v) := fun u v => by
    have h1 : B (I • I • u) (I • v) = B (I • u) v := h.inner_I_smul x (I • u) v
    rw [← h1, hII, map_neg, neg_apply]
  have hj : ∀ u v, B (J x u) v = -B u (J x v) := fun u v => by
    have h1 : B (J x (J x u)) (J x v) = B (J x u) v := h.inner_map x (J x u) v
    rw [← h1, hJ, map_neg, neg_apply]
  have hr : ∀ u v, B (rotate J a b c x u) v = -B u (rotate J a b c x v) := fun u v => by
    simp only [rotate_apply, map_add, map_smul, add_apply, smul_apply, hi, hj, h.map_I_smul]
    simp
    ring
  show B (rotate J a b c x u) (rotate J a b c x v) = B u v
  rw [hr, h1, map_neg, neg_neg]

/-! ### The lowered curvature -/

/-- The lowered curvature is unique. -/
theorem isCurvatureForm_unique
    {R R' : (y : Y) → TangentSpace 𝓘(ℝ, Coord m) y [⋀^Fin 1]→L[ℝ] CovariantTensor (Coord m) 3}
    (hR : IsCurvatureForm g σ R) (hR' : IsCurvatureForm g σ R') : R = R' := by
  funext x
  refine ContinuousAlternatingMap.ext (M := Coord m) fun v => ?_
  have hv : v = fun _ => v 0 := funext fun i => congrArg v (Subsingleton.elim i 0)
  refine ContinuousMultilinearMap.ext fun a => ?_
  rw [hv]
  exact (hR.apply_eq x (v 0) a).trans (hR'.apply_eq x (v 0) a).symm

/-- The lowered curvature is totally symmetric. -/
theorem isCurvatureForm_comp_perm
    {R : (y : Y) → TangentSpace 𝓘(ℝ, Coord m) y [⋀^Fin 1]→L[ℝ] CovariantTensor (Coord m) 3}
    (hR : IsCurvatureForm g σ R) (y : Y) (u : Fin 1 → Coord m) (a : Fin 3 → Coord m)
    (p : Equiv.Perm (Fin 3)) : R y u (a ∘ p) = R y u a := by
  obtain ⟨J, h⟩ := hR.exists_isHyperkahler
  rw [isCurvatureForm_unique hR h.isCurvatureForm]
  exact h.thetaForm_comp_perm y u a p

/-- The lowered curvature represents the Atiyah class of the holomorphic tangent bundle. -/
theorem isThetaRepresentative_of_isCurvatureForm
    {R : (y : Y) → TangentSpace 𝓘(ℝ, Coord m) y [⋀^Fin 1]→L[ℝ] CovariantTensor (Coord m) 3}
    (hR : IsCurvatureForm g σ R) : IsThetaRepresentative σ R := by
  obtain ⟨J, h⟩ := hR.exists_isHyperkahler
  rw [isCurvatureForm_unique hR h.isCurvatureForm]
  exact h.isThetaRepresentative

/-! ### The forms of the diagrams -/

section Forms

variable {k : ℕ} {D D' : Jacobi.Diagram (Fin (2 * k)) Empty}
  {η η' : (y : Y) → TangentSpace 𝓘(ℝ, Coord m) y [⋀^Fin (2 * k)]→L[ℝ] ℂ}

/-- Isomorphic diagrams have the same form. -/
theorem isDiagramForm_eq_of_isIsomorphicTo (hD : D.IsIsomorphicTo D') (h : IsDiagramForm g σ D η)
    (h' : IsDiagramForm g σ D' η') : η = η' := by
  obtain ⟨R, hR, c, rfl⟩ := h
  obtain ⟨R', hR', c', rfl⟩ := h'
  obtain rfl := isCurvatureForm_unique hR hR'
  rw [weightForm_eq_orderedField, weightForm_eq_orderedField]
  exact (orderedField_eq_of_iso _ (fun y u p a => isCurvatureForm_comp_perm hR y _ a p) hD c
    c').symm

/-- For a hyper-Kähler metric every diagram has exactly one form. -/
theorem existsUnique_isDiagramForm (h : IsHyperkahler g J σ)
    (D : Jacobi.Diagram (Fin (2 * k)) Empty) : ∃! η, IsDiagramForm g σ D η := by
  obtain ⟨c⟩ := nonempty_choices D
  exact ⟨_, ⟨_, h.isCurvatureForm, c, rfl⟩, fun _ h' => isDiagramForm_eq_of_isIsomorphicTo
    (isIsomorphicTo_refl D) h' ⟨_, h.isCurvatureForm, c, rfl⟩⟩

/-- An exchange of two half-edges at one vertex changes the sign of the form. -/
theorem isDiagramForm_neg (h : IsDiagramForm g σ D η) (v : Fin (2 * k)) {i j : Fin 3}
    (hij : i ≠ j) :
    IsDiagramForm g σ (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))) (-η) := by
  obtain ⟨R, hR, c, rfl⟩ := h
  obtain ⟨c'⟩ := nonempty_choices (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j))))
  refine ⟨R, hR, c', ?_⟩
  rw [weightForm_eq_orderedField, weightForm_eq_orderedField]
  exact (orderedField_swap_slots _ (fun y u p a => isCurvatureForm_comp_perm hR y _ a p) v hij c
    c').symm

/-- The form of a diagram is closed, so it has a class. -/
theorem exists_isClassOf_of_isDiagramForm (h : IsDiagramForm g σ D η) :
    ∃ a, DolbeaultCohomology.IsClassOf η a := by
  obtain ⟨R, hR, c, rfl⟩ := h
  obtain ⟨J, hJ⟩ := hR.exists_isHyperkahler
  exact exists_class_weightForm hJ.isHolomorphicSymplecticForm.1
    (isThetaRepresentative_of_isCurvatureForm hR) c

/-- The form of the empty diagram is the constant `1`. -/
theorem isDiagramForm_zero {D : Jacobi.Diagram (Fin (2 * 0)) Empty}
    {η : (y : Y) → TangentSpace 𝓘(ℝ, Coord m) y [⋀^Fin (2 * 0)]→L[ℝ] ℂ}
    (h : IsDiagramForm g σ D η) (y : Y) (v : Fin (2 * 0) → Coord m) : η y v = 1 := by
  obtain ⟨R, hR, c, rfl⟩ := h
  rw [weightForm_of_isEmpty σ R c y]
  rfl

end Forms

/-! ### The weight system of the curvature -/

/-- A metric and a form have at most one weight system of the curvature. -/
theorem isCurvatureWeightSystem_unique
    {W W' : Jacobi.Space ℂ Empty →ₗ[ℂ] ⨁ k : ℕ, DolbeaultCohomology (Coord m) Y (2 * k)}
    (h : IsCurvatureWeightSystem g σ W) (h' : IsCurvatureWeightSystem g σ W') : W = W' := by
  refine Jacobi.Space.hom_ext fun n D => ?_
  obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.1 (even_vertices D)
  obtain ⟨η, a, hη, ⟨_, _, rfl⟩, hWa⟩ := h k D
  obtain ⟨η', b, hη', ⟨_, _, rfl⟩, hWb⟩ := h' k D
  obtain rfl := isDiagramForm_eq_of_isIsomorphicTo (isIsomorphicTo_refl D) hη hη'
  rw [hWa, hWb]

/-- The weight system of the Atiyah class is, for every hyper-Kähler metric with the given form, the
weight system of its curvature. -/
theorem isCurvatureWeightSystem_of_isWeightSystem (h : IsHyperkahler g J σ)
    {W : Jacobi.Space ℂ Empty →ₗ[ℂ] ⨁ k : ℕ, DolbeaultCohomology (Coord m) Y (2 * k)}
    (hW : IsWeightSystem σ W) : IsCurvatureWeightSystem g σ W := fun k D => by
  obtain ⟨c⟩ := nonempty_choices D
  obtain ⟨a, ha, hWa⟩ := hW k D _ c h.isThetaRepresentative
  exact ⟨_, a, ⟨_, h.isCurvatureForm, c, rfl⟩, ha, hWa⟩

/-- The empty diagram goes to the class of the constant `1`. -/
theorem isCurvatureWeightSystem_one
    {W : Jacobi.Space ℂ Empty →ₗ[ℂ] ⨁ k : ℕ, DolbeaultCohomology (Coord m) Y (2 * k)}
    (h : IsCurvatureWeightSystem g σ W) :
    ∃ a : DolbeaultCohomology (Coord m) Y (2 * 0), DolbeaultCohomology.IsClassOf
        (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ (Coord m) (Fin 0) 1) a ∧
      W 1 = DirectSum.lof ℂ ℕ (fun k => DolbeaultCohomology (Coord m) Y (2 * k)) 0 a := by
  obtain ⟨η, a, hη, ha, hWa⟩ := h 0 (Jacobi.Diagram.nil (Fin 0) Empty)
  refine ⟨a, ?_, ?_⟩
  · rwa [show η = fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ (Coord m) (Fin 0) 1 from
      form_ext fun y v => isDiagramForm_zero hη y v] at ha
  · rw [Jacobi.Space.one_def, Jacobi.Diagram.cls_fin]
    exact hWa

end General

/-- The lowered curvature of the half-space, at the point `(0, 1)`: a totally symmetric tensor that
is not zero. -/
theorem isCurvatureForm_halfSpace :
    ∃! R, IsCurvatureForm (metric (hasTranslationAtlas_opens halfSpace) isSemiFlat_halfSpace)
      (fun _ => areaForm) R ∧ ∀ u a b c : Coord 2, R basePoint (fun _ => u) ![a, b, c] =
        (conj (u 0) *
            (a 0 * b 0 * c 1 + a 0 * b 1 * c 0 + a 1 * b 0 * c 0 - 3 * (a 1 * b 1 * c 1)) +
          conj (u 1) * (3 * (a 0 * b 0 * c 0) -
            (a 0 * b 1 * c 1 + a 1 * b 0 * c 1 + a 1 * b 1 * c 0))) / 4 :=
  ⟨_, ⟨isCurvatureForm_semiFlat _ _, curvatureTensor_basePoint⟩,
    fun _ h => isCurvatureForm_unique h.1 (isCurvatureForm_semiFlat _ _)⟩

/-- The lowered curvature of a flat torus is zero. -/
theorem isCurvatureForm_torus :
    IsCurvatureForm (metric hasTranslationAtlas_torus isSemiFlat_torus) (fun _ => areaForm) 0 :=
  ⟨⟨_, isHyperkahler_torus⟩, fun x u a =>
    (congrArg (fun T : Coord 2 [⋀^Fin 1]→L[ℝ] CovariantTensor (Coord 2) 3 => T (fun _ => u) a)
      curvatureTensor_torus).symm.trans
        ((isCurvatureForm_semiFlat hasTranslationAtlas_torus isSemiFlat_torus).apply_eq x u a)⟩

set_option maxRecDepth 1000 in
/-- The form of the theta graph for the half-space, at the point `(0, 1)`: it is `-3 / 2` times
`dz̄₁ ∧ dz̄₂`. -/
theorem isDiagramForm_halfSpace :
    ∃! η, IsDiagramForm (metric (hasTranslationAtlas_opens halfSpace) isSemiFlat_halfSpace)
      (fun _ => areaForm) (k := 1) Jacobi.Diagram.theta η ∧
      η basePoint ![(EuclideanSpace.single 0 1 : Coord 2), (EuclideanSpace.single 1 1 : Coord 2)] =
        -3 / 2 := by
  obtain ⟨η, ⟨R, hR, c, hη⟩, h⟩ := existsUnique_isDiagramForm (k := 1) isHyperkahler_halfSpace
    Jacobi.Diagram.theta
  refine ⟨η, ⟨⟨R, hR, c, hη⟩, ?_⟩, fun η' h' => h η' h'.1⟩
  have h1 := isCurvatureForm_unique hR (isCurvatureForm_semiFlat _ isSemiFlat_halfSpace)
  have h2 := weightForm_theta_basePoint (t := 1) (poissonBivector_areaForm basePoint)
    (congrFun h1 basePoint) c
  exact (DFunLike.congr_fun (congrFun hη basePoint) _).trans (h2.trans (by norm_num))

/-- On a flat torus the weight system of the curvature is the weight system of the Atiyah class; it
sends every diagram with a vertex to zero and the empty diagram to a class that is not zero. -/
theorem isCurvatureWeightSystem_torus :
    ∃ W, IsCurvatureWeightSystem (metric hasTranslationAtlas_torus isSemiFlat_torus)
        (fun _ => areaForm) W ∧ IsWeightSystem (fun _ => areaForm) W ∧ W 1 ≠ 0 ∧
      ∀ (k : ℕ) (D : Jacobi.Diagram (Fin (2 * (k + 1))) Empty),
        W (Jacobi.Space.of ℂ (2 * (k + 1)) D) = 0 := by
  obtain ⟨W, hW, hW0⟩ := TwoTorus.weightSystem eq_zero_of_areaForm
  exact ⟨W, isCurvatureWeightSystem_of_isWeightSystem isHyperkahler_torus hW, hW,
    TwoTorus.weightSystem_one_ne_zero eq_zero_of_areaForm hW, hW0⟩

/-- Every hyper-Kähler metric has exactly one weight system of its curvature, on a compact manifold
or not; it is the weight system of the Atiyah class. -/
theorem existsUnique_isCurvatureWeightSystem {m : ℕ} {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (Coord m) Y] [IsManifold 𝓘(ℂ, Coord m) ω Y]
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, Coord m) ∞ (Coord m)
      fun y : Y => TangentSpace 𝓘(ℝ, Coord m) y} {J : Y → Coord m →L[ℝ] Coord m}
    {σ : (y : Y) → TangentSpace 𝓘(ℂ, Coord m) y [⋀^Fin 2]→L[ℂ] ℂ} (h : IsHyperkahler g J σ) :
    ∃ W, IsWeightSystem σ W ∧ ∀ W', IsCurvatureWeightSystem g σ W' ↔ W' = W := by
  obtain ⟨W, hW⟩ := h.exists_isWeightSystem
  have hW' := isCurvatureWeightSystem_of_isWeightSystem h hW
  exact ⟨W, hW, fun W' => ⟨fun h' => isCurvatureWeightSystem_unique h' hW', fun e => e ▸ hW'⟩⟩

/-- A metric that is not flat: on the half-space the weight system of the curvature takes the theta
graph to the class of a form which is `-3/2 dz̄₁ ∧ dz̄₂` at the point `(0, 1)`, for every order in
which the half-edges may be listed. -/
theorem isCurvatureWeightSystem_halfSpace :
    ∃ R W, IsCurvatureForm (metric (hasTranslationAtlas_opens halfSpace) isSemiFlat_halfSpace)
        (fun _ => areaForm) R ∧
      IsCurvatureWeightSystem (metric (hasTranslationAtlas_opens halfSpace) isSemiFlat_halfSpace)
        (fun _ => areaForm) W ∧
      ∀ c : Choices (k := 1) Jacobi.Diagram.theta,
        (∃ a, DolbeaultCohomology.IsClassOf
            (weightForm (fun _ => areaForm) R (k := 1) Jacobi.Diagram.theta c) a ∧
          W (Jacobi.Space.of ℂ (2 * 1) Jacobi.Diagram.theta) = DirectSum.lof ℂ ℕ _ 1 a) ∧
        weightForm (fun _ => areaForm) R (k := 1) Jacobi.Diagram.theta c basePoint
          (![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] : Fin (2 * 1) → Coord 2) =
            -(3 / 2) := by
  obtain ⟨R, ⟨hR, hval⟩, -⟩ := isCurvatureForm_halfSpace
  obtain ⟨W, -, hW⟩ := existsUnique_isCurvatureWeightSystem isHyperkahler_halfSpace
  obtain ⟨η, a, hη, ha, hWa⟩ := (hW W).2 rfl 1 Jacobi.Diagram.theta
  have hsym : IsSymmetricSlot (slotOfForm R) := fun x u p v =>
    isCurvatureForm_comp_perm hR x (fun _ => u) v p
  have hv := weightForm_theta_basePoint (Y := halfSpace) (σ := fun _ => areaForm) (R := R)
    (x := basePoint) rfl hsym hval
  refine ⟨R, W, hR, (hW W).2 rfl, fun c => ⟨⟨a, ?_, hWa⟩, hv c⟩⟩
  rwa [isDiagramForm_eq_of_isIsomorphicTo (isIsomorphicTo_refl _) hη ⟨R, hR, c, rfl⟩] at ha

end FurtherTheorems.HyperkahlerWeightsSanity

end
