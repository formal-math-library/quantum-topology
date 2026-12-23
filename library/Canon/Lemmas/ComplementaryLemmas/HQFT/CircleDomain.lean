/-
Domains of the plane bounded by circles as oriented surfaces, with parametrised boundary circles.
-/
import Canon.Geometry.Manifold.Bordism.HQFTBridge.OddRow
import Canon.Lemmas.Surface.CircleDomain
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.RingTheory.Complex

/-!
# Domains bounded by circles as pieces of cobordisms

The charts of a domain of the plane that is bounded by circles are holomorphic, so they have the
orientation of the plane. Its boundary circles, run through counterclockwise, are outgoing if the
domain lies inside of the circle and incoming if it lies outside.
-/

open Set Metric Surface.CircleDomain Canon.Models.Annulus
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.CircleDomain

variable {n : ℕ} (P : Surface.CircleDomain n)

/-- The multiplication by a complex number, in the plane of the charts. -/
def multiply (c : ℂ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (planeEquiv : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
    ((ContinuousLinearMap.mul ℝ ℂ c).comp (planeEquiv.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ))

/-- Multiplication by a complex number scales areas by the square of its absolute value. -/
theorem det_multiply (c : ℂ) : LinearMap.det (multiply c).toLinearMap = Complex.normSq c := by
  rw [← Algebra.norm_complex_apply, Algebra.norm_apply]
  exact LinearMap.det_conj (LinearMap.mul ℝ ℂ c) planeEquiv.toLinearEquiv

/-- The flattening near a point of a circle is holomorphic. -/
theorem hasDerivAt_mobius {a q z : ℂ} (s : ℝ) (h : q + (z - a) ≠ 0) :
    HasDerivAt (fun z => mobius q s (z - a)) (-(2 * s * q) / (q + (z - a)) ^ 2) z := by
  have h₁ : HasDerivAt (fun z => q - (z - a)) (-1) z := by
    simpa using ((hasDerivAt_id z).sub_const a).const_sub q
  have h₂ : HasDerivAt (fun z => q + (z - a)) 1 z := by
    simpa using ((hasDerivAt_id z).sub_const a).const_add q
  refine ((h₁.div h₂ h).const_mul (s : ℂ)).congr_deriv ?_
  field_simp
  ring

/-- The map of the plane behind the chart at a point. -/
def flat (x : P.carrier) (z : ℂ) : ℂ := planeEquiv.symm ((P.charts x).toFlat z)

/-- The chart at a point of a circle. -/
theorem charts_of_mem_circle {x : P.carrier} {k : Fin n}
    (hk : ‖(x : ℂ) - P.centre k‖ = P.radius k) : P.charts x = P.boundaryChart x k hk := by
  have hx : (x : ℂ) ∉ P.inner := fun h => (h k).ne' (P.defining_eq_zero_iff.2 hk)
  have key (j : Fin n) (hj : ‖(x : ℂ) - P.centre j‖ = P.radius j) :
      P.boundaryChart x j hj = P.boundaryChart x k hk := by
    obtain rfl : j = k := by
      by_contra h
      exact (P.defining_pos_of_ne h hj).ne' (P.defining_eq_zero_iff.2 hk)
    rfl
  rw [charts, dif_neg hx]
  exact key _ _

/-- Near a point of a circle the chart is the flattening of the circle. -/
theorem flat_of_mem_circle {x : P.carrier} {k : Fin n}
    (hk : ‖(x : ℂ) - P.centre k‖ = P.radius k) (z : ℂ) :
    flat P x z = mobius (x - P.centre k) (P.side k) (z - P.centre k) := by
  rw [flat, charts_of_mem_circle P hk]
  exact planeEquiv.symm_apply_apply _

/-- The charts are holomorphic with derivative different from zero. -/
theorem exists_hasDerivAt_flat (x : P.carrier) {z : ℂ} (hz : z ∈ (P.charts x).toFlat.source) :
    ∃ c, c ≠ 0 ∧ HasDerivAt (flat P x) c z := by
  by_cases hx : (x : ℂ) ∈ P.inner
  · refine ⟨1, one_ne_zero, ((hasDerivAt_id z).add_const (1 - (x : ℂ))).congr_of_eventuallyEq
      (.of_forall fun w => ?_)⟩
    rw [flat, charts, dif_pos hx]
    exact planeEquiv.symm_apply_apply _
  · obtain ⟨k, hk⟩ := P.mem_sdiff_inner.1 ⟨x.2, hx⟩
    rw [mem_sphere, dist_eq_norm] at hk
    rw [charts_of_mem_circle P hk] at hz
    have hs : (P.side k : ℂ) ≠ 0 := by rcases P.side_eq k with h | h <;> simp [h]
    have hq : (x : ℂ) - P.centre k ≠ 0 := norm_ne_zero_iff.1 (hk.trans_ne (P.radius_pos k).ne')
    have hz' : (x : ℂ) - P.centre k + (z - P.centre k) ≠ 0 := hz.1
    refine ⟨_, ?_, (hasDerivAt_mobius (P.side k) hz').congr_of_eventuallyEq
      (.of_forall fun w => flat_of_mem_circle P hk w)⟩
    exact div_ne_zero (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero two_ne_zero hs) hq))
      (pow_ne_zero 2 hz')

/-- The derivative of a chart. -/
theorem hasFDerivAt_toFlat {x : P.carrier} {z c : ℂ} (h : HasDerivAt (flat P x) c z) :
    HasFDerivAt (P.charts x).toFlat ((planeEquiv : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
      (ContinuousLinearMap.mul ℝ ℂ c)) z := by
  have h' : HasFDerivAt (flat P x) (ContinuousLinearMap.mul ℝ ℂ c) z :=
    (h.hasFDerivAt.restrictScalars ℝ).congr_fderiv (ContinuousLinearMap.ext fun v => mul_comm v c)
  refine (planeEquiv.hasFDerivAt.comp z h').congr_of_eventuallyEq (.of_forall fun w => ?_)
  exact (planeEquiv.apply_symm_apply _).symm

/-- The changes of coordinates have the orientation of the plane. -/
theorem det_tangentCoordChange_pos (x y : P.carrier)
    (hy : y ∈ (chartAt (EuclideanHalfSpace 2) x).source) :
    0 < LinearMap.det (tangentCoordChange (𝓡∂ 2) x y y :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  set X := P.charts x with hX
  set Y := P.charts y with hY
  have hxs : (y : ℂ) ∈ X.toFlat.source := hy
  obtain ⟨c, hc, hXc⟩ := exists_hasDerivAt_flat P x hxs
  obtain ⟨d, hd, hYd⟩ := exists_hasDerivAt_flat P y Y.mem_source
  let τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun u => Y.toFlat (X.toFlat.symm u)
  have hopen : IsOpen {u | u ∈ X.toFlat.target ∧ X.toFlat.symm u ∈ Y.toFlat.source} :=
    X.toFlat.symm.isOpen_inter_preimage Y.toFlat.open_source
  have hw : X.toFlat y ∈ {u | u ∈ X.toFlat.target ∧ X.toFlat.symm u ∈ Y.toFlat.source} :=
    ⟨X.toFlat.map_source hxs, by rw [X.toFlat.left_inv hxs]; exact Y.mem_source⟩
  have hτ : HasFDerivAt τ (fderiv ℝ τ (X.toFlat y)) (X.toFlat y) :=
    (((X.contDiffOn_transition Y).contDiffAt (hopen.mem_nhds hw)).differentiableAt
      (by simp)).hasFDerivAt
  have hT : tangentCoordChange (𝓡∂ 2) x y y = fderiv ℝ τ (X.toFlat y) := by
    rw [tangentCoordChange_def]
    have he : extChartAt (𝓡∂ 2) x y = X.toFlat y := X.chart_apply_val hxs
    rw [he]
    have hr : X.toFlat y ∈ range (𝓡∂ 2) := he ▸ mem_range_self _
    have key : ∀ u ∈ range (𝓡∂ 2), u ∈ X.toFlat.target ∧ X.toFlat.symm u ∈ Y.toFlat.source →
        (extChartAt (𝓡∂ 2) y ∘ (extChartAt (𝓡∂ 2) x).symm) u = τ u := by
      rintro u hu ⟨h₁, h₂⟩
      have h₃ : X.chart.symm ((𝓡∂ 2).symm u) ∈ Y.chart.source := by
        change ((X.chart.symm ((𝓡∂ 2).symm u) : P.carrier) : ℂ) ∈ Y.toFlat.source
        rwa [X.chart_symm_model hu h₁]
      change (Y.chart (X.chart.symm ((𝓡∂ 2).symm u))).1 = _
      rw [Y.chart_apply_val h₃, X.chart_symm_model hu h₁]
      rfl
    refine (hτ.hasFDerivWithinAt.congr_of_eventuallyEq ?_ (key _ hr hw)).fderivWithin
      ((𝓡∂ 2).uniqueDiffOn _ hr)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hw), self_mem_nhdsWithin]
      with u h₁ h₂ using key u h₂ h₁
  have hcd : (fderiv ℝ τ (X.toFlat y)).comp (multiply c) = multiply d := by
    have h := (hτ.comp (y : ℂ) (hasFDerivAt_toFlat P hXc)).unique
      ((hasFDerivAt_toFlat P hYd).congr_of_eventuallyEq (by
        filter_upwards [X.toFlat.open_source.mem_nhds hxs] with u hu
        exact congrArg Y.toFlat (X.toFlat.left_inv hu)))
    exact congrArg (fun L => L.comp (planeEquiv.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)) h
  have h : LinearMap.det (fderiv ℝ τ (X.toFlat y)).toLinearMap * Complex.normSq c =
      Complex.normSq d := by
    rw [← det_multiply, ← det_multiply, ← hcd, ← LinearMap.det_comp]
    rfl
  rw [hT]
  exact pos_of_mul_pos_left (h ▸ Complex.normSq_pos.2 hd) (Complex.normSq_nonneg c)

/-- The orientation of the plane on a domain bounded by circles. -/
def orientation : HQFT.ManifoldOrientation (𝓡∂ 2) P.carrier where
  sign _ := 1
  eventually_coherent x := by
    filter_upwards [chart_source_mem_nhds (EuclideanHalfSpace 2) x] with y hy
    simpa using det_tangentCoordChange_pos P x y hy

/-- The circles run through counterclockwise: the point of a circle at the angle `θ`. -/
def circlePoint (k : Fin n) (θ : Circ) : ℂ := P.centre k + P.radius k * (θ.toCircle : ℂ)

/-- The points of a circle lie on it. -/
theorem norm_circlePoint (k : Fin n) (θ : Circ) :
    ‖circlePoint P k θ - P.centre k‖ = P.radius k := by
  rw [circlePoint, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (P.radius_pos k).le]

/-- The parametrisation of a circle by the line. -/
theorem circlePoint_coe (k : Fin n) (r : ℝ) :
    circlePoint P k r = P.centre k + P.radius k * Complex.exp (2 * Real.pi * Complex.I * r) := by
  rw [circlePoint, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  push_cast
  ring_nf

/-- The parametrisation of a circle is continuous. -/
theorem continuous_circlePoint (k : Fin n) : Continuous (circlePoint P k) := by
  unfold circlePoint
  exact continuous_const.add (continuous_const.mul
    (continuous_subtype_val.comp AddCircle.continuous_toCircle))

/-- The parametrisation of a circle is smooth. -/
theorem contMDiff_circlePoint (k : Fin n) : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (circlePoint P k) :=
  fun _ => contMDiffAt_of_written (continuous_circlePoint P k).continuousAt
    (g := fun w => P.centre k + P.radius k *
      Complex.exp (2 * Real.pi * Complex.I * (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) w : ℝ)))
    (contDiff_const.add (contDiff_const.mul (Complex.contDiff_exp.comp (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff)))))
    (.of_forall fun w => circlePoint_coe P k (w 0))

/-- The derivative of the parametrisation of a circle. -/
theorem hasMFDerivAt_circlePoint (k : Fin n) (θ : Circ) :
    HasMFDerivAt (𝓡 1) 𝓘(ℝ, ℂ) (circlePoint P k) θ
      ((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).smulRight
        (2 * Real.pi * Complex.I * (circlePoint P k θ - P.centre k) : ℂ)) := by
  refine ⟨(continuous_circlePoint P k).continuousAt, HasFDerivAt.hasFDerivWithinAt ?_⟩
  have hθ : ((extChartAt (𝓡 1) θ θ 0 : ℝ) : Circ) = θ := extChartAt_to_inv (I := 𝓡 1) θ
  have hg (t : ℝ) : HasDerivAt (fun t : ℝ => circlePoint P k t)
      (2 * Real.pi * Complex.I * (circlePoint P k t - P.centre k)) t := by
    have h : HasDerivAt (fun t : ℝ => 2 * Real.pi * Complex.I * t) (2 * Real.pi * Complex.I) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (2 * Real.pi * Complex.I)
    refine (((h.cexp.const_mul (P.radius k : ℂ)).const_add (P.centre k)).congr_deriv ?_)
      |>.congr_of_eventuallyEq (.of_forall fun t => circlePoint_coe P k t)
    rw [circlePoint_coe]
    ring
  have h := (hg (extChartAt (𝓡 1) θ θ 0)).hasFDerivAt.comp (extChartAt (𝓡 1) θ θ)
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
  rw [hθ] at h
  exact h

/-- A circle of the domain as a part of its boundary. -/
def boundaryCircle (k : Fin n) (θ : Circ) : P.carrier :=
  ⟨circlePoint P k θ, P.sphere_subset_carrier k (by
    rw [mem_sphere, dist_eq_norm, norm_circlePoint])⟩

/-- The boundary circles are smooth. -/
theorem contMDiff_boundaryCircle (k : Fin n) : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ (boundaryCircle P k) :=
  fun θ => Manifold.contMDiffAt_of_comp_val_halfPlaneChartedSpace P.charts (𝓡 1) _ θ
    (contMDiff_circlePoint P k θ)

/-- The derivative of a boundary circle, in the charts of the domain. -/
theorem hasMFDerivAt_boundaryCircle (k : Fin n) (θ : Circ) :
    HasMFDerivAt (𝓡 1) (𝓡∂ 2) (boundaryCircle P k) θ
      ((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).smulRight
        (planeEquiv (-(Real.pi * P.side k) * Complex.I))) := by
  have hk := norm_circlePoint P k θ
  have hq : circlePoint P k θ - P.centre k ≠ 0 :=
    norm_ne_zero_iff.1 (hk.trans_ne (P.radius_pos k).ne')
  set x := boundaryCircle P k θ
  have h₁ := hasFDerivAt_toFlat P ((hasDerivAt_mobius (P.side k) (by
    rw [← two_mul]
    exact mul_ne_zero two_ne_zero hq)).congr_of_eventuallyEq
      (.of_forall fun w => flat_of_mem_circle P (x := x) hk w))
  have hc : ContinuousAt (boundaryCircle P k) θ :=
    (contMDiff_boundaryCircle P k).continuous.continuousAt
  have hθ : (extChartAt (𝓡 1) θ).symm (extChartAt (𝓡 1) θ θ) = θ := extChartAt_to_inv (I := 𝓡 1) θ
  have h₂ : HasFDerivWithinAt (circlePoint P k ∘ (extChartAt (𝓡 1) θ).symm) _ (range (𝓡 1))
    (extChartAt (𝓡 1) θ θ) := (hasMFDerivAt_circlePoint P k θ).2
  have h₃ : ∀ᶠ u in 𝓝 (extChartAt (𝓡 1) θ θ),
      writtenInExtChartAt (𝓡 1) (𝓡∂ 2) θ (boundaryCircle P k) u =
        (P.charts x).toFlat (circlePoint P k ((extChartAt (𝓡 1) θ).symm u)) := by
    have hs : ContinuousAt (boundaryCircle P k ∘ (extChartAt (𝓡 1) θ).symm)
        (extChartAt (𝓡 1) θ θ) :=
      (contMDiff_boundaryCircle P k).continuous.continuousAt.comp (continuousAt_extChartAt_symm θ)
    have hx : (P.charts x).chart.source ∈ 𝓝 ((boundaryCircle P k ∘ (extChartAt (𝓡 1) θ).symm)
        (extChartAt (𝓡 1) θ θ)) := by
      rw [Function.comp_apply, hθ]
      exact (P.charts x).chart.open_source.mem_nhds (P.charts x).mem_chart_source
    filter_upwards [hs.eventually hx] with u hu using (P.charts x).chart_apply_val hu
  refine ⟨hc, ((HasFDerivAt.comp_hasFDerivWithinAt (extChartAt (𝓡 1) θ θ) (by
    rw [Function.comp_apply, hθ]
    exact h₁) h₂).congr_of_eventuallyEq (nhdsWithin_le_nhds h₃) h₃.self_of_nhds).congr_fderiv ?_⟩
  have hd (t : ℝ) (s q : ℂ) (hq : q ≠ 0) :
      -(2 * s * q) / (q + q) ^ 2 * (t • (2 * Real.pi * Complex.I * q)) =
        t • (-(Real.pi * s) * Complex.I) := by
    rw [mul_smul_comm]
    congr 1
    field_simp
    ring
  exact ContinuousLinearMap.ext fun v =>
    (congrArg planeEquiv (hd (v 0) (P.side k) _ hq)).trans (map_smul planeEquiv (v 0) _)

/-- The boundary circles are outgoing if the domain is inside, and incoming if it is outside. -/
theorem boundaryOrientationDet_boundaryCircle (k : Fin n) (θ : Circ) :
    HQFT.boundaryOrientationDet (mfderiv (𝓡 1) (𝓡∂ 2) (boundaryCircle P k) θ) =
      Real.pi * P.side k := by
  have h (v : EuclideanSpace ℝ (Fin 2)) : HQFT.boundaryOrientationDet
      ((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).smulRight v) = -v 1 :=
    (Bordism.HQFTBridge.oddRow_boundaryOrientationDet_eq _).trans (by simp)
  refine (congrArg HQFT.boundaryOrientationDet (hasMFDerivAt_boundaryCircle P k θ).mfderiv).trans
    ((h _).trans ?_)
  simp [planeEquiv, Complex.orthonormalBasisOneI_repr_apply]

/-- The boundary circles are embedded. -/
theorem isClosedEmbedding_boundaryCircle (k : Fin n) :
    Topology.IsClosedEmbedding (boundaryCircle P k) := by
  refine (contMDiff_boundaryCircle P k).continuous.isClosedEmbedding fun θ θ' h => ?_
  have h' : circlePoint P k θ = circlePoint P k θ' := congrArg Subtype.val h
  rw [circlePoint, circlePoint, add_right_inj, mul_right_inj' (Complex.ofReal_ne_zero.2
    (P.radius_pos k).ne')] at h'
  exact AddCircle.injective_toCircle one_ne_zero (Subtype.ext h')

/-- The parametrised boundary circle is the whole circle. -/
theorem range_boundaryCircle (k : Fin n) :
    range (boundaryCircle P k) = Subtype.val ⁻¹' sphere (P.centre k) (P.radius k) := by
  ext z
  constructor
  · rintro ⟨θ, rfl⟩
    rw [mem_preimage, mem_sphere, dist_eq_norm]
    exact norm_circlePoint P k θ
  · intro hz
    rw [mem_preimage, mem_sphere, dist_eq_norm] at hz
    have hr : (P.radius k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (P.radius_pos k).ne'
    obtain ⟨θ, hθ⟩ := (AddCircle.homeomorphCircle (T := 1) one_ne_zero).surjective
      ⟨((z : ℂ) - P.centre k) / P.radius k, mem_sphere_zero_iff_norm.2 (by
        rw [norm_div, hz, Complex.norm_real, Real.norm_of_nonneg (P.radius_pos k).le,
          div_self (P.radius_pos k).ne'])⟩
    refine ⟨θ, Subtype.ext ?_⟩
    rw [AddCircle.homeomorphCircle_apply] at hθ
    change P.centre k + P.radius k * (θ.toCircle : ℂ) = z
    rw [hθ, mul_div_cancel₀ _ hr, add_sub_cancel]

/-- Different boundary circles are disjoint. -/
theorem disjoint_range_boundaryCircle {j k : Fin n} (h : j ≠ k) :
    Disjoint (range (boundaryCircle P j)) (range (boundaryCircle P k)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨θ, rfl⟩ ⟨θ', hθ⟩
  have h' : circlePoint P k θ' = circlePoint P j θ := congrArg Subtype.val hθ
  exact (P.defining_pos_of_ne h (norm_circlePoint P j θ)).ne'
    (P.defining_eq_zero_iff.2 (h' ▸ norm_circlePoint P k θ'))

/-- Every point of the domain is a limit of interior points. -/
theorem carrier_subset_closure_inner : P.carrier ⊆ closure P.inner := by
  intro z hz
  by_cases hi : z ∈ P.inner
  · exact subset_closure hi
  obtain ⟨k, hk⟩ := P.mem_sdiff_inner.1 ⟨hz, hi⟩
  rw [mem_sphere, dist_eq_norm] at hk
  let w : ℝ → ℂ := fun t => P.centre k + ((1 - P.side k * t : ℝ) : ℂ) * (z - P.centre k)
  have hw : Continuous w := by fun_prop
  have hw₀ : w 0 = z := by simp [w]
  have ht : Filter.Tendsto w (𝓝[>] 0) (𝓝 z) :=
    (hw₀ ▸ hw.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht (Filter.eventually_all.2 fun j => ?_)
  by_cases hj : k = j
  · subst hj
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    have hs : P.side k * P.side k = 1 := by rcases P.side_eq k with h | h <;> simp [h]
    have hn : ‖w t - P.centre k‖ ^ 2 = (1 - P.side k * t) ^ 2 * P.radius k ^ 2 := by
      rw [add_sub_cancel_left, norm_mul, hk, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hp : P.defining k (w t) = P.radius k ^ 2 * (t * (2 - P.side k * t)) := by
      rw [Surface.CircleDomain.defining, hn]
      linear_combination (2 * t - P.side k * t ^ 2) * P.radius k ^ 2 * hs
    rw [hp]
    refine mul_pos (pow_pos (P.radius_pos k) 2) (mul_pos ht.1 ?_)
    rcases P.side_eq k with h | h <;> rw [h] <;> linarith [ht.1, ht.2]
  · exact ht.eventually ((isOpen_lt continuous_const (P.continuous_defining j)).mem_nhds
      (P.defining_pos_of_ne hj hk))

end ComplementaryLemmas.CircleDomain
