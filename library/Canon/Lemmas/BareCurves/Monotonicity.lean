/-
Monotonicity: the area of a piece of a curve.
-/
import Canon.Lemmas.BareCurves.AreaMeasure
import Canon.Lemmas.Manifold.MFDerivZero
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Confinement.SmallEnergy
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Monotonicity

A piece of a tame map whose frontier is far from one of its points has a definite area, unless the
map is constant near this point.

## Main results

* `BareCurves.exists_forall_mul_sq_le`: monotonicity.
* `BareCurves.IsTameMap.exists_le_norm_sub`: the images of the components are not small.
-/

open Filter Manifold MeasureTheory Set SkeinCount Topology
open FurtherProofs.OoguriVafa
open scoped ContDiff

noncomputable section

namespace BareCurves

section Extension

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

open scoped Classical in
/-- A function on an open set that vanishes near the frontier, continued by zero, is smooth, and its
derivatives are zero outside the set. -/
theorem contMDiff_piecewise_zero {O : Set S} (hO : IsOpen O) {g : S → ℝ}
    (hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ g) (h0 : ∀ q ∈ frontier O, ∀ᶠ y in 𝓝 q, g y = 0) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (O.piecewise g 0) ∧
      (∀ q ∈ O, ∀ j, partialDeriv (O.piecewise g 0) j q = partialDeriv g j q) ∧
      ∀ q ∉ O, ∀ j, partialDeriv (O.piecewise g 0) j q = 0 := by
  have h1 : ∀ q ∈ O, O.piecewise g 0 =ᶠ[𝓝 q] g := fun q hq => by
    filter_upwards [hO.mem_nhds hq] with y hy using piecewise_eq_of_mem _ _ _ hy
  have h2 : ∀ q ∉ O, O.piecewise g 0 =ᶠ[𝓝 q] 0 := fun q hq => by
    by_cases hq' : q ∈ closure O
    · filter_upwards [h0 q ⟨hq', fun h => hq (interior_subset h)⟩] with y hy
      by_cases hyO : y ∈ O
      · exact (piecewise_eq_of_mem _ _ _ hyO).trans hy
      · exact piecewise_eq_of_notMem _ _ _ hyO
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hq'] with y hy
      exact piecewise_eq_of_notMem _ _ _ fun h => hy (subset_closure h)
  refine ⟨fun q => ?_, fun q hq j => ?_, fun q hq j => ?_⟩
  · by_cases hq : q ∈ O
    · exact (hg q).congr_of_eventuallyEq (h1 q hq)
    · exact contMDiffAt_const.congr_of_eventuallyEq (h2 q hq)
  · rw [partialDeriv, (h1 q hq).mfderiv_eq]
    rfl
  · rw [partialDeriv, (h2 q hq).mfderiv_eq]
    exact DFunLike.congr_fun (mfderiv_const (c := (0 : ℝ))) _

end Extension

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {σ : SymplecticForm 𝓘(ℝ, E) X} {L : Set X} {u : BareMap L} {w : X → V} {C C' r : ℝ} {x : X}

/-- A tame map is tame for every larger constant. -/
theorem IsTameMap.mono (h : IsTameMap σ u w C) (hC : C ≤ C') : IsTameMap σ u w C' :=
  ⟨h.contMDiff, h.density_nonneg, fun p => (h.sq_norm_le p).trans
    (mul_le_mul_of_nonneg_right hC (h.density_nonneg p))⟩

/-- A primitive of the symplectic form gives one of the area form of a map. -/
theorem areaDensity_eq_partialDeriv (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) {κ : X → V →L[ℝ] ℝ}
    (hκ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] ℝ) ∞ κ) {p : u.carrier}
    (hu : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p)
    (hd : ∀ v v', σ.toFun (u.toFun p) ![v, v'] =
      (show V →L[ℝ] ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] ℝ) κ (u.toFun p) v)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) w (u.toFun p) v') -
        (show V →L[ℝ] ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] ℝ) κ (u.toFun p) v')
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) w (u.toFun p) v)) :
    areaDensity σ u p = partialDeriv (κ ∘ u.toFun) 1 p (partialDeriv (w ∘ u.toFun) 0 p) -
      partialDeriv (κ ∘ u.toFun) 0 p (partialDeriv (w ∘ u.toFun) 1 p) := by
  let b (j : Fin 2) : E := mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single j (1 : ℝ))
  have h1 (j) : partialDeriv (w ∘ u.toFun) j p = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) w (u.toFun p) (b j) :=
    mfderiv_comp_apply p ((hw _).mdifferentiableAt (by simp)) hu (EuclideanSpace.single j (1 : ℝ))
  have h2 (j) : partialDeriv (κ ∘ u.toFun) j p =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] ℝ) κ (u.toFun p) (b j) :=
    mfderiv_comp_apply p ((hκ _).mdifferentiableAt (by simp)) hu (EuclideanSpace.single j (1 : ℝ))
  rw [h1, h1, h2, h2]
  refine Eq.trans (congrArg (σ.toFun (u.toFun p)) (funext fun i => ?_)) (hd (b 1) (b 0))
  fin_cases i <;> rfl

/-- A primitive near a point gives one of the area form of a curve, where the curve is near this
point. -/
theorem IsTameMap.exists_primitive (h : IsTameMap σ u w C) (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hx : HasPrimitiveNear σ L w C' r x) :
    ∃ κ : u.carrier → V →L[ℝ] ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, V →L[ℝ] ℝ) ∞ κ ∧
      (∀ p, ‖w (u.toFun p) - w x‖ < r → areaDensity σ u p =
        partialDeriv κ 1 p (partialDeriv (w ∘ u.toFun) 0 p) -
          partialDeriv κ 0 p (partialDeriv (w ∘ u.toFun) 1 p)) ∧
      (∀ p q, ‖w (u.toFun p) - w x‖ < r → ‖w (u.toFun q) - w x‖ < r →
        ‖κ p - κ q‖ ≤ C' * ‖w (u.toFun p) - w (u.toFun q)‖) ∧
      ∀ p ∈ (𝓡∂ 2).boundary u.carrier, ‖w (u.toFun p) - w x‖ < r → κ p = 0 := by
  obtain ⟨κ, hκ, hd, hl, h0⟩ := hx
  exact ⟨κ ∘ u.toFun, hκ.comp h.contMDiff, fun p hp => areaDensity_eq_partialDeriv hw hκ
    ((h.contMDiff p).mdifferentiableAt (by simp)) (hd _ hp), fun p q hp hq => hl _ _ hp hq,
    fun p hp hp' => h0 _ (u.mapsTo_boundary hp) hp'⟩

variable [FiniteDimensional ℝ V]

variable (V) in
/-- A smooth function of a vector that is one near the origin and zero far from it. -/
theorem exists_bump : ∃ (b : V → ℝ) (D : ℝ), 0 < D ∧ ContDiff ℝ ∞ b ∧ (∀ v, b v ∈ Icc (0 : ℝ) 1) ∧
    (∀ v, ‖v‖ ≤ 1 / 4 → b v = 1) ∧ (∀ v, 1 / 2 ≤ ‖v‖ → b v = 0) ∧ ∀ v, ‖fderiv ℝ b v‖ ≤ D := by
  let b : ContDiffBump (0 : V) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  obtain ⟨D, hD⟩ := (b.contDiff.continuous_fderiv (n := ∞)
    (by simp)).bounded_above_of_compact_support (b.hasCompactSupport.fderiv ℝ)
  refine ⟨b, max D 1, by positivity, b.contDiff, fun v => ⟨b.nonneg, b.le_one⟩, fun v hv =>
    b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hv), fun v hv => b.zero_of_le_dist ?_,
    fun v => (hD v).trans (le_max_left _ _)⟩
  rwa [dist_zero_right]

variable (E X V) in
/-- **Monotonicity**: a piece of a tame map on which it is not constant has a definite area. -/
theorem exists_forall_mul_sq_le (C : ℝ) : ∃ c > 0, ∀ (σ : SymplecticForm 𝓘(ℝ, E) X) (L : Set X)
    (w : X → V) (u : BareMap L) (μ : Measure u.carrier) (O : Set u.carrier) (p : u.carrier) (r : ℝ),
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w → IsTameMap σ u w C → IsAreaMeasure u σ μ → IsOpen O → p ∈ O →
    0 < r → (∀ q ∈ frontier O, r ≤ ‖w (u.toFun q) - w (u.toFun p)‖) →
    HasPrimitiveNear σ L w C r (u.toFun p) →
    c * r ^ 2 ≤ μ.real {q | q ∈ O ∧ ‖w (u.toFun q) - w (u.toFun p)‖ < r} ∨
      ∀ q ∈ connectedComponentIn O p, w (u.toFun q) = w (u.toFun p) := by
  obtain ⟨c, hc, hcV⟩ := exists_forall_mfderiv_eq_zero V (C := max C 1) (le_max_right _ _)
  obtain ⟨b, D, hD, hb, hb1, hb2, hb3, hb4⟩ := exists_bump V
  refine ⟨c / (16 * D ^ 2), by positivity, fun σ L w u μ O p r hw hu hμ hO hp hr hfr hx => ?_⟩
  by_cases hA : c / (16 * D ^ 2) * r ^ 2 ≤
    μ.real {q | q ∈ O ∧ ‖w (u.toFun q) - w (u.toFun p)‖ < r}
  · exact Or.inl hA
  refine Or.inr ?_
  obtain ⟨κ, hκ, hκd, hκl, hκ0⟩ := hu.exists_primitive hw hx
  let f : u.carrier → V := w ∘ u.toFun
  have hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, V) ∞ f := hw.comp hu.contMDiff
  -- the function whose slices are used
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = r / (4 * D) := ⟨_, rfl⟩
  have hm0 : 0 < m := hm ▸ by positivity
  have hrD : r / D = 4 * m := by
    rw [hm]
    field_simp
  let G : V → ℝ := fun v => r / D * b (r⁻¹ • (v - f p))
  have hG : ContDiff ℝ ∞ G :=
    contDiff_const.mul (hb.comp ((contDiff_id.sub contDiff_const).const_smul r⁻¹))
  have hGd : ∀ v v', |fderiv ℝ G v v'| ≤ ‖v'‖ := fun v v' => by
    have h1 : HasFDerivAt (fun v => r⁻¹ • (v - f p)) (r⁻¹ • ContinuousLinearMap.id ℝ V) v :=
      ((hasFDerivAt_id v).sub_const _).const_smul r⁻¹
    have h2 : HasFDerivAt G ((r / D) • (fderiv ℝ b (r⁻¹ • (v - f p))).comp
        (r⁻¹ • ContinuousLinearMap.id ℝ V)) v :=
      ((hb.differentiable (by simp) _).hasFDerivAt.comp v h1).const_mul (r / D)
    have h3 : fderiv ℝ G v v' = r / D * fderiv ℝ b (r⁻¹ • (v - f p)) (r⁻¹ • v') := by
      rw [h2.fderiv]
      rfl
    rw [h3, abs_mul, abs_of_pos (by positivity : 0 < r / D)]
    calc _ ≤ r / D * (D * (r⁻¹ * ‖v'‖)) := by
          have h4 := (fderiv ℝ b (r⁻¹ • (v - f p))).le_opNorm (r⁻¹ • v')
          rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, Real.norm_eq_abs] at h4
          exact mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_right (hb4 _)
            (by positivity))) (by positivity)
      _ = ‖v'‖ := by field_simp
  have hG0 : ∀ v, r / 2 ≤ ‖v - f p‖ → G v = 0 := fun v hv => by
    have h1 : b (r⁻¹ • (v - f p)) = 0 := hb3 _ (by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, le_inv_mul_iff₀ hr]
      linarith)
    simp only [G, h1, mul_zero]
  classical
  obtain ⟨hρ, hρO, hρO'⟩ := contMDiff_piecewise_zero hO (hG.contMDiff.comp hf) fun q hq => by
    have h1 : r / 2 < ‖f q - f p‖ := (half_lt_self hr).trans_le (hfr q hq)
    filter_upwards [(hf.continuous.sub continuous_const).norm.continuousAt.eventually_const_lt h1]
      with y hy using hG0 _ hy.le
  set ρ : u.carrier → ℝ := O.piecewise (G ∘ f) 0 with hρdef
  have hρm : ∀ q, m < ρ q → q ∈ O ∧ ‖f q - f p‖ < r := fun q hq => by
    by_cases hqO : q ∈ O
    · refine ⟨hqO, lt_of_not_ge fun h => ?_⟩
      rw [hρdef, piecewise_eq_of_mem _ _ _ hqO, Function.comp_apply, hG0 _ (by linarith)] at hq
      exact hq.not_gt hm0
    · rw [hρdef, piecewise_eq_of_notMem _ _ _ hqO] at hq
      exact absurd hq hm0.not_gt
  have hprim : HasPrimitiveBeyond (pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) u.toFun σ.toFun) f κ ρ (max C 1)
      m (5 * m) :=
    { sq_norm_le := fun q _ => (hu.sq_norm_le q).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hu.density_nonneg q))
      abs_le := fun q hq j => by
        rw [hρO q (hρm q hq.1).1 j]
        have h1 : partialDeriv (G ∘ f) j q = fderiv ℝ G (f q) (partialDeriv f j q) :=
          DFunLike.congr_fun ((hG.differentiable (by simp) (f q)).hasFDerivAt.hasMFDerivAt.comp q
            ((hf q).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv _
        rw [h1]
        exact hGd _ _
      norm_sub_le := fun q q' hq hq' => (hκl q q' (hρm q hq.1).2 (hρm q' hq'.1).2).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      eq_zero := fun q hq hq' => hκ0 q hq (hρm q hq'.1).2
      density_eq := Or.inl fun q hq => ⟨hκd q (hρm q hq).2, fun hqb => hκ0 q hqb (hρm q hq).2⟩ }
  -- the area where this function is large
  let χ : ℝ → ℝ := fun t => Real.smoothTransition ((t - m) / m)
  have hχ : Continuous χ :=
    Real.smoothTransition.continuous.comp ((continuous_id.sub continuous_const).div_const _)
  have hχm : ∀ t ≤ m, χ t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hm0.le)
  have h1 := hcV hprim (fun c v => hu.isSmoothForm.continuousInCharts _ c v) hf hκ hρ
    (a := 2 * m) (b := 3 * m) (by linarith) (by linarith) (by linarith) hχ
    (fun t => Real.smoothTransition.nonneg _) hχm
    (fun t ht => Real.smoothTransition.one_of_one_le ((one_le_div hm0).2 (by linarith [ht.le]))) (by
      have := hμ.1
      rw [← hμ.2 (fun q => χ (ρ q)) (hχ.comp hρ.continuous)]
      refine lt_of_le_of_lt ?_ ((not_le.1 hA).trans_eq (by rw [hm]; field_simp; ring))
      have hmeas : MeasurableSet {q | q ∈ O ∧ ‖w (u.toFun q) - w (u.toFun p)‖ < r} :=
        (hO.inter (isOpen_lt (hf.continuous.sub continuous_const).norm
          continuous_const)).measurableSet
      rw [← integral_indicator_one hmeas]
      refine integral_mono_of_nonneg (.of_forall fun q => Real.smoothTransition.nonneg _)
        ((integrable_const 1).indicator hmeas) (.of_forall fun q => ?_)
      by_cases hq : q ∈ {q | q ∈ O ∧ ‖w (u.toFun q) - w (u.toFun p)‖ < r}
      · exact (Real.smoothTransition.le_one _).trans_eq
          (indicator_of_mem hq (1 : u.carrier → ℝ)).symm
      · exact (hχm _ (not_lt.1 fun h => hq (hρm q h))).trans_le (indicator_of_notMem hq _).ge)
  -- the map is constant on the component
  have h2 : IsOpen {q | q ∈ O ∧ f q = f p} := isOpen_iff_mem_nhds.2 fun q hq => by
    have h3 : 3 * m < ρ q := by
      have h4 : b (r⁻¹ • (f q - f p)) = 1 := hb2 _ (by
        rw [hq.2, sub_self, smul_zero, norm_zero]
        norm_num)
      rw [hρdef, piecewise_eq_of_mem _ _ _ hq.1]
      change _ < r / D * b (r⁻¹ • (f q - f p))
      rw [h4, mul_one, hrD]
      linarith
    filter_upwards [hO.mem_nhds hq.1, Manifold.eventually_eq_of_mfderiv_eq_zero (I := 𝓡∂ 2)
      (isOpen_lt continuous_const hρ.continuous) (fun y _ => (hf y).mdifferentiableAt (by simp))
      (fun y hy => h1 y hy) h3] with y hy hy' using ⟨hy, hy'.trans hq.2⟩
  refine fun q hq => (isPreconnected_connectedComponentIn.subset_of_closure_inter_subset h2
    ⟨p, mem_connectedComponentIn hp, hp, rfl⟩ (fun y hy => ⟨connectedComponentIn_subset _ _ hy.2,
      ?_⟩) hq).2
  exact closure_minimal (fun z hz => hz.2) (isClosed_eq hf.continuous continuous_const) hy.1

/-- **No small components**: where the form has a primitive, a tame map is constant on components
of its domain. -/
theorem IsTameMap.exists_le_norm_sub (h : IsTameMap σ u w C) (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hi : Function.Injective w) {p : u.carrier} (hp : HasPrimitiveNear σ L w C' r (u.toFun p)) :
    ∃ q ∈ connectedComponent p, r ≤ ‖w (u.toFun q) - w (u.toFun p)‖ := by
  by_contra! hr
  obtain ⟨κ, hκ, hκd, -, hκ0⟩ := h.exists_primitive hw hp
  have hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, V) ∞ (w ∘ u.toFun) := hw.comp h.contMDiff
  obtain ⟨c, hc, hcV⟩ := exists_forall_mfderiv_eq_zero V (C := max C 1) (le_max_right _ _)
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
  have hO : IsOpen (connectedComponent p) := isOpen_connectedComponent
  obtain ⟨A, hA⟩ : ∃ A, A = integral (𝓡∂ 2) (BorderedRiemannSurface.orientation u.carrier)
    (pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) u.toFun σ.toFun) := ⟨_, rfl⟩
  obtain ⟨t, ht, hAt⟩ : ∃ t : ℝ, 1 ≤ t ∧ A < c * t := ⟨|A| / c + 1, by
    have := abs_nonneg A
    constructor
    · linarith [div_nonneg this hc.le]
    · rw [mul_add, mul_div_cancel₀ _ hc.ne']
      linarith [le_abs_self A]⟩
  -- a function that is large on the component and zero elsewhere
  classical
  obtain ⟨hρ, -, -⟩ := contMDiff_piecewise_zero hO (contMDiff_const (c := 5 * t)) fun q hq =>
    absurd hq (by simp [(IsClopen.frontier_eq ⟨isClosed_connectedComponent, hO⟩)])
  set ρ : u.carrier → ℝ := (connectedComponent p).piecewise (fun _ => 5 * t) 0 with hρdef
  have hρt : ∀ q, t < ρ q → q ∈ connectedComponent p ∧ ρ q = 5 * t := fun q hq => by
    by_cases hqO : q ∈ connectedComponent p
    · exact ⟨hqO, piecewise_eq_of_mem _ _ _ hqO⟩
    · rw [hρdef, piecewise_eq_of_notMem _ _ _ hqO] at hq
      exact absurd hq (by simp; linarith)
  have hρ4 : ∀ q, ρ q ∉ Ioo t (4 * t) := fun q hq => by linarith [(hρt q hq.1).2, hq.2]
  have hprim : HasPrimitiveBeyond (pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) u.toFun σ.toFun) (w ∘ u.toFun) κ
      ρ (max C 1) t (4 * t) :=
    { sq_norm_le := fun q _ => (h.mono (le_max_left _ _)).sq_norm_le q
      abs_le := fun q hq => absurd hq (hρ4 q)
      norm_sub_le := fun q _ hq => absurd hq (hρ4 q)
      eq_zero := fun q _ hq => absurd hq (hρ4 q)
      density_eq := Or.inl fun q hq => ⟨hκd q (hr q (hρt q hq).1), fun hqb =>
        hκ0 q hqb (hr q (hρt q hq).1)⟩ }
  let χ : ℝ → ℝ := fun s => Real.smoothTransition ((s - t) / t)
  have hχ : Continuous χ :=
    Real.smoothTransition.continuous.comp ((continuous_id.sub continuous_const).div_const _)
  have hα : ContinuousInCharts (𝓡∂ 2) (pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) u.toFun σ.toFun) :=
    fun c v => h.isSmoothForm.continuousInCharts _ c v
  have h0 := hcV hprim hα hf hκ hρ (a := 2 * t) (b := 3 * t) (by linarith) (by linarith)
    (by linarith) hχ (fun s => Real.smoothTransition.nonneg _)
    (fun s hs => Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
    (fun s hs => Real.smoothTransition.one_of_one_le
      ((one_le_div (by linarith)).2 (by linarith [hs.le]))) (by
      refine lt_of_le_of_lt (integral_le_integral (fun c v =>
        (hχ.comp hρ.continuous).continuousOn.smul (hα c v)) hα fun q => ?_) (hA ▸ hAt.trans_le ?_)
      · exact mul_le_of_le_one_left (h.density_nonneg q) (Real.smoothTransition.le_one _)
      · rw [show 3 * t - 2 * t = t by ring]
        exact mul_le_mul_of_nonneg_left (by nlinarith) hc.le)
  -- the map is constant on the component
  obtain ⟨q, hq, hqp⟩ := u.isBare p
  refine hqp (hi (Manifold.eq_of_mfderiv_eq_zero_of_isPreconnected (I := 𝓡∂ 2) hO
    isPreconnected_connectedComponent (fun y _ => (hf y).mdifferentiableAt (by simp))
    (fun y hy => h0 y ?_) hq mem_connectedComponent))
  rw [hρdef, piecewise_eq_of_mem _ _ _ hy]
  linarith

end BareCurves
