/-
Stokes' theorem for operators with flat frames.
-/
import Canon.Lemmas.BareCurves.Linear.ChartStokes
import Canon.Lemmas.BareCurves.Linear.FlatSections
import Canon.Lemmas.BareCurves.Linear.VolumeForms

/-!
# Stokes' theorem for operators with flat frames

Let an operator of a bundle along a curve have flat frames.  By Stokes' theorem the pairing of its
values with a section that it kills is zero.

## Main definition

* `BareCurves.operatorMap`: the operator on the sections with the boundary condition.

## Main result

* `BareCurves.exists_nhds_chartPairing_eq_zero`: the pairing for sections with small support.
-/

open Manifold Filter MeasureTheory Metric Set SkeinCount SingularInstanton
open scoped ContDiff Topology

noncomputable section

namespace BareCurves

section Determinant

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The determinant of two pairs of functions, the second of which is holomorphic. -/
private theorem mvfderiv_determinant {c b : S → Fin 2 → ℂ} {p : S}
    (hc : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin 2 → ℂ) c p)
    (hb : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin 2 → ℂ) b p) (hb0 : dbar b p = 0) {h : S → ℂ}
    (hh : h =ᶠ[𝓝 p] fun r => b r 1 * c r 0 - b r 0 * c r 1) (v : EuclideanSpace ℝ (Fin 2)) :
    mvfderiv (𝓡∂ 2) h p v + Complex.I * mvfderiv (𝓡∂ 2) h p (turn v) =
      b p 1 * dbar c p v 0 - b p 0 * dbar c p v 1 := by
  have h1 {F : S → Fin 2 → ℂ} (hF : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin 2 → ℂ) F p) (k : Fin 2) :
      HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℂ) (fun r => F r k) p
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) k).comp
          (mvfderiv (𝓡∂ 2) F p)) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) k).hasMFDerivAt.comp p
      hF.hasMFDerivAt
  have h2 := ((((h1 hb 1).mul (h1 hc 0)).sub ((h1 hb 0).mul (h1 hc 1))).congr_of_eventuallyEq
    hh).mfderiv
  have h3 (v : EuclideanSpace ℝ (Fin 2)) : mvfderiv (𝓡∂ 2) h p v = b p 1 * mvfderiv (𝓡∂ 2) c p v 0 +
      c p 0 * mvfderiv (𝓡∂ 2) b p v 1 - (b p 0 * mvfderiv (𝓡∂ 2) c p v 1 +
        c p 1 * mvfderiv (𝓡∂ 2) b p v 0) :=
    congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ => L v) h2
  have h4 (k : Fin 2) : mvfderiv (𝓡∂ 2) b p v k +
      Complex.I * mvfderiv (𝓡∂ 2) b p (turn v) k = 0 :=
    congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℂ) => L v k) hb0
  have h5 (k : Fin 2) : dbar c p v k = mvfderiv (𝓡∂ 2) c p v k +
      Complex.I * mvfderiv (𝓡∂ 2) c p (turn v) k := rfl
  refine (congrArg₂ (fun x y => x + Complex.I * y) (h3 v) (h3 (turn v))).trans ?_
  rw [h5, h5]
  linear_combination c p 0 * h4 1 - c p 1 * h4 0

end Determinant

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X}
  {u : S → X} {π : S → E →L[ℝ] E} {A : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
  {Ω : S → E [⋀^Fin 3]→L[ℝ] ℂ} {d : S → E} {e : Fin 2 → S → E}

/-- The operator of a bundle on the sections with the boundary condition. -/
def operatorMap [FiniteDimensional ℝ E] (hu : IsBorderedCurve J i u) (hπ : IsSubbundle J i u π)
    (hA : A ∈ bundlePotentials J u π) : sectionSpace hu π →ₗ[ℝ] formSpace hu π where
  toFun s := ⟨bundleOperator J u π A s, bundleOperator_mem hu hπ hA s.2.1⟩
  map_add' s s' := Subtype.ext (funext fun p => by
    have h : linearisedEquation J u (s.1 + s'.1) p =
        linearisedEquation J u s.1 p + linearisedEquation J u s'.1 p :=
      linearisedEquation_add s.2.1 s'.2.1 p
    change (π p).comp (linearisedEquation J u (s.1 + s'.1) p) + A p (s.1 p + s'.1 p) =
      (π p).comp (linearisedEquation J u s.1 p) + A p (s.1 p) +
        ((π p).comp (linearisedEquation J u s'.1 p) + A p (s'.1 p))
    rw [h, ContinuousLinearMap.comp_add, map_add]
    abel)
  map_smul' c s := Subtype.ext (funext fun p => by
    have h : linearisedEquation J u (c • s.1) p = c • linearisedEquation J u s.1 p :=
      linearisedEquation_smul s.2.1 c p
    change (π p).comp (linearisedEquation J u (c • s.1) p) + A p (c • s.1 p) =
      c • ((π p).comp (linearisedEquation J u s.1 p) + A p (s.1 p))
    rw [h, ContinuousLinearMap.comp_smul, map_smul, smul_add])

/-- The operator does not enlarge supports. -/
theorem operatorMap_apply_eq_zero [FiniteDimensional ℝ E] (hu : IsBorderedCurve J i u)
    (hπ : IsSubbundle J i u π) (hA : A ∈ bundlePotentials J u π) {s : sectionSpace hu π} {p : S}
    (hp : p ∉ tsupport s.1) : (operatorMap hu hπ hA s).1 p = 0 :=
  (bundleOperator_congr (notMem_tsupport_iff_eventuallyEq.1 hp)).trans
    (congrFun (congrArg Subtype.val (map_zero (operatorMap hu hπ hA))) p)

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S]
  [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The coefficients of a combination of the frame. -/
theorem frameCoefficients_pairMap {p : S}
    (hω : ∀ v, Ω p (Function.update v 0 (structureAt J (u p) (v 0))) = Complex.I * Ω p v)
    (h1 : Ω p ![d p, e 0 p, e 1 p] = 1) (z : Fin 2 → ℂ) :
    frameCoefficients Ω d e p (pairMap J u e p z) = z := by
  funext k
  rw [frameCoefficients_apply, pairMap, apply_update_coordMap hω,
    Finset.sum_eq_single k (fun l _ hl => ?_) (by simp)]
  · have h2 : ![d p, e 0 p, e 1 p] k.succ = e k p := by
      fin_cases k <;> rfl
    rw [← h2, Function.update_eq_self, h1, mul_one]
  · have h2 : ![d p, e 0 p, e 1 p] l.succ = e l p := by
      fin_cases l <;> rfl
    rw [← h2]
    exact mul_eq_zero_of_right _ ((Ω p).toAlternatingMap.map_update_self _
      fun h => hl (Fin.succ_injective _ h).symm)

/-- At boundary points the unit vector of a chart is tangent to the boundary. -/
theorem exists_unitVector_eq {q p : S} (hp : p ∈ (extChartAt (𝓡∂ 2) q).source)
    (hpb : p ∈ (𝓡∂ 2).boundary S) : ∃ r : ℝ, unitVector q p = r • EuclideanSpace.single 1 1 := by
  obtain ⟨r, -, h⟩ := exists_tangentCoordChange_single (p := q) (q := p)
    (by rwa [← extChartAt_source (𝓡∂ 2)]) hpb
  have h1 : planeEquiv.symm 1 = (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) := by
    rw [ContinuousLinearEquiv.symm_apply_eq, planeEquiv_apply]
    apply Complex.ext <;> simp
  refine ⟨r, ?_⟩
  rw [unitVector, h1, h]
  ext k
  fin_cases k <;> simp

/-- **Stokes' theorem for an operator with a flat frame.** -/
theorem exists_nhds_chartPairing_eq_zero [FiniteDimensional ℝ E] [CompactSpace S]
    (hu : IsBorderedCurve J i u) (hπ : IsSubbundle J i u π)
    (hπu : ∀ p x, π p x = 0 ↔ x ∈ range (curveDeriv (E := E) u p)) (hΩ : IsRealVolume J i u Ω)
    (hA : A ∈ bundlePotentials J u π) {q : S} (he : ∀ k, e k ∈ bundleSections i u π)
    (hD : ∀ᶠ p in 𝓝 q, (∀ k, bundleOperator J u π A (e k) p = 0 ∧
      bundleOperator J u π A (fun r => structureAt J (u r) (e k r)) p = 0) ∧
        ∀ v, Ω p ![curveDeriv u p v, e 0 p, e 1 p] = chartDeriv q p v) :
    ∃ N ∈ 𝓝 q, ∀ s w : sectionSpace hu π, tsupport s.1 ⊆ N → operatorMap hu hπ hA w = 0 →
      chartPairing u Ω q (operatorMap hu hπ hA s).1 w.1 = 0 := by
  obtain ⟨x, hx, -, hxq⟩ := exists_eventually_eq_unitVector q
  have hd := isSmoothAlong_curveDeriv hu.contMDiff hx
  set d : S → E := fun p => curveDeriv u p (x p) with hd'
  have hes (k : Fin 2) := (he k).1
  refine ⟨_, ((hD.and hxq).and (extChartAt_source_mem_nhds (I := 𝓡∂ 2) q)).eventually_nhds,
    fun s w hs hw => ?_⟩
  let h (p : S) : ℂ := Ω p ![d p, s.1 p, w.1 p]
  let g (p : S) : ℂ := Ω p ![d p, bundleOperator J u π A s.1 p (x p), w.1 p]
  have hs0 {p : S} (hp : p ∉ tsupport s.1) : bundleOperator J u π A s.1 p = 0 :=
    operatorMap_apply_eq_zero hu hπ hA hp
  have hgs {p : S} (hp : p ∉ tsupport s.1) : g p = 0 :=
    (Ω p).map_coord_zero 1 (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => L (x p)) (hs0 hp))
  have hhs {p : S} (hp : p ∉ tsupport s.1) : h p = 0 :=
    (Ω p).map_coord_zero 1 (image_eq_zero_of_notMem_tsupport hp : s.1 p = 0)
  have hss : tsupport s.1 ⊆ (extChartAt (𝓡∂ 2) q).source := fun p hp => (hs hp).self_of_nhds.2
  have key := setIntegral_re_dbar_eq_zero (q := q) (h := h) (g := g)
    (contMDiff_volume hΩ hd s.2.1 w.2.1)
    ((closure_minimal (fun p hp => by_contra fun h' => Function.mem_support.1 hp (hhs h'))
      (isClosed_tsupport _)).trans hss)
    (fun p hp => ?_)
    (contMDiff_volume hΩ hd ((operatorMap hu hπ hA s).2.1.comp hx) w.2.1).continuous
    ((closure_minimal (fun p hp => by_contra fun h' => Function.mem_support.1 hp (hgs h'))
      (isClosed_tsupport _)).trans hss)
    fun p hp => ?_
  · refine Eq.trans (integral_congr_ae (.of_forall fun z => ?_)) key
    by_cases hz : chartPoint q z ∈ tsupport s.1
    · have h1 : x (chartPoint q z) = unitVector q (chartPoint q z) := (hs hz).self_of_nhds.1.2
      simp only [g, hd', h1]
      rfl
    · have h1 : (operatorMap hu hπ hA s).1 (chartPoint q z) (unitVector q (chartPoint q z)) = 0 :=
        congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => L _) (hs0 hz)
      beta_reduce
      rw [(Ω _).map_coord_zero 1 h1, hgs hz]
  · by_cases hps : p ∈ tsupport s.1
    · obtain ⟨m, hm, v₁, h1⟩ := s.2.2.2 p hp
      obtain ⟨m', hm', v₂, h2⟩ := w.2.2.2 p hp
      obtain rfl := hu.isSmoothEmbedding.isEmbedding.injective (hm.trans hm'.symm)
      obtain ⟨v₀, h0⟩ := hu.exists_threefoldDeriv_eq hp hm
      obtain ⟨r, hr⟩ := exists_unitVector_eq (hss hps) hp
      have h3 := hΩ.im_eq_zero p hp m hm ![r • v₀, v₁, v₂]
      have h4 : d p = threefoldDeriv i m (r • v₀) := by
        rw [map_smul, h0, ← map_smul, ← hr, ← (hs hps).self_of_nhds.1.2]
      simp only [h]
      rw [h1, h2, hΩ.apply_proj hu hπu hπ.apply_apply]
      refine Eq.trans (congrArg (fun w => (Ω p w).im) (funext fun k => ?_)) h3
      fin_cases k
      exacts [h4, rfl, rfl]
    · rw [hhs hps, Complex.zero_im]
  · by_cases hps : p ∈ tsupport s.1
    · have hgood := hs hps
      have h1 : ∀ᶠ r in 𝓝 p, Ω r ![d r, e 0 r, e 1 r] = 1 := by
        filter_upwards [hgood] with r hr
        simp only [hd']
        rw [hr.1.1.2, hr.1.2, chartDeriv_unitVector hr.2]
      let c (s : S → E) (r : S) : Fin 2 → ℂ := frameCoefficients Ω d e r (s r)
      have hc (s : sectionSpace hu π) : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 2 → ℂ) ∞ (c s.1) :=
        contMDiff_frameCoefficients hΩ hd hes s.2.1
      have h2 (s : sectionSpace hu π) : s.1 =ᶠ[𝓝 p] fun r => pairMap J u e r (c s.1 r) := by
        filter_upwards [h1] with r hr
        exact (pairMap_frameCoefficients hu hπ hΩ (fun k => (he k).2.1 r)
          ((hπu r _).2 ⟨x r, rfl⟩) hr (s.2.2.1 r)).symm
      have h3 (s : sectionSpace hu π) (v) : bundleOperator J u π A s.1 p v =
          pairMap J u e p (dbar (c s.1) p v) := by
        rw [bundleOperator_congr (h2 s)]
        exact bundleOperator_pairMap hu hπ hes (fun k => (he k).2.1 p)
          (.inr hgood.self_of_nhds.1.1.1) ((hc s).mdifferentiable (by simp) p) v
      have h4 : dbar (c w.1) p = 0 := ContinuousLinearMap.ext fun v => by
        rw [← frameCoefficients_pairMap (hΩ.map_structure p) h1.self_of_nhds (dbar (c w.1) p v),
          ← h3]
        have h5 : bundleOperator J u π A w.1 p v = 0 :=
          congrArg (fun f : formSpace hu π => f.1 p v) hw
        rw [h5, map_zero]
        rfl
      have h5 (r : S) (y : E) (hr : w.1 r = pairMap J u e r (c w.1 r)) : Ω r ![d r, y, w.1 r] =
          c w.1 r 1 * frameCoefficients Ω d e r y 0 -
            c w.1 r 0 * frameCoefficients Ω d e r y 1 := by
        have h6 := apply_coordMap_pair (hΩ.map_structure r) (d r) y (fun k => e k r)
          (z := c w.1 r) (h := ![c w.1 r 1, -c w.1 r 0]) (neg_neg _).symm rfl
        rw [hr]
        refine h6.trans ?_
        rw [Fin.sum_univ_two, sub_eq_add_neg, ← neg_mul]
        rfl
      rw [← hgood.self_of_nhds.1.2, mvfderiv_determinant ((hc s).mdifferentiable (by simp) p)
        ((hc w).mdifferentiable (by simp) p) h4 ((h2 w).mono fun r hr => h5 r _ hr)]
      simp only [g]
      rw [h5 p _ (h2 w).self_of_nhds, h3, frameCoefficients_pairMap (hΩ.map_structure p)
        h1.self_of_nhds]
    · have h1 : h =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport s.1).isOpen_compl.mem_nhds hps] with r hr using hhs hr
      have h2 (v : EuclideanSpace ℝ (Fin 2)) : mvfderiv (𝓡∂ 2) h p v = 0 :=
        congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ => L v)
          (h1.mfderiv_eq.trans mfderiv_const)
      refine (congrArg₂ (fun a b => a + Complex.I * b) (h2 _) (h2 _)).trans ?_
      rw [hgs hps, mul_zero, add_zero]

end BareCurves
