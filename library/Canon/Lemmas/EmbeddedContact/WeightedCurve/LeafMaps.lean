/-
Holomorphic maps in the cylinders over Reeb trajectories.
-/
import Canon.Lemmas.EmbeddedContact.ReebFlow
import Canon.Lemmas.EmbeddedContact.WeightedCurve.PlaneMaps

/-!
# Cylinders over Reeb trajectories

The cylinders over Reeb trajectories are the leaves of a holomorphic foliation of the
symplectisation.  A holomorphic map without `dα`-energy runs in a leaf.

## Main definitions

* `EmbeddedContact.leafMap`: the cylinder over the trajectory through a point.

## Main results

* `EmbeddedContact.isHolomorphicMap_leafMap`: the cylinder over a trajectory is holomorphic.
* `EmbeddedContact.IsHolomorphicMap.exists_leafMap`: a holomorphic map without energy runs near each
  point in the cylinder over a trajectory.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric FarFloer.Taubes Manifold3 Manifold3.Reeb

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {X : M → ℝ × Space →L[ℝ] ℝ × Space}
  {ϕ : ℝ → M → M}

/-- The Reeb flow preserves the Reeb field. -/
theorem flowDifferential_field [T2Space M] (hα : IsContactForm o α) (hϕ : IsReebFlow α ϕ) (t : ℝ)
    (x : M) : flowDifferential ϕ t x (field hα x) = field hα (ϕ t x) := by
  have h1 (s : ℝ) : flowDifferential ϕ t (ϕ s x) (field hα (ϕ s x)) = field hα (ϕ (s + t) x) := by
    have h2 := HasMFDerivAt.comp s (mdifferentiableAt_flow hϕ t _).hasMFDerivAt
      (isMIntegralCurve_field hα (hϕ.2.2 x) s)
    have h3 := (isMIntegralCurve_field hα (hϕ.2.2 x)).comp_add t s
    have h4 : (ϕ t ∘ fun s => ϕ s x) = (fun t => ϕ t x) ∘ (· + t) := funext fun s =>
      (flow_add hα hϕ t s x).symm.trans (congrArg (fun t => ϕ t x) (add_comm t s))
    rw [h4] at h2
    have h5 := DFunLike.congr_fun (hasMFDerivAt_unique h2 h3) (1 : ℝ)
    exact ((congrArg (flowDifferential ϕ t (ϕ s x)) (one_smul ℝ _)).symm.trans h5).trans
      (one_smul ℝ _)
  have h2 := h1 0
  rwa [hϕ.2.1, zero_add] at h2

/-- A map of the line with the derivative zero is constant. -/
theorem eventually_eq_of_hasMFDerivAt_zero {g : ℝ → M} {r₀ : ℝ}
    (h : ∀ᶠ r in 𝓝 r₀, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) g r 0) : ∀ᶠ r in 𝓝 r₀, g r = g r₀ := by
  let e := extChartAt (𝓡 3) (g r₀)
  obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff_ball.1 (h.and
    (h.self_of_nhds.continuousAt.eventually_mem (extChartAt_source_mem_nhds (I := 𝓡 3) (g r₀))))
  have h2 (r : ℝ) (hr : r ∈ ball r₀ δ) : HasDerivAt (e ∘ g) 0 r := by
    have h3 := (h1 r hr).2
    rw [extChartAt_source] at h3
    have h4 := (hasMFDerivAt_extChartAt (I := 𝓡 3) h3).comp r (h1 r hr).1
    have h5 : HasFDerivAt (e ∘ g) (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) r :=
      hasMFDerivAt_iff_hasFDerivAt.1 (h4.congr_mfderiv (ContinuousLinearMap.comp_zero _))
    exact h5.hasDerivAt
  filter_upwards [ball_mem_nhds r₀ hδ] with r hr
  refine e.injOn (h1 r hr).2 (mem_extChartAt_source _) ?_
  exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball r₀ δ).isPreconnected
    (fun r hr => (h2 r hr).differentiableAt.differentiableWithinAt) (fun r hr => (h2 r hr).deriv) hr
    (mem_ball_self hδ)

/-- **Curves along the Reeb field** run in one trajectory. -/
theorem eventually_flow_eq [T2Space M] (hα : IsContactForm o α) (hϕ : IsReebFlow α ϕ) {y : ℝ → M}
    {τ c : ℝ → ℝ} {r₀ : ℝ} (h : ∀ᶠ r in 𝓝 r₀, HasDerivAt τ (c r) r ∧
      HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) y r ((1 : ℝ →L[ℝ] ℝ).smulRight (c r • field hα (y r)))) :
    ∀ᶠ r in 𝓝 r₀, ϕ (-τ r) (y r) = ϕ (-τ r₀) (y r₀) := by
  refine eventually_eq_of_hasMFDerivAt_zero (h.mono fun r ⟨hτ, hy⟩ => ?_)
  have hF : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) (fun p : ℝ × M => ϕ p.1 p.2)
      (-τ r, y r) := hϕ.1.mdifferentiable (by simp) _
  have h1 := HasMFDerivAt.comp r hF.hasMFDerivAt
    ((hasMFDerivAt_iff_hasFDerivAt.2 hτ.neg.hasFDerivAt).prodMk hy)
  refine h1.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
  let R : EuclideanSpace ℝ (Fin 3) := field hα (ϕ (-τ r) (y r))
  have h2 : (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => ϕ t (y r)) (-τ r)) (-c r) = -c r • R :=
    DFunLike.congr_fun (isMIntegralCurve_field hα (hϕ.2.2 (y r)) (-τ r)).mfderiv (-c r)
  let R' : EuclideanSpace ℝ (Fin 3) := field hα (y r)
  have h3 : flowDifferential ϕ (-τ r) (y r) (c r • R') = c r • R :=
    (map_smul _ _ _).trans (congrArg (c r • ·) (flowDifferential_field hα hϕ _ _))
  have h4 := mfderiv_prod_eq_add_apply hF (v := (-c r, c r • R'))
  have h5 : -c r • R + c r • R = 0 := by rw [neg_smul, neg_add_cancel]
  refine Eq.trans ?_ (h4.trans ((congrArg₂ (· + ·) h2 h3).trans h5))
  exact congrArg (show ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) from
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) (fun p : ℝ × M => ϕ p.1 p.2) (-τ r, y r))
    (Prod.ext (one_smul ℝ (-c r)) (one_smul ℝ (c r • R')))

/-- A tamed structure on the plane of the line and the Reeb vector. -/
theorem IsTamedStructure.apply_smul (hX : IsTamedStructure α X) (hα : IsContactForm o α) {x : M}
    {R : Space} (hR : IsReebVector α x R) (s c : ℝ) : X x (s, c • R) = (-c, s • R) := by
  have h1 : X x (1, 0) = (0, R) := Prod.ext (hX.apply_height x).1
    ((existsUnique_isReebVector hα x).unique (hX.apply_height x).2 hR)
  have h2 : X x (0, R) = -(1, 0) := by rw [← h1, hX.apply_apply]
  have h3 : ((s, c • R) : ℝ × Space) = s • (1, 0) + c • (0, R) := by simp
  rw [h3, map_add, map_smul, map_smul, h1, h2]
  simp

/-- The cylinder over the trajectory through a point. -/
def leafMap (ϕ : ℝ → M → M) (p : ℝ × M) (w : ℂ) : ℝ × M := (p.1 + w.re, ϕ w.im p.2)

/-- The cylinder over the trajectory through a point starts at the point. -/
theorem leafMap_zero (hϕ : IsReebFlow α ϕ) (p : ℝ × M) : leafMap ϕ p 0 = p := by
  simp [leafMap, hϕ.2.1]

/-- The cylinder over a trajectory is smooth. -/
theorem contMDiff_leafMap (hϕ : IsReebFlow α ϕ) (p : ℝ × M) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (leafMap ϕ p) :=
  (contDiff_const.add Complex.reCLM.contDiff).contMDiff.prodMk
    (hϕ.1.comp (Complex.imCLM.contDiff.contMDiff.prodMk contMDiff_const))

/-- The cylinder over a trajectory is tangent to the line and the Reeb vector. -/
theorem exists_curveDeriv_leafMap (hϕ : IsReebFlow α ϕ) (p : ℝ × M) (w : ℂ) :
    ∃ R : Space, IsReebVector α (ϕ w.im p.2) R ∧
      ∀ v, curveDeriv (planeMap ∅ (leafMap ϕ p)) w v = (v.re, v.im • R) := by
  refine ⟨_, (hϕ.2.2 p.2).2 w.im, fun v => Prod.ext ?_ ?_⟩
  · have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun w : ℂ => p.1 + w.re) w Complex.reCLM :=
      hasMFDerivAt_iff_hasFDerivAt.2 (Complex.reCLM.hasFDerivAt.const_add p.1)
    exact DFunLike.congr_fun h1.mfderiv v
  · have h1 := HasMFDerivAt.comp w ((hϕ.2.2 p.2).1 w.im).hasMFDerivAt
      (hasMFDerivAt_iff_hasFDerivAt.2 Complex.imCLM.hasFDerivAt)
    let L : ℝ →L[ℝ] Space := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => ϕ t p.2) w.im
    exact (DFunLike.congr_fun h1.mfderiv v).trans
      ((congrArg L (mul_one v.im).symm).trans (L.map_smul v.im 1))

/-- **The cylinder over a trajectory** is holomorphic. -/
theorem isHolomorphicMap_leafMap (hα : IsContactForm o α) (hX : IsTamedStructure α X)
    (hϕ : IsReebFlow α ϕ) (p : ℝ × M) : IsHolomorphicMap X univ (leafMap ϕ p) := by
  refine ⟨(contMDiff_leafMap hϕ p).contMDiffOn, fun w _ v => ?_⟩
  obtain ⟨R, hR, h1⟩ := exists_curveDeriv_leafMap hϕ p w
  rw [h1, h1]
  refine Eq.trans ?_ (hX.apply_smul hα hR v.re v.im).symm
  simp

/-- **A curve without energy** runs near each point in the cylinder over a trajectory. -/
theorem IsHolomorphicMap.exists_leafMap [T2Space M] (hα : IsContactForm o α)
    (hX : IsTamedStructure α X) (hϕ : IsReebFlow α ϕ) {U : Set ℂ} {φ : ℂ → ℝ × M} {a : ℂ}
    (hφ : IsHolomorphicMap X U φ) (hU : IsOpen U) (ha : a ∈ U)
    (h : ∀ z ∈ U, ∀ v w : ℂ, Manifold.extDeriv (𝓡 3) α (φ z).2
      ![(planeMap ∅ φ).projDeriv z v, (planeMap ∅ φ).projDeriv z w] = 0) :
    ∃ θ : ℂ → ℂ, AnalyticAt ℂ θ a ∧ θ a = 0 ∧ ∀ᶠ z in 𝓝 a, φ z = leafMap ϕ (φ a) (θ z) := by
  -- the map is tangent to the Reeb field
  have h1 (z : ℂ) (hz : z ∈ U) (v : ℂ) : (planeMap ∅ φ).projDeriv z v =
      -(planeMap ∅ φ).heightDeriv z (Complex.I * v) • (show Space from field hα (φ z).2) := by
    have hR := (hX.apply_height (φ z).2).2
    have h1 := hφ.2 z hz v
    obtain ⟨c, hc⟩ : ∃ c : ℝ, (planeMap ∅ φ).projDeriv z v = c • (X (φ z).2 (1, 0)).2 := by
      by_contra! hc
      have h2 := hX.extDeriv_pos (φ z).2 (curveDeriv (planeMap ∅ φ) z v) hc
      rw [← h1] at h2
      exact h2.ne' (h z hz v (Complex.I * v))
    have h2 : curveDeriv (planeMap ∅ φ) z v =
        ((planeMap ∅ φ).heightDeriv z v, c • (X (φ z).2 (1, 0)).2) := Prod.ext rfl hc
    rw [h2, hX.apply_smul hα hR] at h1
    have h3 : (planeMap ∅ φ).heightDeriv z (Complex.I * v) = -c := congrArg Prod.fst h1
    rw [h3, neg_neg, hc]
    exact congrArg (c • ·) (eq_field hα hR)
  let c (r : ℝ) : ℝ := -(planeMap ∅ φ).heightDeriv (a + r : ℂ) Complex.I
  let τ (r : ℝ) : ℝ := ∫ s in (0)..r, c s
  have h2 : ∀ᶠ r : ℝ in 𝓝 0, HasDerivAt τ (c r) r ∧
      HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun r : ℝ => (φ (a + r)).2) r
        ((1 : ℝ →L[ℝ] ℝ).smulRight (c r • field hα (φ (a + r)).2)) := by
    have h2 : ContinuousAt (fun r : ℝ => a + r) 0 := by fun_prop
    obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff_ball.1
      (h2.eventually_mem (hU.mem_nhds (by simpa using ha)))
    have hc : ContinuousOn c (ball 0 δ) := by
      have h4 : ContDiffOn ℝ ∞ (fun z => (φ z).1) U :=
        (contMDiff_fst.comp_contMDiffOn hφ.1).contDiffOn
      have h5 : c = fun r : ℝ => -fderiv ℝ (fun z => (φ z).1) (a + r) Complex.I := funext fun r =>
        congrArg (fun L : ℂ →L[ℝ] ℝ => -L Complex.I) mfderiv_eq_fderiv
      rw [h5]
      exact (((h4.continuousOn_fderiv_of_isOpen hU (by simp)).comp (by fun_prop) h3).clm_apply
        continuousOn_const).neg
    filter_upwards [ball_mem_nhds 0 hδ] with r hr
    refine ⟨intervalIntegral.integral_hasDerivAt_right (hc.mono
      ((convex_ball (0 : ℝ) δ).ordConnected.uIcc_subset (mem_ball_self hδ) hr)).intervalIntegrable
      (hc.stronglyMeasurableAtFilter isOpen_ball r hr)
      (hc.continuousAt (isOpen_ball.mem_nhds hr)), ?_⟩
    have h4 : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 3) (fun z => (φ z).2) (a + r)
        ((planeMap ∅ φ).projDeriv (a + r : ℂ)) :=
      (mdifferentiableAt_snd.comp _ (hφ.mdifferentiableAt hU (h3 r hr))).hasMFDerivAt
    refine (HasMFDerivAt.comp r h4 (hasMFDerivAt_iff_hasFDerivAt.2
      (Complex.ofRealCLM.hasFDerivAt.const_add a))).congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    refine (congrArg ((planeMap ∅ φ).projDeriv (a + r : ℂ)) Complex.ofReal_one).trans
      ((h1 _ (h3 r hr) 1).trans ?_)
    rw [mul_one]
    exact (one_smul ℝ (c r • (show Space from field hα (φ (a + r)).2))).symm
  have h3 := eventually_flow_eq hα hϕ h2
  have hτ : τ 0 = 0 := intervalIntegral.integral_same
  have h4 : ∀ᶠ r : ℝ in 𝓝 0, φ (a + r) =
      leafMap ϕ (φ a) (((φ (a + r)).1 - (φ a).1 : ℝ) + τ r * Complex.I) := by
    filter_upwards [h3] with r hr
    rw [hτ, neg_zero, hϕ.2.1, Complex.ofReal_zero, add_zero] at hr
    refine Prod.ext (by simp [leafMap]) ?_
    simp [leafMap, ← hr, ← flow_add hα hϕ, hϕ.2.1]
  refine (hφ.exists_factor hX.toIsInvariantStructure hU (isHolomorphicMap_leafMap hα hX hϕ (φ a))
    isOpen_univ ha (mem_univ 0) (leafMap_zero hϕ _).symm ?_).resolve_left
      fun ⟨N, hN, N', hN', h5⟩ => ?_
  · obtain ⟨R, -, h6⟩ := exists_curveDeriv_leafMap hϕ (φ a) 0
    intro h7
    simpa [h7] using congrArg Prod.fst (h6 1)
  · have h6 : ContinuousAt (fun r : ℝ => a + r) 0 := by fun_prop
    have h7 : Tendsto (fun r : ℝ => (((φ (a + r)).1 - (φ a).1 : ℝ) + τ r * Complex.I : ℂ))
        (𝓝 0) (𝓝 0) := by
      have h8 : ContinuousAt φ (a + (0 : ℝ)) := by
        simpa using (hφ.1.contMDiffAt (hU.mem_nhds ha)).continuousAt
      have h9 : ContinuousAt (fun r : ℝ => φ (a + r)) 0 := ContinuousAt.comp h8 h6
      have h10 : ContinuousAt τ 0 := h2.self_of_nhds.1.continuousAt
      have h11 : ContinuousAt (fun r : ℝ =>
          (((φ (a + r)).1 - (φ a).1 : ℝ) + τ r * Complex.I : ℂ)) 0 := by fun_prop
      simpa [ContinuousAt, hτ] using h11
    obtain ⟨r, hr0, hr, hr1, hr2⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ)).and
      (eventually_nhdsWithin_of_eventually_nhds (h4.and ((h6.eventually_mem (by simpa using hN)).and
        (h7.eventually_mem hN'))))).exists
    exact hr0 (by simpa using h5 _ hr1 _ hr2 hr)

end EmbeddedContact
