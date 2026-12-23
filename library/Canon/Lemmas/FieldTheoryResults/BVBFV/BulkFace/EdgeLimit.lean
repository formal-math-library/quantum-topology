/-
The limit of a propagator on an edge whose vertices come together.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.HiddenGraph
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SeamMonomial
import Canon.Lemmas.FieldTheory.BVBFV.Parametrix.SphereLimit
import Canon.Lemmas.FieldTheory.BVBFV.PointPowerIntegral
import Canon.Lemmas.Manifold.BoundaryKernel.SphereSwap
import Canon.Lemmas.FieldTheoryResults.BVBFV.BulkFace.RadialForm
import Canon.Lemmas.FieldTheoryResults.BVBFV.InteriorPullback

/-!
# An edge between two vertices that come together

The limit of a propagator at two points that come together in the interior is a form on the
directions, with integral one over the sphere for the source's order of the points.

* `FieldTheoryResults.BVBFV.BulkFaceExample.tendsto_integral_spherePair`: the integral of a kernel over small
  spheres of first points has a limit.
* `FieldTheoryResults.BVBFV.BulkFaceExample.exists_edgeLimit`: the limit and its integral over the relative
  positions of two vertices.
* `FieldTheoryResults.BVBFV.BulkFaceExample.wedgeValue_edge`: the product of it with constant coefficients.
-/

open Set Filter Module MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV.BulkFaceExample

open _root_.BVBFV QuantisationTheory.BVBFV QuantisationTheory.BVBFV.Union

variable {n : ℕ} {P : PolarisedManifold n} {η : P.PairForm n} {x : P.M}
  {F : NearbyPair n → NearbyPair n [⋀^Fin n]→L[ℝ] ℝ}

/-- The point of `M` in its chart. -/
abbrev centre (x : P.M) : Vec n :=
  extChartAt (𝓡∂ (n + 1)) x x

/-- The pair of the point `p` and the point in the direction `w` at the scale `r`. -/
abbrev pairAt (p : Vec n) (r : ℝ) (w : Vec n) : NearbyPair n :=
  (0, 1, p, r, w)

/-- The limit form of an edge at the second point. -/
def directionForm (F : NearbyPair n → NearbyPair n [⋀^Fin n]→L[ℝ] ℝ) (p w : Vec n) :
    Vec n [⋀^Fin n]→L[ℝ] ℝ :=
  (edgeLimitForm F p w).compContinuousLinearMap (ContinuousLinearMap.inr ℝ _ _)

/-- The two points of a pair. -/
theorem nearbyPairMap_pairAt (p w : Vec n) (r : ℝ) :
    nearbyPairMap (pairAt p r w) = (p, p + r • w) := by
  have hh : (WithLp.toLp 2 (Fin.cons 0 fun _ : Fin n => (0 : ℝ)) : Vec n) = 0 := by
    ext l
    refine Fin.cases ?_ (fun i => ?_) l <;> simp
  simp [nearbyPairMap, hh]

/-- The pairs of which the second point may be on the boundary. -/
theorem pairAt_mem {p w : Vec n} {r : ℝ} (hr : 0 ≤ r) (hw : w ≠ 0)
    (hp : p ∈ (extChartAt (𝓡∂ (n + 1)) x).target)
    (hq : p + r • w ∈ (extChartAt (𝓡∂ (n + 1)) x).target) (h0 : 0 < p 0)
    (h1 : 0 ≤ (p + r • w) 0) : pairAt p r w ∈ nearbyPairDomain P x := by
  refine ⟨zero_le_one, hr, hw, h0.le, h1, Or.inl h0, ?_, ?_⟩
  · rw [nearbyPairMap_pairAt]; exact hp
  · rw [nearbyPairMap_pairAt]; exact hq

/-- Small multiples of a direction stay in the domain. -/
theorem eventually_pairAt_mem (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) {w : Vec n} (hw : w ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), pairAt (centre x) r w ∈ nearbyPairDomain P x := by
  obtain ⟨hnhds, hX0⟩ := interior_chart_facts hx
  have ht : Tendsto (fun r : ℝ => centre x + r • w) (𝓝 0) (𝓝 (centre x)) :=
    (continuous_const.add (continuous_id.smul continuous_const)).tendsto' _ _
      (by show centre x + (0 : ℝ) • w = centre x; rw [zero_smul, add_zero])
  filter_upwards [nhdsWithin_le_nhds (ht hnhds), nhdsWithin_le_nhds (((EuclideanSpace.proj (𝕜 := ℝ)
    (0 : Fin (n + 1))).continuous.tendsto (centre x)).comp ht |>.eventually
      (eventually_gt_nhds hX0)), self_mem_nhdsWithin] with r h1 h2 hr
  exact pairAt_mem (le_of_lt hr) hw (mem_of_mem_nhds hnhds) h1 hX0 (le_of_lt h2)

/-- The limit form of an edge at the second point comes from the unit sphere. -/
theorem isRadial_directionForm (hF : IsNearbyExtension P x η F)
    (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) : IsRadial (directionForm F (centre x)) := by
  obtain ⟨hnhds, hX0⟩ := interior_chart_facts hx
  set X := centre x
  have hmem : ∀ {w : Vec n}, w ≠ 0 → pairAt X 0 w ∈ nearbyPairDomain P x := fun {w} hw =>
    pairAt_mem le_rfl hw (mem_of_mem_nhds hnhds)
      (by rw [zero_smul, add_zero]; exact mem_of_mem_nhds hnhds) hX0
      (by rw [zero_smul, add_zero]; exact hX0.le)
  refine ⟨?_, fun w hw v i c hv => ?_, fun w hw r hr v => ?_⟩
  · have h1 : ContinuousOn (fun w : Vec n => F (pairAt X 0 w)) {0}ᶜ :=
      hF.1.continuousOn.comp (by fun_prop) fun w hw => hmem hw
    exact (ContinuousAlternatingMap.compContinuousLinearMapCLM
      (ContinuousLinearMap.inr ℝ (Vec n) (Vec n))).continuous.comp_continuousOn
        ((ContinuousAlternatingMap.compContinuousLinearMapCLM
          (directionEmbedding n)).continuous.comp_continuousOn h1)
  · refine nearbyExtension_radial_eq_zero_of_degree hF hx hw _ i c ?_
    show (0, v i) = _
    rw [hv]
  · let C : ℝ × Vec n → NearbyPair n := fun p => pairAt X p.1 (r • p.2)
    let C' : ℝ × Vec n → NearbyPair n := fun p => pairAt X (r * p.1) p.2
    have hp : ∀ (f : ℝ × Vec n →L[ℝ] ℝ) (g : ℝ × Vec n →L[ℝ] Vec n) (p : ℝ × Vec n),
        HasFDerivAt (fun p => pairAt X (f p) (g p))
          ((0 : _ →L[ℝ] EuclideanSpace ℝ (Fin n)).prod ((0 : _ →L[ℝ] ℝ).prod
            ((0 : _ →L[ℝ] Vec n).prod (f.prod g)))) p := fun f g p =>
      (hasFDerivAt_const _ p).prodMk ((hasFDerivAt_const _ p).prodMk
        ((hasFDerivAt_const _ p).prodMk (f.hasFDerivAt.prodMk g.hasFDerivAt)))
    have hC : ∀ p, HasFDerivAt C _ p :=
      hp (ContinuousLinearMap.fst ℝ ℝ (Vec n)) (r • ContinuousLinearMap.snd ℝ ℝ (Vec n))
    have hC' : ∀ p, HasFDerivAt C' _ p :=
      hp (r • ContinuousLinearMap.fst ℝ ℝ (Vec n)) (ContinuousLinearMap.snd ℝ ℝ (Vec n))
    have hrw : r • w ≠ 0 := smul_ne_zero hr.ne' hw
    have h := nearbyPull_unique hF (C := C) (C' := C') (x := w) (by unfold C; fun_prop)
      (by unfold C'; fun_prop) (hmem hrw) (by simpa [C'] using hmem hw) ?_ ?_
    · have h1 := congrArg (fun f => f fun i => ((0, v i) : ℝ × Vec n)) h
      simp only [nearbyPull, (hC _).fderiv, (hC' _).fderiv] at h1
      have h2 : C' (0, w) = pairAt X 0 w := by simp [C']
      rw [h2] at h1
      refine Eq.trans ?_ (h1.trans ?_)
      · show F (pairAt X 0 (r • w)) _ = F (pairAt X 0 (r • w)) _
        congr 1
      · show F (pairAt X 0 w) _ = F (pairAt X 0 w) _
        congr 1
        funext i
        simp [directionEmbedding]
    · have h3 : Tendsto (fun t : ℝ => r * t) (𝓝[>] 0) (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨((continuous_const.mul continuous_id).tendsto' 0 0
          (mul_zero r)).mono_left nhdsWithin_le_nhds,
            by filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos hr ht⟩
      filter_upwards [eventually_pairAt_mem hx hrw, h3.eventually (eventually_pairAt_mem hx hw),
        self_mem_nhdsWithin] with t h1 h2 (ht : 0 < t)
      exact ⟨⟨h1, one_pos, ht⟩, h2, one_pos, mul_pos hr ht⟩
    · refine Eventually.of_forall fun y _ => ?_
      rw [nearbyPairMap_pairAt, nearbyPairMap_pairAt, smul_smul, mul_comm]

/-- The antipode of a radial form. -/
theorem IsRadial.neg {β : Vec n → Vec n [⋀^Fin n]→L[ℝ] ℝ} (h : IsRadial β) :
    IsRadial fun w => (β (-w)).compContinuousLinearMap (-ContinuousLinearMap.id ℝ (Vec n)) := by
  refine ⟨?_, fun w hw v i c hv => ?_, fun w hw r hr v => ?_⟩
  · exact (ContinuousAlternatingMap.compContinuousLinearMapCLM
      (-ContinuousLinearMap.id ℝ (Vec n))).continuous.comp_continuousOn
        (h.continuousOn.comp continuousOn_neg fun w hw => neg_ne_zero.2 hw)
  · refine h.radial _ (neg_ne_zero.2 hw) _ i c ?_
    simp [hv]
  · refine Eq.trans ?_ (h.scale _ (neg_ne_zero.2 hw) r hr fun i => -v i)
    show β _ _ = β _ _
    rw [smul_neg]
    congr 1
    funext i
    simp

/-- The integral of the antipode of a form over a hyperplane. -/
theorem planeIntegral_neg (β : Vec n → Vec n [⋀^Fin n]→L[ℝ] ℝ) (ε : ℝ) :
    planeIntegral (fun w => (β (-w)).compContinuousLinearMap
      (-ContinuousLinearMap.id ℝ (Vec n))) ε = (-1) ^ n * planeIntegral β (-ε) := by
  rw [planeIntegral, planeIntegral, ← integral_neg_eq_self, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have h1 : -planePoint ε (-y) = planePoint (-ε) y := by
    ext i
    refine Fin.cases rfl (fun i => ?_) i
    exact neg_neg (y i)
  show β (-planePoint ε (-y)) _ = _ * β (planePoint (-ε) y) _
  rw [h1]
  refine Eq.trans ?_ (((β (planePoint (-ε) y)).toMultilinearMap.map_smul_univ
    (fun _ => (-1 : ℝ)) fun i => horizontalLift n (EuclideanSpace.single i 1)).trans ?_)
  · show β (planePoint (-ε) y) _ = β (planePoint (-ε) y) _
    congr 1
    funext i
    exact (neg_one_smul ℝ _).symm
  · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rfl

/-- The integral of `η` over small spheres of first points about `x` tends to one. -/
abbrev IsNormalisedAt (η : P.PairForm n) (x : P.M) : Prop :=
  Tendsto (fun r => chartSign P x * Manifold.integral (𝓡 n) (Manifold.sphereOrientation n)
    (Manifold.pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (spherePair P x r) η)) (𝓝[>] 0) (𝓝 1)

/-- The pair of a point of a sphere about `p` and its centre. -/
abbrev spherePoint (p : Vec n) (z : ℝ × Vec n) : NearbyPair n :=
  pairAt (p + z.1 • z.2) z.1 (-z.2)

theorem nearbyPairMap_spherePoint (p : Vec n) (r : ℝ) (v : Vec n) :
    nearbyPairMap (spherePoint p (r, v)) = (p + r • v, p) :=
  (nearbyPairMap_pairAt _ _ _).trans (Prod.ext rfl (show p + r • v + r • -v = p by module))

/-- The inclusion of the unit sphere. -/
abbrev sphereVal (n : ℕ) : Metric.sphere (0 : Vec n) 1 → Vec n :=
  Subtype.val

/-- The derivative of the pairs along the directions. -/
def spherePointDeriv (r : ℝ) : Vec n →L[ℝ] NearbyPair n :=
  (0 : Vec n →L[ℝ] EuclideanSpace ℝ (Fin n)).prod ((0 : Vec n →L[ℝ] ℝ).prod
    ((r • ContinuousLinearMap.id ℝ (Vec n)).prod ((0 : Vec n →L[ℝ] ℝ).prod
      (-ContinuousLinearMap.id ℝ (Vec n)))))

/-- The derivative of the pairs along the sphere. -/
theorem hasMFDerivAt_spherePoint (p : Vec n) (r : ℝ) (v : Metric.sphere (0 : Vec n) 1) :
    HasMFDerivAt (𝓡 n) 𝓘(ℝ, NearbyPair n) (fun v => spherePoint p (r, sphereVal n v)) v
      ((spherePointDeriv r).comp (show EuclideanSpace ℝ (Fin n) →L[ℝ] Vec n from
        mfderiv (𝓡 n) 𝓘(ℝ, Vec n) (sphereVal n) v)) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  have hL : HasFDerivAt (fun v => spherePoint p (r, v)) (spherePointDeriv r) (v : Vec n) :=
    (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk
      ((((hasFDerivAt_id _).const_smul r).const_add p).prodMk
        ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _).neg)))
  exact hL.hasMFDerivAt.comp v
    ((contMDiff_coe_sphere (n := n) (m := ∞) v).mdifferentiableAt (by simp)).hasMFDerivAt

/-- The form on the pairs on a sphere of radius `r`. -/
theorem pullback_spherePair (hF : IsNearbyExtension P x η F) {r : ℝ} (hr : 0 < r)
    (hS : ∀ v : Metric.sphere (0 : Vec n) 1,
      spherePoint (centre x) (r, (v : Vec n)) ∈ nearbyPairDomain P x ∧
        centre x + r • (v : Vec n) ∈ interior (extChartAt (𝓡∂ (n + 1)) x).target)
    (hX : centre x ∈ interior (extChartAt (𝓡∂ (n + 1)) x).target) :
    Manifold.pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (spherePair P x r) η =
      Manifold.pullback (𝓡 n) 𝓘(ℝ, NearbyPair n)
        (fun v => spherePoint (centre x) (r, sphereVal n v)) F := by
  set φ := extChartAt (𝓡∂ (n + 1)) x
  let g : Metric.sphere (0 : Vec n) 1 → Vec n × Vec n := fun u =>
    nearbyPairMap (spherePoint (centre x) (r, sphereVal n u))
  have hg : ∀ u, g u = (centre x + r • (u : Vec n), centre x) := fun u =>
    nearbyPairMap_spherePoint _ _ _
  have hs : spherePair P x r = fun u => (φ.symm (g u).1, φ.symm (g u).2) := funext fun u => by
    rw [hg]
    exact Prod.ext rfl (φ.left_inv (mem_extChartAt_source x)).symm
  funext v
  refine ContinuousAlternatingMap.ext fun ξ => ?_
  have hd := hasMFDerivAt_spherePoint (centre x) r v
  have hgd : HasMFDerivAt (𝓡 n) 𝓘(ℝ, Vec n × Vec n) g v _ :=
    ((contDiff_nearbyPairMap.differentiable (by simp)
      (spherePoint (centre x) (r, (v : Vec n)))).hasFDerivAt.hasMFDerivAt).comp v hd
  rw [hs]
  refine (Manifold.BoundaryKernel.pullback_symm_comp hgd.mdifferentiableAt
    (by rw [hg]; exact (hS v).2) (by rw [hg]; exact hX) ξ).trans ?_
  refine Eq.trans ?_ (Manifold.pullback_apply (I' := 𝓘(ℝ, NearbyPair n)) _ F v ξ).symm
  rw [hgd.mfderiv, hd.mfderiv, hF.2 _ (hS v).1 one_pos hr]
  rfl

/-- The limit on small spheres. -/
theorem pullback_spherePoint_zero (p : Vec n) :
    Manifold.pullback (𝓡 n) 𝓘(ℝ, NearbyPair n) (fun v => spherePoint p (0, sphereVal n v)) F =
      Manifold.pullback (𝓡 n) 𝓘(ℝ, Vec n) (sphereVal n) fun w =>
        (directionForm F p (-w)).compContinuousLinearMap (-ContinuousLinearMap.id ℝ (Vec n)) := by
  funext v
  refine ContinuousAlternatingMap.ext fun ξ => ?_
  refine (Manifold.pullback_apply (I' := 𝓘(ℝ, NearbyPair n)) _ F v ξ).trans
    (Eq.trans ?_ (Manifold.pullback_apply (I' := 𝓘(ℝ, Vec n)) _ _ v ξ).symm)
  rw [(hasMFDerivAt_spherePoint p 0 v).mfderiv]
  have h0 : spherePoint p (0, (v : Vec n)) = pairAt p 0 (-(v : Vec n)) := by simp [spherePoint]
  rw [h0]
  show F (pairAt p 0 (-(v : Vec n))) _ = F (pairAt p 0 (-(v : Vec n))) _
  congr 1
  funext i
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext (zero_smul ℝ _) rfl))

/-- **The integral of a kernel over small spheres** of first points about an interior point has a
limit. -/
theorem tendsto_integral_spherePair (hF : IsNearbyExtension P x η F)
    (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) :
    Tendsto (fun r => chartSign P x * Manifold.integral (𝓡 n) (Manifold.sphereOrientation n)
      (Manifold.pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (spherePair P x r) η)) (𝓝[>] 0)
      (𝓝 (chartSign P x * Manifold.integral (𝓡 n) (Manifold.sphereOrientation n)
        (Manifold.pullback (𝓡 n) 𝓘(ℝ, NearbyPair n)
          (fun v => spherePoint (centre x) (0, sphereVal n v)) F))) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  obtain ⟨hnhds, hX0⟩ := interior_chart_facts hx
  set φ := extChartAt (𝓡∂ (n + 1)) x
  set X := centre x
  have hX : X ∈ interior φ.target := mem_of_mem_nhds (interior_mem_nhds.2 hnhds)
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, ∀ z ∈ Metric.closedBall X δ, z ∈ interior φ.target ∧ 0 < z 0 :=
    Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem (interior_mem_nhds.2 hnhds)
      ((isOpen_lt continuous_const (by fun_prop)).mem_nhds hX0) :
        interior φ.target ∩ {z : Vec n | 0 < z 0} ∈ 𝓝 X)
  have hS : ∀ r ∈ Icc 0 δ, ∀ v : Metric.sphere (0 : Vec n) 1,
      spherePoint X (r, (v : Vec n)) ∈ nearbyPairDomain P x ∧
        X + r • (v : Vec n) ∈ interior φ.target := by
    intro r hr v
    have hin : X + r • (v : Vec n) ∈ Metric.closedBall X δ := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr.1]
      exact hr.2
    have h1 := hball _ hin
    have h2 : X + r • (v : Vec n) + r • (-(v : Vec n)) = X := by module
    exact ⟨pairAt_mem hr.1 (neg_ne_zero.2 (ne_zero_of_mem_unit_sphere v)) (interior_subset h1.1)
      (by rw [h2]; exact interior_subset hX) h1.2 (by rw [h2]; exact hX0.le), h1.1⟩
  have hcont := continuousOn_integral_pullback_sphere finrank_euclideanSpace_fin.symm
    (by unfold spherePoint; fun_prop : ContDiff ℝ ∞ (spherePoint X)) hF.1.continuousOn
    fun r hr v => (hS r hr v).1
  refine (((hcont 0 ⟨le_rfl, hδ.le⟩).tendsto.mono_left
    (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hδ))).const_mul (chartSign P x)).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hδ] with r hr
  rw [pullback_spherePair hF hr.1 (fun v => hS r ⟨hr.1.le, hr.2⟩ v) hX]

/-- **The limit of a propagator at two points that come together** has integral `(-1) ^ d` over the
directions of the second point. -/
theorem integral_directionForm (hF : IsNearbyExtension P x η F)
    (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) (hη : IsNormalisedAt η x) :
    chartSign P x * (planeIntegral (directionForm F (centre x)) 1 -
      planeIntegral (directionForm F (centre x)) (-1)) = (-1) ^ (n + 1) := by
  have hone := (congrArg (fun θ => chartSign P x * Manifold.integral (𝓡 n)
    (Manifold.sphereOrientation n) θ) (pullback_spherePoint_zero (centre x))).symm.trans
      (tendsto_nhds_unique (tendsto_integral_spherePair hF hx) hη)
  replace hone := (congrArg (chartSign P x * ·)
    (isRadial_directionForm hF hx).neg.integral_sphere_eq).symm.trans hone
  rw [planeIntegral_neg, planeIntegral_neg, neg_neg] at hone
  have ha : (-1 : ℝ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  generalize planeIntegral (directionForm F (centre x)) 1 = p at hone ⊢
  generalize planeIntegral (directionForm F (centre x)) (-1) = m at hone ⊢
  rw [pow_succ]
  linear_combination (-(-1) ^ n) * hone - chartSign P x * (p - m) * ha

/-- The relative positions of two points are given by the second one. -/
theorem setIntegral_interiorDomain {ε : ℝ} (hε : ε ≠ 0) (f : ConfigurationVector n 0 1 → ℝ) :
    ∫ u in interiorDomain ε, f u = ∫ y : EuclideanSpace ℝ (Fin n), f (0, fun _ => y) := by
  have hu : interiorDomain (n := n) (j := 0) ε = Set.univ := by
    refine Set.eq_univ_of_forall fun u a b hab => ?_
    have h0 : ∀ c : Fin 2, (interiorRelative (j := 0) ε u c) 0 = if c = 0 then 0 else ε :=
      fun c => by fin_cases c <;> rfl
    have h := congrArg (fun e : Vec n => e 0) hab
    simp only [h0] at h
    fin_cases a <;> fin_cases b <;> simp_all
  have hv : (volume : Measure (ConfigurationVector n 0 1)) =
      (Measure.dirac (0 : Fin 0 → Vec n)).prod volume := by
    rw [Measure.volume_eq_prod, volume_pi (α := fun _ : Fin 0 => Vec n), Measure.pi_of_empty _ 0]
  rw [hu, Measure.restrict_univ, hv, Measure.dirac_prod,
    (measurableEmbedding_prodMk_left (0 : Fin 0 → Vec n)).integral_map]
  exact ((volume_preserving_funUnique (Fin 1) (EuclideanSpace ℝ (Fin n))).symm.integral_comp'
    fun z => f (0, z)).symm

/-- The coordinate vectors of the relative positions of two points. -/
abbrev edgeFrame (n : ℕ) (i : Fin n) : ConfigurationVector n 0 1 :=
  interiorFrame n 0 (Fin.cast (by omega) i)

theorem edgeFrame_eq (i : Fin n) : edgeFrame n i = (0, fun _ => EuclideanSpace.single i 1) := by
  have h : coordinateIndex n 0 1 (Fin.cast (by omega) i) = Sum.inr (0, i) :=
    (Equiv.eq_symm_apply _).1 (Fin.ext (by simp [coordinateIndex]))
  rw [edgeFrame, interiorFrame, h]
  refine Prod.ext rfl (funext fun k => ?_)
  rw [Subsingleton.elim k 0]
  exact Pi.single_eq_same (M := fun _ : Fin 1 => EuclideanSpace ℝ (Fin n)) 0
    (EuclideanSpace.single i 1)

/-- **The limit of a propagator on an edge between two vertices that come together**, and its
integral over the relative positions. -/
theorem exists_edgeLimit (hη : IsSmoothOnTwoPoints P η) (hx : (𝓡∂ (n + 1)).IsInteriorPoint x)
    (hη1 : IsNormalisedAt η x) :
    ∃ A : ℝ → ConfigurationVector n 0 1 →
        (EuclideanSpace ℝ (Fin (n + 1)) × ConfigurationVector n 0 1) [⋀^Fin n]→L[ℝ] ℝ,
      (∀ ε u, ε ≠ 0 → Tendsto (fun t => (Manifold.pullback
        𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)) × ConfigurationVector n 0 1)
        ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (fun z => (interiorPoints x ε t z 0, interiorPoints x ε t z 1)) η (0, u) :
          (EuclideanSpace ℝ (Fin (n + 1)) × ConfigurationVector n 0 1) [⋀^Fin n]→L[ℝ] ℝ))
        (𝓝[>] 0) (𝓝 (A ε u))) ∧
      chartSign P x * ((∫ u in interiorDomain 1, A 1 u fun i => (0, edgeFrame n i)) -
        ∫ u in interiorDomain (-1), A (-1) u fun i => (0, edgeFrame n i)) = (-1) ^ (n + 1) := by
  obtain ⟨F, hF⟩ := hη.2 x
  refine ⟨fun ε u => edgeTerm (edgeLimitForm F (centre x)) ε u (0, 1), fun ε u hε => ?_, ?_⟩
  · refine (tendsto_edge_self hF hx ε u fun h => hε ?_).congr'
      (eventually_pullback_interiorPoints η hx ε u 0 1)
    exact (congrArg (fun w : Vec n => w 0) h).symm
  · rw [← integral_directionForm hF hx hη1, setIntegral_interiorDomain one_ne_zero,
      setIntegral_interiorDomain (neg_ne_zero.2 one_ne_zero)]
    have h : ∀ (ε : ℝ) (y : EuclideanSpace ℝ (Fin n)),
        edgeTerm (edgeLimitForm F (centre x)) ε ((0, fun _ => y) : ConfigurationVector n 0 1) (0, 1)
          (fun i => (0, edgeFrame n i)) =
        directionForm F (centre x) (planePoint ε y) fun i =>
          horizontalLift n (EuclideanSpace.single i 1) := by
      intro ε y
      simp only [edgeFrame_eq]
      have h1 : interiorRelative ε ((0, fun _ => y) : ConfigurationVector n 0 1) 1 -
        interiorRelative ε ((0, fun _ => y) : ConfigurationVector n 0 1) 0 = planePoint ε y :=
          sub_zero _
      show edgeLimitForm F _ (interiorRelative ε ((0, fun _ => y) : ConfigurationVector n 0 1) 1 -
        interiorRelative ε ((0, fun _ => y) : ConfigurationVector n 0 1) 0) _ =
          edgeLimitForm F _ (planePoint ε y) _
      rw [h1]
      congr 1
      funext i
      exact Prod.ext rfl (sub_zero _)
    simp only [h, planeIntegral]

/-- **The limit of a propagator on an edge in the other direction**, and its integral. -/
theorem exists_edgeLimit_reversed (hη : IsSmoothOnTwoPoints P η)
    (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) (hη1 : IsNormalisedAt η x) :
    ∃ A : ℝ → ConfigurationVector n 0 1 →
        (EuclideanSpace ℝ (Fin (n + 1)) × ConfigurationVector n 0 1) [⋀^Fin n]→L[ℝ] ℝ,
      (∀ ε u, ε ≠ 0 → Tendsto (fun t => (Manifold.pullback
        𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)) × ConfigurationVector n 0 1)
        ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (fun z => (interiorPoints x ε t z 1, interiorPoints x ε t z 0)) η (0, u) :
          (EuclideanSpace ℝ (Fin (n + 1)) × ConfigurationVector n 0 1) [⋀^Fin n]→L[ℝ] ℝ))
        (𝓝[>] 0) (𝓝 (A ε u))) ∧
      chartSign P x * ((∫ u in interiorDomain 1, A 1 u fun i => (0, edgeFrame n i)) -
        ∫ u in interiorDomain (-1), A (-1) u fun i => (0, edgeFrame n i)) = 1 := by
  obtain ⟨F, hF⟩ := hη.2 x
  refine ⟨fun ε u => edgeTerm (edgeLimitForm F (centre x)) ε u (1, 0), fun ε u hε => ?_, ?_⟩
  · refine (tendsto_edge_self hF hx ε u fun h => hε ?_).congr'
      (eventually_pullback_interiorPoints η hx ε u 1 0)
    exact congrArg (fun w : Vec n => w 0) h
  · rw [setIntegral_interiorDomain one_ne_zero,
      setIntegral_interiorDomain (neg_ne_zero.2 one_ne_zero)]
    have h : ∀ (ε : ℝ) (y : EuclideanSpace ℝ (Fin n)),
        edgeTerm (edgeLimitForm F (centre x)) ε ((0, fun _ => y) : ConfigurationVector n 0 1) (1, 0)
          (fun i => (0, edgeFrame n i)) =
        ((directionForm F (centre x) (-planePoint ε y)).compContinuousLinearMap
          (-ContinuousLinearMap.id ℝ (Vec n))) fun i =>
            horizontalLift n (EuclideanSpace.single i 1) := by
      intro ε y
      simp only [edgeFrame_eq]
      have h1 : interiorRelative ε ((0, fun _ => y) : ConfigurationVector n 0 1) 0 -
        interiorRelative ε ((0, fun _ => y) : ConfigurationVector n 0 1) 1 = -planePoint ε y :=
          zero_sub _
      show edgeLimitForm F _ (interiorRelative ε ((0, fun _ => y) : ConfigurationVector n 0 1) 0 -
        interiorRelative ε ((0, fun _ => y) : ConfigurationVector n 0 1) 1) _ =
          edgeLimitForm F _ (-planePoint ε y) _
      rw [h1]
      congr 1
      funext i
      exact Prod.ext rfl (zero_sub _)
    simp only [h]
    have hβ := fun ε => planeIntegral_neg (directionForm F (centre x)) ε
    have hone := integral_directionForm hF hx hη1
    refine (congrArg (chartSign P x * ·) (congrArg₂ (· - ·) (hβ 1) (hβ (-1)))).trans ?_
    rw [neg_neg]
    have ha : (-1 : ℝ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    rw [pow_succ] at hone
    linear_combination (-(-1) ^ n) * hone + ha

/-- The product of the constant coefficients of two vertices with the form of the edge between
them. -/
theorem wedgeValue_edge
    (c : (EuclideanSpace ℝ (Fin (n + 1)) × ConfigurationVector n 0 1) [⋀^Fin 0]→L[ℝ] ℝ)
    (a : (EuclideanSpace ℝ (Fin (n + 1)) × ConfigurationVector n 0 1) [⋀^Fin n]→L[ℝ] ℝ)
    (v : Fin 0 → EuclideanSpace ℝ (Fin (n + 1))) :
    wedgeValue [⟨0, c⟩, ⟨0, c⟩, ⟨n, a⟩]
      (Fin.append (fun i => (v i, 0)) fun i => (0, interiorFrame n 0 i)) =
        c ![] ^ 2 * a fun i => (0, edgeFrame n i) := by
  have h : ∀ {q : ℕ} (e : n = q)
      (w : Fin q → EuclideanSpace ℝ (Fin (n + 1)) × ConfigurationVector n 0 1),
      wedgeValue [⟨n, a⟩] w = a (w ∘ Fin.cast e) := by
    rintro _ rfl w
    exact wedgeValue_singleton_apply a w
  rw [wedgeValue_cons_scalar, wedgeValue_cons_scalar, ← mul_assoc, ← sq]
  refine congrArg (_ * ·) ((h (by omega) _).trans (congrArg a (funext fun i => ?_)))
  refine Eq.trans ?_ (Fin.append_right
    (fun i => (v i, (0 : ConfigurationVector n 0 1))) (fun i => (0, interiorFrame n 0 i))
    (Fin.cast (by omega) i))
  exact congrArg (Fin.append _ _) (Fin.ext (zero_add (i : ℕ)).symm)

end FieldTheoryResults.BVBFV.BulkFaceExample
