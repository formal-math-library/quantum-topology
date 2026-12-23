/-
Complete hyperbolic 3-manifolds by Riemannian metrics and by quotients of hyperbolic space.
-/
import Canon.Lemmas.Checks.Hyperbolic.ClosedMetricForm
import Canon.Lemmas.Hyperbolic.LinkStructure.Complete
import Canon.Lemmas.Hyperbolic.Rigidity.DevelopingCoverComplete
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SliceGeometry

/-!
# Complete hyperbolic 3-manifolds: metrics and quotients

A 3-manifold is hyperbolic when it has a complete Riemannian metric of constant sectional curvature
`-1`. This is the same as being homeomorphic to the orbit space of a free and properly discontinuous
group of isometries of hyperbolic 3-space, and the two volumes are equal. The manifold need not be
compact.

* `Riemannian.volumeMeasure_eq_euclideanHausdorffMeasure`: the volume measure of a Riemannian metric
  is the Hausdorff measure of its distance.
* `Hyperbolic.CompleteStructure.riemannianVolume_eq`: the volume of a complete structure is that of
  its Riemannian metric.
* `Hyperbolic.CompleteStructure.exists_volume_eq_iff_riemannian`: the two forms of the definition.
-/

open Bundle Function Manifold MeasureTheory Metric Set
open scoped Topology ContDiff ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

/-- The volume measure of a Riemannian metric is the Hausdorff measure of its distance, in the
normalisation that gives Lebesgue measure on `ℝⁿ`. -/
theorem Riemannian.volumeMeasure_eq_euclideanHausdorffMeasure {n : ℕ} {M : Type*} [EMetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M]
    [BorelSpace M] [SecondCountableTopology M]
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    (hd : ∀ x y : M, edist x y =
      letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      riemannianEDist (𝓡 n) x y) : Riemannian.volumeMeasure g = μHE[n] := by
  obtain ⟨a, -, ha⟩ := exists_hausdorffMeasure_euclidean_eq_smul_volume (n := n)
  have hac : (volume : Measure (EuclideanSpace ℝ (Fin n))) =
      Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin n))) μH[n] • μH[n] :=
    Measure.isAddLeftInvariant_eq_smul _ _
  set c := Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin n))) μH[n]
  have h1 : (c : ℝ≥0∞) * a = 1 := by
    have h := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin n)) => μ (Metric.ball 0 1)) hac
    rw [ha, Measure.smul_apply, ENNReal.smul_def, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
      ← mul_assoc] at h
    exact (ENNReal.eq_div_iff (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne).2
      (by rw [mul_comm]; exact h.symm) |>.trans
        (ENNReal.div_self (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne)
  rw [Measure.euclideanHausdorffMeasure_def, hausdorffMeasure_eq_smul_volumeMeasure g hd ha,
    ENNReal.smul_def, smul_smul, h1, one_smul]

namespace Hyperbolic.CompleteStructure

/-- The volume of a complete structure is the volume of every Riemannian metric that its projection
pulls back to the metric of hyperbolic space. -/
theorem riemannianVolume_eq {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)} (S : CompleteStructure M)
    (hΦ : IsDevelopingCover isModel_upperHalfSpaceCoord g (S.proj ∘ upperHalfSpacePoint)) :
    Riemannian.volume g = S.volume := by
  have := S.connectedSpace
  have := S.t2Space_and_secondCountableTopology.2
  obtain ⟨m, hm, hd⟩ := Riemannian.exists_metricSpace g
  subst hm
  borelize M
  have hloc : ∀ p : UpperHalfSpace, ∃ r > 0,
      (∀ q ∈ ball p r, ∀ q' ∈ ball p r, dist (S.proj q) (S.proj q') = dist q q') ∧
        S.proj '' ball p r = ball (S.proj p) r := by
    intro p
    set Φ := S.proj ∘ upperHalfSpacePoint
    obtain ⟨P, hP, hPeq⟩ := hΦ.isLocalDiffeomorph (upperHalfSpaceCoord p)
    have hΦP : ∀ x ∈ P.target, Φ (P.symm x) = x := fun x hx =>
      (hPeq (P.map_target hx)).trans (P.right_inv hx)
    have hΞ : IsMetricChart g P.symm.toOpenPartialHomeomorph := by
      refine ⟨P.contMDiffOn_invFun, P.contMDiffOn_toFun,
        fun x hx (v w : EuclideanSpace ℝ (Fin 3)) => ?_⟩
      let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
        mfderiv (𝓡 3) (𝓡 3) Φ (P.symm x)
      let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
        mfderiv (𝓡 3) (𝓡 3) P.symm x
      have hB : MDifferentiableAt (𝓡 3) (𝓡 3) P.symm x :=
        (P.contMDiffOn_invFun.contMDiffAt (P.open_target.mem_nhds hx)).mdifferentiableAt (by simp)
      have hAB : A.comp B = ContinuousLinearMap.id ℝ _ := by
        refine (mfderiv_comp x (hΦ.contMDiff.mdifferentiableAt (by simp)) hB).symm.trans ?_
        rw [Filter.EventuallyEq.mfderiv_eq (f₁ := Φ ∘ P.symm) (f := id)
          (Filter.eventually_of_mem (P.open_target.mem_nhds hx) hΦP), mfderiv_id]
        rfl
      have hpt : ∀ y : M, y = x → ∀ a b : EuclideanSpace ℝ (Fin 3),
          g.inner y a b = g.inner x a b := by
        rintro _ rfl a b
        rfl
      have key : ∀ u, A (B u) = u := fun u =>
        congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => L u) hAB
      exact (hΦ.metric_eq (P.symm x) (B v) (B w)).symm.trans
        ((hpt _ (hΦP x hx) (A (B v)) (A (B w))).trans
          (congrArg₂ (fun a b : EuclideanSpace ℝ (Fin 3) => g.inner x a b) (key v) (key w)))
    -- near `p` the projection is the inverse of the chart
    have hproj : ∀ q : UpperHalfSpace, upperHalfSpaceCoord q ∈ P.source →
        S.proj q ∈ P.target ∧ P.symm (S.proj q) = upperHalfSpaceCoord q := fun q hq => by
      have h : P (upperHalfSpaceCoord q) = S.proj q :=
        (hPeq hq).symm.trans (congrArg S.proj (upperHalfSpacePoint_coord q))
      rw [← h]
      exact ⟨P.map_source hq, P.left_inv hq⟩
    obtain ⟨r, hr, hball, hdist⟩ := hΞ.exists_isometric_ball isModel_upperHalfSpaceCoord
      (x := S.proj p) (hproj p hP).1
    simp only [hd, ENNReal.ofReal_lt_ofReal_iff hr,
      ENNReal.ofReal_eq_ofReal_iff dist_nonneg dist_nonneg] at hball hdist
    obtain ⟨s, hs, hsP⟩ := Metric.isOpen_iff.1 (P.open_source.preimage
      isModel_upperHalfSpaceCoord.toHomeomorph.continuous) p hP
    have hχ : ∀ q ∈ ball p s, upperHalfSpacePoint (P.symm (S.proj q)) = q := fun q hq => by
      rw [(hproj q (hsP hq)).2, upperHalfSpacePoint_coord]
    have hp : upperHalfSpacePoint (P.symm (S.proj p)) = p := hχ p (mem_ball_self hs)
    have hmem : ∀ q ∈ ball p (min r s), dist (S.proj p) (S.proj q) < r := fun q hq => by
      have hqs := ball_subset_ball (min_le_right r s) hq
      refine (hball _).2 ⟨(hproj q (hsP hqs)).1, ?_⟩
      change dist (upperHalfSpacePoint (P.symm (S.proj q)))
        (upperHalfSpacePoint (P.symm (S.proj p))) < r
      rw [hχ q hqs, hp]
      exact ball_subset_ball (min_le_left r s) hq
    have hiso : ∀ q ∈ ball p (min r s), ∀ q' ∈ ball p (min r s),
        dist (S.proj q) (S.proj q') = dist q q' := fun q hq q' hq' => by
      refine (hdist _ _ (hmem q hq) (hmem q' hq')).trans ?_
      change dist (upperHalfSpacePoint (P.symm (S.proj q)))
        (upperHalfSpacePoint (P.symm (S.proj q'))) = _
      rw [hχ q (ball_subset_ball (min_le_right r s) hq),
        hχ q' (ball_subset_ball (min_le_right r s) hq')]
    have hp0 : p ∈ ball p (min r s) := mem_ball_self (lt_min hr hs)
    refine ⟨min r s, lt_min hr hs, hiso, Subset.antisymm ?_ fun a ha => ?_⟩
    · rintro _ ⟨q, hq, rfl⟩
      rw [mem_ball, hiso q hq p hp0]
      exact hq
    · have har : dist (S.proj p) a < r := by
        rw [dist_comm]
        exact ball_subset_ball (min_le_left r s) ha
      refine ⟨upperHalfSpacePoint (P.symm a), ?_, hΦP a ((hball a).1 har).1⟩
      have h := hdist a (S.proj p) har (hmem p hp0)
      change _ = dist (upperHalfSpacePoint (P.symm a))
        (upperHalfSpacePoint (P.symm (S.proj p))) at h
      rw [mem_ball, ← congrArg (dist _) hp, ← h]
      exact ha
  rw [← S.hausdorffVolume_eq_volume (Equiv.refl M) hloc, hausdorffVolume_eq,
    ← Riemannian.volumeMeasure_univ, Riemannian.volumeMeasure_eq_euclideanHausdorffMeasure g
      fun x y => by rw [hd, edist_dist]]

/-- **Complete hyperbolic 3-manifolds.** A space is homeomorphic to the orbit space of a free and
properly discontinuous group of isometries of hyperbolic 3-space, with volume `v`, if and only if it
is a smooth connected Hausdorff 3-manifold with a complete Riemannian metric of constant sectional
curvature `-1` and volume `v`. -/
theorem exists_volume_eq_iff_riemannian {N : Type*} [TopologicalSpace N] {v : ℝ≥0∞} :
    (∃ S : CompleteStructure N, S.volume = v) ↔
      ConnectedSpace N ∧ T2Space N ∧ ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
        (_ : IsManifold (𝓡 3) ∞ N) (g : ContMDiffRiemannianMetric (𝓡 3) ∞
          (EuclideanSpace ℝ (Fin 3)) (fun x : N => TangentSpace (𝓡 3) x)),
        Riemannian.IsComplete g ∧ Riemannian.HasConstantCurvature g (-1) ∧
          Riemannian.volume g = v := by
  constructor
  · rintro ⟨S, rfl⟩
    obtain ⟨_, _, h⟩ := S.exists_chartedSpace
    have := S.t2Space_and_secondCountableTopology.1
    obtain ⟨g, hg⟩ := exists_isDevelopingCover_of_deck isModel_upperHalfSpaceCoord h
      (S.proj_isQuotientCoveringMap.isCoveringMap.comp_homeomorph upperHalfSpacePoint)
      (S.proj_surj.comp upperHalfSpacePoint.surjective) fun p q hpq => by
        simp only [comp_apply, upperHalfSpacePoint_coord] at hpq ⊢
        obtain ⟨γ, hγ, rfl⟩ := S.proj_eq_iff_exists_mem.1 hpq
        exact ⟨γ, rfl, fun x => S.proj_apply_of_mem hγ x⟩
    exact ⟨S.connectedSpace, this, _, _, g, hg.isComplete, hg.hasConstantCurvature,
      S.riemannianVolume_eq hg⟩
  · rintro ⟨_, _, _, _, g, hgc, hg, rfl⟩
    obtain ⟨S, -, hS⟩ := exists_smooth_of_hasConstantCurvature g hgc hg
    exact ⟨S, (S.riemannianVolume_eq hS).symm⟩

end Hyperbolic.CompleteStructure

end
