/-
The integrals over small spheres of a form pulled back by the difference of an immersion.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Parametrix.PairSmooth
import Canon.Lemmas.Manifold.Integral.ParametricContinuity

/-!
# The limit of the integrals over small spheres

At an interior point `y`, the pull-back to a small sphere of first points of a cut-off pull-back is
the pull-back of the polar extension at the scale `r`; as `r` tends to zero its integral tends to
the integral of the extension over the image of the sphere under the differential at `y`.

## Main results

* `BVBFV.tendsto_integral_spherePair_cutOffPullback`: the limit.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ}

/-- The coordinate frames of the unit sphere, seen in the ambient space, are continuous. -/
theorem continuousOn_mfderiv_coe_sphere_chartFrame
    (c : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
    ContinuousOn (fun v => (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) Subtype.val v
      (Manifold.chartFrame (𝓡 n) c v i) : EuclideanSpace ℝ (Fin (n + 1))))
      (extChartAt (𝓡 n) c).source := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  set φ := extChartAt (𝓡 n) c with hφ
  set g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun z => ((φ.symm z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
      EuclideanSpace ℝ (Fin (n + 1))) with hg
  have hs : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) ∞ φ.symm φ.target :=
    contMDiffOn_extChartAt_symm c
  have hgs : ContDiffOn ℝ ∞ g φ.target :=
    contMDiffOn_iff_contDiffOn.1 (contMDiff_coe_sphere.comp_contMDiffOn hs)
  have ho : IsOpen φ.target := isOpen_extChartAt_target c
  refine (((hgs.continuousOn_fderiv_of_isOpen ho (by simp)).comp (continuousOn_extChartAt c)
    fun v hv => φ.map_source hv).clm_apply (continuousOn_const
      (c := finBasis ℝ (EuclideanSpace ℝ (Fin n)) i))).congr fun v hv => ?_
  have hv' : v ∈ (chartAt (EuclideanSpace ℝ (Fin n)) c).source := by
    rwa [← extChartAt_source (I := 𝓡 n)]
  have h1 := Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡 n) hv'
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h1
  have h2 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) φ.symm (φ v) :=
    (hs.contMDiffAt (ho.mem_nhds (φ.map_source hv))).mdifferentiableAt (by simp)
  have h3 : MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        EuclideanSpace ℝ (Fin (n + 1))) (φ.symm (φ v)) :=
    (contMDiff_coe_sphere (n := n) (m := ∞) _).mdifferentiableAt (by simp)
  show _ = fderiv ℝ g (φ v) (finBasis ℝ (EuclideanSpace ℝ (Fin n)) i)
  rw [← mfderiv_eq_fderiv, show g = Subtype.val ∘ φ.symm from rfl, mfderiv_comp _ h3 h2]
  show _ = mfderiv (𝓡 n) _ Subtype.val (φ.symm (φ v)) (mfderiv _ _ φ.symm (φ v) _)
  rw [h1, φ.left_inv hv]
  rfl

/-- The integral over the unit sphere of the pull-back by a smooth family of maps of a continuous
form is continuous in the parameter. -/
theorem continuousOn_integral_pullback_sphere {k : ℕ}
    (hk : k = finrank ℝ (EuclideanSpace ℝ (Fin n))) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {R : ℝ × EuclideanSpace ℝ (Fin (n + 1)) → V} (hR : ContDiff ℝ ∞ R)
    {Q : V → V [⋀^Fin k]→L[ℝ] ℝ} {δ : ℝ} {S : Set V} (hQ : ContinuousOn Q S)
    (hS : ∀ r ∈ Icc 0 δ, ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      R (r, v) ∈ S) :
    ContinuousOn (fun r => Manifold.integral (𝓡 n) (Manifold.sphereOrientation n)
      (Manifold.pullback (𝓡 n) 𝓘(ℝ, V)
        (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => R (r, v)) Q))
      (Icc 0 δ) := by
  subst hk
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  refine continuousOn_iff_continuous_domRestrict.2
    (Manifold.continuous_integral_of_forall_continuousOn _ fun c => ?_)
  have hcoe : Continuous fun p : Icc (0 : ℝ) δ ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
      ((p.1 : ℝ), (p.2 : EuclideanSpace ℝ (Fin (n + 1)))) := by fun_prop
  have h1 : Continuous fun p : Icc (0 : ℝ) δ ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => Q (R (p.1, p.2)) :=
    hQ.comp_continuous (hR.continuous.comp hcoe) fun p => hS _ p.1.2 p.2
  have h2 : ∀ i, ContinuousOn (fun p : Icc (0 : ℝ) δ ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => fderiv ℝ R (p.1, p.2)
        ((0 : ℝ), (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) Subtype.val p.2
          (Manifold.chartFrame (𝓡 n) c p.2 i) : EuclideanSpace ℝ (Fin (n + 1)))))
      (univ ×ˢ (extChartAt (𝓡 n) c).source) := fun i =>
    ((hR.continuous_fderiv (by simp)).comp hcoe).continuousOn.clm_apply
      (continuousOn_const.prodMk ((continuousOn_mfderiv_coe_sphere_chartFrame c i).comp
        continuousOn_snd fun p hp => hp.2))
  refine (h1.continuousOn.eval (continuousOn_pi.2 h2)).congr fun p _ => ?_
  refine (Manifold.pullback_apply (I' := 𝓘(ℝ, V)) _ Q p.2 _).trans
    (congrArg (Q (R (p.1, p.2))) (funext fun i => ?_))
  have hd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ, V)
      (fun w => R ((p.1 : ℝ), w)) (p.2 : EuclideanSpace ℝ (Fin (n + 1))) :=
    ((hR.differentiable (by simp)).comp
      (differentiable_const _ |>.prodMk differentiable_id)).differentiableAt.mdifferentiableAt
  have hc := (contMDiff_coe_sphere (n := n) (m := ∞) p.2).mdifferentiableAt (by simp)
  rw [show (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
      R ((p.1 : ℝ), v)) = (fun w => R ((p.1 : ℝ), w)) ∘ Subtype.val from rfl,
    mfderiv_comp p.2 hd hc, mfderiv_eq_fderiv]
  have hpair : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin (n + 1)) => ((p.1 : ℝ), w))
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin (n + 1))))
      (p.2 : EuclideanSpace ℝ (Fin (n + 1))) :=
    hasFDerivAt_prodMk_right _ _
  rw [show (fun w => R ((p.1 : ℝ), w)) = R ∘ fun w => ((p.1 : ℝ), w) from rfl,
    ((hR.differentiable (by simp) _).hasFDerivAt.comp _ hpair).fderiv]
  rfl

variable (P : PolarisedManifold n) {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- **The limit of the integrals over small spheres.** -/
theorem tendsto_integral_spherePair_cutOffPullback {e : P.M → F}
    (he : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, F) ∞ e) {y : P.M}
    (hy : (𝓡∂ (n + 1)).IsInteriorPoint y)
    (hinj : Function.Injective (mvfderiv (𝓡∂ (n + 1)) e y)) {χ : P.M × P.M → ℝ}
    (hχ : ∀ᶠ q in 𝓝 (y, y), χ q = 1)
    {ψ : (q : P.M × F) → TangentSpace ((𝓡∂ (n + 1)).prod 𝓘(ℝ, F)) q [⋀^Fin n]→L[ℝ] ℝ}
    {Ω : Set (P.M × F)}
    (hΩ : ∀ u, (¬∀ v, inner ℝ (mvfderiv (𝓡∂ (n + 1)) e y v) u = 0) → (y, u) ∈ Ω)
    {Q : ℝ × EuclideanSpace ℝ (Fin (n + 1)) × F →
      (ℝ × EuclideanSpace ℝ (Fin (n + 1)) × F) [⋀^Fin n]→L[ℝ] ℝ}
    (hQ : ContinuousOn Q {p | p.2.1 ∈ (extChartAt (𝓡∂ (n + 1)) y).target ∧
      ((extChartAt (𝓡∂ (n + 1)) y).symm p.2.1, p.2.2) ∈ Ω})
    (hQeq : ∀ p : ℝ × EuclideanSpace ℝ (Fin (n + 1)) × F,
      p.2.1 ∈ (extChartAt (𝓡∂ (n + 1)) y).target →
      ((extChartAt (𝓡∂ (n + 1)) y).symm p.2.1, p.2.2) ∈ Ω → 0 < p.1 →
      Q p = (Manifold.formInChartB ((𝓡∂ (n + 1)).prod 𝓘(ℝ, F)) (y, 0) ψ
        (p.2.1, p.1 • p.2.2)).compContinuousLinearMap
          (fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin (n + 1)) × F => (p.2.1, p.1 • p.2.2))
            p)) :
    Tendsto (fun r => Manifold.integral (𝓡 n) (Manifold.sphereOrientation n)
        (Manifold.pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (spherePair P y r)
          (cutOffPullback P e χ ψ)))
      (𝓝[>] 0)
      (𝓝 (Manifold.integral (𝓡 n) (Manifold.sphereOrientation n)
        (Manifold.pullback (𝓡 n) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 1)) × F)
          (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
            ((0 : ℝ), extChartAt (𝓡∂ (n + 1)) y y,
              mvfderiv (𝓡∂ (n + 1)) e y (v : EuclideanSpace ℝ (Fin (n + 1))))) Q))) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  set φ := extChartAt (𝓡∂ (n + 1)) y with hφ
  set a₀ := φ y with ha₀
  have hy0 : φ.symm a₀ = y := φ.left_inv (mem_extChartAt_source y)
  have hrange : range (𝓡∂ (n + 1)) ∈ 𝓝 a₀ := mem_interior_iff_mem_nhds.1 hy
  have htgt : φ.target ∈ 𝓝 a₀ := by
    have := extChartAt_target_mem_nhdsWithin (I := 𝓡∂ (n + 1)) y
    rwa [nhdsWithin_eq_nhds.2 hrange] at this
  obtain ⟨G, κ, hκ, hGs, hG⟩ := exists_chartExtension he y (mem_extChartAt_source y) hinj
  obtain ⟨r₀, hr₀, hval, hest⟩ := hG (κ / 2) (by positivity)
  obtain ⟨Hq, W, hH, hWo, haW, hHq, hH0⟩ := Hadamard.exists_twoPointQuotient
    (g := fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) => G p.2)
    (a := a₀) (Eventually.of_forall fun p => (hGs.comp contDiff_snd).contDiffAt)
  set R : ℝ × EuclideanSpace ℝ (Fin (n + 1)) → ℝ × EuclideanSpace ℝ (Fin (n + 1)) × F :=
    fun q => (q.1, a₀, Hq (a₀, q.1, q.2)) with hR
  have hRs : ContDiff ℝ ∞ R :=
    contDiff_fst.prodMk (contDiff_const.prodMk
      (hH.comp (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd))))
  -- the points of the small spheres
  have hnear : ∀ᶠ a in 𝓝 a₀, a ∈ Metric.ball a₀ r₀ ∧ a ∈ φ.target ∧ (a₀, a) ∈ W ∧
      χ (φ.symm a, y) = 1 := by
    have h1 : Tendsto (fun a => (φ.symm a, y)) (𝓝 a₀) (𝓝 (y, y)) := by
      have := (continuousAt_extChartAt_symm (I := 𝓡∂ (n + 1)) y).tendsto
      rw [extChartAt_to_inv] at this
      exact this.prodMk_nhds tendsto_const_nhds
    have h2 : Tendsto (fun a => (a₀, a)) (𝓝 a₀) (𝓝 (a₀, a₀)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    exact Eventually.and (Metric.ball_mem_nhds a₀ hr₀) (Eventually.and htgt
      (Eventually.and (h2.eventually (hWo.mem_nhds haW)) (h1.eventually hχ)))
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  set δ := δ₀ / 2 with hδdef
  have hδ : 0 < δ := half_pos hδ₀
  have hmem : ∀ r ∈ Icc 0 δ, ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      a₀ + r • (v : EuclideanSpace ℝ (Fin (n + 1))) ∈ Metric.ball a₀ δ₀ := fun r hr v => by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere,
      mul_one, Real.norm_eq_abs, abs_of_nonneg hr.1]
    linarith [hr.2]
  have hquot : ∀ r ∈ Icc 0 δ, ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      r • Hq (a₀, r, (v : EuclideanSpace ℝ (Fin (n + 1)))) =
        G (a₀ + r • (v : EuclideanSpace ℝ (Fin (n + 1)))) - G a₀ := fun r hr v =>
    hHq a₀ r _ haW (hball _ (hmem r hr v)).2.2.1
  have hva₀ := hval a₀ ⟨Metric.mem_ball_self hr₀, mem_range_self _⟩
  rw [hy0] at hva₀
  have hR0 : ∀ v, Hq (a₀, 0, v) = mvfderiv (𝓡∂ (n + 1)) e y v := fun v => by
    rw [hH0 a₀ v haW, hva₀.2.2 v, tangentCoordChange_self (mem_extChartAt_source y)]
  -- the polar coordinates stay in the domain of the extension
  have hS : ∀ r ∈ Icc 0 δ, ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      R (r, (v : EuclideanSpace ℝ (Fin (n + 1)))) ∈
        {p : ℝ × EuclideanSpace ℝ (Fin (n + 1)) × F |
          p.2.1 ∈ φ.target ∧ (φ.symm p.2.1, p.2.2) ∈ Ω} := by
    refine fun r hr v => ⟨φ.map_source (mem_extChartAt_source y), ?_⟩
    show (φ.symm a₀, Hq (a₀, r, (v : EuclideanSpace ℝ (Fin (n + 1))))) ∈ Ω
    rw [hy0]
    refine hΩ _ fun horth => ?_
    have hv0 : (v : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := fun h => by
      simpa [h] using norm_eq_of_mem_sphere v
    obtain ⟨hlow, hdiff⟩ := hest a₀ (Metric.mem_ball_self hr₀)
    obtain rfl | hr' := hr.1.eq_or_lt
    · have h := horth (v : EuclideanSpace ℝ (Fin (n + 1)))
      rw [hR0, inner_self_eq_zero] at h
      exact hv0 (hinj (h.trans (map_zero _).symm))
    · have hd := hdiff _ (hball _ (hmem r hr v)).1
      rw [← hquot r hr v] at hd
      have h := eq_zero_of_orthogonal _ hlow (η := κ / 2) (by linarith) hd fun w => by
        rw [inner_smul_right, hva₀.2.2 w]
        exact mul_eq_zero_of_right _ (horth _)
      rw [add_sub_cancel_left, smul_eq_zero] at h
      exact hv0 (h.resolve_left hr'.ne')
  -- at a positive scale the pull-back is that of the extension
  have heq : ∀ r ∈ Ioc 0 δ,
      Manifold.pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (spherePair P y r)
          (cutOffPullback P e χ ψ) =
        Manifold.pullback (𝓡 n) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 1)) × F)
          (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => R (r, v)) Q := by
    intro r hr
    have hr' : r ∈ Icc 0 δ := ⟨hr.1.le, hr.2⟩
    set Pol : ℝ × EuclideanSpace ℝ (Fin (n + 1)) × F → EuclideanSpace ℝ (Fin (n + 1)) × F :=
      fun p => (p.2.1, p.1 • p.2.2) with hPol
    set g : EuclideanSpace ℝ (Fin (n + 1)) → F := fun w => r • Hq (a₀, r, w) with hg
    have hgs : ContDiff ℝ ∞ g :=
      (hH.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).const_smul r
    have hpd : (pairDifference P e ∘ spherePair P y r) =
        fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => (y, g v) := by
      funext v
      have hb := hball _ (hmem r hr' v)
      have h1 := hval _ ⟨hb.1, extChartAt_target_subset_range y hb.2.1⟩
      refine Prod.ext rfl ?_
      show e (φ.symm (a₀ + r • (v : EuclideanSpace ℝ (Fin (n + 1))))) - e y =
        r • Hq (a₀, r, (v : EuclideanSpace ℝ (Fin (n + 1))))
      rw [hquot r hr' v, h1.2.1, hva₀.2.1]
    funext v
    have hsp : MDifferentiableAt (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (spherePair P y r) v := by
      have h0 : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞
          fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
            φ.symm (a₀ + r • (v : EuclideanSpace ℝ (Fin (n + 1)))) :=
        (contMDiffOn_extChartAt_symm y).comp_contMDiff
          ((contDiff_const.add (contDiff_id.const_smul r)).contMDiff.comp contMDiff_coe_sphere)
          fun v => (hball _ (hmem r hr' v)).2.1
      exact ((h0.prodMk contMDiff_const) v).mdifferentiableAt (by simp)
    have hχ1 : χ (spherePair P y r v) = 1 := (hball _ (hmem r hr' v)).2.2.2
    have hcoe := (contMDiff_coe_sphere (n := n) (m := ∞) v).mdifferentiableAt (by simp)
    have hgd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ, F) g
        (v : EuclideanSpace ℝ (Fin (n + 1))) :=
      (hgs.differentiable (by simp) _).mdifferentiableAt
    have hRr : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin (n + 1)) => R (r, w) :=
      hRs.comp (contDiff_const.prodMk contDiff_id)
    have hRd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 1)) × F) (fun w => R (r, w))
        (v : EuclideanSpace ℝ (Fin (n + 1))) :=
      (hRr.differentiable (by simp) _).mdifferentiableAt
    obtain ⟨hS1, hS2⟩ := hS r hr' v
    ext w
    refine Eq.trans ?_ (Manifold.pullback_apply (I' := 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 1)) × F))
      _ Q v w).symm
    rw [Manifold.pullback_apply, hQeq _ hS1 hS2 hr.1]
    show χ (spherePair P y r v) * Manifold.pullback _ _ (pairDifference P e) ψ
      (spherePair P y r v) _ = _
    rw [hχ1, one_mul, Manifold.pullback_apply]
    have hform : ∀ (u : F) (x : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × F),
        Manifold.formInChartB ((𝓡∂ (n + 1)).prod 𝓘(ℝ, F)) (y, (0 : F)) ψ (a₀, u) x =
          ψ (y, u) x := fun u x => by
      have hsym : (extChartAt ((𝓡∂ (n + 1)).prod 𝓘(ℝ, F)) (y, (0 : F))).symm (a₀, u) = (y, u) := by
        rw [extChartAt_prod]
        exact Prod.ext hy0 rfl
      rw [Manifold.formInChart_apply, hsym]
      refine congrArg (ψ (y, u)) (funext fun i => ?_)
      exact tangentCoordChange_self (I := (𝓡∂ (n + 1)).prod 𝓘(ℝ, F))
        (mem_extChartAt_source (y, u))
    show _ = Manifold.formInChartB ((𝓡∂ (n + 1)).prod 𝓘(ℝ, F)) (y, (0 : F)) ψ
      (a₀, r • Hq (a₀, r, (v : EuclideanSpace ℝ (Fin (n + 1))))) _
    rw [hform]
    have hf := congrFun hpd v
    simp only [Function.comp_apply] at hf
    rw [hf]
    refine congrArg (ψ (y, g v)) (funext fun i => ?_)
    show mfderiv _ _ (pairDifference P e) (spherePair P y r v)
        (mfderiv _ _ (spherePair P y r) v (w i)) =
      fderiv ℝ Pol (R (r, (v : EuclideanSpace ℝ (Fin (n + 1)))))
        (mfderiv _ _ ((fun w => R (r, w)) ∘ Subtype.val) v (w i))
    rw [← mfderiv_comp_apply v ((contMDiff_pairDifference P he _).mdifferentiableAt (by simp)) hsp,
      hpd, mfderiv_comp v hRd hcoe,
      show (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => (y, g v)) =
        fun v => (y, (g ∘ Subtype.val) v) from rfl,
      mfderiv_prodMk mdifferentiableAt_const
        (show MDifferentiableAt (𝓡 n) 𝓘(ℝ, F) (g ∘ Subtype.val) v from hgd.comp v hcoe),
      mfderiv_comp v hgd hcoe, mfderiv_const, mfderiv_eq_fderiv, mfderiv_eq_fderiv]
    have hchain : fderiv ℝ (Pol ∘ fun w => R (r, w)) (v : EuclideanSpace ℝ (Fin (n + 1))) =
        (fderiv ℝ Pol (R (r, (v : EuclideanSpace ℝ (Fin (n + 1)))))).comp
          (fderiv ℝ (fun w => R (r, w)) (v : EuclideanSpace ℝ (Fin (n + 1)))) :=
      fderiv_comp _ ((show ContDiff ℝ ∞ Pol from (contDiff_fst.comp contDiff_snd).prodMk
        (contDiff_fst.smul (contDiff_snd.comp contDiff_snd))).differentiable (by simp) _)
        (hRr.differentiable (by simp) _)
    rw [show (Pol ∘ fun w => R (r, w)) = fun w => (a₀, g w) from rfl,
      DifferentiableAt.fderiv_prodMk (differentiableAt_const a₀) (hgs.differentiable (by simp) _),
      fderiv_fun_const] at hchain
    refine Eq.trans ?_ (DFunLike.congr_fun hchain _)
    rfl
  have hlim := (continuousOn_integral_pullback_sphere (k := n) finrank_euclideanSpace_fin.symm
    hRs hQ hS 0 (left_mem_Icc.2 hδ.le)).mono_of_mem_nhdsWithin
      (mem_of_superset (Ioc_mem_nhdsGT hδ) Ioc_subset_Icc_self : Icc 0 δ ∈ 𝓝[>] (0 : ℝ))
  have h0 : (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
      R (0, (v : EuclideanSpace ℝ (Fin (n + 1))))) =
      fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
      ((0 : ℝ), a₀, mvfderiv (𝓡∂ (n + 1)) e y (v : EuclideanSpace ℝ (Fin (n + 1)))) :=
    funext fun v => congrArg (fun u => ((0 : ℝ), a₀, u)) (hR0 _)
  rw [← h0]
  refine hlim.tendsto.congr' (eventually_of_mem (Ioc_mem_nhdsGT hδ) fun r hr => ?_)
  exact congrArg (Manifold.integral (𝓡 n) (Manifold.sphereOrientation n)) (heq r hr).symm

end BVBFV
