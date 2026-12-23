/-
Bare maps that are holomorphic inside are holomorphic at the boundary, too.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Perturbation
import Canon.Lemmas.BareCurves.EquationCharts
import Canon.Lemmas.FloerAnalysis.REG.EdgeRegularity
import Canon.Lemmas.SkeinCount.Invariance.Isomorphism
import Canon.Lemmas.Symplectic.GromovCompactness.Bridge.Structures

/-!
# Regularity at the boundary

A bare map carries the boundary of its domain to a Lagrangian submanifold.  So it is smooth up to
the boundary and solves the equation there if it is holomorphic at interior points.

## Main result

* `BareCurves.isHolomorphic_of_interior`
-/

open EuclideanHalfSpace Filter FloerAnalysis Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {σ : SymplecticForm 𝓘(ℝ, E) X} {e : OpenPartialHomeomorph X E}

/-- The coordinates of the half plane along its edge. -/
private def edgeCoord : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj 0).prod (-EuclideanSpace.proj 1)

private theorem ofComplex_edgeCoord (w : EuclideanSpace ℝ (Fin 2)) :
    ofComplex ⟨-(edgeCoord w).2, (edgeCoord w).1⟩ = (𝓡∂ 2).symm w := by
  refine congrArg (𝓡∂ 2).symm ?_
  ext i
  fin_cases i <;> simp [edgeCoord]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- A map that is smooth up to the edge in coordinates along the boundary is smooth at a boundary
point, and its derivative can be read there. -/
private theorem contMDiffAt_and_mfderiv_eq (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X)
    {v : S → X} {p : S} (hv : ContinuousAt v p) (hp : v p ∈ e.source) {z₀ : ℝ × ℝ} {r : ℝ}
    (hr : 0 < r) (hz₀ : edgeCoord (extChartAt (𝓡∂ 2) p p) = z₀) (hz : z₀.1 = 0)
    (h : ContDiffOn ℝ ∞ (fun z => e (v (edgePoint (chartAt (EuclideanHalfSpace 2) p) (z₀ + z))))
      (closedRect r r)) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E) ∞ v p ∧ ∀ w : EuclideanSpace ℝ (Fin 2),
      mfderiv (𝓡∂ 2) 𝓘(ℝ, E) v p w = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e (v p))
        (fderivWithin ℝ (fun z => e (v (edgePoint (chartAt (EuclideanHalfSpace 2) p) (z₀ + z))))
          (closedRect r r) 0 (edgeCoord w)) := by
  set u : ℝ × ℝ → E :=
    fun z => e (v (edgePoint (chartAt (EuclideanHalfSpace 2) p) (z₀ + z))) with hu
  have h0 : (0 : ℝ × ℝ) ∈ closedRect r r := ⟨⟨le_rfl, hr.le⟩, neg_nonpos.2 hr.le, hr.le⟩
  have hN : {w | edgeCoord w - z₀ ∈ closedRect r r} ∈
      𝓝[range (𝓡∂ 2)] (extChartAt (𝓡∂ 2) p p) := by
    have h1 : ∀ᶠ w in 𝓝 (extChartAt (𝓡∂ 2) p p), edgeCoord w - z₀ ∈ Metric.ball (0 : ℝ × ℝ) r :=
      (Continuous.continuousAt (by fun_prop)).eventually_mem (by
        rw [hz₀, sub_self]
        exact Metric.ball_mem_nhds _ hr)
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with w hw hw'
    rw [range_modelWithCornersEuclideanHalfSpace] at hw'
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hw
    refine ⟨⟨?_, (le_abs_self _).trans hw.1.le⟩, abs_le.1 hw.2.le⟩
    rw [Prod.fst_sub, hz, sub_zero]
    exact hw'
  have hfun : writtenInExtChartAt (𝓡∂ 2) 𝓘(ℝ, E) p (e ∘ v) = fun w => u (edgeCoord w - z₀) :=
    funext fun w => by
      simp only [hu, add_sub_cancel, edgePoint, ofComplex_edgeCoord]
      rfl
  have hc0 : edgeCoord (extChartAt (𝓡∂ 2) p p) - z₀ = 0 := by rw [hz₀, sub_self]
  have hsm : ContDiffWithinAt ℝ ∞ (fun w => u (edgeCoord w - z₀)) (range (𝓡∂ 2))
      (extChartAt (𝓡∂ 2) p p) :=
    ContDiffWithinAt.comp_of_preimage_mem_nhdsWithin (t := closedRect r r) _ (hc0.symm ▸ h 0 h0)
      (by fun_prop) hN
  have hd : HasFDerivWithinAt (fun w => u (edgeCoord w - z₀))
      ((fderivWithin ℝ u (closedRect r r) 0).comp edgeCoord) (range (𝓡∂ 2))
      (extChartAt (𝓡∂ 2) p p) := by
    have h1 : HasFDerivWithinAt u (fderivWithin ℝ u (closedRect r r) 0) (closedRect r r)
        (edgeCoord (extChartAt (𝓡∂ 2) p p) - z₀) := by
      rw [hc0]
      exact ((h 0 h0).differentiableWithinAt (by simp)).hasFDerivWithinAt
    exact (HasFDerivWithinAt.comp (f := fun w => edgeCoord w - z₀) _ h1
      (edgeCoord.hasFDerivAt.sub_const z₀).hasFDerivWithinAt
      (mapsTo_preimage _ _)).mono_of_mem_nhdsWithin hN
  have hg : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E) ∞ (e ∘ v) p :=
    contMDiffAt_iff.2 ⟨(e.continuousAt hp).comp hv, hsm.congr (fun w _ => congrFun hfun w)
      (congrFun hfun _)⟩
  have hg' : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, E) (e ∘ v) p
      ((fderivWithin ℝ u (closedRect r r) 0).comp edgeCoord) :=
    ⟨(e.continuousAt hp).comp hv, hfun.symm ▸ hd⟩
  have hv' : v =ᶠ[𝓝 p] e.symm ∘ e ∘ v := by
    filter_upwards [hv.eventually_mem (e.open_source.mem_nhds hp)] with q hq
      using (e.left_inv hq).symm
  have he' := contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hp)
  refine ⟨(he'.comp p hg).congr_of_eventuallyEq hv', fun w => ?_⟩
  have h1 := ((he'.mdifferentiableAt (by simp)).hasMFDerivAt.comp p hg').congr_of_eventuallyEq hv'
  exact DFunLike.congr_fun h1.mfderiv w

/-- **Regularity at the boundary**: a bare map that is holomorphic inside is holomorphic. -/
theorem isHolomorphic_of_interior {i : M → X} (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
    {v : BareMap (range i)}
    {J₀ : v.carrier → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ₀ : ∀ p x, (J₀ p x).comp (J₀ p x) = -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x))
    (hJ₀' : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      fun q : v.carrier × X => Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (J₀ q.1 q.2))
    (ht : ∀ p ∈ (𝓡∂ 2).boundary v.carrier, ∀ a : TangentSpace 𝓘(ℝ, E) (v.toFun p), a ≠ 0 →
      0 < σ.toFun (v.toFun p) ![a, J₀ p (v.toFun p) a])
    (h : ∀ p ∈ (𝓡∂ 2).interior v.carrier, IsHolomorphicAt v.toFun J₀ p) : v.IsHolomorphic J₀ := by
  suffices hb : ∀ p ∈ (𝓡∂ 2).boundary v.carrier, IsHolomorphicAt v.toFun J₀ p by
    have h' (p) : IsHolomorphicAt v.toFun J₀ p := by
      by_cases hp : p ∈ (𝓡∂ 2).interior v.carrier
      · exact h p hp
      · exact hb p ((𝓡∂ 2).compl_interior.subset hp)
    exact ⟨fun p => (h' p).1, fun p => (h' p).2⟩
  intro p hp
  set c := chartAt (EuclideanHalfSpace 2) p with hc
  have hca : c ∈ atlas (EuclideanHalfSpace 2) v.carrier := chart_mem_atlas _ p
  -- a chart that straightens the threefold
  obtain ⟨y, hy⟩ := v.mapsTo_boundary hp
  obtain ⟨e, L, hye, -, heL, -⟩ := Symplectic.GromovCompactness.exists_isStraightened_range hi.1 y
  rw [hy] at hye
  obtain ⟨P, hP⟩ : ∃ P : E →L[ℝ] E, ∀ w, P w = 0 ↔ w ∈ L := by
    obtain ⟨M, hM⟩ := L.exists_isCompl
    exact ⟨LinearMap.toContinuousLinearMap (M.projection L hM.symm), fun w => by
      simp⟩
  -- the coordinates
  set z₀ := edgeCoord (extChartAt (𝓡∂ 2) p p) with hz₀
  have hz₁ : z₀.1 = 0 := by
    have h1 : extChartAt (𝓡∂ 2) p p ∈ frontier (range (𝓡∂ 2)) := hp
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at h1
    exact Eq.symm h1
  set k : ℝ × ℝ → EuclideanHalfSpace 2 := fun z => ofComplex ⟨-(z₀ + z).2, (z₀ + z).1⟩ with hk
  have hk0 : k 0 = c p := by
    simp only [hk, add_zero]
    exact (ofComplex_edgeCoord _).trans ((𝓡∂ 2).left_inv _)
  have hkc : Continuous k :=
    continuous_ofComplex.comp (Complex.equivRealProdCLM.symm.continuous.comp
      (f := fun z : ℝ × ℝ => (-(z₀ + z).2, (z₀ + z).1)) (by fun_prop))
  have hp0 : c.symm (k 0) = p := by rw [hk0, c.left_inv (mem_chart_source _ p)]
  obtain ⟨a, ha, hat⟩ : ∃ a > 0, ∀ z ∈ closedRect a a,
      k z ∈ c.target ∧ v.toFun (c.symm (k z)) ∈ e.source := by
    have h0 : k 0 ∈ c.target := hk0 ▸ c.map_source (mem_chart_source _ p)
    have h1 : ContinuousAt (fun z => v.toFun (c.symm (k z))) 0 :=
      v.continuous_toFun.continuousAt.comp ((c.continuousAt_symm h0).comp hkc.continuousAt)
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff_ball.1
      ((hkc.continuousAt.eventually_mem (c.open_target.mem_nhds h0)).and
        (h1.eventually_mem (e.open_source.mem_nhds (by rwa [hp0]))))
    refine ⟨ε / 2, half_pos hε, fun z hz => h2 z ?_⟩
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
    exact ⟨(abs_le.2 ⟨by linarith [hz.1.1], hz.1.2⟩).trans_lt (half_lt_self hε),
      (abs_le.2 hz.2).trans_lt (half_lt_self hε)⟩
  have him (z) (hz : z ∈ closedRect a a) : (toComplex (c (c.symm (k z)))).im = z.1 := by
    have h1 : 0 ≤ (z₀ + z).1 := by
      rw [Prod.fst_add, hz₁, zero_add]
      exact hz.1.1
    rw [c.right_inv (hat z hz).1, toComplex_ofComplex h1, Prod.fst_add, hz₁, zero_add]
  set u : ℝ × ℝ → E := fun z => e (v.toFun (edgePoint c (z₀ + z))) with hu
  set A : (ℝ × ℝ) × E → E →L[ℝ] E := chartCoeff e fun z => J₀ (edgePoint c (z₀ + z)) with hA
  have hdom (z) (hz : z ∈ closedRect a a) : z₀ + z ∈ edgeDomain c :=
    ⟨by rw [Prod.fst_add, hz₁, zero_add]; exact hz.1.1, (hat z hz).1⟩
  have hin (z) (hz : z ∈ openRect a a) : ContDiffAt ℝ ∞ u z ∧
      fderiv ℝ u z (1, 0) + A (z, u z) (fderiv ℝ u z (0, 1)) = 0 := by
    have hz' := openRect_subset_closedRect hz
    have h1 : 0 < (z₀ + z).1 := by
      rw [Prod.fst_add, hz₁, zero_add]
      exact hz.1.1
    obtain ⟨h2, h3⟩ := (isHolomorphicAt_edgePoint_iff hca heL.1 v.continuous_toFun hJ₀
      (hdom z hz') h1 (hat z hz').2).1 (h _ (BorderedRiemannSurface.symm_ofComplex_mem_interior hca
        h1 (hat z hz').1))
    refine ⟨h2.comp z (contDiffAt_const.add contDiffAt_id), ?_⟩
    rwa [hu, fderiv_comp_add_left (f := fun z => e (v.toFun (edgePoint c z)))]
  have hAs : ContDiffOn ℝ ∞ A (closedRect a a ×ˢ e.target) :=
    (contDiffOn_chartCoeff hca heL.1 hJ₀').comp (f := fun q : (ℝ × ℝ) × E => (z₀ + q.1, q.2))
      (by fun_prop) fun q hq => ⟨hdom _ hq.1, hq.2⟩
  have huc : ContinuousOn u (closedRect a a) := fun z hz =>
    ((e.continuousAt (hat z hz).2).comp (f := fun z => v.toFun (c.symm (k z)))
      (v.continuous_toFun.continuousAt.comp
        ((c.continuousAt_symm (hat z hz).1).comp hkc.continuousAt))).continuousWithinAt
  have hu0 : u 0 = e (v.toFun p) := congrArg (fun q => e (v.toFun q)) hp0
  have hu0' : e.symm (u 0) = v.toFun p := by rw [hu0, e.left_inv hye]
  have hut : u 0 ∈ e.target := hu0 ▸ e.map_source hye
  have hinj (w : E) (h1 : P w = 0) (h2 : P (A ((0, 0), u (0, 0)) w) = 0) : w = 0 := by
    have h3 (q) (hq : q = p) (x) (hx : x = v.toFun p) (b : TangentSpace 𝓘(ℝ, E) x) (hb : b ≠ 0) :
        0 < σ.toFun x ![b, J₀ q x b] := by
      subst hq hx
      exact ht _ hp b hb
    exact Symplectic.GromovCompactness.eq_zero_of_chartCoeff_mem hi heL hut
      (hu0 ▸ (heL.2 _ hye).1 (v.mapsTo_boundary hp)) (h3 _ hp0 _ hu0') ((hP _).1 h1) ((hP _).1 h2)
  have hedge (t : ℝ) (ht : t ∈ Icc (-a) a) : P (u (0, t)) = 0 := by
    have h1 : ((0 : ℝ), t) ∈ closedRect a a := ⟨⟨le_rfl, ha.le⟩, ht⟩
    refine (hP _).2 ((heL.2 _ (hat _ h1).2).1 (v.mapsTo_boundary ?_))
    rw [← (𝓡∂ 2).compl_interior]
    exact fun h2 => (BorderedRiemannSurface.toComplex_chart_im_pos hca
      (c.map_target (hat _ h1).1) h2).ne' (him _ h1)
  obtain ⟨r, hr, hur⟩ := exists_contDiffOn_closedRect (P := P) (A := A) (B := fun _ => 0) (u := u)
    e.open_target ha ha hAs contDiffOn_const (fun x hx w => chartCoeff_sq heL.1 hx.2
      (fun w => DFunLike.congr_fun (hJ₀ _ _) w) w) hinj huc
      (fun z hz => e.map_source (hat z hz).2) (fun z hz => (hin z hz).1.contDiffWithinAt)
      (fun z hz => (hin z hz).2) hedge
  -- the equation at the point
  set D := fderivWithin ℝ u (closedRect r r) with hD
  have hDs : ContDiffOn ℝ ∞ D (closedRect r r) :=
    hur.fderivWithin (uniqueDiffOn_closedRect hr hr) (by simp)
  have heq : D 0 (1, 0) + A (0, u 0) (D 0 (0, 1)) = 0 := by
    have h0 : 0 < min r a := lt_min hr ha
    have hr' : closedRect (min r a) (min r a) ⊆ closedRect r r :=
      closedRect_mono (min_le_left _ _) (min_le_left _ _)
    have ha' : closedRect (min r a) (min r a) ⊆ closedRect a a :=
      closedRect_mono (min_le_right _ _) (min_le_right _ _)
    refine EqOn.of_subset_closure (f := fun z => D z (1, 0) + A (z, u z) (D z (0, 1)))
      (g := fun _ => 0) (s := openRect (min r a) (min r a)) (t := closedRect (min r a) (min r a))
      (fun z hz => ?_) (ContinuousOn.add ?_ (ContinuousOn.clm_apply ?_ ?_)) continuousOn_const
      openRect_subset_closedRect (closure_openRect h0 h0).ge ⟨⟨le_rfl, h0.le⟩, neg_nonpos.2 h0.le,
        h0.le⟩
    · have h1 : D z = fderiv ℝ u z := fderivWithin_of_mem_nhds
        (mem_of_superset (isOpen_openRect.mem_nhds hz) (openRect_subset_closedRect.trans hr'))
      simp only [h1]
      exact (hin z (openRect_mono (min_le_right _ _) (min_le_right _ _) hz)).2
    · exact (hDs.continuousOn.mono hr').clm_apply continuousOn_const
    · exact hAs.continuousOn.comp (continuousOn_id.prodMk (huc.mono ha')) fun z hz =>
        ⟨ha' hz, e.map_source (hat z (ha' hz)).2⟩
    · exact (hDs.continuousOn.mono hr').clm_apply continuousOn_const
  obtain ⟨h1, h2⟩ := contMDiffAt_and_mfderiv_eq heL.1 v.continuous_toFun.continuousAt hye hr rfl hz₁
    hur
  refine ⟨h1, ?_⟩
  set Q : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e (v.toFun p)) with hQ
  set T : E →L[ℝ] E := J₀ p (v.toFun p) with hT
  have h3 : edgeCoord (EuclideanSpace.single 0 (1 : ℝ)) = (1, 0) := by simp [edgeCoord]
  have h4 : edgeCoord (EuclideanSpace.single 1 (1 : ℝ)) = -(0, 1) := by simp [edgeCoord]
  have h5 (w : E) : Q (A (0, u 0) w) = T (Q w) := by
    have h6 (q) (hq : q = p) (x) (hx : x = v.toFun p) : (J₀ q x : E →L[ℝ] E) = T := by
      subst hq hx
      rfl
    rw [hu0]
    exact (Symplectic.GromovCompactness.mfderiv_symm_chartCoeff heL.1 (e.map_source hye) 0 w).trans
      (DFunLike.congr_fun (h6 _ hp0 _ (e.left_inv hye)) (Q w))
  have h6 : Q (D 0 (1, 0)) = T (Q (D 0 (-(0, 1)))) := by
    rw [eq_neg_of_add_eq_zero_left heq, map_neg, map_neg, map_neg, map_neg, h5]
  refine (h2 _).trans ((congrArg (fun w => Q (D 0 w)) h3).trans (h6.trans (congrArg T
    ((congrArg (fun w => Q (D 0 w)) h4).symm.trans (h2 _).symm))))

end BareCurves
