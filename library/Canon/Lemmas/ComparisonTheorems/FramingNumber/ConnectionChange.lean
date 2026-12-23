/-
The Pontryagin forms of two connections which agree near the boundary.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.SmoothPontryagin
import Canon.Lemmas.Geometry.Manifold.ChainIntegralZero
import Canon.Lemmas.Geometry.Manifold.ChainStokesTop
import Canon.Lemmas.Geometry.Manifold.SingularChainMaps
import Canon.Lemmas.Manifold.Integral.TransferEmbedding
import Canon.Lemmas.Manifold.LocalCohomology.Forms
import Canon.Lemmas.Manifold.Pontryagin.ConnectionIndependence
import Canon.Lemmas.FurtherProofs.TautFoliation.Flux

/-!
# The Pontryagin form and the connection

Two connections on the tangent bundle of a compact four-manifold agree near the boundary.  Then
their Pontryagin forms differ by the exterior derivative of a form which vanishes near the boundary:
the change from one connection to the other is made in the charts of a partition of unity, one after
the other, and in a chart the difference is the derivative of that of the Chern–Simons forms.  So
the two Pontryagin forms have the same integrals over the chains with boundary in the boundary.

## Main results

* `ComparisonTheorems.FramingNumber.exists_extDeriv_eq_pontryaginForm_sub`: the difference of the forms.
* `ComparisonTheorems.FramingNumber.chainIntegral_pontryaginForm_eq_of_boundary_subset`: the integrals.
-/

open AlgebraicTopology Filter Manifold Module Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComparisonTheorems.FramingNumber

section VectorSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A divergence times a form of top degree is an exterior derivative. -/
theorem extDeriv_sum_smul_curryLeft {n : ℕ} (hV : finrank ℝ V = n + 1) {ι : Type*} [Fintype ι]
    {f : ι → V → ℝ} {z : V} (hf : ∀ i, DifferentiableAt ℝ (f i) z) (w : ι → V)
    (ν : V [⋀^Fin (n + 1)]→L[ℝ] ℝ) :
    _root_.extDeriv (fun y => ∑ i, f i y • ν.curryLeft (w i)) z =
      (∑ i, fderiv ℝ (f i) z (w i)) • ν := by
  have h : HasFDerivAt (fun y => ∑ i, f i y • ν.curryLeft (w i))
      (∑ i, (fderiv ℝ (f i) z).smulRight (ν.curryLeft (w i))) z :=
    HasFDerivAt.fun_sum fun i _ => (hf i).hasFDerivAt.smul_const (ν.curryLeft (w i))
  rw [_root_.extDeriv, h.fderiv, Finset.sum_smul]
  refine (map_sum (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V ℝ) _ _).trans
    (Finset.sum_congr rfl fun i _ => ?_)
  exact FurtherProofs.TautFoliation.alternatizeUncurryFin_smulRight_curryLeft hV ν _ _

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

/-- **The Pontryagin integrands of two one-forms** which agree off a closed subset `K` of an open
set `U` differ on `U` by the exterior derivative of a three-form which vanishes off `K`. -/
theorem exists_extDeriv_eq_pontryaginDensity_sub (hV : finrank ℝ V = 4) (T : R →L[ℝ] ℝ)
    (hT : ∀ x y, T (x * y) = T (y * x)) (b : Fin 4 → V) (ν : V [⋀^Fin 4]→L[ℝ] ℝ) {U K : Set V}
    (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U) {A A' : V → V →L[ℝ] R}
    (hA : ContDiffOn ℝ ∞ A U) (hA' : ContDiffOn ℝ ∞ A' U) (heq : ∀ z ∈ U, z ∉ K → A' z = A z) :
    ∃ C : V → V [⋀^Fin 3]→L[ℝ] ℝ, ContDiff ℝ ∞ C ∧ (∀ z ∉ K, C z = 0) ∧
      ∀ z ∈ U, _root_.extDeriv C z =
        (pontryaginDensity T A' univ b z - pontryaginDensity T A univ b z) • ν := by
  let d : Equiv.Perm (Fin 4) → V → ℝ := fun σ => U.indicator fun z =>
    chernSimonsTerm T A' b σ z - chernSimonsTerm T A b σ z
  have hcd : ∀ B : V → V →L[ℝ] R, ContDiffOn ℝ ∞ B U → ∀ σ, ∀ z ∈ U,
      ContDiffAt ℝ ∞ (chernSimonsTerm T B b σ) z := fun B hB σ z hz => by
    have h1 : ContDiffAt ℝ ∞ B z := hB.contDiffAt (hU.mem_nhds hz)
    have h2 : ContDiffAt ℝ ∞ (fderiv ℝ B) z := h1.fderiv_right (by simp)
    have e : ∀ v, ContDiffAt ℝ ∞ (fun y => B y v) z := fun v => h1.clm_apply contDiffAt_const
    exact contDiffAt_const.mul ((T.contDiff.contDiffAt.comp z ((e _).mul
      ((h2.clm_apply contDiffAt_const).clm_apply contDiffAt_const))).add
        (contDiffAt_const.mul (T.contDiff.contDiffAt.comp z (((e _).mul (e _)).mul (e _)))))
  have hd0 : ∀ σ, ∀ z ∉ K, d σ z = 0 := fun σ z hz => by
    by_cases hzU : z ∈ U
    · have hev : A' =ᶠ[𝓝 z] A := by
        filter_upwards [hU.mem_nhds hzU, hK.isOpen_compl.mem_nhds hz] with y hy hy'
        exact heq y hy hy'
      simp [d, hzU, chernSimonsTerm, hev.fderiv_eq, hev.eq_of_nhds]
    · exact indicator_of_notMem hzU _
  have hdU : ∀ σ, ∀ z ∈ U, d σ =ᶠ[𝓝 z] fun z =>
      chernSimonsTerm T A' b σ z - chernSimonsTerm T A b σ z := fun σ z hz =>
    eventually_of_mem (hU.mem_nhds hz) fun y hy => indicator_of_mem hy _
  have hd : ∀ σ, ContDiff ℝ ∞ (d σ) := fun σ => contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ U
    · exact ((hcd A' hA' σ z hz).sub (hcd A hA σ z hz)).congr_of_eventuallyEq (hdU σ z hz)
    · exact contDiffAt_const.congr_of_eventuallyEq
        (eventually_of_mem (hK.isOpen_compl.mem_nhds fun hk => hz (hKU hk)) (hd0 σ))
  let s : Equiv.Perm (Fin 4) → ℝ := fun σ => ((Equiv.Perm.sign σ : ℤ) : ℝ)
  have hsd : ∀ σ, ContDiff ℝ ∞ fun z => s σ * d σ z := fun σ => contDiff_const.mul (hd σ)
  refine ⟨fun z => ∑ σ, (s σ * d σ z) • ν.curryLeft (b (σ 0)),
    ContDiff.sum fun σ _ => (hsd σ).smul contDiff_const, fun z hz =>
      Finset.sum_eq_zero fun σ _ => by rw [hd0 σ z hz, mul_zero, zero_smul], fun z hz => ?_⟩
  rw [extDeriv_sum_smul_curryLeft hV (fun σ => (hsd σ).differentiable (by simp) z),
    pontryaginDensity_eq_altSum_fderiv T hT b
      ((hA'.contDiffAt (hU.mem_nhds hz)).of_le (WithTop.coe_le_coe.2 le_top)),
    pontryaginDensity_eq_altSum_fderiv T hT b
      ((hA.contDiffAt (hU.mem_nhds hz)).of_le (WithTop.coe_le_coe.2 le_top)), ← altSum_sub]
  refine congrArg (· • ν) (Finset.sum_congr rfl fun σ _ => ?_)
  have d1 := (hcd A' hA' σ z hz).differentiableAt (by simp)
  have d2 := (hcd A hA σ z hz).differentiableAt (by simp)
  rw [fderiv_const_mul ((hd σ).differentiable (by simp) z), (hdU σ z hz).fderiv_eq,
    fderiv_fun_sub d1 d2]
  rfl

end VectorSpace

variable {W : Type} [TopologicalSpace W] [T2Space W]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin 3))) W]
  [IsManifold boundingCorners ∞ W]
  {cov cov' : CovariantDerivative boundingCorners BoundingModel
    (fun x : W => TangentSpace boundingCorners x)}

/-- The Pontryagin forms of two connections which agree off a compact set of interior points of one
chart differ by the exterior derivative of a form which vanishes off this set. -/
theorem exists_extDeriv_eq_sub_of_eq_outside
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (hcov' : CovariantDerivative.ContMDiffCovariantDerivative cov' ∞) {c : W} {K : Set W}
    (hK : IsCompact K) (hKc : K ⊆ (extChartAt boundingCorners c).source)
    (hKi : ∀ x ∈ K, boundingCorners.IsInteriorPoint x)
    (heq : ∀ c' x : W, x ∈ (extChartAt boundingCorners c').source → x ∉ K →
      connectionForm cov' c' (extChartAt boundingCorners c' x) =
        connectionForm cov c' (extChartAt boundingCorners c' x)) :
    ∃ η : (x : W) → TangentSpace boundingCorners x [⋀^Fin 3]→L[ℝ] ℝ,
      IsSmoothForm boundingCorners η ∧ (∀ x ∉ K, η x = 0) ∧
      ∀ x, extDeriv boundingCorners η x = pontryaginForm cov' x - pontryaginForm cov x := by
  classical
  set e := extChartAt boundingCorners c with he
  have hUt : interior e.target ⊆ e.target := interior_subset
  have hKU : e '' K ⊆ interior e.target := by
    rintro _ ⟨x, hx, rfl⟩
    have hxs : x ∈ (chartAt (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin 3)))
        c).source := by
      rw [← extChartAt_source boundingCorners c]
      exact hKc hx
    exact (boundingCorners.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas _ c) hxs).1 (hKi x hx)
  have hKe : IsClosed (e '' K) :=
    (hK.image_of_continuousOn ((continuousOn_extChartAt c).mono hKc)).isClosed
  obtain ⟨C, hC, hC0, hdC⟩ := exists_extDeriv_eq_pontryaginDensity_sub (by simp)
    (clmTrace BoundingModel) clmTrace_mul_comm boundingBasis
    (-(1 / (32 * Real.pi ^ 2)) • boundingVolume) isOpen_interior hKe hKU
    ((contDiffOn_connectionForm hcov c).mono hUt) ((contDiffOn_connectionForm hcov' c).mono hUt)
    fun z hz hzK => by
      have h := heq c _ (e.map_target (hUt hz)) fun h => hzK ⟨_, h, e.right_inv (hUt hz)⟩
      rwa [← he, e.right_inv (hUt hz)] at h
  have hCs : IsSmoothForm 𝓘(ℝ, BoundingModel) (M := BoundingModel) C :=
    (isSmoothForm_self_iff C).2 hC
  let η : (x : W) → TangentSpace boundingCorners x [⋀^Fin 3]→L[ℝ] ℝ := fun x =>
    if x ∈ K then pullback boundingCorners 𝓘(ℝ, BoundingModel) e C x else 0
  have hη0 : ∀ x ∉ K, η x = 0 := fun x hx => if_neg hx
  have hηe : ∀ x ∈ e.source, η x = pullback boundingCorners 𝓘(ℝ, BoundingModel) e C x :=
    fun x hx => by
      by_cases hxK : x ∈ K
      · exact if_pos hxK
      · refine (hη0 x hxK).trans (ContinuousAlternatingMap.ext fun v => ?_)
        exact (DFunLike.congr_fun (hC0 (e x) fun ⟨y, hy, hyx⟩ => hxK (e.injOn (hKc hy) hx hyx ▸ hy))
          fun i => mfderiv boundingCorners 𝓘(ℝ, BoundingModel) e x (v i)).symm
  have hes : IsOpen e.source := isOpen_extChartAt_source c
  have hsm : ContMDiffOn boundingCorners 𝓘(ℝ, BoundingModel) ∞ e e.source := by
    rw [he, extChartAt_source]
    exact contMDiffOn_extChartAt
  refine ⟨η, isSmoothForm_of_pullback_on_open hes hK.isClosed hKc hsm hCs hηe hη0, hη0,
    fun x => ?_⟩
  by_cases hx : x ∈ K
  swap
  · rw [extDeriv_congr_of_eventuallyEq (η' := 0)
      (eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hx) hη0),
      Manifold.LocalCohomology.extDeriv_zero_apply,
      pontryaginForm_sub_eq_zero hcov hcov' hK.isClosed heq hx]
  have hxs := hKc hx
  have hxU : e x ∈ interior e.target := hKU (mem_image_of_mem e hx)
  have hr : range boundingCorners ∈ 𝓝 (e x) :=
    mem_of_superset (mem_interior_iff_mem_nhds.1 hxU) (extChartAt_target_subset_range c)
  have hu : ∀ (B : BoundingModel → BoundingModel →L[ℝ] BoundingModel →L[ℝ] BoundingModel)
      (v : Fin 4 → BoundingModel),
      pontryaginDensity (clmTrace BoundingModel) B (range boundingCorners) v (e x) =
        pontryaginDensity (clmTrace BoundingModel) B univ boundingBasis (e x) *
          boundingVolume v := fun B v => by
    rw [boundingVolume_apply, ← pontryaginDensity_eq_det]
    simp only [pontryaginDensity, localCurvature, fderivWithin_univ, fderivWithin_of_mem_nhds hr]
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [extDeriv_congr_of_eventuallyEq (eventually_of_mem (hes.mem_nhds hxs) hηe),
    extDeriv_pullback_apply (eventually_of_mem (hes.mem_nhds hxs) fun y hy =>
      (hsm y hy).contMDiffAt (hes.mem_nhds hy))
      ((hCs.contDiffWithinAt (e x)).differentiableWithinAt (by simp))]
  let u : Fin 4 → BoundingModel := fun i => tangentCoordChange boundingCorners x c x (v i)
  have hxx : x ∈ (extChartAt boundingCorners x).source := mem_extChartAt_source x
  have hv : v = fun i => tangentCoordChange boundingCorners c x x (u i) := funext fun i =>
    ((tangentCoordChange_comp ⟨⟨hxx, hxs⟩, hxx⟩).trans (tangentCoordChange_self hxx)).symm
  have h1 : mfderiv boundingCorners 𝓘(ℝ, BoundingModel) e x =
      tangentCoordChange boundingCorners x c x := mfderiv_extChartAt_eq_tangentCoordChange
    (by rwa [← extChartAt_source boundingCorners c])
  have h2 : ∀ i, mfderiv boundingCorners 𝓘(ℝ, BoundingModel) e x (v i) = u i := fun i =>
    congrArg (fun L : BoundingModel →L[ℝ] BoundingModel => L (v i)) h1
  have h3 : ∀ {cov : CovariantDerivative boundingCorners BoundingModel
      (fun x : W => TangentSpace boundingCorners x)},
      CovariantDerivative.ContMDiffCovariantDerivative cov ∞ → pontryaginForm cov x v =
        -(1 / (32 * Real.pi ^ 2)) * (pontryaginDensity (clmTrace BoundingModel)
          (connectionForm cov c) univ boundingBasis (e x) * boundingVolume u) := fun hcov => by
    rw [← hu, ← pontryaginForm_apply_chart hcov hxs u, ← hv]
  have h4 := DFunLike.congr_fun (hdC (e x) hxU) u
  refine Eq.trans ?_ (congrArg₂ (· - ·) (h3 hcov') (h3 hcov)).symm
  refine Eq.trans ?_ (h4.trans ?_)
  · exact (congrArg (Manifold.extDeriv 𝓘(ℝ, BoundingModel) (M := BoundingModel) C (e x))
      (funext h2)).trans (congrArg
        (fun θ : BoundingModel → BoundingModel [⋀^Fin 4]→L[ℝ] ℝ => θ (e x) u) (extDeriv_self C))
  · simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    ring

/-- **The Pontryagin forms of two connections** which agree near the boundary differ by the exterior
derivative of a form which vanishes where they agree. -/
theorem exists_extDeriv_eq_pontryaginForm_sub [CompactSpace W]
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (hcov' : CovariantDerivative.ContMDiffCovariantDerivative cov' ∞) {U : Set W} (hU : IsOpen U)
    (hb : boundingCorners.boundary W ⊆ U)
    (hnear : ∀ c x : W, x ∈ (extChartAt boundingCorners c).source → x ∈ U →
      connectionForm cov' c (extChartAt boundingCorners c x) =
        connectionForm cov c (extChartAt boundingCorners c x)) :
    ∃ η : (x : W) → TangentSpace boundingCorners x [⋀^Fin 3]→L[ℝ] ℝ,
      IsSmoothForm boundingCorners η ∧ (∀ x ∈ U, η x = 0) ∧
      ∀ x, extDeriv boundingCorners η x = pontryaginForm cov' x - pontryaginForm cov x := by
  classical
  set ρ := (chartPartition boundingCorners W).1
  have hsub : ρ.toPartitionOfUnity.IsSubordinate
      fun c : W => (extChartAt boundingCorners c).source :=
    chartPartition_isSubordinate boundingCorners
  let f : Finset W → W → ℝ := fun T x => ∑ c ∈ T, ρ c x
  let C : Finset W → CovariantDerivative boundingCorners BoundingModel
      (fun x : W => TangentSpace boundingCorners x) := fun T =>
    CovariantDerivative.affineCombination cov' cov (f T)
  have hC : ∀ T, CovariantDerivative.ContMDiffCovariantDerivative (C T) ∞ := fun T =>
    CovariantDerivative.ContMDiffCovariantDerivative.affineCombination cov' cov
      (contMDiff_finsetSum fun c _ => (ρ c).contMDiff) hcov' hcov
  have hstep : ∀ T, ∃ η : (x : W) → TangentSpace boundingCorners x [⋀^Fin 3]→L[ℝ] ℝ,
      IsSmoothForm boundingCorners η ∧ (∀ x ∈ U, η x = 0) ∧
      ∀ x, extDeriv boundingCorners η x = pontryaginForm (C T) x - pontryaginForm cov x := by
    intro T
    induction T using Finset.induction with
    | empty =>
      have h0 : C ∅ = cov := CovariantDerivative.ext (funext fun s => funext fun x => by
        simp [C, f])
      refine ⟨0, isSmoothForm_zero, fun _ _ => rfl, fun x => ?_⟩
      rw [h0, sub_self, Manifold.LocalCohomology.extDeriv_zero_apply]
    | insert a T ha ih =>
      obtain ⟨η, hη, hη0, hηd⟩ := ih
      obtain ⟨θ, hθ, hθ0, hθd⟩ := exists_extDeriv_eq_sub_of_eq_outside (hC T) (hC (insert a T))
        (c := a) (K := tsupport (ρ a) ∩ Uᶜ)
        ((isClosed_tsupport _).inter hU.isClosed_compl).isCompact
        (inter_subset_left.trans (hsub a)) (fun x hx =>
          (boundingCorners.isInteriorPoint_iff_not_isBoundaryPoint x).2 fun hx' => hx.2 (hb hx'))
        fun c' x hx hxK => by
          rw [connectionForm_affineCombination _ hx, connectionForm_affineCombination _ hx]
          by_cases hN : x ∈ U
          · rw [hnear c' x hx hN]
            module
          · have h0 : ρ a x = 0 := image_eq_zero_of_notMem_tsupport fun ht => hxK ⟨ht, hN⟩
            simp only [f, Finset.sum_insert ha, h0, zero_add]
      refine ⟨η + θ, hη.add hθ, fun x hx => ?_, fun x => ?_⟩
      · rw [Pi.add_apply, hη0 x hx, hθ0 x fun h => h.2 hx, add_zero]
      · rw [extDeriv_add hη hθ, Pi.add_apply, hηd, hθd]
        abel
  set S := (ρ.locallyFinite.finite_nonempty_of_compact).toFinset
  have hone : ∀ x, f S x = 1 := fun x => by
    refine (finsum_eq_sum_of_support_subset _ fun c hc => ?_).symm.trans (ρ.sum_eq_one (mem_univ x))
    exact (Set.Finite.mem_toFinset _).2 ⟨x, hc⟩
  have h1 : C S = cov' := CovariantDerivative.ext (funext fun s => funext fun x => by
    simp [C, hone x])
  rw [← h1]
  exact hstep S

/-- **The integrals of the Pontryagin form over relative cycles** depend on the connection near the
boundary alone. -/
theorem chainIntegral_pontryaginForm_eq_of_boundary_subset [CompactSpace W]
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (hcov' : CovariantDerivative.ContMDiffCovariantDerivative cov' ∞) {U : Set W} (hU : IsOpen U)
    (hb : boundingCorners.boundary W ⊆ U)
    (hnear : ∀ c x : W, x ∈ (extChartAt boundingCorners c).source → x ∈ U →
      connectionForm cov' c (extChartAt boundingCorners c x) =
        connectionForm cov c (extChartAt boundingCorners c x))
    {z : SmoothSimplex boundingCorners W 4 →₀ ℤ}
    (hz : singularChainBoundary W 4 (toSingularChain 4 z) ∈
      singularChainsIn W (boundingCorners.boundary W) 3) :
    chainIntegral boundingCorners (pontryaginForm cov') z =
      chainIntegral boundingCorners (pontryaginForm cov) z := by
  obtain ⟨η, hη, hη0, hd⟩ := exists_extDeriv_eq_pontryaginForm_sub hcov hcov' hU hb hnear
  have h : pontryaginForm cov' = pontryaginForm cov + extDeriv boundingCorners η :=
    funext fun x => by rw [Pi.add_apply, hd, add_sub_cancel]
  have hz' : SingularSubdivision.SmallSupp {boundingCorners.boundary W}
      (toSChain 3 (chainBoundary 3 z)) := by
    rw [← schainEquiv_toSingularChain, ← singularChainBoundary_toSingularChain]
    exact SingularSubdivision.smallSupp_schainEquiv_iff.2 hz
  rw [h, chainIntegral_add (isSmoothForm_pontryaginForm hcov) hη.extDeriv,
    chainIntegral_extDeriv hη, add_eq_left]
  refine chainIntegral_eq_zero_of_forall_eq_zero fun σ hσ t => ?_
  obtain ⟨_, rfl, hσ'⟩ := hz' _ (mem_support_toSChain hσ)
  exact hη0 _ (hb (hσ' (mem_range_self t)))

end ComparisonTheorems.FramingNumber
