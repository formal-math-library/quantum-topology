/-
Points at which the curve of a holomorphic family of unordered tuples is smooth.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.LocalPoly
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Clean points of a curve of tuples

The local polynomial along a holomorphic family of tuples is the equation of the curve that they
sweep out.

## Main results

* `FloerAnalysis.GenericCurves.isCleanPoint_of_rank`: it follows from the rank of the polynomial.
* `FloerAnalysis.GenericCurves.IsCleanPoint.eventually`: it is an open condition.
-/

open Filter Metric Module Set SymmetricProductSpace Topology Uniformity
open scoped Manifold ContDiff

namespace FloerAnalysis.GenericCurves

/-- The derivatives of converging holomorphic functions converge. -/
theorem tendsto_deriv_of_tendsto {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {l : Filter ι} {F : ι → ℂ → E} {f : ℂ → E} {ζ₀ : ℂ}
    (hF : ∀ᶠ a in l ×ˢ 𝓝 ζ₀, DifferentiableAt ℂ (F a.1) a.2)
    (h : ∀ᶠ ζ in 𝓝 ζ₀, ContinuousAt f ζ ∧
      Tendsto (fun a : ι × ℂ => F a.1 a.2) (l ×ˢ 𝓝 ζ) (𝓝 (f ζ))) :
    Tendsto (fun a : ι × ℂ => deriv (F a.1) a.2) (l ×ˢ 𝓝 ζ₀) (𝓝 (deriv f ζ₀)) := by
  obtain rfl | hl := l.eq_or_neBot
  · simp
  obtain ⟨I, hI, J, hJ, hIJ⟩ := mem_prod_iff.1 hF
  obtain ⟨s, hs, hso, hζ₀⟩ := _root_.mem_nhds_iff.1 (inter_mem hJ h)
  have h1 : TendstoLocallyUniformlyOn F f l s := hso.tendstoLocallyUniformlyOn_iff_forall_tendsto.2
    fun ζ hζ => (((hs hζ).2.1.tendsto.comp tendsto_snd).prodMk_nhds (hs hζ).2.2).mono_right
      (nhds_le_uniformity _)
  have hd : ∀ᶠ a in l, DifferentiableOn ℂ (F a) s := by
    filter_upwards [hI] with a ha ζ hζ
    exact (hIJ (mk_mem_prod ha (hs hζ).1)).differentiableWithinAt
  have h2 := (hso.tendstoLocallyUniformlyOn_iff_forall_tendsto.1 (h1.deriv hd hso)) ζ₀ hζ₀
  have h3 : ContinuousAt (deriv f) ζ₀ :=
    (((h1.differentiableOn hd hso).deriv hso).continuousOn).continuousAt (hso.mem_nhds hζ₀)
  exact Uniform.tendsto_nhds_right.2
    ((Uniform.tendsto_nhds_right.1 (h3.tendsto.comp tendsto_snd)).uniformity_trans h2)

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- A coordinate disc about a point without points of a given tuple on its boundary. -/
theorem exists_radius {φ : OpenPartialHomeomorph S ℂ} {p : S} (hp : p ∈ φ.source)
    (s : SymmetricProductSpace S d) : ∃ r > 0, closedBall (φ p) r ⊆ φ.target ∧
      ∀ q ∈ points s, q ∈ φ.source → ‖φ q - φ p‖ ≠ r := by
  classical
  obtain ⟨r₀, hr₀, hsub⟩ := nhds_basis_closedBall.mem_iff.1
    (φ.open_target.mem_nhds (φ.map_source hp))
  obtain ⟨r, hr, hr'⟩ := (Ioc_infinite hr₀).exists_notMem_finset
    ((points s).toFinset.image fun q => ‖φ q - φ p‖)
  refine ⟨r, hr.1, (closedBall_subset_closedBall hr.2).trans hsub, fun q hq _ h => hr' ?_⟩
  exact Finset.mem_image.2 ⟨q, Multiset.mem_toFinset.2 hq, h⟩

variable [ChartedSpace ℂ S] [RiemannSurface S] {φ : OpenPartialHomeomorph S ℂ} {c : ℂ} {r : ℝ}
  {κ : OpenPartialHomeomorph (SymmetricProductSpace S d) (Fin d → ℂ)}

/-- The coordinates of the tuples that have no points on the boundary of a disc are an open set. -/
theorem isOpen_setOf_forall_ne (hc : closedBall c r ⊆ φ.target)
    (κ : OpenPartialHomeomorph (SymmetricProductSpace S d) (Fin d → ℂ)) :
    IsOpen {e | e ∈ κ.target ∧ ∀ p ∈ points (κ.symm e), p ∈ φ.source → ‖φ p - c‖ ≠ r} :=
  isOpen_iff_mem_nhds.2 fun e he => by
    filter_upwards [κ.open_target.mem_nhds he.1,
      (κ.continuousAt_symm he.1).eventually (eventually_countP_eq hc he.2)] with e' h h'
      using ⟨h, h'.1⟩

variable [Nonempty S]

/-- The derivative of a function in the chart at a point is onto if that of the function is. -/
theorem surjective_fderiv_chart {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    {f : X → F} {s : X} (hf : MDifferentiableAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, F) f s)
    (hs : Function.Surjective (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, F) f s)) :
    Function.Surjective (fderiv ℝ (fun e => f ((chartAt (Fin d → ℂ) s).symm e))
      (chartAt (Fin d → ℂ) s s)) := by
  have h1 : DifferentiableAt ℂ (fun e => f ((chartAt (Fin d → ℂ) s).symm e))
      (chartAt (Fin d → ℂ) s s) := by
    have h := hf.differentiableWithinAt_writtenInExtChartAt
    rw [ModelWithCorners.range_eq_univ] at h
    exact differentiableWithinAt_univ.1 h
  rw [hf.mfderiv, ModelWithCorners.range_eq_univ, fderivWithin_univ] at hs
  rw [h1.fderiv_restrictScalars ℝ]
  exact hs

/-- The value of the local polynomial at a point is holomorphic in the tuple. -/
theorem contMDiffAt_localPoly_left (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hc : closedBall c r ⊆ φ.target) {s : SymmetricProductSpace S d}
    (hs : ∀ p ∈ points s, p ∈ φ.source → ‖φ p - c‖ ≠ r) (z : ℂ) :
    ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω (fun t => localPoly φ c r t z) s :=
  ContMDiffAt.comp (g := fun a : SymmetricProductSpace S d × ℂ => localPoly φ c r a.1 a.2) s
    (contMDiffAt_localPoly hφ hc hs z) (contMDiffAt_id.prodMk contMDiffAt_const)

/-- The local polynomial in a chart of the symmetric product is holomorphic. -/
theorem contDiffAt_localPoly_chart (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hc : closedBall c r ⊆ φ.target)
    (hκ : κ ∈ atlas (Fin d → ℂ) (SymmetricProductSpace S d)) {e : Fin d → ℂ} (he : e ∈ κ.target)
    (hs : ∀ p ∈ points (κ.symm e), p ∈ φ.source → ‖φ p - c‖ ≠ r) (z : ℂ) :
    ContDiffAt ℂ ω (fun a : (Fin d → ℂ) × ℂ => localPoly φ c r (κ.symm a.1) a.2) (e, z) := by
  have h1 : ContMDiffAt 𝓘(ℂ, (Fin d → ℂ) × ℂ) 𝓘(ℂ, Fin d → ℂ) ω
      (fun a : (Fin d → ℂ) × ℂ => κ.symm a.1) (e, z) :=
    ContMDiffAt.comp (e, z) ((contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas hκ)).contMDiffAt (κ.open_target.mem_nhds he))
        contDiff_fst.contMDiff.contMDiffAt
  exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp
    (g := fun a : SymmetricProductSpace S d × ℂ => localPoly φ c r a.1 a.2) (e, z)
      (contMDiffAt_localPoly hφ hc hs z) (h1.prodMk contDiff_snd.contMDiff.contMDiffAt))

/-- The local polynomial along a holomorphic curve of tuples. -/
theorem hasFDerivAt_localPoly_curve (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hc : closedBall c r ⊆ φ.target) (hκ : κ ∈ atlas (Fin d → ℂ) (SymmetricProductSpace S d))
    {w : ℂ → SymmetricProductSpace S d} {ζ : ℂ} (hw : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) w ζ)
    (hs : w ζ ∈ κ.source) (hne : ∀ p ∈ points (w ζ), p ∈ φ.source → ‖φ p - c‖ ≠ r) (z : ℂ) :
    HasFDerivAt (fun a : ℂ × ℂ => localPoly φ c r (w a.1) a.2)
      ((fderiv ℂ (fun a : (Fin d → ℂ) × ℂ => localPoly φ c r (κ.symm a.1) a.2) (κ (w ζ), z)).comp
        (((ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight (deriv (fun ζ => κ (w ζ)) ζ)).prod
          (ContinuousLinearMap.snd ℂ ℂ ℂ))) (ζ, z) := by
  have h1 : DifferentiableAt ℂ (fun ζ => κ (w ζ)) ζ := mdifferentiableAt_iff_differentiableAt.1
    ((mdifferentiableAt_atlas (I := 𝓘(ℂ, Fin d → ℂ)) hκ hs).comp ζ hw)
  have h2 := (contDiffAt_localPoly_chart hφ hc hκ (κ.map_source hs)
    (by rwa [κ.left_inv hs]) z).differentiableAt (by simp)
  have h3 := HasFDerivAt.comp (g := fun ζ => κ (w ζ)) (f := Prod.fst) (ζ, z)
    h1.hasDerivAt.hasFDerivAt hasFDerivAt_fst
  have h4 : HasFDerivAt (fun a : ℂ × ℂ => (κ (w a.1), a.2))
      (((ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight (deriv (fun ζ => κ (w ζ)) ζ)).prod
        (ContinuousLinearMap.snd ℂ ℂ ℂ)) (ζ, z) :=
    (h3.congr_fderiv (by ext <;> simp)).prodMk hasFDerivAt_snd
  refine (h2.hasFDerivAt.comp (ζ, z) h4).congr_of_eventuallyEq ?_
  filter_upwards [(hw.continuousAt.comp continuousAt_fst).eventually_mem
    (κ.open_source.mem_nhds hs)] with a ha
  exact congrArg (localPoly φ c r · a.2) (κ.left_inv ha).symm

/-- A point is clean if the local polynomial has large rank there, and at `z` also in each of its
two variables. -/
theorem isCleanPoint_of_rank (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hc : closedBall c r ⊆ φ.target) (hκ : κ ∈ atlas (Fin d → ℂ) (SymmetricProductSpace S d))
    {w : ℂ → SymmetricProductSpace S d} {ζ : ℂ} (hw : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) w ζ)
    (hs : w ζ ∈ κ.source) (hne : ∀ p ∈ points (w ζ), p ∈ φ.source → ‖φ p - c‖ ≠ r) {z p : S}
    (hp : p ∈ φ.source) (hpr : ‖φ p - c‖ < r)
    (h1 : ¬ 1 + finrank ℝ (fderiv ℝ (fun a : ℂ × ℂ =>
      localPoly φ c r (κ.symm (κ (w a.1))) a.2) (ζ, φ p)).range < finrank ℝ ℂ)
    (h2 : p = z → ¬ 1 + finrank ℝ (fderiv ℝ (fun a : ℂ × (Fin 0 → ℝ) =>
      localPoly φ c r (κ.symm (κ (w a.1))) (φ z)) (ζ, 0)).range < finrank ℝ ℂ)
    (h3 : p = z → deriv (localPoly φ c r (w ζ)) (φ z) ≠ 0) : IsCleanPoint z w ζ p := by
  obtain ⟨F, hF⟩ : ∃ F, HasFDerivAt (fun a : ℂ × ℂ => localPoly φ c r (w a.1) a.2) F (ζ, φ p) :=
    ⟨_, hasFDerivAt_localPoly_curve hφ hc hκ hw hs hne (φ p)⟩
  have he : ∀ᶠ a : ℂ in 𝓝 ζ, κ.symm (κ (w a)) = w a :=
    (hw.continuousAt.eventually_mem (κ.open_source.mem_nhds hs)).mono fun a ha => κ.left_inv ha
  refine ⟨φ, hφ, c, r, hc, hp, hpr, hne, F, hF, fun h0 => h1 ?_, ?_⟩
  · have h4 : HasFDerivAt (fun a : ℂ × ℂ => localPoly φ c r (κ.symm (κ (w a.1))) a.2)
        (0 : ℂ × ℂ →L[ℝ] ℂ) (ζ, φ p) := ((hF.restrictScalars ℝ).congr_of_eventuallyEq
      ((continuousAt_fst.eventually he).mono fun a ha =>
        congrArg (localPoly φ c r · a.2) ha)).congr_fderiv (by rw [h0]; rfl)
    rw [h4.fderiv]
    simp
  · rintro rfl
    refine ⟨fun h0 => h2 rfl ?_, fun h0 => h3 rfl ?_⟩
    · have h4 : HasFDerivAt (fun a : ℂ × (Fin 0 → ℝ) => localPoly φ c r (κ.symm (κ (w a.1))) (φ p))
          (0 : ℂ × (Fin 0 → ℝ) →L[ℝ] ℂ) (ζ, 0) := by
        have h5 := (HasFDerivAt.comp (f := fun a : ℂ × (Fin 0 → ℝ) => (a.1, φ p))
          (ζ, (0 : Fin 0 → ℝ)) (hF.restrictScalars ℝ)
          (hasFDerivAt_fst.prodMk (hasFDerivAt_const (φ p) _))).congr_of_eventuallyEq
            ((continuousAt_fst.eventually he).mono fun a ha =>
              congrArg (localPoly φ c r · (φ p)) ha)
        refine h5.congr_fderiv (ContinuousLinearMap.ext fun a => ?_)
        simpa [h0] using map_smul F a.1 (1, 0)
      rw [h4.fderiv]
      simp
    · exact (hF.comp_hasDerivAt (φ p)
        ((hasDerivAt_const (φ p) ζ).prodMk (hasDerivAt_id _))).deriv.trans h0

/-- Clean points are stable. -/
theorem IsCleanPoint.eventually {z p : S} {v : ℂ → SymmetricProductSpace S d} {ζ₀ : ℂ}
    (h : IsCleanPoint z v ζ₀ p) {ι : Type*} {l : Filter ι} {V : ι → ℂ → SymmetricProductSpace S d}
    (hv : ∀ᶠ ζ in 𝓝 ζ₀, ContinuousAt v ζ ∧
      Tendsto (fun a : ι × ℂ => V a.1 a.2) (l ×ˢ 𝓝 ζ) (𝓝 (v ζ)))
    (hv₀ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) v ζ₀)
    (hV : ∀ᶠ a in l ×ˢ 𝓝 ζ₀, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) (V a.1) a.2) {ζ : ι → ℂ}
    (hζ : Tendsto ζ l (𝓝 ζ₀)) {q : ι → S} (hq : Tendsto q l (𝓝 p)) :
    ∀ᶠ a in l, IsCleanPoint z (V a) (ζ a) (q a) := by
  obtain ⟨φ, hφ, c, r, hc, hp, hpr, hne, F, hF, hF0, hFz⟩ := h
  have hs : v ζ₀ ∈ (chartAt (Fin d → ℂ) (v ζ₀)).source := mem_chart_source _ _
  have hκ := chart_mem_atlas (Fin d → ℂ) (v ζ₀)
  generalize chartAt (Fin d → ℂ) (v ζ₀) = κ at hs hκ
  have hζ' : Tendsto (fun a => (a, ζ a)) l (l ×ˢ 𝓝 ζ₀) := tendsto_id.prodMk hζ
  have hVζ : Tendsto (fun a => V a (ζ a)) l (𝓝 (v ζ₀)) := hv.self_of_nhds.2.comp hζ'
  have hd : Tendsto (fun a => deriv (fun ζ => κ (V a ζ)) (ζ a)) l
      (𝓝 (deriv (fun ζ => κ (v ζ)) ζ₀)) := by
    refine Tendsto.comp (tendsto_deriv_of_tendsto (F := fun a ζ => κ (V a ζ))
      (f := fun ζ => κ (v ζ)) ?_ ?_) hζ'
    · filter_upwards [hV, hv.self_of_nhds.2.eventually (κ.open_source.mem_nhds hs)] with a ha ha'
      exact mdifferentiableAt_iff_differentiableAt.1 ((mdifferentiableAt_atlas
        (I := 𝓘(ℂ, Fin d → ℂ)) hκ ha').comp a.2 ha)
    · filter_upwards [hv, hv.self_of_nhds.1.eventually (κ.open_source.mem_nhds hs)] with ζ hζ hζ'
      exact ⟨(κ.continuousAt hζ').comp hζ.1, (κ.continuousAt hζ').tendsto.comp hζ.2⟩
  -- the derivative of the local polynomial
  have hx : Tendsto (fun a => (κ (V a (ζ a)), φ (q a))) l (𝓝 (κ (v ζ₀), φ p)) :=
    ((κ.continuousAt hs).tendsto.comp hVζ).prodMk_nhds ((φ.continuousAt hp).tendsto.comp hq)
  have hf := ((contDiffAt_localPoly_chart hφ hc hκ (κ.map_source hs) (by rwa [κ.left_inv hs])
    (φ p)).fderiv_right (m := 0) (by simp)).continuousAt.tendsto.comp hx
  have happ : Continuous fun b : ((Fin d → ℂ) × ℂ →L[ℂ] ℂ) × ((Fin d → ℂ) × ℂ) => b.1 b.2 :=
    continuous_fst.clm_apply continuous_snd
  let T : ι → ℂ × ℂ →L[ℂ] ℂ := fun a =>
    (fderiv ℂ (fun a : (Fin d → ℂ) × ℂ => localPoly φ c r (κ.symm a.1) a.2)
      (κ (V a (ζ a)), φ (q a))).comp (((ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight
        (deriv (fun ζ => κ (V a ζ)) (ζ a))).prod (ContinuousLinearMap.snd ℂ ℂ ℂ))
  have h1 : Tendsto (fun a => T a (1, 0)) l (𝓝 (F (1, 0))) := by
    rw [hF.unique (hasFDerivAt_localPoly_curve hφ hc hκ hv₀ hs hne (φ p))]
    simpa [T, Function.comp_def] using (happ.tendsto _).comp
      (hf.prodMk_nhds (hd.prodMk_nhds (tendsto_const_nhds (x := (0 : ℂ)))))
  have h2 : Tendsto (fun a => T a (0, 1)) l (𝓝 (F (0, 1))) := by
    rw [hF.unique (hasFDerivAt_localPoly_curve hφ hc hκ hv₀ hs hne (φ p))]
    simpa [T, Function.comp_def] using (happ.tendsto _).comp
      (hf.prodMk_nhds (tendsto_const_nhds (x := ((0 : Fin d → ℂ), (1 : ℂ)))))
  have h3 : ∀ᶠ a in l, T a ≠ 0 := by
    by_cases h : F (1, 0) = 0
    · have h' : F (0, 1) ≠ 0 := fun h' => hF0 (by ext <;> simp [h, h'])
      exact (h2.eventually_ne h').mono fun a ha h => ha (by simp [h])
    · exact (h1.eventually_ne h).mono fun a ha h => ha (by simp [h])
  have h4 : ∀ᶠ a in l, q a = z → T a (1, 0) ≠ 0 ∧ T a (0, 1) ≠ 0 := by
    by_cases hz : p = z
    · exact ((h1.eventually_ne (hFz hz).1).and (h2.eventually_ne (hFz hz).2)).mono fun _ h _ => h
    · exact (hq.eventually_ne hz).mono fun _ h h' => (h h').elim
  filter_upwards [hVζ.eventually (κ.open_source.mem_nhds hs),
    hVζ.eventually (eventually_countP_eq hc hne), hq.eventually (φ.open_source.mem_nhds hp),
    (((φ.continuousAt hp).tendsto.comp hq).sub_const c).norm.eventually_lt_const hpr,
    hζ'.eventually hV, h3, h4] with a ha1 ha2 ha3 ha4 ha5 ha6 ha7
  exact ⟨φ, hφ, c, r, hc, ha3, ha4, ha2.1, T a,
    hasFDerivAt_localPoly_curve hφ hc hκ ha5 ha1 ha2.1 _, ha6, ha7⟩

end FloerAnalysis.GenericCurves
