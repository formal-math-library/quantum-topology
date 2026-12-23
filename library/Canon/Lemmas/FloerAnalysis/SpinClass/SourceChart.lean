/-
Coordinates about a source in which a given trajectory is the positive axis.
-/
import Canon.Lemmas.EulerStructure.BallChange
import Canon.Lemmas.FloerAnalysis.SpinClass.CapTurning
import Canon.Lemmas.FloerAnalysis.SpinClass.GradientFlow

/-!
# Coordinates about a source

Near a standard zero of index zero the flow multiplies the coordinates by exponentials, so
points with positively proportional coordinates are on one trajectory.  The coordinates can be
turned so that a given trajectory is the positive axis of `ℝ × ℂ` and that a trivialisation of
the tangent bundle reads the linear field with positive determinant.

## Main results

* `FloerAnalysis.SpinClass.SourceChart`: the coordinates.
* `FloerAnalysis.SpinClass.exists_sourceChart`: they exist.
* `FloerAnalysis.SpinClass.SourceChart.eq_flow_of_smul`: proportional points.
* `FloerAnalysis.SpinClass.SourceChart.localMap`: the trivialisation in the coordinates.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Function EulerVect PoleDegree ComplexConjugate

noncomputable section

namespace FloerAnalysis

namespace SpinClass

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {w : ∀ q : M, TangentSpace (𝓡 3) q} {Θ : ℝ → M → M}

omit [T2Space M] in
/-- A trivialisation in the coordinates of a chart followed by a linear change. -/
def chartReading (L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ)
    (e : OpenPartialHomeomorph M R3) (ℓ : (ℝ × ℂ) ≃L[ℝ] R3) (Y : ℝ × ℂ) :
    (ℝ × ℂ) →L[ℝ] ℝ × ℂ :=
  LinearMap.toContinuousLinearMap ((L (e.symm (ℓ Y))).comp
    ((show R3 →L[ℝ] TangentSpace (𝓡 3) (e.symm (ℓ Y)) from
      mfderiv (𝓡 3) (𝓡 3) e.symm (ℓ Y)).toLinearMap.comp ℓ.toLinearEquiv.toLinearMap))

/-- The rotation of a spinor has positive determinant. -/
theorem det_spinorRotation {s : ℂ × ℂ} (hs : s ≠ 0) :
    0 < LinearMap.det (spinorRotation s).toLinearMap := by
  have h : LinearMap.det (spinorRotation s).toLinearMap =
      (Complex.normSq s.1 + Complex.normSq s.2) ^ 3 := by
    have e := triple_map (spinorRotation s).toLinearMap (1, 0) (0, 1) (0, Complex.I)
    have e1 : triple ((1, 0) : ℝ × ℂ) (0, 1) (0, Complex.I) = 1 := by simp [triple]
    rw [e1, mul_one] at e
    rw [← e]
    simp [triple, spinorRotation_apply, Complex.normSq_apply, pow_succ]
    ring
  rw [h]
  exact pow_pos (normSq_add_pos hs) 3

/-- A linear chart at a source with a linear change of its coordinates which turns a trajectory
to the positive axis. -/
structure SourceChart (w : ∀ q : M, TangentSpace (𝓡 3) q) (Θ : ℝ → M → M)
    (L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ) (p z : M) where
  /-- The chart. -/
  e : OpenPartialHomeomorph M R3
  /-- The change of coordinates. -/
  ℓ : (ℝ × ℂ) ≃L[ℝ] R3
  /-- The radius. -/
  δ : ℝ
  /-- A time at which the trajectory is in the ball. -/
  t₀ : ℝ
  /-- The chart makes the field linear. -/
  linear : IsLinearIn w e fun _ => 1
  /-- The zero is in the chart. -/
  mem_source : p ∈ e.source
  /-- It is the origin. -/
  map_zero' : e p = 0
  /-- The radius is positive. -/
  δ_pos : 0 < δ
  /-- The ball is in the target. -/
  ball_subset : ball 0 δ ⊆ e.target
  /-- The flow on the ball. -/
  flow_eq : ∀ y ∈ ball (0 : R3) δ, ∀ t ≤ 0, Θ t (e.symm y) = e.symm (Real.exp t • y)
  /-- The trajectory is in the ball. -/
  mem_ball : Θ t₀ z ∈ e.source ∧ e (Θ t₀ z) ∈ ball 0 δ
  /-- It is on the positive axis. -/
  axis : ∃ c : ℝ, 0 < c ∧ ℓ.symm (e (Θ t₀ z)) = c • ((1, 0) : ℝ × ℂ)
  /-- The trivialisation has positive determinant. -/
  det_pos : 0 < LinearMap.det (chartReading L e ℓ 0).toLinearMap

variable {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ} {p z : M}

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The chart of a linear field is differentiable both ways. -/
theorem IsLinearIn.mDifferentiable {e : OpenPartialHomeomorph M R3} {ε : Fin 3 → ℝ}
    (he : IsLinearIn w e ε) : e.MDifferentiable (𝓡 3) (𝓡 3) :=
  ⟨(contMDiffOn_of_mem_maximalAtlas he.1).mdifferentiableOn (by simp),
    (contMDiffOn_symm_of_mem_maximalAtlas he.1).mdifferentiableOn (by simp)⟩

/-- A source chart exists about a standard zero of index zero to which a trajectory tends
backwards. -/
theorem exists_sourceChart [CompactSpace M]
    (hw : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun q => (⟨q, w q⟩ : TangentBundle (𝓡 3) M))
    (hint : ∀ q, IsMIntegralCurve (fun t => Θ t q) w)
    (h0 : ∀ q, Θ 0 q = q) (hLi : ∀ q, Injective (L q))
    {e : OpenPartialHomeomorph M R3} (hlin : IsLinearIn w e fun _ => 1) (hp : p ∈ e.source)
    (hep : e p = 0) (hlim : Tendsto (fun t => Θ t z) atBot (𝓝 p)) (hne : ∀ t, Θ t z ≠ p) :
    Nonempty (SourceChart w Θ L p z) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 e.open_target (e p) (e.map_source hp)
  rw [hep] at hball
  have hflow : ∀ y ∈ ball (0 : R3) δ, ∀ t ≤ 0, Θ t (e.symm y) = e.symm (Real.exp t • y) := by
    intro y hy t ht
    rw [mem_ball_zero_iff] at hy
    obtain ⟨η, hη, hηy⟩ : ∃ η > (0 : ℝ), Real.exp η * ‖y‖ < δ := by
      have hc : Continuous fun η : ℝ => Real.exp η * ‖y‖ := by fun_prop
      obtain ⟨d, hd, hdb⟩ := Metric.eventually_nhds_iff.1
        ((hc.tendsto 0).eventually (gt_mem_nhds (show Real.exp 0 * ‖y‖ < δ by simpa using hy)))
      exact ⟨d / 2, half_pos hd, hdb (by rw [dist_zero_right, Real.norm_of_nonneg (by linarith)]; linarith)⟩
    have hexp : ∀ s, expDiag (fun _ => (1 : ℝ)) s y = Real.exp s • y := fun s => by
      simpa using expDiag_eq_smul (c := 1) (y := y) (fun i => Or.inl rfl) s
    have h := hlin.eq_symm hw (hint (e.symm y)) (u := y) (a := t - 1) (b := η) (t₀ := 0)
      ⟨by linarith, hη⟩ (h0 _) (fun s hs => ?_) t ⟨by linarith, by linarith⟩
    · rwa [sub_zero, hexp] at h
    · rw [sub_zero, hexp]
      refine hball (mem_ball_zero_iff.2 ?_)
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos s).le]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hs.2.le)
        (norm_nonneg y)) hηy
  obtain ⟨t₀, hts, htb⟩ : ∃ t₀, Θ t₀ z ∈ e.source ∧ e (Θ t₀ z) ∈ ball 0 δ := by
    have h1 := hlim.eventually (e.open_source.mem_nhds hp)
    have h2 := ((e.continuousAt hp).tendsto.comp hlim).eventually
      (ball_mem_nhds (e p) hδ)
    rw [hep] at h2
    exact (h1.and h2).exists
  have hu : e (Θ t₀ z) ≠ 0 := fun h => hne t₀ (by
    rw [← e.left_inv hts, h, ← hep, e.left_inv hp])
  -- the trivialisation at the source
  have hdiff := hlin.mDifferentiable
  have h0t : (0 : R3) ∈ e.target := hball (mem_ball_self hδ)
  set A₀ : R3 →ₗ[ℝ] ℝ × ℂ := (L (e.symm 0)).comp
    (show R3 →L[ℝ] TangentSpace (𝓡 3) (e.symm 0) from mfderiv (𝓡 3) (𝓡 3) e.symm 0).toLinearMap
    with hA₀
  have hinj : Injective A₀ :=
    (hLi _).comp (hdiff.symm.mfderiv_injective (by simpa using h0t))
  let A : R3 ≃ₗ[ℝ] ℝ × ℂ := LinearEquiv.ofBijective A₀ ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Module.finrank_prod, Complex.finrank_real_complex])).1 hinj⟩
  have hv : A (e (Θ t₀ z)) ≠ 0 := fun h => hu (A.injective (h.trans (map_zero A).symm))
  obtain ⟨s, -, hs⟩ := exists_hasPoleDegree_lift (f := fun _ : ℂ => A (e (Θ t₀ z)))
    continuousOn_const fun _ _ => hv
  obtain ⟨hsp, hs0⟩ := hs 0 (mem_closedBall_self zero_le_one)
  let S : (ℝ × ℂ) ≃ₗ[ℝ] ℝ × ℂ := LinearEquiv.ofBijective (spinorRotation (s 0)).toLinearMap
    ⟨injective_spinorRotation hs0,
      LinearMap.injective_iff_surjective.1 (injective_spinorRotation hs0)⟩
  set ℓ : (ℝ × ℂ) ≃L[ℝ] R3 := (S.trans A.symm).toContinuousLinearEquiv with hℓ
  have hpos := normSq_add_pos hs0
  have hlpos := len_pos hv
  have hnorth : spinorRotation (s 0) (1, 0) =
      ((Complex.normSq (s 0).1 + Complex.normSq (s 0).2) / len (A (e (Θ t₀ z)))) •
        A (e (Θ t₀ z)) := by
    have h1 := spinorRotation_north hsp
    rw [div_eq_inv_mul, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hlpos.ne', one_smul]
  refine ⟨⟨e, ℓ, δ, t₀, hlin, hp, hep, hδ, hball, hflow, ⟨hts, htb⟩, ?_, ?_⟩⟩
  · refine ⟨len (A (e (Θ t₀ z))) / (Complex.normSq (s 0).1 + Complex.normSq (s 0).2),
      div_pos hlpos hpos, ℓ.injective ?_⟩
    rw [ℓ.apply_symm_apply, map_smul]
    show _ = _ • A.symm (spinorRotation (s 0) (1, 0))
    rw [hnorth, map_smul, smul_smul, A.symm_apply_apply, div_mul_div_comm, mul_comm,
      div_self (mul_ne_zero hpos.ne' hlpos.ne'), one_smul]
  · have e1 : ∀ h, chartReading L e ℓ 0 h = spinorRotation (s 0) h := fun h => by
      show L (e.symm (ℓ 0)) (mfderiv (𝓡 3) (𝓡 3) e.symm (ℓ 0) (ℓ h)) = _
      have key : ∀ y : R3, y = 0 →
          L (e.symm y) (mfderiv (𝓡 3) (𝓡 3) e.symm y (ℓ h)) = spinorRotation (s 0) h := by
        rintro y rfl
        show A₀ (ℓ h) = _
        exact A.apply_symm_apply _
      exact key _ (map_zero ℓ)
    rw [ContinuousLinearMap.ext e1]
    exact det_spinorRotation hs0

namespace SourceChart

variable (C : SourceChart w Θ L p z)

/-- The coordinates. -/
def coord (q : M) : ℝ × ℂ := C.ℓ.symm (C.e q)

/-- The open set of the coordinates. -/
def dom : Set M := C.e.source ∩ C.e ⁻¹' ball 0 C.δ

/-- The trivialisation in the coordinates. -/
def localMap (Y : ℝ × ℂ) : (ℝ × ℂ) →L[ℝ] ℝ × ℂ := chartReading L C.e C.ℓ Y

/-- The ball in the coordinates. -/
def coordBall : Set (ℝ × ℂ) := C.ℓ ⁻¹' ball 0 C.δ

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The set of the coordinates is open. -/
theorem isOpen_dom : IsOpen C.dom := C.e.isOpen_inter_preimage isOpen_ball

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The zero is in it. -/
theorem mem_dom : p ∈ C.dom :=
  ⟨C.mem_source, by rw [mem_preimage, C.map_zero']; exact mem_ball_self C.δ_pos⟩

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The flow backwards multiplies the coordinates. -/
theorem coord_flow {q : M} (hq : q ∈ C.dom) {t : ℝ} (ht : t ≤ 0) :
    Θ t q ∈ C.dom ∧ C.coord (Θ t q) = Real.exp t • C.coord q := by
  have h := C.flow_eq _ hq.2 t ht
  rw [C.e.left_inv hq.1] at h
  have hb : Real.exp t • C.e q ∈ ball (0 : R3) C.δ := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (Real.exp_pos t).le]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ht))
      (mem_ball_zero_iff.1 hq.2)
  rw [h]
  refine ⟨⟨C.e.map_target (C.ball_subset hb), by rw [mem_preimage, C.e.right_inv (C.ball_subset hb)]; exact hb⟩, ?_⟩
  rw [coord, coord, C.e.right_inv (C.ball_subset hb), map_smul]

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- Points of the set with one coordinate are equal. -/
theorem injOn_coord : InjOn C.coord C.dom := fun _ hq _ hq' h =>
  C.e.injOn hq.1 hq'.1 (C.ℓ.symm.injective h)

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- Points with positively proportional coordinates are on one trajectory. -/
theorem eq_flow_of_smul (hadd : ∀ s t q, Θ (s + t) q = Θ s (Θ t q)) (h0 : ∀ q, Θ 0 q = q)
    {q q' : M} (hq : q ∈ C.dom) (hq' : q' ∈ C.dom) {a : ℝ} (ha : 0 < a)
    (h : C.coord q = a • C.coord q') : q = Θ (Real.log a) q' := by
  rcases le_total (Real.log a) 0 with hle | hle
  · obtain ⟨hm, hc⟩ := C.coord_flow hq' hle
    exact C.injOn_coord hq hm (by rw [hc, Real.exp_log ha, h])
  · obtain ⟨hm, hc⟩ := C.coord_flow hq (neg_nonpos.2 hle)
    have e := C.injOn_coord hm hq' (by
      rw [hc, Real.exp_neg, Real.exp_log ha, h, smul_smul, inv_mul_cancel₀ ha.ne', one_smul])
    rw [← e, ← hadd, add_neg_cancel, h0]

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The trajectory is on the positive axis. -/
theorem coord_trajectory (hadd : ∀ s t q, Θ (s + t) q = Θ s (Θ t q)) {t : ℝ}
    (ht : Θ t z ∈ C.dom) : ∃ c : ℝ, 0 < c ∧ C.coord (Θ t z) = c • ((1, 0) : ℝ × ℂ) := by
  obtain ⟨c, hc, he⟩ := C.axis
  have hm : Θ C.t₀ z ∈ C.dom := C.mem_ball
  rcases le_total t C.t₀ with hle | hle
  · refine ⟨Real.exp (t - C.t₀) * c, mul_pos (Real.exp_pos _) hc, ?_⟩
    rw [show Θ t z = Θ (t - C.t₀) (Θ C.t₀ z) by rw [← hadd, sub_add_cancel],
      (C.coord_flow hm (sub_nonpos.2 hle)).2]
    show _ • C.ℓ.symm (C.e (Θ C.t₀ z)) = _
    rw [he, smul_smul]
  · refine ⟨(Real.exp (C.t₀ - t))⁻¹ * c, mul_pos (inv_pos.2 (Real.exp_pos _)) hc, ?_⟩
    have h := (C.coord_flow ht (sub_nonpos.2 hle)).2
    rw [← hadd, sub_add_cancel] at h
    rw [mul_smul, ← he]
    show _ = _ • C.coord (Θ C.t₀ z)
    rw [h, smul_smul, inv_mul_cancel₀ (Real.exp_pos _).ne', one_smul]

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- A point with coordinates on the positive axis is on the trajectory. -/
theorem exists_eq_of_axis (hadd : ∀ s t q, Θ (s + t) q = Θ s (Θ t q)) (h0 : ∀ q, Θ 0 q = q)
    {q : M} (hq : q ∈ C.dom) {a : ℝ} (ha : 0 < a) (h : C.coord q = a • ((1, 0) : ℝ × ℂ)) :
    ∃ t, q = Θ t z := by
  obtain ⟨c, hc, he⟩ := C.axis
  refine ⟨Real.log (a / c) + C.t₀, ?_⟩
  rw [hadd]
  refine C.eq_flow_of_smul hadd h0 hq C.mem_ball (div_pos ha hc) ?_
  show _ = _ • C.ℓ.symm (C.e (Θ C.t₀ z))
  rw [h, he, smul_smul, div_mul_cancel₀ _ hc.ne']

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The vectors at a point, read in the trivialisation, come from the coordinates. -/
theorem apply_eq {q : M} (hq : q ∈ C.e.source) (v : TangentSpace (𝓡 3) q) :
    L q v = C.localMap (C.coord q) (C.ℓ.symm (show R3 from mfderiv (𝓡 3) (𝓡 3) C.e q v)) := by
  show _ = L (C.e.symm (C.ℓ (C.ℓ.symm (C.e q))))
    (mfderiv (𝓡 3) (𝓡 3) C.e.symm (C.ℓ (C.ℓ.symm (C.e q)))
      (C.ℓ (C.ℓ.symm (show R3 from mfderiv (𝓡 3) (𝓡 3) C.e q v))))
  have key : ∀ y : R3, y = C.e q → ∀ u : R3,
      (show R3 from mfderiv (𝓡 3) (𝓡 3) C.e q v) = u →
      L q v = L (C.e.symm y) (mfderiv (𝓡 3) (𝓡 3) C.e.symm y u) := by
    rintro y rfl u rfl
    have h1 : mfderiv (𝓡 3) (𝓡 3) C.e.symm (C.e q) (mfderiv (𝓡 3) (𝓡 3) C.e q v) = v :=
      congrArg (fun A => A v) (C.linear.mDifferentiable.symm_comp_deriv hq)
    have key2 : ∀ q' : M, q' = q → ∀ v' : R3, v' = (show R3 from v) → L q v = L q' v' := by
      rintro q' rfl v' rfl
      rfl
    exact key2 _ (C.e.left_inv hq) _ h1
  exact key _ (C.ℓ.apply_symm_apply _) _ (C.ℓ.apply_symm_apply _).symm

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The field in the trivialisation is the linear field in the coordinates. -/
theorem apply_field {q : M} (hq : q ∈ C.e.source) :
    L q (w q) = C.localMap (C.coord q) (C.coord q) := by
  rw [C.apply_eq hq (w q)]
  congr 1
  show C.ℓ.symm _ = C.ℓ.symm (C.e q)
  congr 1
  exact (C.linear.2 q hq).trans (by ext i; simp)

omit [T2Space M] in
/-- The trivialisation in the coordinates is continuous and injective, of positive
determinant. -/
theorem localMap_spec (hLi : ∀ q, Injective (L q))
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) :
    ContinuousOn C.localMap C.coordBall ∧ (∀ Y ∈ C.coordBall, Injective (C.localMap Y)) ∧
      ∀ Y ∈ C.coordBall, 0 < LinearMap.det (C.localMap Y).toLinearMap := by
  have hT : MapsTo C.ℓ C.coordBall C.e.target := fun Y hY => C.ball_subset hY
  have hd := C.linear.mDifferentiable
  have hc : ContinuousOn C.localMap C.coordBall := by
    refine continuousOn_clm_apply.2 fun h => ?_
    have he := IsManifold.maximalAtlas_subset_of_le (show (1 : ℕ∞ω) ≤ ∞ by decide) C.linear.1
    have h1 : ContinuousOn (tangentMap (𝓡 3) (𝓡 3) C.e.symm)
        (Bundle.TotalSpace.proj ⁻¹' C.e.target) :=
      ((contMDiffOn_symm_of_mem_maximalAtlas he).continuousOn_tangentMapWithin le_rfl
        C.e.open_target.uniqueMDiffOn).congr fun a ha =>
          (tangentMapWithin_eq_tangentMap (C.e.open_target.uniqueMDiffWithinAt ha)
            (mdifferentiableAt_symm_of_mem_maximalAtlas he ha)).symm
    have h2 : Continuous fun Y : ℝ × ℂ =>
        ((tangentBundleModelSpaceHomeomorph (𝓡 3)).symm (C.ℓ Y, C.ℓ h) :
          TangentBundle (𝓡 3) R3) :=
      (tangentBundleModelSpaceHomeomorph (𝓡 3)).symm.continuous.comp
        (C.ℓ.continuous.prodMk continuous_const)
    exact hLc.comp_continuousOn (h1.comp h2.continuousOn hT)
  have hi : ∀ Y ∈ C.coordBall, Injective (C.localMap Y) := fun Y hY a b hab =>
    C.ℓ.injective (hd.symm.mfderiv_injective (hT hY) (hLi _ hab))
  refine ⟨hc, hi, fun Y hY => ?_⟩
  have h0 : (0 : ℝ × ℂ) ∈ C.coordBall := by
    rw [coordBall, mem_preimage, map_zero]
    exact mem_ball_self C.δ_pos
  have hpre : IsPreconnected C.coordBall :=
    ((convex_ball 0 C.δ).linear_preimage C.ℓ.toLinearEquiv.toLinearMap).isPreconnected
  have hdet : ContinuousOn (fun Y => LinearMap.det (C.localMap Y).toLinearMap) C.coordBall :=
    ContinuousLinearMap.continuous_det.comp_continuousOn hc
  by_contra hle
  obtain ⟨Y', hY', hY0⟩ :=
    hpre.intermediate_value hY h0 hdet ⟨not_lt.1 hle, C.det_pos.le⟩
  refine (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective (C.localMap Y').toLinearMap
    ⟨hi Y' hY', LinearMap.injective_iff_surjective.1 (hi Y' hY')⟩)).ne_zero ?_
  exact hY0

end SourceChart

end SpinClass

end FloerAnalysis
