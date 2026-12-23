import Canon.Lemmas.DiscEmbedding.NormalThickening
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The boundary of a normal thickening

Read in a chart, a normal thickening of an immersed disc is strictly differentiable within the
product of the disc and the plane. Over the circle it maps onto neighbourhoods in the boundary of
the manifold, and it is injective on a closed tube about the boundary curve.
-/

open Set Metric Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

/-- The unit circle. -/
abbrev unitCircle : Set Plane := sphere 0 1

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] {f : Plane → M} {F : Plane × Plane → M}

/-- A normal thickening over the model of the product space. -/
theorem contMDiffOn_of_isNormalThickening (hF : Manifold.IsNormalThickening f F) :
    ContMDiffOn 𝓘(ℝ, Plane × Plane) (𝓡∂ 4) ∞ F (unitDisc ×ˢ univ) := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact hF.contMDiffOn

/-- A disc with a normal thickening is differentiable inside. -/
theorem mdifferentiableAt_of_isNormalThickening (hF : Manifold.IsNormalThickening f F) {w : Plane}
    (hw : w ∈ ball (0 : Plane) 1) : MDifferentiableAt (𝓡 2) (𝓡∂ 4) f w := by
  have h : ContMDiffOn (𝓡 2) (𝓡∂ 4) ∞ (F ∘ fun v => (v, (0 : Plane))) unitDisc :=
    hF.contMDiffOn.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
      fun v hv => ⟨hv, mem_univ _⟩
  exact ((h.congr fun v hv => (hF.apply_zero v hv).symm).contMDiffAt
    (mem_of_superset (isOpen_ball.mem_nhds hw) ball_subset_closedBall)).mdifferentiableAt (by simp)

/-- The differential of a normal thickening over the model of the product space is bijective. -/
theorem bijective_of_isNormalThickening (hF : Manifold.IsNormalThickening f F) {p : Plane × Plane}
    (hp : p ∈ unitDisc ×ˢ (univ : Set Plane)) :
    Bijective (mfderivWithin 𝓘(ℝ, Plane × Plane) (𝓡∂ 4) F (unitDisc ×ˢ univ) p) := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact hF.bijective_mfderivWithin p.1 hp.1 p.2

/-- The differential in a chart is the manifold differential followed by that of the chart. -/
theorem fderivWithin_extChartAt_eq {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {G : Z → M} {s : Set Z} {p : Z} {y : M}
    (hG : ContMDiffOn 𝓘(ℝ, Z) (𝓡∂ 4) ∞ G s) (hs : UniqueDiffOn ℝ s) (hp : p ∈ s)
    (hy : G p ∈ (extChartAt (𝓡∂ 4) y).source) (v : Z) :
    fderivWithin ℝ (fun q => extChartAt (𝓡∂ 4) y (G q)) s p v =
      mfderiv (𝓡∂ 4) 𝓘(ℝ, FourSpace) (extChartAt (𝓡∂ 4) y) (G p)
        (mfderivWithin 𝓘(ℝ, Z) (𝓡∂ 4) G s p v) := by
  have h := mfderiv_comp_mfderivWithin p
    (mdifferentiableAt_extChartAt (I := 𝓡∂ 4) (by rwa [extChartAt_source] at hy))
    ((hG p hp).mdifferentiableWithinAt (by simp))
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (hs p hp))
  rw [mfderivWithin_eq_fderivWithin] at h
  exact congrArg (fun T => T v) h

/-- In a chart the differential of a normal thickening is bijective. -/
theorem bijective_fderivWithin_chart (hF : Manifold.IsNormalThickening f F) {p : Plane × Plane}
    {y : M}
    (hp : p ∈ unitDisc ×ˢ (univ : Set Plane)) (hy : F p ∈ (extChartAt (𝓡∂ 4) y).source) :
    Bijective (fderivWithin ℝ (fun q => extChartAt (𝓡∂ 4) y (F q)) (unitDisc ×ˢ univ) p) := by
  obtain ⟨Φ, hΦ⟩ := exists_fderivWithin_extChartAt (contMDiffOn_of_isNormalThickening hF)
    uniqueDiffOn_disc_prod hp hy
  rw [funext hΦ]
  exact Φ.bijective.comp (bijective_of_isNormalThickening hF hp)

/-- A normal thickening is strictly differentiable within its domain in each chart. -/
theorem exists_norm_chart_sub_le (hF : Manifold.IsNormalThickening f F) {p : Plane × Plane} {y : M}
    (hp : p ∈ unitDisc ×ˢ (univ : Set Plane)) (hy : F p ∈ (extChartAt (𝓡∂ 4) y).source) {η : ℝ}
    (hη : 0 < η) :
    ∃ r > 0, ∀ z ∈ unitDisc ×ˢ univ ∩ ball p r, F z ∈ (extChartAt (𝓡∂ 4) y).source ∧
      ∀ w ∈ unitDisc ×ˢ univ ∩ ball p r,
        ‖extChartAt (𝓡∂ 4) y (F z) - extChartAt (𝓡∂ 4) y (F w) -
          fderivWithin ℝ (fun q => extChartAt (𝓡∂ 4) y (F q)) (unitDisc ×ˢ univ) p (z - w)‖ ≤
          η * ‖z - w‖ := by
  have hG := contMDiffOn_of_isNormalThickening hF
  have hu := uniqueDiffOn_disc_prod (T := Plane)
  set κ := fun q => extChartAt (𝓡∂ 4) y (F q) with hκ
  obtain ⟨-, hdκ⟩ := contDiffWithinAt_fderivWithin_extChartAt hG hu hp hy
  have h1 : ∀ᶠ q in 𝓝[unitDisc ×ˢ univ] p, F q ∈ (extChartAt (𝓡∂ 4) y).source ∧
      ‖fderivWithin ℝ κ (unitDisc ×ˢ univ) q - fderivWithin ℝ κ (unitDisc ×ˢ univ) p‖ ≤ η := by
    refine Eventually.and ((hG.continuousOn p hp).preimage_mem_nhdsWithin
      ((isOpen_extChartAt_source y).mem_nhds hy)) ?_
    filter_upwards [hdκ.continuousWithinAt.preimage_mem_nhdsWithin (closedBall_mem_nhds _ hη)]
      with q hq
    rw [mem_preimage, mem_closedBall, dist_eq_norm] at hq
    exact hq
  obtain ⟨r, hr, hball⟩ := mem_nhdsWithin_iff.1 h1
  refine ⟨r, hr, fun z hz => ⟨(hball ⟨hz.2, hz.1⟩).1, fun w hw => ?_⟩⟩
  refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := κ)
    (f' := fderivWithin ℝ κ (unitDisc ×ˢ univ)) (fun q hq => ?_)
      (fun q hq => (hball ⟨hq.2, hq.1⟩).2)
    (((convex_closedBall 0 1).prod convex_univ).inter (convex_ball p r)) hw hz
  exact ((contDiffWithinAt_fderivWithin_extChartAt hG hu hq.1
    (hball ⟨hq.2, hq.1⟩).1).1.differentiableWithinAt (by simp)).hasFDerivWithinAt.mono
      inter_subset_left

/-- A normal thickening is injective near each point. -/
theorem exists_injOn_nhdsWithin (hF : Manifold.IsNormalThickening f F) {p : Plane × Plane}
    (hp : p ∈ unitDisc ×ˢ (univ : Set Plane)) : ∃ r > 0, InjOn F (unitDisc ×ˢ univ ∩ ball p r) := by
  set y := F p
  have hy := mem_extChartAt_source (I := 𝓡∂ 4) y
  set Λ := fderivWithin ℝ (fun q => extChartAt (𝓡∂ 4) y (F q)) (unitDisc ×ˢ univ) p with hΛ
  set e : (Plane × Plane) ≃L[ℝ] FourSpace :=
      (LinearEquiv.ofBijective (Λ : Plane × Plane →ₗ[ℝ] FourSpace)
    (bijective_fderivWithin_chart hF hp hy)).toContinuousLinearEquiv
  set c := ‖(e.symm : FourSpace →L[ℝ] Plane × Plane)‖ + 1
  have hc : c ≠ 0 := by positivity
  obtain ⟨r, hr, h⟩ := exists_norm_chart_sub_le hF hp hy (η := 1 / (2 * c)) (by positivity)
  refine ⟨r, hr, fun z hz w hw hzw => ?_⟩
  have h1 := (h z hz).2 w hw
  rw [hzw, sub_self, zero_sub, norm_neg] at h1
  have h2 : ‖z - w‖ ≤ c * (1 / (2 * c) * ‖z - w‖) :=
    calc ‖z - w‖ = ‖(e.symm : FourSpace →L[ℝ] Plane × Plane) (Λ (z - w))‖ := by
          rw [show Λ (z - w) = e (z - w) from rfl]; simp
      _ ≤ ‖(e.symm : FourSpace →L[ℝ] Plane × Plane)‖ * ‖Λ (z - w)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ c * (1 / (2 * c) * ‖z - w‖) :=
        mul_le_mul (by linarith) h1 (norm_nonneg _) (by positivity)
  have h3 : ‖z - w‖ ≤ 0 := by
    rw [← mul_assoc, show c * (1 / (2 * c)) = 1 / 2 by field_simp] at h2
    linarith
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h3)

/-- The circle times the plane, mapped into the manifold by a thickening. -/
def boundaryTube (F : Plane × Plane → M) (p : unitCircle × Plane) : M := F (p.1, p.2)

/-- The boundary tube is continuous. -/
theorem continuous_boundaryTube (hF : Manifold.IsNormalThickening f F) :
    Continuous (boundaryTube F) := by
  refine hF.contMDiffOn.continuousOn.comp_continuous ?_
    fun p => ⟨sphere_subset_closedBall p.1.2, mem_univ _⟩
  fun_prop

/-- The boundary tube lies in the boundary. -/
theorem boundaryTube_mem_boundary (hF : Manifold.IsNormalThickening f F) (p : unitCircle × Plane) :
    boundaryTube F p ∈ (𝓡∂ 4).boundary M :=
  (hF.mem_boundary_iff _ (sphere_subset_closedBall p.1.2) _).2 p.1.2

/-- The core of the boundary tube is the boundary curve. -/
theorem boundaryTube_zero (hF : Manifold.IsNormalThickening f F) (s : unitCircle) :
    boundaryTube F (s, 0) = f s :=
  hF.apply_zero _ (sphere_subset_closedBall s.2)

/-- The boundary tube maps neighbourhoods onto neighbourhoods in the boundary. -/
theorem image_boundaryTube_mem_nhdsWithin (hF : Manifold.IsNormalThickening f F)
    (p : unitCircle × Plane)
    {A : Set (unitCircle × Plane)} (hA : A ∈ 𝓝 p) :
    boundaryTube F '' A ∈ 𝓝[(𝓡∂ 4).boundary M] boundaryTube F p := by
  classical
  obtain ⟨s, u⟩ := p
  set a := (s : Plane) 0 with ha
  set b := (s : Plane) 1 with hb
  have hab : a ^ 2 + b ^ 2 = 1 := by
    have h : ‖(s : Plane)‖ = 1 := mem_sphere_zero_iff_norm.1 s.2
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
    simpa [Fin.sum_univ_two] using h
  -- the circle through `s`, parametrised by the angle
  set γ : ℝ → Plane := fun θ =>
    Real.cos θ • (s : Plane) + Real.sin θ • (!₂[-b, a] : Plane) with hγ
  have hγmem : ∀ θ, γ θ ∈ unitCircle := fun θ => by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two]
    simp [hγ, ← ha, ← hb]
    nlinarith [Real.cos_sq_add_sin_sq θ, hab]
  have hγ0 : γ 0 = s := by simp [hγ]
  have hγd : HasDerivAt γ !₂[-b, a] 0 := by
    simpa using ((Real.hasDerivAt_cos 0).smul_const (s : Plane)).fun_add
      ((Real.hasDerivAt_sin 0).smul_const !₂[-b, a])
  have hG := contMDiffOn_of_isNormalThickening hF
  set y := boundaryTube F (s, u) with hy
  set φ := extChartAt (𝓡∂ 4) y with hφ
  have hys : y ∈ φ.source := mem_extChartAt_source y
  set ι : ℝ × Plane → Plane × Plane := fun q => (γ q.1, q.2) with hι
  have hγs : ContDiff ℝ ∞ γ :=
    (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)
  have hιs : ContDiff ℝ ∞ ι := (hγs.comp contDiff_fst).prodMk contDiff_snd
  have hιS : ∀ q, ι q ∈ unitDisc ×ˢ (univ : Set Plane) := fun q =>
    ⟨sphere_subset_closedBall (hγmem _), mem_univ _⟩
  have hι0 : ι (0, u) = ((s : Plane), u) := by simp [hι, hγ0]
  set k : ℝ × Plane → FourSpace := fun q => φ (F (ι q)) with hk
  have hcont : Continuous fun q => F (ι q) :=
    hG.continuousOn.comp_continuous hιs.continuous hιS
  have hnear : ∀ᶠ q in 𝓝 (0, u), F (ι q) ∈ φ.source :=
    hcont.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source y).mem_nhds (by rw [hι0]; exact hys))
  have hy' : F (ι (0, u)) ∈ φ.source := hnear.self_of_nhds
  have hks : ContDiffAt ℝ ∞ k (0, u) :=
    contDiffWithinAt_univ.1 ((contDiffWithinAt_fderivWithin_extChartAt hG uniqueDiffOn_disc_prod
      (hιS _) hy').1.comp (0, u) hιs.contDiffAt.contDiffWithinAt fun q _ => hιS q)
  set Λ := fderivWithin ℝ (fun q => φ (F q)) (unitDisc ×ˢ univ) (ι (0, u))
  have hΛ : Bijective Λ := bijective_fderivWithin_chart hF (hιS _) hy'
  set J : ℝ × Plane →L[ℝ] Plane × Plane :=
    (ContinuousLinearMap.toSpanSingleton ℝ (!₂[-b, a] : Plane)).prodMap
      (ContinuousLinearMap.id ℝ Plane) with hJ
  have hJd : HasFDerivAt ι J (0, u) :=
    (hγd.hasFDerivAt.prodMap (p := ((0 : ℝ), u)) (hasFDerivAt_id u))
  have hkd : HasFDerivAt k (Λ.comp J) (0, u) :=
    hasFDerivWithinAt_univ.1 (((contDiffWithinAt_fderivWithin_extChartAt hG uniqueDiffOn_disc_prod
      (hιS _) hy').1.differentiableWithinAt (by simp)).hasFDerivWithinAt.comp (0, u)
        hJd.hasFDerivWithinAt fun q _ => hιS q)
  -- the coordinate cutting out the boundary vanishes on the tube
  have hk0 : ∀ᶠ q in 𝓝 (0, u), k q 0 = 0 := hnear.mono fun q hq =>
    (mem_boundary_iff_extChartAt_eq_zero hq).1
      (boundaryTube_mem_boundary hF (⟨γ q.1, hγmem _⟩, q.2))
  have hΛ0 : ∀ z, Λ (J z) 0 = 0 := fun z => by
    have h : HasFDerivAt (fun q => k q 0) ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).comp
        (Λ.comp J)) (0, u) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.comp _ hkd
    exact congrArg (fun T : ℝ × Plane →L[ℝ] ℝ => T z)
      (h.unique ((hasFDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq hk0))
  set π : FourSpace →L[ℝ] EuclideanSpace ℝ (Fin 3) := LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 fun i => z i.succ
      map_add' := fun z w => by ext i; simp
      map_smul' := fun c z => by ext i; simp } with hπ
  have hπinj : ∀ z w : FourSpace, z 0 = w 0 → π z = π w → z = w := fun z w h0 h => by
    ext i
    refine Fin.cases h0 (fun j => ?_) i
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v j) h
  have hg : HasStrictFDerivAt (fun q => π (k q)) (π.comp (Λ.comp J)) (0, u) :=
    (π.contDiff.contDiffAt.comp (0, u) hks).hasStrictFDerivAt'
      (π.hasFDerivAt.comp (0, u) hkd) (by simp)
  have hJinj : Injective J := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨t, v⟩ htv
    rw [hJ, ContinuousLinearMap.coe_prodMap', Prod.map_apply, Prod.ext_iff] at htv
    obtain ⟨h1, h2⟩ := htv
    simp only [ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.id_apply,
      Prod.fst_zero, Prod.snd_zero, smul_eq_zero] at h1 h2
    rcases h1 with h1 | h1
    · rw [h1, h2]; rfl
    · have e1 : -b = 0 := congrArg (fun w : Plane => w 0) h1
      have e2 : a = 0 := congrArg (fun w : Plane => w 1) h1
      exact absurd hab (by rw [e2, neg_eq_zero.1 e1]; norm_num)
  have hsurj : LinearMap.range ((π.comp (Λ.comp J)) : ℝ × Plane →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      = ⊤ := by
    refine LinearMap.range_eq_top.2 ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp)).1 fun z w hzw => hJinj (hΛ.1 (hπinj _ _ ?_ hzw)))
    rw [hΛ0 z, hΛ0 w]
  -- every nearby boundary point is reached
  have hA' : {q : ℝ × Plane | ((⟨γ q.1, hγmem _⟩, q.2) : unitCircle × Plane) ∈ A ∧ F (ι q) ∈
      φ.source ∧
      k q 0 = 0} ∈ 𝓝 (0, u) := by
    refine inter_mem ?_ (hnear.and hk0)
    refine ((Continuous.subtype_mk (hιs.continuous.fst) fun q => hγmem q.1).prodMk
      continuous_snd).continuousAt.preimage_mem_nhds ?_
    convert hA using 3
    exact Subtype.ext hγ0
  have himg := hg.map_nhds_eq_of_surj hsurj ▸ image_mem_map (m := fun q => π (k q)) hA'
  have hk00 : k (0, u) = φ y := by simp [hk, hι0, hy, boundaryTube]
  have hφc : ContinuousAt (fun z => π (φ z)) y :=
    π.continuous.continuousAt.comp (continuousAt_extChartAt y)
  rw [hk00] at himg
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hφc.preimage_mem_nhds himg),
    mem_nhdsWithin_of_mem_nhds ((isOpen_extChartAt_source y).mem_nhds hys),
    self_mem_nhdsWithin] with z hz hzs hzb
  obtain ⟨q, ⟨hqA, hqs, hq0⟩, hq⟩ := hz
  refine ⟨_, hqA, ?_⟩
  refine φ.injOn hqs hzs (hπinj _ _ ?_ hq)
  rw [(mem_boundary_iff_extChartAt_eq_zero hzs).1 hzb, ← hq0]

/-- A thickening is injective on a closed tube about the boundary curve. -/
theorem exists_injOn_boundaryTube [T2Space M] (hf : InjOn f unitCircle)
    (hF : Manifold.IsNormalThickening f F) :
    ∃ ε > 0, InjOn (boundaryTube F) (univ ×ˢ closedBall (0 : Plane) ε) := by
  have hcore : InjOn (boundaryTube F) ((univ : Set unitCircle) ×ˢ ({0} : Set Plane)) := by
    rintro ⟨s, u⟩ ⟨-, rfl : u = 0⟩ ⟨s', u'⟩ ⟨-, rfl : u' = 0⟩ h
    rw [boundaryTube_zero hF, boundaryTube_zero hF] at h
    rw [Subtype.ext (hf s.2 s'.2 h)]
  have hloc : ∀ x ∈ (univ : Set unitCircle) ×ˢ ({0} : Set Plane), ∃ u ∈ 𝓝 x,
      InjOn (boundaryTube F) u := by
    rintro ⟨s, u⟩ -
    obtain ⟨r, hr, hinj⟩ := exists_injOn_nhdsWithin hF (p := ((s : Plane), u))
      ⟨sphere_subset_closedBall s.2, mem_univ _⟩
    refine ⟨ball (s, u) r, ball_mem_nhds _ hr, fun p hp q hq hpq => ?_⟩
    have hm : ∀ p ∈ ball (s, u) r, (((p.1 : Plane), p.2) : Plane × Plane) ∈
        unitDisc ×ˢ (univ : Set Plane) ∩ ball ((s : Plane), u) r := fun p hp => by
      refine ⟨⟨sphere_subset_closedBall p.1.2, mem_univ _⟩, ?_⟩
      rw [mem_ball, Prod.dist_eq] at hp ⊢
      exact hp
    have h : ((p.1 : Plane), p.2) = ((q.1 : Plane), q.2) := hinj (hm p hp) (hm q hq) hpq
    rw [Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) h.2
  obtain ⟨t, ht, hinj⟩ := hcore.exists_mem_nhdsSet (isCompact_univ.prod isCompact_singleton)
    (fun p _ => (continuous_boundaryTube hF).continuousAt) hloc
  obtain ⟨V, hV, hsV, hVt⟩ := mem_nhdsSet_iff_exists.1 ht
  obtain ⟨U, W, -, hW, hU, hW0, hUW⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hV hsV
  obtain ⟨ε, hε, hεW⟩ := nhds_basis_closedBall.mem_iff.1 (hW.mem_nhds (hW0 rfl))
  exact ⟨ε, hε, hinj.mono ((prod_mono hU hεW).trans (hUW.trans hVt))⟩

end DiscEmbedding
