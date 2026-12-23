/-
Smooth holomorphic patches of surfaces with complex tangent planes.
-/
import Canon.Lemmas.BareCurves.Patches
import Canon.Lemmas.StatementNotions.OpenModuli.Automorphisms.ComplexCharts

/-!
# Smooth patches of surfaces

A surface in an almost complex manifold whose tangent planes are complex lines has isothermal
coordinates near its interior points.  So it is covered by smooth holomorphic patches, if its
boundary points have such patches.

## Main results

* `BareCurves.exists_planeChart_of_immersion`: isothermal coordinates on an immersed surface.
* `BareCurves.IsCurveOn.exists_isPatch_of_mem`: the patches.
* `BareCurves.exists_contMDiffAt_leftInverse`: the inverse of a patch is smooth.
-/

open EuclideanHalfSpace Filter Manifold Metric Set SkeinCount SingularInstanton Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- The inverse of a smooth parametrisation is smooth where this is immersed. -/
theorem exists_contMDiffAt_leftInverse {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {κ : ℂ → S} {V : Set ℂ}
    (hV : UniqueDiffOn ℝ V) (ho : IsOpenEmbedding fun ζ : V => κ ζ)
    (hκ : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ κ V) {a : ℂ} (ha : a ∈ V)
    (hi : Function.Injective (mfderivWithin 𝓘(ℝ, ℂ) (𝓡∂ 2) κ V a)) :
    ∃ q : S → ℂ, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ q (κ a) ∧ ∀ ζ ∈ V, q (κ ζ) = ζ := by
  have hinj : InjOn κ V := injOn_iff_injective.2 ho.injective
  set q : S → ℂ := Function.invFunOn κ V
  have hq : ∀ ζ ∈ V, q (κ ζ) = ζ := hinj.leftInvOn_invFunOn
  refine ⟨q, ?_, hq⟩
  -- relatively open sets have open images
  have himg {U : Set ℂ} (hU : IsOpen U) : IsOpen (κ '' (V ∩ U)) := by
    have h1 := ho.isOpenMap _ (hU.preimage continuous_subtype_val)
    convert! h1 using 1
    ext x
    constructor
    · rintro ⟨ζ, ⟨h2, h3⟩, rfl⟩
      exact ⟨⟨ζ, h2⟩, h3, rfl⟩
    · rintro ⟨⟨ζ, h2⟩, h3, rfl⟩
      exact ⟨ζ, ⟨h2, h3⟩, rfl⟩
  have hqc : ContinuousOn q (κ '' V) := by
    have h1 : IsOpen (κ '' V) := by simpa using himg isOpen_univ
    refine (continuousOn_open_iff h1).2 fun U hU => ?_
    convert! himg hU using 1
    ext x
    constructor
    · rintro ⟨⟨ζ, h2, rfl⟩, h3⟩
      exact ⟨ζ, ⟨h2, by rwa [mem_preimage, hq ζ h2] at h3⟩, rfl⟩
    · rintro ⟨ζ, ⟨h2, h3⟩, rfl⟩
      exact ⟨⟨ζ, h2, rfl⟩, by rwa [mem_preimage, hq ζ h2]⟩
  set c := extChartAt (𝓡∂ 2) (κ a)
  let G : ℂ → EuclideanSpace ℝ (Fin 2) := c ∘ κ
  obtain ⟨W₁, hW₁, h1⟩ := continuousOn_iff'.1 hκ.continuousOn _
    (isOpen_extChartAt_source (I := 𝓡∂ 2) (κ a))
  have haW₁ : a ∈ V ∩ W₁ := by
    have h2 : a ∈ κ ⁻¹' c.source ∩ V := ⟨mem_extChartAt_source (κ a), ha⟩
    rw [h1] at h2
    exact h2.symm
  have hmem {ζ : ℂ} (hζ : ζ ∈ V ∩ W₁) : κ ζ ∈ c.source := by
    have h2 : ζ ∈ W₁ ∩ V := hζ.symm
    rw [← h1] at h2
    exact h2.1
  have hG : ContDiffOn ℝ ∞ G (V ∩ W₁) :=
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_extChartAt.comp (hκ.mono inter_subset_left)
      fun ζ hζ => (extChartAt_source (𝓡∂ 2) (κ a)).subset (hmem hζ))
  have hV₁ : UniqueDiffOn ℝ (V ∩ W₁) := hV.inter hW₁
  -- the parametrisation is immersed near the point
  obtain ⟨W₂, hW₂, h2⟩ := continuousOn_iff'.1 (hG.continuousOn_fderivWithin hV₁ (by simp)) _
    (ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := ℂ) (F := EuclideanSpace ℝ (Fin 2)))
  have haW₂ : a ∈ W₂ := by
    let D : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderivWithin 𝓘(ℝ, ℂ) (𝓡∂ 2) κ V a
    have h3 : HasFDerivWithinAt G D V a := by
      have h := ((hκ a ha).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt.2
      exact h.mono fun ζ hζ => ⟨hζ, mem_range_self ζ⟩
    have h4 := (h3.mono (inter_subset_left (t := W₁))).fderivWithin (hV₁ a haW₁)
    have h5 : a ∈ fderivWithin ℝ G (V ∩ W₁) ⁻¹'
        range ((↑) : (ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) → _) ∩ (V ∩ W₁) := by
      refine ⟨?_, haW₁⟩
      let L : ℂ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
        D.toLinearMap.linearEquivOfInjective hi (by simp)
      exact ⟨L.toContinuousLinearEquiv,
        (ContinuousLinearMap.ext fun v => rfl : _ = D).trans h4.symm⟩
    rw [h2] at h5
    exact h5.1
  set V₂ : Set ℂ := V ∩ W₁ ∩ W₂
  have hV₂ : UniqueDiffOn ℝ V₂ := hV₁.inter hW₂
  have hinv : ∀ ζ ∈ V₂, (fderivWithin ℝ G V₂ ζ).IsInvertible := fun ζ hζ => by
    rw [fderivWithin_inter (hW₂.mem_nhds hζ.2)]
    have h3 : ζ ∈ W₂ ∩ (V ∩ W₁) := hζ.symm
    rw [← h2] at h3
    exact h3.1
  have hκV₂ : IsOpen (κ '' V₂) := by
    rw [show V₂ = V ∩ (W₁ ∩ W₂) from inter_assoc V W₁ W₂]
    exact himg (hW₁.inter hW₂)
  -- the inverse in the chart
  obtain ⟨U, hU, h3⟩ := continuousOn_iff'.1 (continuousOn_extChartAt_symm (I := 𝓡∂ 2) (κ a)) _ hκV₂
  have hmem' {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ c.target ∩ U) :
      ∃ ζ ∈ V₂, κ ζ = c.symm y := by
    have h4 : y ∈ U ∩ c.target := hy.symm
    rw [← h3] at h4
    exact h4.1
  have hs : UniqueDiffOn ℝ (c.target ∩ U) := (uniqueDiffOn_extChartAt_target (κ a)).inter hU
  have h4 : ContDiffOn ℝ ∞ (q ∘ c.symm) (c.target ∩ U) := by
    refine contDiffOn_of_comp_left hs hV₂ (hG.mono inter_subset_left) hinv (fun y hy => ?_) ?_
      (contDiffOn_id.congr fun y hy => ?_)
    · obtain ⟨ζ, hζ, h5⟩ := hmem' hy
      rwa [Function.comp_apply, ← h5, hq ζ hζ.1.1]
    · refine hqc.comp ((continuousOn_extChartAt_symm (κ a)).mono inter_subset_left) fun y hy => ?_
      obtain ⟨ζ, hζ, h5⟩ := hmem' hy
      exact ⟨ζ, hζ.1.1, h5⟩
    · obtain ⟨ζ, hζ, h5⟩ := hmem' hy
      show c (κ (q (c.symm y))) = y
      rw [← h5, hq ζ hζ.1.1, h5, c.right_inv hy.1]
  have h5 : c (κ a) ∈ c.target ∩ U := by
    refine ⟨mem_extChartAt_target (κ a), ?_⟩
    have h6 : c (κ a) ∈ c.symm ⁻¹' (κ '' V₂) ∩ c.target := by
      refine ⟨?_, mem_extChartAt_target (κ a)⟩
      rw [mem_preimage, c.left_inv (mem_extChartAt_source (κ a))]
      exact ⟨a, ⟨haW₁, haW₂⟩, rfl⟩
    rw [h3] at h6
    exact h6.1
  refine contMDiffAt_iff.2 ⟨(hqc.continuousAt ((by simpa using himg isOpen_univ :
    IsOpen (κ '' V)).mem_nhds ⟨a, ha, rfl⟩)), (h4 _ h5).mono_of_mem_nhdsWithin ?_⟩
  exact inter_mem (extChartAt_target_mem_nhdsWithin (κ a))
    (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds h5.2))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {J : EndoField E X}

/-- **Isothermal coordinates** on an immersed surface with complex tangent planes. -/
theorem exists_planeChart_of_immersion (hJ : IsAlmostComplexStructure J) {g : ℂ → X} {U : Set ℂ}
    (hU : IsOpen U) (hg : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ g U)
    (hi : ∀ z ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) g z))
    (h : ∀ z ∈ U, ∀ v : ℂ, ∃ v' : ℂ, J (g z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) g z v) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) g z v') {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, z₀ ∈ e.source ∧ e.source ⊆ U ∧ ContDiffOn ℝ ∞ e e.source ∧
      ContDiffOn ℝ ∞ e.symm e.target ∧ ∀ ζ ∈ e.target,
        (show E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (g ∘ e.symm) ζ Complex.I) =
          structureAt J (g (e.symm ζ)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (g ∘ e.symm) ζ (1 : ℂ)) := by
  -- a coordinate of the space in which the surface is nearly flat
  let D (z : ℂ) : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) g z
  obtain ⟨ρ, hρ⟩ := (D z₀).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (hi z₀ hz₀))
  let ρc : E →L[ℝ] ℂ := LinearMap.toContinuousLinearMap ρ
  let c := chartAt E (g z₀)
  let l : X → ℂ := ρc ∘ c
  have hl : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ l c.source :=
    ρc.contMDiff.comp_contMDiffOn contMDiffOn_chart
  set U₁ : Set ℂ := U ∩ g ⁻¹' c.source
  have hU₁ : IsOpen U₁ := hg.continuousOn.isOpen_inter_preimage hU c.open_source
  have hz₁ : z₀ ∈ U₁ := ⟨hz₀, mem_chart_source E (g z₀)⟩
  have hlg : ContDiffOn ℝ ∞ (l ∘ g) U₁ :=
    contMDiffOn_iff_contDiffOn.1 (hl.comp (hg.mono inter_subset_left) fun z hz => hz.2)
  let dl (x : X) : E →L[ℝ] ℂ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) l x
  have hB {z : ℂ} (hz : z ∈ U₁) : fderiv ℝ (l ∘ g) z = (dl (g z)).comp (D z) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp z
      ((hl.contMDiffAt (c.open_source.mem_nhds hz.2)).mdifferentiableAt (by simp))
      ((hg.contMDiffAt (hU.mem_nhds hz.1)).mdifferentiableAt (by simp))
  have hB₀ : fderiv ℝ (l ∘ g) z₀ = ContinuousLinearMap.id ℝ ℂ := by
    have h1 := ((hg.contMDiffAt (hU.mem_nhds hz₀)).mdifferentiableAt (by simp)).hasMFDerivAt.2
    simp only [writtenInExtChartAt, mfld_simps] at h1
    refine (ρc.hasFDerivAt.comp z₀ (h1.hasFDerivAt univ_mem)).fderiv.trans ?_
    exact ContinuousLinearMap.ext fun v => LinearMap.congr_fun hρ v
  set U₂ : Set ℂ := U₁ ∩ fderiv ℝ (l ∘ g) ⁻¹' range ((↑) : (ℂ ≃L[ℝ] ℂ) → ℂ →L[ℝ] ℂ)
  have hU₂ : IsOpen U₂ := (hlg.continuousOn_fderiv_of_isOpen hU₁ (by simp)).isOpen_inter_preimage
    hU₁ (ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := ℂ) (F := ℂ))
  have hz₂ : z₀ ∈ U₂ := ⟨hz₁, .refl ℝ ℂ, hB₀.symm⟩
  -- the complex structure in the plane
  let C (z : ℂ) : ℂ →L[ℝ] ℂ := (dl (g z)).comp ((structureAt J (g z)).comp (D z))
  have hC : ContDiffOn ℝ ∞ C U₁ := by
    rw [contDiffOn_clm_apply]
    intro v
    have h0 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞
        fun z => (⟨z, v⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ) :=
      contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
    have h1 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E).tangent ∞
        (fun z => (⟨g z, D z v⟩ : TangentBundle 𝓘(ℝ, E) X)) U :=
      ((hg.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn).comp
        h0.contMDiffOn fun z hz => hz).congr fun z hz => by
          rw [Function.comp_apply, tangentMapWithin, mfderivWithin_of_isOpen hU hz]
          rfl
    have h2 := (hJ.contMDiff.comp_contMDiffOn hg).clm_bundle_apply h1
    have h3 := (hl.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
      c.open_source.uniqueMDiffOn).comp (h2.mono inter_subset_left) fun z hz => hz.2
    have h4 := (contMDiff_snd_tangentBundle_modelSpace ℂ 𝓘(ℝ, ℂ)).comp_contMDiffOn h3
    exact (contMDiffOn_iff_contDiffOn.1 h4).congr fun z hz =>
      (DFunLike.congr_fun (mfderivWithin_of_isOpen c.open_source hz.2) _).symm
  let A (z : ℂ) : ℂ →L[ℝ] ℂ := (fderiv ℝ (l ∘ g) z).inverse.comp (C z)
  have hA : ContDiffOn ℝ ∞ A U₂ := fun z hz => by
    obtain ⟨L, hL⟩ := hz.2
    have h1 : ContDiffWithinAt ℝ ∞ (fderiv ℝ (l ∘ g)) U₂ z :=
      ((hlg.fderiv_of_isOpen hU₁ (m := ∞) (by simp)).mono inter_subset_left) z hz
    have h2 : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (ℂ →L[ℝ] ℂ) → ℂ →L[ℝ] ℂ)
      (fderiv ℝ (l ∘ g) z) := hL ▸ contDiffAt_map_inverse L
    exact (h2.comp_contDiffWithinAt z h1).clm_comp ((hC.mono inter_subset_left) z hz)
  have hDA {z : ℂ} (hz : z ∈ U₂) (v : ℂ) : D z (A z v) = structureAt J (g z) (D z v) := by
    obtain ⟨v', hv'⟩ := h z hz.1.1 v
    obtain ⟨L, hL⟩ := hz.2
    have h1 : structureAt J (g z) (D z v) = D z v' := hv'
    have h2 : A z v = v' := by
      show (fderiv ℝ (l ∘ g) z).inverse (dl (g z) (structureAt J (g z) (D z v))) = v'
      have h3 : dl (g z) (D z v') = L v' := by
        rw [← ContinuousLinearMap.comp_apply, ← hB hz.1, ← hL]
        rfl
      rw [h1, h3, ← hL, ContinuousLinearMap.inverse_equiv]
      exact L.symm_apply_apply v'
    rw [h2, h1]
  have hA2 : ∀ z ∈ U₂, ∀ v, A z (A z v) = -v := fun z hz v => hi z hz.1.1 <| by
    show D z (A z (A z v)) = D z (-v)
    rw [hDA hz, hDA hz, map_neg]
    exact DFunLike.congr_fun (hJ.comp_self (g z)) (D z v)
  obtain ⟨e, he₀, heU, he, he', heA⟩ :=
    StatementNotions.OpenModuli.exists_planeChart hU₂ hA hA2 hz₂
  refine ⟨e, he₀, fun z hz => (heU hz).1.1, he, he', fun ζ hζ => ?_⟩
  have hz : e.symm ζ ∈ e.source := e.map_target hζ
  have h1 : DifferentiableAt ℝ e (e.symm ζ) :=
    (he.differentiableOn (by simp)).differentiableAt (e.open_source.mem_nhds hz)
  have h2 : DifferentiableAt ℝ e.symm ζ :=
    (he'.differentiableOn (by simp)).differentiableAt (e.open_target.mem_nhds hζ)
  have h3 (v : ℂ) : fderiv ℝ e.symm ζ (fderiv ℝ e (e.symm ζ) v) = v := by
    have h4 : e.symm ∘ e =ᶠ[𝓝 (e.symm ζ)] id :=
      eventually_of_mem (e.open_source.mem_nhds hz) fun z hz => e.left_inv hz
    have h5 := fderiv_comp (𝕜 := ℝ) (e.symm ζ) (g := e.symm) (f := e)
      ((e.right_inv hζ).symm ▸ h2) h1
    rw [h4.fderiv_eq, fderiv_id, e.right_inv hζ] at h5
    exact (DFunLike.congr_fun h5 v).symm
  have h4 (v : ℂ) : (show E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (g ∘ e.symm) ζ v) =
      D (e.symm ζ) (fderiv ℝ e.symm ζ v) := by
    have h5 := mfderiv_comp ζ ((hg.contMDiffAt (hU.mem_nhds (heU hz).1.1)).mdifferentiableAt
      (by simp)) h2.mdifferentiableAt
    rw [mfderiv_eq_fderiv] at h5
    exact DFunLike.congr_fun h5 v
  have h5 (v : ℂ) : fderiv ℝ e (e.symm ζ) (fderiv ℝ e.symm ζ v) = v := by
    have h6 : e ∘ e.symm =ᶠ[𝓝 ζ] id :=
      eventually_of_mem (e.open_target.mem_nhds hζ) fun z hz => e.right_inv hz
    have h7 := fderiv_comp ζ h1 h2
    rw [h6.fderiv_eq, fderiv_id] at h7
    exact (DFunLike.congr_fun h7 v).symm
  have h6 := h3 (A (e.symm ζ) (fderiv ℝ e.symm ζ 1))
  rw [heA _ hz, h5, mul_one] at h6
  rw [h4, h6, hDA (heU hz)]
  exact congrArg (structureAt J (g (e.symm ζ))) (h4 1).symm

section Interior

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] [BorderedRiemannSurface S] in
/-- A smooth holomorphic parametrisation of interior points gives patches. -/
private theorem exists_isPatch_of_openPartialHomeomorph {w : S → X} {O : Set S} (hO : IsOpen O)
    (hw : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, E) ∞ w O) (h : ∀ x ∈ O, HasComplexPlaneAt J w x)
    {Ψ : OpenPartialHomeomorph ℂ S} (h0 : Complex.I ∈ Ψ.source)
    (hΨ : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ Ψ Ψ.source)
    (hΨ' : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ Ψ.symm Ψ.target)
    (hΨO : ∀ ζ ∈ Ψ.source, Ψ ζ ∈ O ∧ Ψ ζ ∉ (𝓡∂ 2).boundary S) (hJ : ∀ ζ ∈ Ψ.source,
      (show E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun ζ => w (Ψ ζ)) ζ Complex.I) =
        structureAt J (w (Ψ ζ)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun ζ => w (Ψ ζ)) ζ (1 : ℂ))) :
    ∃ δ, IsPatch J w ((𝓡∂ 2).boundary S) Complex.I δ Ψ ∧ MapsTo Ψ (halfBall Complex.I δ) O ∧
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ Ψ (halfBall Complex.I δ) ∧ Function.Injective
        (mfderivWithin 𝓘(ℝ, ℂ) (𝓡∂ 2) Ψ (halfBall Complex.I δ) Complex.I) := by
  have hdΨ : Ψ.MDifferentiable 𝓘(ℝ, ℂ) (𝓡∂ 2) :=
    ⟨hΨ.mdifferentiableOn (by simp), hΨ'.mdifferentiableOn (by simp)⟩
  obtain ⟨δ₀, hδ₀, h1⟩ := Metric.isOpen_iff.1 Ψ.open_source _ h0
  have hsub : halfBall Complex.I (min δ₀ 1) ⊆ Ψ.source := fun ζ hζ =>
    h1 (mem_ball_iff_norm.2 (hζ.2.trans_le (min_le_left _ _)))
  have hpos : ∀ ζ ∈ halfBall Complex.I (min δ₀ 1), 0 < ζ.im := fun ζ hζ => by
    have h1 := (Complex.abs_im_le_norm _).trans_lt (hζ.2.trans_le (min_le_right _ _))
    rw [Complex.sub_im, Complex.I_im] at h1
    linarith [(abs_lt.1 h1).1]
  have hmem : Complex.I ∈ halfBall Complex.I (min δ₀ 1) := ⟨by simp, by simpa using hδ₀⟩
  have hopen : IsOpen (halfBall Complex.I (min δ₀ 1)) :=
    isOpen_iff_mem_nhds.2 fun ζ hζ => halfBall_mem_nhds hζ (hpos ζ hζ)
  refine ⟨min δ₀ 1, ⟨lt_min hδ₀ one_pos, by simp, Ψ.isOpenEmbedding_restrict.comp
    (.inclusion hsub (hopen.preimage continuous_subtype_val)), fun ζ hζ =>
      iff_of_false (hΨO ζ (hsub hζ)).2 (hpos ζ hζ).ne', hw.comp (hΨ.mono hsub) fun ζ hζ =>
        (hΨO ζ (hsub hζ)).1, fun ζ hζ _ => ?_, fun ζ hζ _ => hJ ζ (hsub hζ)⟩,
    fun ζ hζ => (hΨO ζ (hsub hζ)).1, hΨ.mono hsub, ?_⟩
  · have hζ' := hsub hζ
    have h2 := mfderiv_comp ζ ((hw.contMDiffAt (hO.mem_nhds (hΨO ζ hζ').1)).mdifferentiableAt
      (by simp)) (hdΨ.mdifferentiableAt hζ')
    exact (congrArg (fun L : ℂ →L[ℝ] E => Function.Injective L) h2).mpr
      ((h _ (hΨO ζ hζ').1).1.comp (hdΨ.mfderiv_bijective hζ').1)
  · rw [mfderivWithin_of_isOpen hopen hmem]
    exact (hdΨ.mfderiv_bijective h0).1

/-- Interior points of a surface with complex tangent planes have smooth holomorphic patches. -/
theorem exists_isPatch_of_mem_interior (hJ : IsAlmostComplexStructure J) {w : S → X} {O : Set S}
    (hO : IsOpen O) (hw : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, E) ∞ w O)
    (h : ∀ x ∈ O, HasComplexPlaneAt J w x) {x : S} (hx : x ∈ O) (hi : x ∈ (𝓡∂ 2).interior S) :
    ∃ δ κ, IsPatch J w ((𝓡∂ 2).boundary S) Complex.I δ κ ∧ κ Complex.I = x ∧
      MapsTo κ (halfBall Complex.I δ) O ∧
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ κ (halfBall Complex.I δ) ∧ Function.Injective
        (mfderivWithin 𝓘(ℝ, ℂ) (𝓡∂ 2) κ (halfBall Complex.I δ) Complex.I) := by
  let ψ : OpenPartialHomeomorph S ℂ := (chartAt (EuclideanHalfSpace 2) x ≫ₕ interiorModel (𝓡∂ 2)) ≫ₕ
    planeEquiv.toHomeomorph.toOpenPartialHomeomorph
  have hψ₀ : x ∈ ψ.source := ⟨⟨mem_chart_source _ x, hi⟩, trivial⟩
  have hψ : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ ψ ψ.source :=
    planeEquiv.contDiff.contMDiff.comp_contMDiffOn ((contMDiffOn_interiorModel (𝓡∂ 2) ∞).comp
      (contMDiffOn_chart.mono fun x hx => hx.1.1) fun x hx => hx.1.2)
  have hψ' : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ ψ.symm ψ.target :=
    contMDiffOn_chart_symm.comp ((contMDiffOn_interiorModel_symm (𝓡∂ 2) ∞).comp
      planeEquiv.symm.contDiff.contMDiff.contMDiffOn fun z hz => hz.2.1) fun z hz => hz.2.2
  have hd : ψ.MDifferentiable (𝓡∂ 2) 𝓘(ℝ, ℂ) :=
    ⟨hψ.mdifferentiableOn (by simp), hψ'.mdifferentiableOn (by simp)⟩
  set U : Set ℂ := ψ.target ∩ ψ.symm ⁻¹' O
  have hU : IsOpen U := ψ.isOpen_inter_preimage_symm hO
  have hg : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (w ∘ ψ.symm) U :=
    hw.comp (hψ'.mono inter_subset_left) fun z hz => hz.2
  let D (z : ℂ) : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) ψ.symm z
  have hD {z : ℂ} (hz : z ∈ U) : Function.Bijective (D z) := hd.symm.mfderiv_bijective hz.1
  have hgD {z : ℂ} (hz : z ∈ U) (v : ℂ) :
      (show E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (w ∘ ψ.symm) z v) = curveDeriv w (ψ.symm z) (D z v) :=
    DFunLike.congr_fun (mfderiv_comp z
      ((hw.contMDiffAt (hO.mem_nhds hz.2)).mdifferentiableAt (by simp))
      (hd.symm.mdifferentiableAt hz.1)) v
  obtain ⟨e, he₀, heU, he, he', heJ⟩ := exists_planeChart_of_immersion hJ hU hg
    (fun z hz v v' h1 => (hD hz).1 ((h _ hz.2).1 ((hgD hz v).symm.trans (h1.trans (hgD hz v')))))
    (fun z hz v => by
      rcases eq_or_ne v 0 with rfl | hv
      · exact ⟨0, (congrArg (J _) (map_zero _)).trans ((map_zero _).trans (map_zero _).symm)⟩
      obtain ⟨u, h1, -⟩ := (h _ hz.2).2 (D z v) fun h1 =>
        hv ((hD hz).1 (h1.trans (map_zero _).symm))
      obtain ⟨v', rfl⟩ := (hD hz).2 u
      exact ⟨v', (congrArg (structureAt J _) (hgD hz v)).trans (h1.trans (hgD hz v').symm)⟩)
    (show ψ x ∈ U from ⟨ψ.map_source hψ₀, by rwa [mem_preimage, ψ.left_inv hψ₀]⟩)
  -- the parametrisation, with the centre `i`
  let T : ℂ ≃ₜ ℂ := Homeomorph.addRight (e (ψ x) - Complex.I)
  have hT : T Complex.I = e (ψ x) := add_sub_cancel _ _
  let Ψ : OpenPartialHomeomorph ℂ S := (T.toOpenPartialHomeomorph ≫ₕ e.symm) ≫ₕ ψ.symm
  have hΨ₀ : Complex.I ∈ Ψ.source := by
    refine ⟨⟨trivial, ?_⟩, ?_⟩
    · show T Complex.I ∈ e.target
      rw [hT]
      exact e.map_source he₀
    · show e.symm (T Complex.I) ∈ ψ.target
      rw [hT, e.left_inv he₀]
      exact ψ.map_source hψ₀
  have hΨI : Ψ Complex.I = x := by
    show ψ.symm (e.symm (T Complex.I)) = x
    rw [hT, e.left_inv he₀, ψ.left_inv hψ₀]
  have hTs : ContDiff ℝ ∞ T := contDiff_id.add contDiff_const
  have hTs' : ContDiff ℝ ∞ T.symm := contDiff_id.add contDiff_const
  have hΨ : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ Ψ Ψ.source :=
    hψ'.comp ((he'.comp hTs.contDiffOn fun ζ hζ => hζ.1.2).contMDiffOn) fun ζ hζ => hζ.2
  have hΨ' : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ Ψ.symm Ψ.target :=
    hTs'.contMDiff.comp_contMDiffOn (he.contMDiffOn.comp (hψ.mono fun y hy => hy.1)
      fun y hy => hy.2.1)
  have hΨO : ∀ ζ ∈ Ψ.source, Ψ ζ ∈ O ∧ Ψ ζ ∉ (𝓡∂ 2).boundary S := fun ζ hζ => by
    have h1 : Ψ ζ ∈ ψ.source := ψ.map_target hζ.2
    refine ⟨(heU (e.map_target hζ.1.2)).2, fun h2 => ?_⟩
    have h3 : (𝓡∂ 2) (chartAt (EuclideanHalfSpace 2) x (Ψ ζ)) ∈ interior (range (𝓡∂ 2)) := h1.1.2
    rw [interior_range_modelWithCornersEuclideanHalfSpace] at h3
    exact h3.ne' ((Double.im_toComplex_eq_zero (chart_mem_atlas _ x) h1.1.1).2 h2)
  obtain ⟨δ, h1, h2, h3, h4⟩ := exists_isPatch_of_openPartialHomeomorph hO hw h hΨ₀ hΨ hΨ' hΨO
    fun ζ hζ => by
      have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ((w ∘ ψ.symm) ∘ e.symm) (T ζ) :=
        ((hg.comp he'.contMDiffOn fun ζ hζ => heU (e.map_target hζ)).contMDiffAt
          (e.open_target.mem_nhds hζ.1.2)).mdifferentiableAt (by simp)
      have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) T ζ (ContinuousLinearMap.id ℝ ℂ) :=
        ((hasFDerivAt_id ζ).add_const _).hasMFDerivAt
      have h3 := (h1.hasMFDerivAt.comp ζ h2).mfderiv
      have h4 (v : ℂ) : (show E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun ζ => w (Ψ ζ)) ζ v) =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ((w ∘ ψ.symm) ∘ e.symm) (T ζ) v := DFunLike.congr_fun h3 v
      exact (h4 _).trans ((heJ (T ζ) hζ.1.2).trans (congrArg (structureAt J _) (h4 _).symm))
  exact ⟨δ, Ψ, h1, hΨI, h2, h3, h4⟩

/-- **A surface with complex tangent planes has smooth holomorphic patches.** -/
theorem IsCurveOn.exists_isPatch_of_mem (hJ : IsAlmostComplexStructure J) {L : Set X} {w : S → X}
    {O : Set S} (hO : IsOpen O) (hw : IsCurveOn J L w O) {x : S} (hx : x ∈ O) :
    ∃ a δ κ, IsPatch J w ((𝓡∂ 2).boundary S) a δ κ ∧ κ a = x ∧ MapsTo κ (halfBall a δ) O ∧
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ κ (halfBall a δ) ∧
      Function.Injective (mfderivWithin 𝓘(ℝ, ℂ) (𝓡∂ 2) κ (halfBall a δ) a) := by
  by_cases hb : x ∈ (𝓡∂ 2).boundary S
  · exact ⟨0, hw.exists_isPatch x hx hb⟩
  · rw [← (𝓡∂ 2).compl_interior, notMem_compl_iff] at hb
    exact ⟨Complex.I,
      exists_isPatch_of_mem_interior hJ hO hw.contMDiffOn hw.hasComplexPlaneAt hx hb⟩

end Interior

end BareCurves
