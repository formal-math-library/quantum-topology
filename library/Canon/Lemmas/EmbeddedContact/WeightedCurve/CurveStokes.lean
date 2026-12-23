/-
Stokes' theorem for holomorphic curves in pieces.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CurveCount
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Densities

/-!
# Stokes' theorem for holomorphic curves

A holomorphic curve in a symplectisation is cut into pieces, each in one chart of the surface. The
heights tend to infinity at the punctures. So forms with bounded heights are integrable over the
curve, and the integral of the differential of `c α` is zero for a function `c` on the line with
compact support.

## Main results

* `EmbeddedContact.IsChartPartition.sum_setIntegral_eq`: integrals over discs in a surface.
* `EmbeddedContact.Parametrisation.IsTamedCurve.isHolomorphicMap_chart`: a curve in a chart.
* `EmbeddedContact.IsChartPartition.pieceIntegral_tamingDensity_eq_zero`: Stokes' theorem.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric MeasureTheory Manifold3 FarFloer.Taubes

noncomputable section

namespace EmbeddedContact

section Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {N : ℕ}
  {b : Fin N → S} {A : Fin N → Set S}

/-- **The integral of a density** over a holomorphic disc in a surface is the sum of the integrals
over the pieces. -/
theorem IsChartPartition.sum_setIntegral_eq (hA : IsChartPartition b A) {U : Set ℂ} (hU : IsOpen U)
    {q : ℂ → S} (hq : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω q U) (hqi : InjOn q U) {F : Fin N → ℂ → ℝ}
    {F' : ℂ → ℝ} (hF : ∀ j, ∀ ζ ∈ U, q ζ ∈ A j → ∀ L : ℂ →L[ℝ] ℂ,
      HasFDerivAt (chartAt ℂ (b j) ∘ q) L ζ → L Complex.I = Complex.I * L 1 →
        F' ζ = |L.det| • F j (chartAt ℂ (b j) (q ζ))) (hi : IntegrableOn F' U) :
    (∀ j, MeasurableSet (chartAt ℂ (b j) '' (A j ∩ q '' U))) ∧
      ∑ j, ∫ ζ in chartAt ℂ (b j) '' (A j ∩ q '' U), F j ζ = ∫ ζ in U, F' ζ := by
  have hA' (j : Fin N) : A j ⊆ (chartAt ℂ (b j)).source := by
    obtain ⟨K, -, h2, h3⟩ := hA.exists_isCompact j
    exact h2.trans h3
  let B (j : Fin N) : Set ℂ := U ∩ q ⁻¹' A j
  have h1 (j : Fin N) : (chartAt ℂ (b j) ∘ q) '' B j = chartAt ℂ (b j) '' (A j ∩ q '' U) := by
    rw [image_comp, image_inter_preimage, inter_comm]
  have hT (j : Fin N) : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (chartAt ℂ (b j) ∘ q)
      (U ∩ q ⁻¹' (chartAt ℂ (b j)).source) :=
    contMDiffOn_chart.comp (hq.mono inter_subset_left) inter_subset_right
  have hV (j : Fin N) : IsOpen (U ∩ q ⁻¹' (chartAt ℂ (b j)).source) :=
    hq.continuousOn.isOpen_inter_preimage hU (chartAt ℂ (b j)).open_source
  have hm (j : Fin N) : MeasurableSet (B j) := by
    convert (hV j).measurableSet.subtype_image
      ((hT j).continuousOn.domRestrict.measurable (hA.measurableSet j)) using 1
    ext ζ
    simp only [B, Subtype.exists, mem_image, mem_preimage, exists_and_right, exists_eq_right,
      mem_inter_iff, domRestrict_apply, Function.comp_apply]
    refine ⟨fun ⟨h, h'⟩ => ⟨⟨h, hA' j h'⟩, _, h', rfl⟩, fun ⟨⟨h, h'⟩, x, hx, hxq⟩ => ⟨h, ?_⟩⟩
    exact (chartAt ℂ (b j)).injOn (hA' j hx) h' hxq ▸ hx
  have h2 (j : Fin N) (ζ : ℂ) (hζ : ζ ∈ B j) : ∃ L : ℂ →L[ℝ] ℂ,
      HasFDerivAt (chartAt ℂ (b j) ∘ q) L ζ ∧ L Complex.I = Complex.I * L 1 := by
    have h4 := (((hT j).contMDiffAt ((hV j).mem_nhds ⟨hζ.1, hA' j hζ.2⟩)).contDiffAt
      ).differentiableAt (by simp)
    exact ⟨_, h4.hasFDerivAt.restrictScalars ℝ, by simp⟩
  choose! L hL hLI using h2
  have h3 (j : Fin N) : InjOn (chartAt ℂ (b j) ∘ q) (B j) := fun ζ hζ ζ' hζ' h =>
    hqi hζ.1 hζ'.1 ((chartAt ℂ (b j)).injOn (hA' j hζ.2) (hA' j hζ'.2) h)
  have h4 (j : Fin N) : ∫ ζ in chartAt ℂ (b j) '' (A j ∩ q '' U), F j ζ = ∫ ζ in B j, F' ζ := by
    rw [← h1, integral_image_eq_integral_abs_det_fderiv_smul MeasureTheory.volume (hm j)
      (fun ζ hζ => (hL j ζ hζ).hasFDerivWithinAt) (h3 j)]
    exact setIntegral_congr_fun (hm j) fun ζ hζ =>
      (hF j ζ hζ.1 hζ.2 _ (hL j _ hζ) (hLI j _ hζ)).symm
  refine ⟨fun j => h1 j ▸ measurable_image_of_fderivWithin (hm j)
    (fun ζ hζ => (hL j ζ hζ).hasFDerivWithinAt) (h3 j), ?_⟩
  rw [Finset.sum_congr rfl fun j _ => h4 j, ← integral_iUnion_fintype hm ?_ fun j =>
    hi.mono_set inter_subset_left]
  · rw [← inter_iUnion, ← preimage_iUnion, iUnion_eq_univ_iff.2 fun x =>
      (hA.existsUnique_mem x).exists, preimage_univ, inter_univ]
  · exact fun i j hij => disjoint_left.2 fun ζ hζ hζ' =>
      hij ((hA.existsUnique_mem _).unique hζ.2 hζ'.2)

end Surface

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {o : Manifold.Orientation (𝓡 3) M} {u : Parametrisation M}

namespace Parametrisation.IsTamedCurve

variable (hu : u.IsTamedCurve α X) (hα : IsContactForm o α)
include hu

omit [T2Space M] in
/-- **A holomorphic curve in a chart** of the surface. -/
theorem isHolomorphicMap_chart (c : u.Domain) :
    IsHolomorphicMap X ((chartAt ℂ c).target ∩ (chartAt ℂ c).symm ⁻¹' u.interior)
      (u.map ∘ (chartAt ℂ c).symm) := by
  obtain ⟨h1, h2, -, h4, hs, hh, -⟩ := id hu
  refine ⟨hs.comp ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := c)).mono inter_subset_left)
    fun ζ hζ => hζ.2, fun ζ hζ v => ?_⟩
  have hc : HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ c).symm ζ _ :=
    (mdifferentiableAt_atlas_symm (I := 𝓘(ℂ)) (chart_mem_atlas ℂ c) hζ.1).hasMFDerivAt
  let D : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ c).symm ζ
  have hD : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ c).symm ζ (D.restrictScalars ℝ) :=
    ⟨hc.1, hc.2.restrictScalars ℝ⟩
  have h5 (v : ℂ) : curveDeriv (planeMap ∅ (u.map ∘ (chartAt ℂ c).symm)) ζ v =
      curveDeriv u ((chartAt ℂ c).symm ζ) (D v) :=
    (pairDeriv_comp ((hs.contMDiffAt (u.isOpen_interior.mem_nhds hζ.2)).mdifferentiableAt (by simp))
      hD.mdifferentiableAt v).trans
        (congrArg (pairDeriv u.map _) (DFunLike.congr_fun hD.mfderiv v))
  rw [h5, h5, ← smul_eq_mul, map_smul, smul_eq_mul, hh _ hζ.2]
  rfl

omit [T2Space M] in
/-- Functions with compact support on a holomorphic curve, extended over the punctures. -/
theorem contMDiff_indicator {f : ℝ × M → ℝ} (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ f)
    (hf' : HasCompactSupport f) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (u.interior.indicator (f ∘ u.map)) := by
  have := hu.2.1
  obtain ⟨R, hR⟩ := hf'.isCompact.exists_bound_of_continuousOn continuous_fst.continuousOn
  have hK := (hu.isCompact_height R).isClosed
  intro x
  by_cases hx : x ∈ u.interior
  · refine (ContMDiffAt.comp x (hf _) (hu.2.2.2.2.1.contMDiffAt
      (u.isOpen_interior.mem_nhds hx))).congr_of_eventuallyEq ?_
    filter_upwards [u.isOpen_interior.mem_nhds hx] with y hy using indicator_of_mem hy _
  · refine contMDiffAt_const (c := 0) |>.congr_of_eventuallyEq ?_
    filter_upwards [hK.isOpen_compl.mem_nhds fun h => hx h.1] with y hy
    refine indicator_apply_eq_zero.2 fun hyi => ?_
    exact image_eq_zero_of_notMem_tsupport (f := f) fun h => hy ⟨hyi, hR _ h⟩

include hα

/-- The density of a form with bounded heights is integrable on compact parts of coordinates. -/
theorem integrableOn_tamingDensity [CompactSpace M] {g h : ℝ × M → ℝ} (hg : Continuous g)
    (hh : Continuous h) {R : ℝ} (h0 : ∀ x : ℝ × M, R < |x.1| → g x = 0 ∧ h x = 0) {U K B : Set ℂ}
    {q : ℂ → u.Domain} (hU : IsOpen U) (hq : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ q U) (hK : IsCompact K)
    (hKU : K ⊆ U) (hB : MeasurableSet B) (hBK : B ⊆ K) (hBi : MapsTo q B u.interior) :
    IntegrableOn (tamingDensity α g h (u.map ∘ q)) B := by
  have h1 := hu.2.1
  have h2 : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (u.map ∘ q) (U ∩ q ⁻¹' u.interior) :=
    hu.2.2.2.2.1.comp (hq.mono inter_subset_left) fun ζ hζ => hζ.2
  have h3 : IsCompact (K ∩ q ⁻¹' {w ∈ u.interior | |(u.map w).1| ≤ R}) :=
    hK.of_isClosed_subset ((hq.continuousOn.mono hKU).preimage_isClosed_of_isClosed hK.isClosed
      (hu.isCompact_height R).isClosed) inter_subset_left
  refine (((continuousOn_tamingDensity hα.1 hg hh (hq.continuousOn.isOpen_inter_preimage hU
    u.isOpen_interior) h2).mono fun ζ hζ => ⟨hKU hζ.1, hζ.2.1⟩).integrableOn_compact h3
      ).of_forall_sdiff_eq_zero hB fun ζ hζ => ?_
  have h4 : R < |((u.map ∘ q) ζ).1| := not_le.1 fun h => hζ.2 ⟨hBK hζ.1, hBi hζ.1, h⟩
  rw [tamingDensity, (h0 _ h4).1, (h0 _ h4).2]
  simp [tamingForm]

end Parametrisation.IsTamedCurve

namespace IsChartPartition

variable {N : ℕ} {b : Fin N → u.Domain} {A : Fin N → Set u.Domain} (hA : IsChartPartition b A)
include hA

omit [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- The pieces without the punctures lie in the domains of the maps in charts. -/
theorem image_sdiff_punctures_subset (j : Fin N) : chartAt ℂ (b j) '' (A j \ u.punctures) ⊆
    (chartAt ℂ (b j)).target ∩ (chartAt ℂ (b j)).symm ⁻¹' u.interior := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨K, -, hAK, hKs⟩ := hA.exists_isCompact j
  refine ⟨(chartAt ℂ (b j)).map_source (hKs (hAK hx.1)), ?_⟩
  rw [mem_preimage, (chartAt ℂ (b j)).left_inv (hKs (hAK hx.1))]
  exact hx.2

omit [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- The pieces of a surface without its punctures. -/
theorem image_sdiff_punctures (j : Fin N) : ∃ F : Set ℂ, F.Finite ∧
    chartAt ℂ (b j) '' (A j \ u.punctures) = (chartAt ℂ (b j) '' A j) \ F := by
  obtain ⟨K, -, h1, h2⟩ := hA.exists_isCompact j
  refine ⟨chartAt ℂ (b j) '' (u.punctures ∩ A j),
    (u.punctures.finite_toSet.inter_of_left _).image _, ?_⟩
  rw [← sdiff_inter_self_eq_sdiff, ((chartAt ℂ (b j)).injOn.mono (h1.trans h2)).image_sdiff_subset
    inter_subset_right]

omit [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
theorem measurableSet_sdiff_punctures (j : Fin N) :
    MeasurableSet (chartAt ℂ (b j) '' (A j \ u.punctures)) := by
  obtain ⟨F, hF, h⟩ := hA.image_sdiff_punctures j
  exact h ▸ (hA.measurableSet j).diff hF.measurableSet

/-- The density of a form with bounded heights is integrable on the pieces. -/
theorem integrableOn_tamingDensity [CompactSpace M] (hα : IsContactForm o α)
    (hu : u.IsTamedCurve α X) {g h : ℝ × M → ℝ} (hg : Continuous g) (hh : Continuous h) {R : ℝ}
    (h0 : ∀ x : ℝ × M, R < |x.1| → g x = 0 ∧ h x = 0) (j : Fin N) :
    IntegrableOn (tamingDensity α g h (u.map ∘ (chartAt ℂ (b j)).symm))
      (chartAt ℂ (b j) '' (A j \ u.punctures)) := by
  have h4 := hu.2.2.2.1
  obtain ⟨K, hK, hAK, hKs⟩ := hA.exists_isCompact j
  refine hu.integrableOn_tamingDensity hα hg hh h0 (chartAt ℂ (b j)).open_target
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := b j)) (hK.image_of_continuousOn
      ((chartAt ℂ (b j)).continuousOn.mono hKs)) ?_ (hA.measurableSet_sdiff_punctures j)
    (image_mono (sdiff_subset.trans hAK)) fun ζ hζ => (hA.image_sdiff_punctures_subset j hζ).2
  rintro _ ⟨x, hx, rfl⟩
  exact (chartAt ℂ (b j)).map_source (hKs hx)

omit [T2Space M] in
/-- **The integral of a two-form** over a disc in a holomorphic curve is the sum of the integrals
over the pieces. -/
theorem sum_setIntegral_tamingDensity (hu : u.IsTamedCurve α X) {g h : ℝ × M → ℝ} {U : Set ℂ}
    (hU : IsOpen U) {q : ℂ → u.Domain} (hq : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω q U) (hqi : InjOn q U)
    (hqu : MapsTo q U u.interior) (hi : IntegrableOn (tamingDensity α g h (u.map ∘ q)) U) :
    (∀ j, MeasurableSet (chartAt ℂ (b j) '' (A j ∩ q '' U))) ∧
      ∑ j, ∫ ζ in chartAt ℂ (b j) '' (A j ∩ q '' U),
        tamingDensity α g h (u.map ∘ (chartAt ℂ (b j)).symm) ζ =
          ∫ ζ in U, tamingDensity α g h (u.map ∘ q) ζ := by
  obtain ⟨-, h2, -, h4, -⟩ := id hu
  refine hA.sum_setIntegral_eq hU hq hqi (F := fun j =>
    tamingDensity α g h (u.map ∘ (chartAt ℂ (b j)).symm)) (fun j ζ hζ hζA L hL hLI => ?_) hi
  obtain ⟨K, -, hAK, hKs⟩ := hA.exists_isCompact j
  have h5 := hKs (hAK hζA)
  have h6 : u.map ∘ q =ᶠ[𝓝 ζ] (u.map ∘ (chartAt ℂ (b j)).symm) ∘ (chartAt ℂ (b j) ∘ q) := by
    filter_upwards [hq.continuousOn.continuousAt (hU.mem_nhds hζ)
      ((chartAt ℂ (b j)).open_source.mem_nhds h5)] with ζ' hζ'
    exact congrArg u.map ((chartAt ℂ (b j)).left_inv hζ').symm
  rw [tamingDensity_congr h6]
  refine tamingDensity_comp ((hu.isHolomorphicMap_chart (b j)).mdifferentiableAt
    ((chartAt ℂ (b j)).isOpen_inter_preimage_symm u.isOpen_interior)
    ⟨(chartAt ℂ (b j)).map_source h5, ?_⟩) hL hLI
  rw [mem_preimage, Function.comp_apply, (chartAt ℂ (b j)).left_inv h5]
  exact hqu hζ

omit [T2Space M] in
/-- **Stokes' theorem** for a holomorphic curve and functions with compact support. -/
theorem pieceIntegral_planeJacobian_eq_zero (hu : u.IsTamedCurve α X) {f g : ℝ × M → ℝ}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ f)
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ g) (hf' : HasCompactSupport f)
    (hg' : HasCompactSupport g) :
    let φ j := u.map ∘ (chartAt ℂ (b j)).symm
    let A' j := chartAt ℂ (b j) '' (A j \ u.punctures)
    (∀ j, IntegrableOn (planeJacobian (f ∘ φ j) (g ∘ φ j)) (A' j)) ∧
      pieceIntegral 1 A' φ (fun ψ => planeJacobian (f ∘ ψ) (g ∘ ψ)) = 0 := by
  intro φ A'
  obtain ⟨h1, h2, -, h4, -⟩ := id hu
  let F (f : ℝ × M → ℝ) := u.interior.indicator (f ∘ u.map)
  have hF : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (F f) := hu.contMDiff_indicator hf hf'
  have hG : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (F g) := hu.contMDiff_indicator hg hg'
  have h5 (f : ℝ × M → ℝ) (j : Fin N) (ζ : ℂ) (hζ : ζ ∈ A' j) :
      F f ∘ (chartAt ℂ (b j)).symm =ᶠ[𝓝 ζ] f ∘ φ j := by
    obtain ⟨x, hx, rfl⟩ := hζ
    obtain ⟨K, -, hAK, hKs⟩ := hA.exists_isCompact j
    have h5 := (chartAt ℂ (b j)).continuousAt_symm ((chartAt ℂ (b j)).map_source (hKs (hAK hx.1)))
    rw [ContinuousAt, (chartAt ℂ (b j)).left_inv (hKs (hAK hx.1))] at h5
    filter_upwards [h5 (u.isOpen_interior.mem_nhds hx.2)] with w hw using
      indicator_of_mem (a := (chartAt ℂ (b j)).symm w) hw (f ∘ u.map)
  have h6 (j : Fin N) : IntegrableOn (planeJacobian (F f ∘ (chartAt ℂ (b j)).symm)
      (F g ∘ (chartAt ℂ (b j)).symm)) (chartAt ℂ (b j) '' A j) := by
    obtain ⟨K, hK, hAK, hKs⟩ := hA.exists_isCompact j
    refine (((continuousOn_planeJacobian (chartAt ℂ (b j)).open_target (contDiffOn_chart hF (b j))
      (contDiffOn_chart hG (b j))).mono ?_).integrableOn_compact (hK.image_of_continuousOn
        ((chartAt ℂ (b j)).continuousOn.mono hKs))).mono_set (image_mono hAK)
    rintro _ ⟨x, hx, rfl⟩
    exact (chartAt ℂ (b j)).map_source (hKs hx)
  have h7 (j : Fin N) : EqOn (planeJacobian (F f ∘ (chartAt ℂ (b j)).symm)
      (F g ∘ (chartAt ℂ (b j)).symm)) (planeJacobian (f ∘ φ j) (g ∘ φ j)) (A' j) := fun ζ hζ =>
    planeJacobian_congr (h5 f j ζ hζ) (h5 g j ζ hζ)
  refine ⟨fun j => ((h6 j).mono_set (image_mono sdiff_subset)).congr_fun (h7 j)
    (hA.measurableSet_sdiff_punctures j), ?_⟩
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (hA.sum_integral_eq_zero hF hG)
  obtain ⟨B, hB, h8⟩ := hA.image_sdiff_punctures j
  rw [Pi.one_apply, Nat.cast_one, one_mul, ← setIntegral_congr_fun
    (hA.measurableSet_sdiff_punctures j) (h7 j), h8]
  exact setIntegral_congr_set (sdiff_null_ae_eq_self (hB.measure_zero _))

/-- **Stokes' theorem** for the form `c α` with a function `c` on the line with compact support. -/
theorem pieceIntegral_tamingDensity_eq_zero [CompactSpace M] (hα : IsContactForm o α)
    (hu : u.IsTamedCurve α X) {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (hc' : HasCompactSupport c) :
    let φ j := u.map ∘ (chartAt ℂ (b j)).symm
    let A' j := chartAt ℂ (b j) '' (A j \ u.punctures)
    pieceIntegral 1 A' φ (tamingDensity α (fun x => deriv c x.1) fun x => c x.1) = 0 := by
  intro φ A'
  obtain ⟨ι, hι, F, G, hFG, h1⟩ := exists_tamingDensity_eq_sum hα.1 hc hc'
  have h2 (i : ι) := hA.pieceIntegral_planeJacobian_eq_zero hu (hFG i).1.1 (hFG i).2.1
    (hFG i).1.2 (hFG i).2.2
  have h3 (j : Fin N) :
      ∫ ζ in A' j, tamingDensity α (fun x => deriv c x.1) (fun x => c x.1) (φ j) ζ =
        ∑ i, ∫ ζ in A' j, planeJacobian (F i ∘ φ j) (G i ∘ φ j) ζ := by
    rw [← integral_finsetSum _ fun i _ => (h2 i).1 j]
    have := hu.2.1
    exact setIntegral_congr_fun (hA.measurableSet_sdiff_punctures j) fun ζ hζ => h1 _ ζ
      ((hu.isHolomorphicMap_chart (b j)).mdifferentiableAt
        ((chartAt ℂ (b j)).isOpen_inter_preimage_symm u.isOpen_interior)
        (hA.image_sdiff_punctures_subset j hζ))
  simp only [pieceIntegral, h3, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun i _ => (h2 i).2

end IsChartPartition

end EmbeddedContact
