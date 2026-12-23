/-
Integrals of two-forms over fundamental cycles of a closed surface.
-/
import Canon.ChernSimons.Classical.Line
import Canon.Lemmas.ChernSimons.SurfaceCycles
import Canon.Lemmas.Gauge.CheegerChernSimons.RelativeFundamentalChain
import Canon.Lemmas.Manifold.Integral.Basic
import Canon.Lemmas.Manifold.Integral.InteriorStokes
import Canon.Lemmas.Manifold.Integral.SupportParametrization
import Canon.Lemmas.Manifold.OrientationAlong
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Two-forms on closed surfaces

A two-form on a closed oriented surface has the same integral over all smooth fundamental cycles,
and near each point this integral is the integral over the surface, so a form all of whose
multiples integrate to zero is zero.

## Main results

* `Manifold.SmoothFundamentalCycle.chainIntegral_eq`: independence of the cycle.
* `Manifold.SmoothFundamentalCycle.chainIntegral_extDeriv_eq_zero`: exact forms integrate to zero.
* `Manifold.SmoothFundamentalCycle.eq_zero_of_forall_chainIntegral_eq_zero`: detection.
-/

open Module MeasureTheory AlgebraicTopology Set SingularSubdivision
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold.SmoothFundamentalCycle

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y] {o : Orientation (𝓡 2) Y}

omit [T2Space Y] [CompactSpace Y] in
/-- A two-form of a surface integrates to zero over boundaries. -/
theorem chainIntegral_chainBoundary {β : (x : Y) → TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hβ : IsSmoothForm (𝓡 2) β) (w : SmoothSimplex (𝓡 2) Y 3 →₀ ℤ) :
    chainIntegral (𝓡 2) β (chainBoundary 2 w) = 0 := by
  rw [← chainIntegral_extDeriv_three hβ,
    form_eq_zero_of_finrank_lt (by rw [finrank_euclideanSpace_fin]; norm_num) (extDeriv (𝓡 2) β),
    chainIntegral_zero]

/-- The integral of a two-form over a fundamental cycle does not depend on the cycle. -/
theorem chainIntegral_eq {β : (x : Y) → TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hβ : IsSmoothForm (𝓡 2) β) (y y' : SmoothFundamentalCycle o 2) :
    chainIntegral (𝓡 2) β y.chain = chainIntegral (𝓡 2) β y'.chain := by
  obtain ⟨w, hw⟩ := y.exists_chainBoundary_eq_sub y'
  have h := chainIntegral_chainBoundary hβ w
  rw [hw, map_sub, sub_eq_zero] at h
  exact h.symm

/-- Near each point the integral over a fundamental cycle is the integral over the surface. -/
theorem exists_nhds_chainIntegral_eq_integral (y : SmoothFundamentalCycle o 2) (x : Y) :
    ∃ N ∈ 𝓝 x, ∀ α : (z : Y) → TangentSpace (𝓡 2) z [⋀^Fin 2]→L[ℝ] ℝ, IsSmoothForm (𝓡 2) α →
      (∀ z ∉ N, α z = 0) → chainIntegral (𝓡 2) α y.chain = integral (𝓡 2) o α := by
  classical
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have : Nonempty Y := ⟨x⟩
  obtain ⟨m, ι, V, r, hι, hV, hr, hmem, hrι⟩ := exists_smooth_retraction (n := 2) (M := Y)
  have hint : ∀ z : Y, (𝓡 2).IsInteriorPoint z := fun z => BoundarylessManifold.isInteriorPoint
  obtain ⟨σ, c, L', N, hL', hN, hNc, hNL, -, hL'i, -, hσb, hσl, hσint⟩ :=
    exists_smoothSimplex_integral_eq o hn.symm (hint x) (W := univ) Filter.univ_mem
  refine ⟨N, hN, fun α hα hαN => ?_⟩
  set d := y.chain - Finsupp.single σ c with hddef
  have hd : toSingularChain 2 d = toSingularChain 2 y.chain - Finsupp.single σ.toSingular c := by
    rw [hddef, map_sub, toSingularChain_single]
  have hdb : singularChainBoundary Y 2 (toSingularChain 2 d) ∈ singularChainsIn Y L'ᶜ 1 := by
    rw [hd, map_sub, y.isFundamentalCycle.boundary_eq_zero, zero_sub]
    exact Submodule.neg_mem _ hσb
  have hrel : HomologousRel L'ᶜ (toSingularChain 2 d) 0 := by
    refine (isLocallyDetected_of_isInteriorPoint (I := 𝓡 2) hn hL' hL'i).2 _ hdb fun z hz => ?_
    obtain ⟨w, u, hu, hw⟩ :=
      (hσl z hz).homologousRel hn (hint z) (y.isFundamentalCycle.2.2 z (hint z))
    refine ⟨-w, -u, Submodule.neg_mem _ hu, ?_⟩
    rw [hd, map_neg, hw]
    abel
  obtain ⟨w, e, he, hw⟩ := hrel
  have hw' := congrArg (schainEquiv Y 2) hw
  rw [schainEquiv_boundary, zero_sub, map_sub, map_neg, schainEquiv_toSingularChain] at hw'
  have he' : SmallSupp {L'ᶜ} (-schainEquiv Y 2 e) := (smallSupp_schainEquiv_iff.2 he).neg
  obtain ⟨v, u, hvu, hu⟩ := exists_eq_chainBoundary_add_of_retraction hι hV hr hmem hrι
    hNc.isClosed hNL (n := 1) (c := d) (w := -schainEquiv Y 3 w) he'
    (by rw [map_neg, hw']; abel)
  have hd0 : chainIntegral (𝓡 2) α d = 0 := by
    rw [hvu, map_add, chainIntegral_chainBoundary hα, zero_add]
    refine chainIntegral_eq_zero_of_forall_eq_zero fun τ hτ t => hαN _ ?_
    obtain ⟨_, rfl, h⟩ := hu _ (mem_support_toSChain hτ)
    exact h ⟨t, rfl⟩
  rw [hddef, map_sub, chainIntegral_single, sub_eq_zero] at hd0
  rw [hd0, hσint α hα.continuousInCharts hαN]

/-- A smooth two-form whose multiples by smooth functions all integrate to zero over a
fundamental cycle is zero. -/
theorem eq_zero_of_forall_chainIntegral_eq_zero (y : SmoothFundamentalCycle o 2)
    {β : (x : Y) → TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ} (hβ : IsSmoothForm (𝓡 2) β)
    (h : ∀ f : Y → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f →
      chainIntegral (𝓡 2) (fun x => f x • β x) y.chain = 0) : β = 0 := by
  classical
  by_contra hne
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hne
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  set b := finBasis ℝ (EuclideanSpace ℝ (Fin 2)) with hb
  set φ := extChartAt (𝓡 2) x with hφ
  set co : EuclideanSpace ℝ (Fin 2) → ℝ := fun z =>
    formInChartB (𝓡 2) x β z fun i => b (Fin.cast hn.symm i) with hco
  have hTo : IsOpen φ.target := isOpen_extChartAt_target x
  have hxT : φ x ∈ φ.target := mem_extChartAt_target x
  have hcoc : ContinuousOn co φ.target :=
    (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) ℝ
      fun i => b (Fin.cast hn.symm i)).continuous.comp_continuousOn (hβ x).continuousOn
  have hco0 : co (φ x) ≠ 0 := by
    intro h0
    refine hx (ContinuousAlternatingMap.toAlternatingMap_injective ?_)
    refine (b.reindex (finCongr hn)).ext_alternating fun v hv => ?_
    let τ : Equiv.Perm (Fin 2) := Equiv.ofBijective v (Finite.injective_iff_bijective.1 hv)
    have hv' : (fun i => b.reindex (finCongr hn) (v i)) =
        (fun i => b (Fin.cast hn.symm i)) ∘ τ := funext fun i => Basis.reindex_apply _ _ _
    rw [hv']
    show (β x).toAlternatingMap ((fun i => b (Fin.cast hn.symm i)) ∘ τ) = (0 : ℝ)
    refine (AlternatingMap.map_perm (show EuclideanSpace ℝ (Fin 2) [⋀^Fin 2]→ₗ[ℝ] ℝ from
      (β x).toAlternatingMap) (fun i => b (Fin.cast hn.symm i)) τ).trans ?_
    have h1 : β x (fun i => b (Fin.cast hn.symm i)) = 0 := by
      have hsx : φ.symm (φ x) = x := extChartAt_to_inv x
      have := h0
      simp only [hco, formInChart_apply] at this
      rw [← hφ, hsx] at this
      have hid : ∀ u : EuclideanSpace ℝ (Fin 2), tangentCoordChange (𝓡 2) x x x u = u := fun u =>
        tangentCoordChange_self (I := 𝓡 2) (mem_extChartAt_source x)
      simp only [hid] at this
      exact this
    show Equiv.Perm.sign τ • β x (fun i => b (Fin.cast hn.symm i)) = 0
    rw [h1, smul_zero]
  obtain ⟨N, hN, hNint⟩ := exists_nhds_chainIntegral_eq_integral y x
  have hev : ∀ᶠ z in 𝓝 x, z ∈ N ∧ z ∈ φ.source ∧ 0 < co (φ x) * co (φ z) ∧
      frameSign (o.toFun z) (chartFrame (𝓡 2) x z) =
        frameSign (o.toFun x) (chartFrame (𝓡 2) x x) := by
    have hc : ContinuousAt (fun z => co (φ z)) x :=
      (hcoc.continuousAt (hTo.mem_nhds hxT)).comp (continuousAt_extChartAt x)
    have h1 := (continuousAt_const.mul hc).eventually (lt_mem_nhds (mul_self_pos.2 hco0))
    filter_upwards [hN, extChartAt_source_mem_nhds (I := 𝓡 2) x, h1,
      frameSign_chartFrame_eventuallyEq (𝓡 2) o (mem_extChartAt_source (I := 𝓡 2) x)]
      with z a₁ a₂ a₃ a₄
      using ⟨a₁, a₂, a₃, a₄⟩
  obtain ⟨W, hW, hWo, hxW⟩ := mem_nhds_iff.1 hev
  obtain ⟨χ, -, hχs⟩ :=
    ((SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 2) x).mem_iff).1 (hWo.mem_nhds hxW)
  have hχ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ χ := χ.contMDiff
  set α : (z : Y) → TangentSpace (𝓡 2) z [⋀^Fin 2]→L[ℝ] ℝ := fun z => χ z • β z with hα
  have hαs : IsSmoothForm (𝓡 2) α := hβ.fun_smul hχ
  have hαW : ∀ z ∉ W, α z = 0 := fun z hz => by
    have : χ z = 0 := image_eq_zero_of_notMem_tsupport fun h' => hz (hχs h')
    simp [hα, this]
  have hI : integral (𝓡 2) o α = 0 :=
    (hNint α hαs fun z hz => hαW z fun h' => hz (hW h').1).symm.trans (h χ hχ)
  set U := φ.target ∩ φ.symm ⁻¹' W with hU
  have hUo : IsOpen U := (continuousOn_extChartAt_symm x).isOpen_inter_preimage hTo hWo
  have hgd : ∀ z ∈ U, MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) φ.symm z :=
    fun z hz => ((contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt
      (hTo.mem_nhds hz.1)).mdifferentiableAt (by simp)
  have hnull : ∀ c : Y, b.addHaar {z | z ∈ (extChartAt (𝓡 2) c).target ∧
      α ((extChartAt (𝓡 2) c).symm z) ≠ 0 ∧ (extChartAt (𝓡 2) c).symm z ∉ φ.symm '' U} = 0 := by
    refine fun c => measure_mono_null (fun z hz => absurd ?_ hz.2.2) measure_empty
    have hW' : (extChartAt (𝓡 2) c).symm z ∈ W := by
      by_contra h'
      exact hz.2.1 (hαW _ h')
    have hs := (hW hW').2.1
    exact ⟨φ ((extChartAt (𝓡 2) c).symm z),
      ⟨φ.map_source hs, by rwa [mem_preimage, φ.left_inv hs]⟩, φ.left_inv hs⟩
  rw [integral_eq_setIntegral_of_null (𝓡 2) o hαs.continuousInCharts hn.symm b
    hUo.measurableSet hgd (φ.symm.injOn.mono inter_subset_left) hnull] at hI
  set s₀ := frameSign (o.toFun x) (chartFrame (𝓡 2) x x) with hs₀
  have hint : ∀ z ∈ U, frameSign (o.toFun (φ.symm z))
      (fun i => mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) φ.symm z (b i)) •
      α (φ.symm z) (fun i => mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) φ.symm z
        (b (Fin.cast hn.symm i))) = s₀ * (χ (φ.symm z) * co z) := fun z hz => by
    have hs : φ.symm z ∈ φ.source := φ.map_target hz.1
    have hd : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) φ.symm z =
        tangentCoordChange (𝓡 2) x (φ.symm z) (φ.symm z) := by
      have h' := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡 2) (x₀ := x)
        (x := φ.symm z) (by rwa [← extChartAt_source (I := 𝓡 2)])
      rw [← hφ, φ.right_inv hz.1, mfderivWithin_of_mem_nhds (by simp)] at h'
      exact h'
    have hf : (fun i => mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) φ.symm z (b i)) =
        chartFrame (𝓡 2) x (φ.symm z) := by
      rw [hd]
      rfl
    rw [hf, (hW hz.2).2.2.2, hd, smul_eq_mul]
    rfl
  rw [setIntegral_congr_fun hUo.measurableSet hint, MeasureTheory.integral_const_mul] at hI
  have hs₀0 : s₀ ≠ 0 := by
    rw [hs₀, frameSign]
    split_ifs <;> norm_num
  have hI0 := (mul_eq_zero.1 hI).resolve_left hs₀0
  have hpos : ∀ z ∈ U, 0 < co (φ x) * co z := fun z hz => by
    have h' := (hW hz.2).2.2.1
    rwa [φ.right_inv hz.1] at h'
  set G : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => co (φ x) * (χ (φ.symm z) * co z) with hG
  have hG0 : ∀ z ∈ U, 0 ≤ G z := fun z hz => by
    show 0 ≤ co (φ x) * (χ (φ.symm z) * co z)
    rw [show co (φ x) * (χ (φ.symm z) * co z) = χ (φ.symm z) * (co (φ x) * co z) by ring]
    exact mul_nonneg (χ.nonneg) (hpos z hz).le
  have hGc : ContinuousOn G U :=
    continuousOn_const.mul (((hχ.continuous.comp_continuousOn
      (continuousOn_extChartAt_symm x)).mul hcoc).mono inter_subset_left)
  have hGI : ∫ z in U, G z ∂b.addHaar = 0 := by
    rw [hG, MeasureTheory.integral_const_mul, hI0, mul_zero]
  have hGx : φ x ∈ U ∧ 0 < G (φ x) := by
    refine ⟨⟨hxT, by rw [mem_preimage, extChartAt_to_inv]; exact hxW⟩, ?_⟩
    rw [hG]
    simp only [hφ, extChartAt_to_inv, χ.eq_one, one_mul]
    exact mul_self_pos.2 hco0
  have hGint : IntegrableOn G U b.addHaar := by
    set K := φ '' tsupport χ
    have hKsub : tsupport χ ⊆ φ.source := fun z hz => (hW (hχs hz)).2.1
    have hK : IsCompact K := (isClosed_tsupport _).isCompact.image_of_continuousOn
      ((continuousOn_extChartAt x).mono hKsub)
    have hKU : K ⊆ U := by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨φ.map_source (hKsub hz), by
        rw [mem_preimage, φ.left_inv (hKsub hz)]; exact hχs hz⟩
    refine ((hGc.mono hKU).integrableOn_compact hK).of_forall_sdiff_eq_zero hUo.measurableSet
      fun z hz => ?_
    have hz' : χ (φ.symm z) = 0 := image_eq_zero_of_notMem_tsupport fun h' =>
      hz.2 ⟨φ.symm z, h', φ.right_inv hz.1.1⟩
    simp [hG, hz']
  have hae : G =ᵐ[b.addHaar.restrict U] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae ((ae_restrict_mem hUo.measurableSet).mono hG0) hGint).1 hGI
  exact hGx.2.ne' (Measure.eqOn_open_of_ae_eq hae hUo hGc continuousOn_const hGx.1)

/-- The integral over a fundamental cycle is the integral over the surface. -/
theorem chainIntegral_eq_integral (y : SmoothFundamentalCycle o 2)
    {η : (x : Y) → TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ} (hη : IsSmoothForm (𝓡 2) η) :
    chainIntegral (𝓡 2) η y.chain = integral (𝓡 2) o η := by
  classical
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  choose N hN hNint using exists_nhds_chainIntegral_eq_integral y
  obtain ⟨t, -, hcover⟩ := isCompact_univ.elim_nhds_subcover (fun x => interior (N x))
    fun x _ => interior_mem_nhds.2 (hN x)
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 2) isClosed_univ
    (fun i : t => interior (N i)) (fun _ => isOpen_interior) fun x hx => by
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hcover hx)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩
  let p : t → (x : Y) → TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ := fun i x => f i x • η x
  have hp : ∀ i, IsSmoothForm (𝓡 2) (p i) := fun i => hη.fun_smul (f i).contMDiff
  have hpi : ∀ i, chainIntegral (𝓡 2) (p i) y.chain = integral (𝓡 2) o (p i) := fun i =>
    hNint i _ (hp i) fun z hz => by
      have h0 : f i z = 0 := by
        by_contra h
        exact hz (interior_subset (hf i (subset_tsupport _ h)))
      simp [p, h0]
  have hzero : integral (𝓡 2) o
      (0 : (x : Y) → TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ) = 0 := by
    have h0 := (isSmoothForm_zero (I := 𝓡 2) (M := Y) (k := 2) (V := ℝ)).continuousInCharts
    have h := integral_add_of_continuousInCharts (𝓡 2) o h0 h0 hn.symm
    rw [show (fun x => (0 : (x : Y) → TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ) x +
      (0 : (x : Y) → TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ) x) = 0 from
        funext fun _ => add_zero _] at h
    linarith
  have key : ∀ s : Finset t, IsSmoothForm (𝓡 2) (∑ i ∈ s, p i) ∧
      chainIntegral (𝓡 2) (∑ i ∈ s, p i) y.chain = integral (𝓡 2) o (∑ i ∈ s, p i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨isSmoothForm_zero, by rw [Finset.sum_empty, chainIntegral_zero, hzero]⟩
    | insert a s has ih =>
      rw [Finset.sum_insert has]
      refine ⟨(hp a).add ih.1, ?_⟩
      rw [chainIntegral_add (hp a) ih.1, hpi a, ih.2]
      exact (integral_add_of_continuousInCharts (𝓡 2) o (hp a).continuousInCharts
        ih.1.continuousInCharts hn.symm).symm
  have hsum : η = ∑ i, p i := by
    funext x
    rw [Finset.sum_apply]
    show η x = ∑ i, f i x • η x
    rw [← Finset.sum_smul, ← finsum_eq_sum_of_fintype, f.sum_eq_one (mem_univ x), one_smul]
  rw [hsum]
  exact (key Finset.univ).2

/-- An exact two-form integrates to zero over a fundamental cycle. -/
theorem chainIntegral_extDeriv_eq_zero (y : SmoothFundamentalCycle o 2)
    {θ : (x : Y) → TangentSpace (𝓡 2) x [⋀^Fin 1]→L[ℝ] ℝ} (hθ : IsSmoothForm (𝓡 2) θ) :
    chainIntegral (𝓡 2) (extDeriv (𝓡 2) θ) y.chain = 0 := by
  rw [y.chainIntegral_eq_integral hθ.extDeriv]
  exact integral_extDeriv_eq_zero o (by rw [finrank_euclideanSpace_fin]) hθ

end Manifold.SmoothFundamentalCycle
