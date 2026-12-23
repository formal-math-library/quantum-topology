/-
Uniform bounds for the normal discs of a holomorphic curve, without coordinates of the surface.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.NormalStructure
import Canon.Lemmas.Manifold.DifferentialForm.Pullback

/-!
# Normal discs in a vector space

The manifold `M` is mapped to a vector space by a smooth map `ι`.  There the discs normal to a
holomorphic curve have derivatives that are bounded and depend on the points of the discs with a
Lipschitz constant, uniformly along the curve.

## Main definitions

* `EmbeddedContact.imageDeriv`: the derivative along the curve and its normal discs, after `ι`.

## Main results

* `EmbeddedContact.exists_forall_norm_imageDeriv_le`: the bounds.
* `EmbeddedContact.exists_forall_norm_constantMove_sub_sub_le`: the discs to first order.
* `EmbeddedContact.exists_forall_norm_constantMove_sub_le`: the points of the discs are near the
  curve.
-/

universe u

open Complex FarFloer.Taubes Manifold Manifold3 Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : M → F}

section Chart

variable (ι) in
/-- The map `L` composed with the derivative of `ι` in the chart at `x₀`. -/
def chartImage (x₀ : M) (q : Space × (ℂ × ℂ →L[ℝ] ℝ × Space)) : ℂ × ℂ →L[ℝ] ℝ × F :=
  ((ContinuousLinearMap.id ℝ ℝ).prodMap
    (fderiv ℝ (fun y => ι ((extChartAt (𝓡 3) x₀).symm y)) q.1)).comp q.2

theorem contDiffOn_chartImage (hι : ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ ι) (x₀ : M) :
    ContDiffOn ℝ ∞ (chartImage ι x₀) ((extChartAt (𝓡 3) x₀).target ×ˢ univ) := by
  have h1 : ContDiffOn ℝ ∞ (fun y => ι ((extChartAt (𝓡 3) x₀).symm y))
      (extChartAt (𝓡 3) x₀).target :=
    (hι.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)).contDiffOn
  have h2 : ContDiffOn ℝ ∞ (fun q : Space × (ℂ × ℂ →L[ℝ] ℝ × Space) =>
      fderiv ℝ (fun y => ι ((extChartAt (𝓡 3) x₀).symm y)) q.1)
      ((extChartAt (𝓡 3) x₀).target ×ˢ univ) :=
    (h1.fderiv_of_isOpen (isOpen_extChartAt_target_of_boundaryless x₀) (m := ∞) le_rfl).comp
      contDiffOn_fst fun q hq => hq.1
  exact ((ContinuousLinearMap.prodMapL ℝ ℝ ℝ Space F).contDiff.comp_contDiffOn
    (contDiffOn_const.prodMk h2)).clm_comp contDiffOn_snd

theorem mfderiv_apply_eq {x₀ x : M} (hι : ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ ι)
    (hx : x ∈ (extChartAt (𝓡 3) x₀).source) (w : Space) :
    (show Space →L[ℝ] F from mfderiv (𝓡 3) 𝓘(ℝ, F) ι x) w =
      fderiv ℝ (fun y => ι ((extChartAt (𝓡 3) x₀).symm y)) (extChartAt (𝓡 3) x₀ x)
        (tangentCoordChange (𝓡 3) x x₀ x w) := by
  have hx' : x ∈ (chartAt Space x₀).source := by rwa [← extChartAt_source (𝓡 3)]
  have h1 : MDifferentiableAt 𝓘(ℝ, Space) 𝓘(ℝ, F)
      (fun y => ι ((extChartAt (𝓡 3) x₀).symm y)) (extChartAt (𝓡 3) x₀ x) :=
    (((hι.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)).contMDiffAt
      ((isOpen_extChartAt_target_of_boundaryless x₀).mem_nhds
        ((extChartAt (𝓡 3) x₀).map_source hx))).mdifferentiableAt (by simp))
  have h2 := h1.hasMFDerivAt.comp x (mdifferentiableAt_extChartAt (I := 𝓡 3) hx').hasMFDerivAt
  have h3 : ι =ᶠ[𝓝 x] (fun y => ι ((extChartAt (𝓡 3) x₀).symm y)) ∘ extChartAt (𝓡 3) x₀ := by
    filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hx] with x' hx'
    exact congrArg ι ((extChartAt (𝓡 3) x₀).left_inv hx').symm
  rw [h3.mfderiv_eq, h2.mfderiv, mfderiv_extChartAt_eq_tangentCoordChange hx', mfderiv_eq_fderiv]
  rfl

omit [IsManifold (𝓡 3) ∞ M] in
/-- The derivative of a surface in a vector space. -/
theorem hasMFDerivAt_image (hι : ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ ι) {u : Parametrisation M} {z : u.Domain}
    (hu : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) u.map z) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × F) (fun z => ((u.map z).1, ι (u.map z).2)) z
      (((ContinuousLinearMap.id ℝ ℝ).prodMap (show Space →L[ℝ] F from
        mfderiv (𝓡 3) 𝓘(ℝ, F) ι (u.map z).2)).comp (curveDeriv u z)) := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact hu.fst.hasMFDerivAt.prodMk
    (((hι _).mdifferentiableAt (by simp)).hasMFDerivAt.comp z hu.snd.hasMFDerivAt)

/-- On compact sets immersions have a lower bound. -/
theorem exists_norm_le_chartImage (hι : ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ ι)
    (hι' : ∀ x, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, F) ι x)) {x₀ : M}
    {C : Set (Space × (ℂ × ℂ →L[ℝ] ℝ × Space))} (hC : IsCompact C)
    (hC' : C ⊆ (extChartAt (𝓡 3) x₀).target ×ˢ {L | L.IsInvertible}) :
    ∃ K : ℝ, ∀ q ∈ C, ∀ a, ‖a‖ ≤ K * ‖chartImage ι x₀ q a‖ := by
  have h1 : ContinuousOn (fun x : (Space × (ℂ × ℂ →L[ℝ] ℝ × Space)) × ℂ × ℂ =>
      ‖chartImage ι x₀ x.1 x.2‖) (C ×ˢ sphere 0 1) :=
    ((((contDiffOn_chartImage hι x₀).continuousOn.mono (hC'.trans
      (prod_mono_right (subset_univ _)))).comp continuousOn_fst fun x hx => hx.1).clm_apply
        continuousOn_snd).norm
  have h2 (q) (hq : q ∈ C) (a : ℂ × ℂ) (ha : a ≠ 0) : chartImage ι x₀ q a ≠ 0 := by
    obtain ⟨hy, hL⟩ := hC' hq
    intro h
    have h3 := (extChartAt (𝓡 3) x₀).map_target hy
    set x := (extChartAt (𝓡 3) x₀).symm q.1
    have h4 (b : Space) : tangentCoordChange (𝓡 3) x x₀ x (tangentCoordChange (𝓡 3) x₀ x x b) = b :=
      (tangentCoordChange_comp ⟨⟨h3, mem_extChartAt_source _⟩, h3⟩).trans
        (tangentCoordChange_self h3)
    have h5 : tangentCoordChange (𝓡 3) x₀ x x (q.2 a).2 = 0 := by
      refine hι' x ((mfderiv_apply_eq hι h3 _).trans ?_)
      rw [h4, (extChartAt (𝓡 3) x₀).right_inv hy]
      exact (congrArg Prod.snd h).trans (map_zero (mfderiv (𝓡 3) 𝓘(ℝ, F) ι x)).symm
    refine ha (hL.injective (Eq.trans (b := (0 : ℝ × Space)) (Prod.ext ?_ ?_) (map_zero _).symm))
    · exact congrArg (fun x : ℝ × F => x.1) h
    · rw [← h4 (q.2 a).2, h5, map_zero]
      rfl
  obtain ⟨K, hK⟩ := (hC.prod (isCompact_sphere 0 1)).exists_bound_of_continuousOn
    (h1.inv₀ fun x hx => norm_ne_zero_iff.2 (h2 _ hx.1 _ (ne_zero_of_mem_unit_sphere ⟨x.2, hx.2⟩)))
  refine ⟨K, fun q hq a => ?_⟩
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have h3 : ‖‖chartImage ι x₀ q (‖a‖⁻¹ • a)‖⁻¹‖ ≤ K :=
    hK (q, ‖a‖⁻¹ • a) ⟨hq, by simp [norm_smul, ha]⟩
  have h4 : 0 < ‖chartImage ι x₀ q a‖ := norm_pos_iff.2 (h2 q hq a ha)
  simp only [map_smul, norm_smul, norm_inv, norm_norm, mul_inv, inv_inv] at h3
  rw [← div_eq_mul_inv] at h3
  exact (div_le_iff₀ h4).1 ((le_abs_self _).trans h3)

end Chart

variable {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {E : TangentBundle (𝓡 3) M → M} {v : Parametrisation M}
  {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ} {e : v.Domain → ℝ × Space} {Y : v.Domain → ℂ}
  {T : v.Domain → ℂ →L[ℝ] ℂ} {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} {r : ℝ} {x₀ : M} {κ : ℂ → v.Domain}
  {Ω : Set ℂ}

variable (ι α J E v e Y) in
/-- The derivative along the curve and its normal discs, in the vector space to which `ι` maps the
manifold. -/
def imageDeriv (z : v.Domain) (w : ℂ) : ℂ × ℂ →L[ℝ] ℝ × F :=
  ((ContinuousLinearMap.id ℝ ℝ).prodMap (show Space →L[ℝ] F from
    mfderiv (𝓡 3) 𝓘(ℝ, F) ι ((constantMove α J E v e w).map z).2)).comp
      (normalDeriv α J E v e Y z w)

theorem imageDeriv_zero (hE : IsLocalAddition E) (z : v.Domain) (c : ℂ) :
    imageDeriv ι α J E v e Y z 0 (c, 0) =
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (show Space →L[ℝ] F from
        mfderiv (𝓡 3) 𝓘(ℝ, F) ι (v.map z).2)) (curveDeriv v z (Y z * c)) := by
  have h := normalDeriv_zero (α := α) (J := J) (v := v) (e := e) (Y := Y) (z := z) hE c 0
  rw [map_zero, add_zero] at h
  rw [← h]
  exact congrArg (fun x : M => ((ContinuousLinearMap.id ℝ ℝ).prodMap
    (show Space →L[ℝ] F from mfderiv (𝓡 3) 𝓘(ℝ, F) ι x)) (normalDeriv α J E v e Y z 0 (c, 0)))
      (congrArg Prod.snd (congrFun (map_constantMove_zero hE) z))

theorem IsNormalBox.imageDeriv_eq (h : IsNormalBox α J E v e Y r x₀ κ Ω)
    (hι : ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ ι) {ζ w : ℂ} (hζ : ζ ∈ Ω) (hw : ‖w‖ < r) :
    imageDeriv ι α J E v e Y (κ ζ) w =
      chartImage ι x₀ (normalDerivInChart α J E v e Y x₀ (κ ζ) w) :=
  ContinuousLinearMap.ext fun _ => Prod.ext rfl (mfderiv_apply_eq hι (h.mem_source hζ hw) _)

/-- The bounds over a part of the surface. -/
theorem IsNormalBox.exists_forall_norm_imageDeriv_le (h : IsNormalBox α J E v e Y r x₀ κ Ω)
    (hι : ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ ι) : ∃ K : ℝ, ∀ ζ ∈ Ω, ∀ w : ℂ, ‖w‖ < r →
      ‖imageDeriv ι α J E v e Y (κ ζ) w‖ ≤ K ∧
      ‖imageDeriv ι α J E v e Y (κ ζ) w - imageDeriv ι α J E v e Y (κ ζ) 0‖ ≤ K * ‖w‖ ∧
      ((∀ x, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, F) ι x)) →
        ∀ a, ‖a‖ ≤ K * ‖imageDeriv ι α J E v e Y (κ ζ) w a‖) := by
  have ht := isOpen_extChartAt_target_of_boundaryless (I := 𝓡 3) x₀
  obtain ⟨B, hB, hBu⟩ : ∃ B : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ × F, IsBoundedMap (Ω ×ˢ ball 0 r) univ B ∧
      ∀ ζ ∈ Ω, ∀ w : ℂ, ‖w‖ < r → imageDeriv ι α J E v e Y (κ ζ) w = B (ζ, w) :=
    ⟨_, (h.isBoundedMap.mono h.isOpen h.isOpen subset_rfl (prod_mono_right (subset_univ _))).comp
      h.isOpen (contDiffOn_chartImage hι x₀) (ht.prod isOpen_univ) (mapsTo_univ _ _),
        fun ζ hζ w hw => h.imageDeriv_eq hι hζ hw⟩
  obtain ⟨K, hK⟩ := hB.exists_norm_le h.isOpen 1
  have h2 (ζ : ℂ) (hζ : ζ ∈ Ω) (w : ℂ) (hw : ‖w‖ < r) : ‖B (ζ, w)‖ ≤ K := by
    have h3 := hK (ζ, w) ⟨hζ, mem_ball_zero_iff.2 hw⟩ 0 zero_le_one
    rwa [norm_iteratedFDeriv_zero] at h3
  have h3 (ζ : ℂ) (hζ : ζ ∈ Ω) (w : ℂ) (hw : ‖w‖ < r) : ‖B (ζ, w) - B (ζ, 0)‖ ≤ K * ‖w‖ := by
    have hr : 0 < r := (norm_nonneg _).trans_lt hw
    have h4 (w : ℂ) (hw : w ∈ ball (0 : ℂ) r) : HasFDerivAt (fun w => B (ζ, w))
        ((fderiv ℝ B (ζ, w)).comp (.inr ℝ ℂ ℂ)) w :=
      ((hB.contDiffOn.contDiffAt (h.isOpen.mem_nhds ⟨hζ, hw⟩)).differentiableAt
        (by simp)).hasFDerivAt.comp w (hasFDerivAt_prodMk_right ζ w)
    have h5 := (convex_ball (0 : ℂ) r).norm_image_sub_le_of_norm_hasFDerivWithin_le (C := K)
      (fun w hw => (h4 w hw).hasFDerivWithinAt) (fun w hw => ?_) (mem_ball_self hr)
        (mem_ball_zero_iff.2 hw)
    · rwa [sub_zero] at h5
    · have h6 := hK (ζ, w) ⟨hζ, hw⟩ 1 le_rfl
      rw [norm_iteratedFDeriv_one] at h6
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (ContinuousLinearMap.norm_inr_le_one ..)).trans h6
  obtain ⟨C, hC, hC', hCm⟩ := h.isBoundedMap.2
  by_cases hι' : ∀ x, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, F) ι x)
  · obtain ⟨K', hK'⟩ := exists_norm_le_chartImage hι hι' hC' hC
    refine ⟨max K K', fun ζ hζ w hw => ⟨?_, ?_, fun _ a => ?_⟩⟩
    · exact hBu ζ hζ w hw ▸ (h2 ζ hζ w hw).trans (le_max_left _ _)
    · rw [hBu ζ hζ w hw, hBu ζ hζ 0 (by simpa using (norm_nonneg _).trans_lt hw)]
      exact (h3 ζ hζ w hw).trans (by gcongr; exact le_max_left _ _)
    · rw [h.imageDeriv_eq hι hζ hw]
      refine (hK' _ (hCm (x := (ζ, w)) ⟨hζ, mem_ball_zero_iff.2 hw⟩) a).trans ?_
      gcongr
      exact le_max_right _ _
  · refine ⟨K, fun ζ hζ w hw => ⟨hBu ζ hζ w hw ▸ h2 ζ hζ w hw, ?_, fun h => (hι' h).elim⟩⟩
    rw [hBu ζ hζ w hw, hBu ζ hζ 0 (by simpa using (norm_nonneg _).trans_lt hw)]
    exact h3 ζ hζ w hw

section Discs

variable [CompactSpace M] [T2Space M] (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
  (hJ : IsCompatibleStructure α J) (hE : IsLocalAddition E)
  (hv : IsFramedCurve α J v σ l e Y T A)

include hα hn hJ hE hv

/-- Small normal discs are coordinates of `ℝ × M` near the curve. -/
theorem exists_forall_isInvertible_normalDeriv : ∃ r > 0, ∀ z ∈ v.interior, ∀ w : ℂ, ‖w‖ < r →
    ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (fun q : v.Domain × ℂ => (constantMove α J E v e q.2).map q.1) (z, w) ∧
    (normalDeriv α J E v e Y z w).IsInvertible := by
  obtain ⟨r, n, x₀, κ, Ω, hr, hbox, hcov⟩ := exists_isNormalBox hα hn hJ hE hv
  obtain ⟨ψ, k, -, hframe⟩ := hv.exists_isLineFrame
  obtain ⟨-, hT2, -, -, hvs, -⟩ := hv.isCurve
  refine ⟨r, hr, fun z hz w hw => ?_⟩
  obtain ⟨j, ζ, hζ, rfl⟩ := mem_iUnion.1 (hcov hz)
  exact ⟨contMDiffAt_constantMove hα hJ hvs hframe.isSmoothAlong hz ((hbox j).contMDiffAt hζ hw),
    (hbox j).isInvertible_normalDeriv hζ hw⟩

/-- Small normal fields move the curve to immersed surfaces. -/
theorem exists_forall_injective_curveDeriv : ∃ r > 0, ∀ f : v.Domain → ℂ,
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior → (∀ z ∈ v.interior, ‖f z‖ < r) →
      ∀ z ∈ v.interior,
        Function.Injective (curveDeriv (moved E v (frameSection α J v e f ())) z) := by
  obtain ⟨r, hr, h⟩ := exists_forall_isInvertible_normalDeriv hα hn hJ hE hv
  have := hv.isCurve.2.1
  refine ⟨r, hr, fun f hf hfr z hz a b hab => ?_⟩
  obtain ⟨h1, h2⟩ := h z hz (f z) (hfr z hz)
  have hY := hv.isSurfaceField.ne_zero z hz
  have h3 (c : ℂ) := curveDeriv_moved (Y := Y) (h1.mdifferentiableAt (by simp))
    ((hf.contMDiffAt (isOpen_punctured.mem_nhds hz)).mdifferentiableAt (by simp)) (c / Y z)
  simp only [mul_div_cancel₀ _ hY] at h3
  exact (div_left_inj' hY).1 <| congrArg Prod.fst <|
    h2.injective ((h3 a).symm.trans (hab.trans (h3 b)))

/-- **Uniform bounds** for the normal discs. -/
theorem exists_forall_norm_imageDeriv_le (hι : ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ ι) :
    ∃ r K : ℝ, 0 < r ∧ ∀ z ∈ v.interior, ∀ w : ℂ, ‖w‖ < r →
      ‖imageDeriv ι α J E v e Y z w‖ ≤ K ∧
      ‖imageDeriv ι α J E v e Y z w - imageDeriv ι α J E v e Y z 0‖ ≤ K * ‖w‖ ∧
      ((∀ x, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, F) ι x)) →
        ∀ a, ‖a‖ ≤ K * ‖imageDeriv ι α J E v e Y z w a‖) := by
  obtain ⟨r, n, x₀, κ, Ω, hr, hbox, hcov⟩ := exists_isNormalBox hα hn hJ hE hv
  choose K hK using fun j => (hbox j).exists_forall_norm_imageDeriv_le hι
  refine ⟨r, ∑ j, |K j|, hr, fun z hz w hw => ?_⟩
  obtain ⟨j, ζ, hζ, rfl⟩ := mem_iUnion.1 (hcov hz)
  obtain ⟨h1, h2, h3⟩ := hK j ζ hζ w hw
  have h4 : K j ≤ ∑ j, |K j| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (K j)) (Finset.mem_univ j))
  exact ⟨h1.trans h4, h2.trans (by gcongr), fun h a => (h3 h a).trans (by gcongr)⟩

/-- The normal discs to first order. -/
theorem exists_forall_norm_constantMove_sub_sub_le (hι : ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ ι) :
    ∃ r K : ℝ, 0 < r ∧ ∀ z ∈ v.interior, ∀ w w' : ℂ, ‖w‖ < r → ‖w'‖ < r →
      let x := (constantMove α J E v e w).map z
      let x' := (constantMove α J E v e w').map z
      ‖(x.1 - x'.1, ι x.2 - ι x'.2) - imageDeriv ι α J E v e Y z 0 (0, w - w')‖ ≤
        K * max ‖w‖ ‖w'‖ * ‖w - w'‖ := by
  obtain ⟨r, K, hr, hK⟩ := exists_forall_norm_imageDeriv_le hα hn hJ hE hv hι
  obtain ⟨r', hr', h1⟩ := exists_forall_isInvertible_normalDeriv hα hn hJ hE hv
  refine ⟨min r r', K, lt_min hr hr', fun z hz w w' hw hw' => ?_⟩
  have h2 (a : ℂ) (ha : a ∈ closedBall (0 : ℂ) (max ‖w‖ ‖w'‖)) : ‖a‖ < min r r' :=
    (mem_closedBall_zero_iff.1 ha).trans_lt (max_lt hw hw')
  have h3 (a : ℂ) (ha : a ∈ closedBall (0 : ℂ) (max ‖w‖ ‖w'‖)) : HasFDerivAt
      (fun w => (((constantMove α J E v e w).map z).1, ι ((constantMove α J E v e w).map z).2))
      ((imageDeriv ι α J E v e Y z a).comp (.inr ℝ ℂ ℂ)) a := by
    have h4 := hasMFDerivAt_image hι (u := planeMap ∅ fun w' => (constantMove α J E v e w').map z)
      (z := a) (((h1 z hz a ((h2 a ha).trans_le (min_le_right _ _))).1.comp a
        (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp))
    rw [imageDeriv, ContinuousLinearMap.comp_assoc, normalDeriv,
      ContinuousLinearMap.coprod_comp_inr]
    exact hasMFDerivAt_iff_hasFDerivAt.1 h4
  refine (convex_closedBall (0 : ℂ) (max ‖w‖ ‖w'‖)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (φ := (imageDeriv ι α J E v e Y z 0).comp (.inr ℝ ℂ ℂ))
      (fun a ha => (h3 a ha).hasFDerivWithinAt) (fun a ha => ?_)
        (mem_closedBall_zero_iff.2 (le_max_right _ _)) (mem_closedBall_zero_iff.2 (le_max_left _ _))
  obtain ⟨h4, h5, -⟩ := hK z hz a ((h2 a ha).trans_le (min_le_left _ _))
  rw [← ContinuousLinearMap.sub_comp]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_right
    (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ..)).trans (h5.trans ?_))
  exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 ha) ((norm_nonneg _).trans h4)

/-- The points of the normal discs are near the curve. -/
theorem exists_forall_norm_constantMove_sub_le (hι : ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ ι) :
    ∃ r K : ℝ, 0 < r ∧ ∀ z ∈ v.interior, ∀ w : ℂ, ‖w‖ < r →
      let x := (constantMove α J E v e w).map z
      ‖(x.1 - (v.map z).1, ι x.2 - ι (v.map z).2)‖ ≤ K * ‖w‖ := by
  obtain ⟨r, K, hr, hK⟩ := exists_forall_norm_imageDeriv_le hα hn hJ hE hv hι
  obtain ⟨r', K', hr', hK'⟩ := exists_forall_norm_constantMove_sub_sub_le hα hn hJ hE hv hι
  refine ⟨min r r', K + |K'| * r', lt_min hr hr', fun z hz w hw => ?_⟩
  have h1 := (hK z hz 0 (by simpa using hr)).1
  have h2 := hK' z hz w 0 (hw.trans_le (min_le_right _ _)) (by simpa using hr')
  rw [map_constantMove_zero hE, sub_zero, norm_zero, max_eq_left (norm_nonneg w)] at h2
  have h3 := (imageDeriv ι α J E v e Y z 0).le_of_opNorm_le h1 (0, w)
  rw [show ‖((0 : ℂ), w)‖ = ‖w‖ by simp [Prod.norm_mk]] at h3
  refine (norm_le_norm_sub_add _ (imageDeriv ι α J E v e Y z 0 (0, w))).trans ?_
  refine (add_le_add h2 h3).trans ?_
  have h4 : K' * ‖w‖ * ‖w‖ ≤ |K'| * r' * ‖w‖ := by
    gcongr
    exacts [le_abs_self _, (hw.trans_le (min_le_right _ _)).le]
  linarith

end Discs

end EmbeddedContact
