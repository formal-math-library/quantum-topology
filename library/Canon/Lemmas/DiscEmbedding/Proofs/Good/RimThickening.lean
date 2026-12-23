import Canon.Lemmas.DiscEmbedding.Proofs.Good.RimExtension
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.Arc
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.Push
import Mathlib.Analysis.Complex.OperatorNorm

/-!
# Thickened discs on a framed circle

An immersed disc which leaves a framed circle straight has a thickening which leaves the circle
turned some number of times and is the disc away from a thin collar. The thickening has a given
sign.

## Main results

* `DiscEmbedding.exists_rimThickening`: the thickening.
-/

open Set Filter Function Metric Module Manifold HandleCalculus.Wall
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace DiscEmbedding

/-- A map fixing the plane with positive determinant turns the fibre positively. -/
theorem fibrePart_pos {L : ℂ × ℂ →L[ℝ] ℂ × ℂ} (hL : ∀ a, L (a, 0) = (a, 0))
    (hdet : 0 < LinearMap.det (L : (ℂ × ℂ) →ₗ[ℝ] ℂ × ℂ)) :
    0 < (conj (L (0, 1)).2 * (L (0, Complex.I)).2).im := by
  set A : ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (L.comp (ContinuousLinearMap.inr ℝ ℂ ℂ)) with hA
  set P : ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).comp (L.comp (ContinuousLinearMap.inr ℝ ℂ ℂ)) with hP
  have hsplit : ∀ a v, L (a, v) = (a + P v, A v) := fun a v => by
    rw [show ((a, v) : ℂ × ℂ) = (a, 0) + (0, v) by simp, map_add, hL]
    simp [hA, hP, Prod.ext_iff]
  set F : ℝ → (ℂ × ℂ →L[ℝ] ℂ × ℂ) := fun t => (ContinuousLinearMap.id ℝ ℂ).prodMap A +
    t • ((ContinuousLinearMap.inl ℝ ℂ ℂ).comp (P.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)))
  have hFval : ∀ t a v, F t (a, v) = (a + t • P v, A v) := fun t a v => by
    simp [F]
  have hF1 : F 1 = L := ContinuousLinearMap.ext fun ⟨a, v⟩ => by rw [hFval, hsplit, one_smul]
  have hLinj : Injective L := by
    have : IsUnit (LinearMap.det (L : (ℂ × ℂ) →ₗ[ℝ] ℂ × ℂ)) := isUnit_iff_ne_zero.2 hdet.ne'
    exact (LinearMap.equivOfDetNeZero _ hdet.ne').injective
  have hne : ∀ t, LinearMap.det (F t : (ℂ × ℂ) →ₗ[ℝ] ℂ × ℂ) ≠ 0 := fun t h0 => by
    obtain ⟨⟨a, v⟩, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hFval, Prod.mk_eq_zero] at hv
    obtain ⟨h1, h2⟩ := hv
    have hv0 : v = 0 := by
      have := @hLinj (0, v) (P v, 0) (by rw [hsplit, hL, h2, zero_add])
      exact congrArg Prod.snd this
    subst hv0
    exact hne (by simpa using h1)
  have hpos : 0 < LinearMap.det (F 0 : (ℂ × ℂ) →ₗ[ℝ] ℂ × ℂ) := by
    have hcont : Continuous fun t => (F t).det :=
      ContinuousLinearMap.continuous_det.comp (continuous_const.add
        (continuous_id.smul continuous_const))
    by_contra hle
    obtain ⟨t, -, ht⟩ := isPreconnected_univ.intermediate_value (mem_univ (0 : ℝ))
      (mem_univ 1) hcont.continuousOn
      (show (0 : ℝ) ∈ Icc (F 0).det (F 1).det by
        rw [hF1]; exact ⟨not_lt.1 hle, hdet.le⟩)
    exact hne t ht
  have hF0 : (F 0 : (ℂ × ℂ) →ₗ[ℝ] ℂ × ℂ) = LinearMap.id.prodMap (A : ℂ →ₗ[ℝ] ℂ) :=
    LinearMap.ext fun ⟨a, v⟩ => by
      show F 0 (a, v) = (a, A v)
      rw [hFval, zero_smul, add_zero]
  rw [hF0, LinearMap.det_prodMap, LinearMap.det_id, one_mul,
    ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two] at hpos
  simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
    Matrix.cons_val_zero, Matrix.cons_val_one, ContinuousLinearMap.coe_coe] at hpos
  refine lt_of_lt_of_eq hpos ?_
  show _ = (conj (A 1) * A Complex.I).im
  simp
  ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] [T2Space M]
  {o : Orientation (𝓡∂ 4) M} {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))}

/-- An immersed disc has a thickening of positive sign. -/
theorem exists_positiveThickening {O : Set M} (hO : IsOpen O) (hOint : O ⊆ (𝓡∂ 4).interior M)
    {g : ℂ → M} (hgO : ∀ x, g x ∈ O)
    (himm : ∀ x ∈ closedBall (0 : ℂ) 3, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ g x ∧
      Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 4) g x)) :
    ∃ (G : ℂ × ℂ → M) (N : Set (ℂ × ℂ)), IsOpen N ∧
      closedBall (0 : ℂ) 2 ×ˢ ({0} : Set ℂ) ⊆ N ∧
      (∀ z ∈ N, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ G z) ∧ MapsTo G N O ∧
      ∀ x ∈ closedBall (0 : ℂ) 2, G (x, 0) = g x ∧
        (Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o G (x, 0) := by
  set T : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.smulLeft (Units.mk0 (3 / 2 : ℝ) (by norm_num)) with hT
  have hTn : ∀ x, ‖T x‖ = 3 / 2 * ‖x‖ := fun x => by
    show ‖(3 / 2 : ℝ) • x‖ = _
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  obtain ⟨H, N, hN, hsub, hH, hHO, hHg⟩ := exists_localDiffeomorph_thickening (h := g ∘ T) hO hOint
    (fun x => hgO _) fun x hx => by
      obtain ⟨h1, h2⟩ := himm (T x) (mem_closedBall_zero_iff.2 (by
        rw [hTn]; linarith [mem_closedBall_zero_iff.1 hx]))
      refine ⟨h1.comp x T.contDiff.contMDiff.contMDiffAt, ?_⟩
      rw [mfderiv_comp x (h1.mdifferentiableAt (by simp)) T.differentiableAt.mdifferentiableAt,
        mfderiv_eq_fderiv, T.fderiv]
      exact h2.comp T.injective
  set S : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ := T.symm.prodCongr (ContinuousLinearEquiv.refl ℝ ℂ)
  set G₁ : ℂ × ℂ → M := H ∘ S
  have hG₁ : ∀ z ∈ S ⁻¹' N, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ G₁ z := fun z hz =>
    IsLocalDiffeomorphAt.comp (f := S) (g := H) _ _ (isLocalDiffeomorphAt_of_injective_fderiv
      (Eventually.of_forall fun _ => S.contDiff.contDiffAt) (by rw [S.fderiv]; exact S.injective))
      (hH _ hz)
  have hball : ∀ x ∈ closedBall (0 : ℂ) 2, T.symm x ∈ ball (0 : ℂ) 2 := fun x hx => by
    have := hTn (T.symm x)
    rw [T.apply_symm_apply] at this
    rw [mem_ball_zero_iff]
    linarith [mem_closedBall_zero_iff.1 hx]
  have hN₁ : closedBall (0 : ℂ) 2 ×ˢ ({0} : Set ℂ) ⊆ S ⁻¹' N := fun z ⟨hx, h0⟩ =>
    hsub ⟨hball _ hx, h0⟩
  have hG₁g : ∀ x ∈ closedBall (0 : ℂ) 2, G₁ (x, 0) = g x := fun x hx => by
    show H (T.symm x, 0) = g x
    rw [hHg _ (hball x hx), comp_apply, T.apply_symm_apply]
  rcases Orientation.forall_preservesAt_or_forall_neg (Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν) o
    (n := ∞) (by simp)
    ((convex_closedBall (0 : ℂ) 2).isPreconnected.prod isPreconnected_singleton)
    (fun z hz => hG₁ z (hN₁ hz)) with hpos | hneg
  · exact ⟨G₁, S ⁻¹' N, hN.preimage S.continuous, hN₁, hG₁, fun z hz => hHO hz,
      fun x hx => ⟨hG₁g x hx, hpos _ ⟨hx, rfl⟩⟩⟩
  set F : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ := (ContinuousLinearEquiv.refl ℝ ℂ).prodCongr Complex.conjCLE
  have hF0 : ∀ x : ℂ, F (x, 0) = (x, 0) := fun x => by simp [F]
  refine ⟨G₁ ∘ F, F ⁻¹' (S ⁻¹' N), (hN.preimage S.continuous).preimage F.continuous,
    fun z hz => ?_, fun z hz => ?_, fun z hz => hHO hz, fun x hx => ⟨?_, ?_⟩⟩
  · obtain ⟨x, v⟩ := z
    obtain ⟨hx, rfl : v = 0⟩ := hz
    rw [mem_preimage, hF0]
    exact hN₁ ⟨hx, rfl⟩
  · exact IsLocalDiffeomorphAt.comp (f := F) (g := G₁) _ _
      (isLocalDiffeomorphAt_of_injective_fderiv (Eventually.of_forall fun _ =>
        F.contDiff.contDiffAt) (by rw [F.fderiv]; exact F.injective)) (hG₁ _ hz)
  · rw [comp_apply, hF0, hG₁g x hx]
  · refine preservesAt_comp_of_det_neg ?_ ?_ F.differentiableAt ?_
    · rw [hF0]; exact hneg _ ⟨hx, rfl⟩
    · rw [F.fderiv]
      show LinearMap.det ((LinearMap.id (R := ℝ) (M := ℂ)).prodMap (Complex.conjLIE.toLinearEquiv : ℂ →ₗ[ℝ] ℂ)) < 0
      rw [LinearMap.det_prodMap, LinearMap.det_id, Complex.det_conjLIE]
      norm_num
    · rw [hF0]; exact (hG₁ _ (hN₁ (show ((x, 0) : ℂ × ℂ) ∈ _ from ⟨hx, rfl⟩))).mdifferentiableAt (by simp)

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M]
  [T2Space M] in
/-- Without turns the model does not depend on the height. -/
theorem rimModel_zero (ε ε' : ℝ) (C : ℂ × ℂ → M) : rimModel 0 ε C = rimModel 0 ε' C := by
  ext z
  simp [rimModel, rimMap, rimTwist_zero]

/-- **A thickened disc on a framed circle.** An immersed disc which is the straight collar of the
framed circle `C` near the rim has a positive thickening with the collar turned `j` times, and
with the same core away from a thin collar. -/
theorem exists_rimThickening {C : ℂ × ℂ → M} (hC : IsTube (𝓡∂ 4) circlePeriods C)
    (hpos : (Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o (C ∘ collarSwap) 0)
    {O : Set M} (hO : IsOpen O) (hOint : O ⊆ (𝓡∂ 4).interior M)
    {g : ℂ → M} (hgO : ∀ x, g x ∈ O)
    (himm : ∀ x ∈ closedBall (0 : ℂ) 3, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ g x ∧
      Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 4) g x))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : ε₀ < 1)
    (hgC : ∀ x : ℂ, |1 - ‖x‖| ≤ ε₀ → g x = rimModel 0 ε₀ C (x, 0)) :
    ∃ (h : ℂ × ℂ → M) (r ε : ℝ) (j : ℤ), 0 < r ∧ 0 < ε ∧ ε ≤ ε₀ ∧
      (∀ z ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ h z ∧
        h z ∈ (𝓡∂ 4).interior M ∧
        (Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o h z) ∧
      (∀ x ∈ closedBall (0 : ℂ) 2, (1 - ‖x‖ < ε ∧ h (x, 0) = rimModel j ε C (x, 0)) ∨
        (ε / 2 < 1 - ‖x‖ ∧ h (x, 0) = g x)) ∧
      ∀ (s ρ : ℝ) (v : ℂ), ρ ≤ ε / 3 →
        h (((1 - ρ : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I), v) =
          turnCircle j C (⟨s, v.re⟩, ⟨ρ, v.im⟩) := by
  obtain ⟨G, N, hN, hsub, hG, hGO, hGg⟩ :=
    exists_positiveThickening (o := o) (ν := ν) hO hOint hgO himm
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  set Γ := rimModel 0 ε₀ C
  have hΓ : ∀ z : ℂ × ℂ, z.1 ≠ 0 → ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ Γ z := fun z hz =>
    hC.contMDiffAt_rimModel 0 ε₀ hz
  set N₀ : Set (ℂ × ℂ) := {z | z.1 ≠ 0}
  have hN₀ : IsOpen N₀ := isOpen_ne_fun continuous_fst continuous_const
  set L : Set (ℂ × ℂ) := sphere (0 : ℂ) 1 ×ˢ ({0} : Set ℂ)
  have hLN₀ : L ⊆ N₀ := fun z hz h0 => by
    have h1 := mem_sphere_zero_iff_norm.1 hz.1
    rw [show z.1 = 0 from h0, norm_zero] at h1
    exact zero_ne_one h1
  have hring : ∀ x : ℂ, |1 - ‖x‖| ≤ ε₀ → x ∈ closedBall (0 : ℂ) 2 := fun x hx => by
    rw [mem_closedBall_zero_iff]
    linarith [(abs_le.1 hx).1]
  have hrim : ∀ z ∈ L, z ∈ N ∧ G z = Γ z := by
    rintro ⟨x, v⟩ ⟨hx, rfl : v = 0⟩
    have h1 : |1 - ‖x‖| ≤ ε₀ := by rw [mem_sphere_zero_iff_norm.1 hx]; simpa using hε₀.le
    exact ⟨hsub ⟨hring x h1, rfl⟩, (hGg x (hring x h1)).1.trans (hgC x h1)⟩
  have hLc : IsCompact (Subtype.val ⁻¹' L : Set ↥N₀) :=
    Topology.IsEmbedding.subtypeVal.isCompact_iff.2 (by
      rw [image_preimage_eq_of_subset (by rwa [Subtype.range_coe])]
      exact (isCompact_sphere 0 1).prod isCompact_singleton)
  obtain ⟨V₁, ι, hLV, hι, hιeq⟩ := exists_lift_extension hN hG
    (ContinuousOn.comp_continuous (fun z hz => (hΓ z hz).continuousAt.continuousWithinAt)
      continuous_subtype_val (fun z : ↥N₀ => z.2)) hLc continuous_subtype_val.continuousOn
    (fun z hz => (hrim _ hz).1) fun z hz => (hrim _ hz).2
  set ξ : ℂ × ℂ → ℂ × ℂ := fun z => if h : z ∈ N₀ then ι ⟨z, h⟩ else z with hξ
  set V : Set (ℂ × ℂ) := Subtype.val '' V₁
  have hV : IsOpen V := hN₀.isOpenMap_subtype_val _ hι.isOpen
  have hVN₀ : V ⊆ N₀ := fun z ⟨y, _, hy⟩ => hy ▸ y.2
  have hlift : IsLiftOn G N Γ V ξ := by
    refine ⟨hV, ?_, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      refine ContinuousAt.continuousWithinAt ?_
      refine (hN₀.isOpenEmbedding_subtypeVal.continuousAt_iff).1
        ((hι.continuousOn.continuousAt (hι.isOpen.mem_nhds hz)).congr ?_)
      exact Eventually.of_forall fun y => by simp [hξ]
    · rintro _ ⟨z, hz, rfl⟩
      simp only [hξ, dif_pos z.2]
      exact hι.mapsTo hz
    · rintro _ ⟨z, hz, rfl⟩
      simp only [hξ, dif_pos z.2]
      exact hι.apply_eq z hz
  have hξs : ContDiffOn ℝ ∞ ξ V := fun z hz =>
    contMDiffWithinAt_iff_contDiffWithinAt.1 ((hlift.contMDiffWithinAt (s := univ) hG hz
      (hΓ z (hVN₀ hz)).contMDiffWithinAt).mono (subset_univ _))
  -- the reading fixes the plane near the rim
  set U₀ : Set ℂ := interior {y | ((y, 0) : ℂ × ℂ) ∈ V ∧ ξ (y, 0) = (y, 0) ∧
    y ∈ closedBall (0 : ℂ) 2}
  have hU₀e : sphere (0 : ℂ) 1 ⊆ U₀ := fun x hx => by
    have hzL : ((x, 0) : ℂ × ℂ) ∈ L := ⟨hx, rfl⟩
    have hz₀ := hLN₀ hzL
    have hzV : ((x, 0) : ℂ × ℂ) ∈ V := ⟨⟨_, hz₀⟩, hLV hzL, rfl⟩
    have hξx : ξ (x, 0) = (x, 0) := by simp only [hξ, dif_pos hz₀]; exact hιeq hzL
    obtain ⟨Φ, hzΦ, hΦ⟩ := hG _ (hrim _ hzL).1
    have hc : ContinuousAt (fun y : ℂ => (y, (0 : ℂ))) x := by fun_prop
    have hξc : ContinuousAt (fun y : ℂ => ξ (y, 0)) x :=
      (hlift.continuousOn.continuousAt (hV.mem_nhds hzV)).comp (f := fun y : ℂ => (y, (0 : ℂ))) hc
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hc.preimage_mem_nhds (hV.mem_nhds hzV),
      hc.preimage_mem_nhds (Φ.open_source.mem_nhds hzΦ),
      hξc.preimage_mem_nhds (Φ.open_source.mem_nhds (by rwa [hξx])),
      (continuous_abs.comp (continuous_const.sub continuous_norm)).continuousAt.preimage_mem_nhds
        (isOpen_Iio.mem_nhds (show |1 - ‖x‖| < ε₀ by
          rw [mem_sphere_zero_iff_norm.1 hx]; simpa using hε₀))] with y h1 h2 h3 h4
    refine ⟨h1, Φ.toPartialEquiv.injOn h3 h2 ?_, hring y (le_of_lt h4)⟩
    rw [← hΦ h3, ← hΦ h2, hlift.apply_eq _ h1, (hGg y (hring y (le_of_lt h4))).1]
    exact (hgC y (le_of_lt h4)).symm
  have hU₀0 : ∀ x ∈ U₀, x ≠ 0 := fun x hx => hVN₀ (interior_subset hx).1
  -- the normal part is positive
  set A : ℂ → ℂ →L[ℝ] ℂ := fun x => (ContinuousLinearMap.snd ℝ ℂ ℂ).comp
    ((fderiv ℝ ξ (x, 0)).comp (ContinuousLinearMap.inr ℝ ℂ ℂ))
  have hApos : ∀ x ∈ U₀, 0 < (conj (A x 1) * A x Complex.I).im := fun x hx => by
    obtain ⟨hxV, hξx, hx2⟩ := interior_subset hx
    have hd := ((hξs.contDiffAt (hV.mem_nhds hxV)).differentiableAt (by simp)).hasFDerivAt
    refine fibrePart_pos (fun a => ?_) ?_
    · have h1 := hd.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x (0 : ℂ))
      have h2 : HasFDerivAt (fun y : ℂ => ((y, 0) : ℂ × ℂ)) (ContinuousLinearMap.inl ℝ ℂ ℂ) x :=
        hasFDerivAt_prodMk_left x (0 : ℂ)
      exact congrArg (fun L : ℂ →L[ℝ] ℂ × ℂ => L a) ((h1.congr_of_eventuallyEq
        (eventually_of_mem (isOpen_interior.mem_nhds hx)
          fun y hy => ((interior_subset hy).2.1).symm)).unique h2)
    · have hΓpos := hC.preservesAt_rimModel hdim (j := 0) hε₀ o hpos (hU₀0 x hx)
      have hξpos : (Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt
          (Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν) ξ (x, 0) := by
        refine Orientation.PreservesAt.of_comp_left (g := G) (o'' := o) ?_
          (hΓpos.congr_of_eventuallyEq (eventually_of_mem (hV.mem_nhds hxV)
            fun y hy => (hlift.apply_eq y hy).symm)) ?_ hd.differentiableAt.mdifferentiableAt
        · rw [hξx]; exact (hGg x hx2).2
        · rw [hξx]; exact (hG _ (hsub (show ((x, 0) : ℂ × ℂ) ∈ _ from ⟨hx2, rfl⟩))).mdifferentiableAt (by simp)
      obtain ⟨T₀, hT, hTo⟩ := hξpos
      let T : (ℂ × ℂ) ≃ₗ[ℝ] ℂ × ℂ := T₀
      have hTd : (T : (ℂ × ℂ) →ₗ[ℝ] ℂ × ℂ) = (fderiv ℝ ξ (x, 0) : (ℂ × ℂ) →ₗ[ℝ] ℂ × ℂ) :=
        LinearMap.ext fun v => by
          refine (hT v).trans ?_
          rw [mfderiv_eq_fderiv]
          rfl
      rw [← hTd]
      exact (Orientation.PreservesAt.reindex_map_eq_self_iff T T.finrank_eq ν).1 hTo
  have hAs : ContDiffOn ℝ ∞ A U₀ := by
    refine contDiffOn_const.clm_comp (ContDiffOn.clm_comp ?_ contDiffOn_const)
    exact (hξs.fderiv_of_isOpen hV (by simp)).comp (contDiff_id.prodMk contDiff_const).contDiffOn
      fun x hx => (interior_subset hx).1
  obtain ⟨j, B, hB, hBinj, hBA⟩ := exists_rimExtension isOpen_interior hU₀e hAs hApos
  obtain ⟨W, hW', hWe, hWA⟩ : ∃ W, IsOpen W ∧ sphere (0 : ℂ) 1 ⊆ W ∧
      ∀ x ∈ W, (∀ v, B x v = A x (rimPhase j x * v)) ∧ x ∈ U₀ := by
    obtain ⟨W, hW, hWsub⟩ := eventually_nhdsSet_iff_exists.1 hBA
    exact ⟨W ∩ U₀, hW.inter isOpen_interior, subset_inter hWsub.1 hU₀e,
      fun x hx => ⟨hWsub.2 x hx.1, hx.2⟩⟩
  obtain ⟨K, hK, heK, hKW⟩ := exists_compact_between (isCompact_sphere (0 : ℂ) 1) hW' hWe
  obtain ⟨K', hK', hKK', hK'W⟩ := exists_compact_between hK hW' hKW
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := (⊤ : ℕ∞))
    𝓘(ℝ, ℂ) isOpen_interior.isClosed_compl hK.isClosed
    (disjoint_left.2 fun x h h' => h (hKK' h'))
  set τ : ℂ × ℂ → ℂ × ℂ := fun z => (z.1, rimPhase j z.1 * z.2) with hτdef
  set Ξ : ℂ × ℂ → ℂ × ℂ := fun z => χ z.1 • ξ (τ z) + (1 - χ z.1) • (z.1, B z.1 z.2) with hΞdef
  have hW0 : ∀ x ∈ W, x ≠ 0 := fun x hx => hU₀0 x (hWA x hx).2
  have hWfix : ∀ x ∈ W, ((x, 0) : ℂ × ℂ) ∈ V ∧ ξ (x, 0) = (x, 0) := fun x hx =>
    ⟨(interior_subset (hWA x hx).2).1, (interior_subset (hWA x hx).2).2.1⟩
  have hτs : ∀ z : ℂ × ℂ, z.1 ∈ W → ContDiffAt ℝ ∞ τ z := fun z hz =>
    contDiffAt_fst.prodMk (((contDiffAt_rimPhase j (hW0 _ hz)).comp z contDiffAt_fst).mul
      contDiffAt_snd)
  have hτ0 : ∀ x : ℂ, τ (x, 0) = (x, 0) := fun x => by simp [hτdef]
  have hχs : ContDiff ℝ ∞ χ := χ.contMDiff.contDiff
  have hlin : ContDiff ℝ ∞ fun z : ℂ × ℂ => (z.1, B z.1 z.2) :=
    contDiff_fst.prodMk ((hB.comp contDiff_fst).clm_apply contDiff_snd)
  have hΞs : ∀ x : ℂ, ∀ᶠ z in 𝓝 ((x, 0) : ℂ × ℂ), ContDiffAt ℝ ∞ Ξ z := fun x => by
    by_cases hx : x ∈ K'
    · have hxW := hK'W hx
      have hxV : τ (x, 0) ∈ V := (hτ0 x).symm ▸ (hWfix x hxW).1
      filter_upwards [(hW'.preimage continuous_fst).mem_nhds (x := ((x, 0) : ℂ × ℂ)) hxW,
        (hτs (x, 0) hxW).continuousAt.preimage_mem_nhds (hV.mem_nhds hxV)] with z hz hzV
      exact ((hχs.contDiffAt.comp z contDiffAt_fst).smul
        ((hξs.contDiffAt (hV.mem_nhds hzV)).comp z (hτs z hz))).add
        ((contDiffAt_const.sub (hχs.contDiffAt.comp z contDiffAt_fst)).smul hlin.contDiffAt)
    · filter_upwards [(hK'.isClosed.isOpen_compl.preimage continuous_fst).mem_nhds
        (x := ((x, 0) : ℂ × ℂ)) hx] with z hz
      refine hlin.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(hK'.isClosed.isOpen_compl.preimage continuous_fst).mem_nhds hz] with y hy
      simp [hΞdef, show χ y.1 = 0 from hχ0 fun h => hy (interior_subset h)]
  have hΞ0 : ∀ x : ℂ, Ξ (x, 0) = (x, 0) := fun x => by
    by_cases hx : x ∈ K'
    · simp only [hΞdef, hτ0, (hWfix x (hK'W hx)).2, map_zero]
      rw [← add_smul, add_sub_cancel, one_smul]
    · simp [hΞdef, show χ x = 0 from hχ0 fun h => hx (interior_subset h)]
  have hΞinj : ∀ x : ℂ, Injective (fderiv ℝ Ξ (x, 0)) := fun x => by
    have hd := ((hΞs x).self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have hplane : ∀ a, fderiv ℝ Ξ (x, 0) (a, 0) = (a, 0) := fun a => by
      have h1 := (hd.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x (0 : ℂ))).congr_of_eventuallyEq
        (f₁ := fun y : ℂ => ((y, 0) : ℂ × ℂ)) (Eventually.of_forall fun y => by simp [hΞ0])
      exact congrArg (fun L : ℂ →L[ℝ] ℂ × ℂ => L a) (h1.unique (hasFDerivAt_prodMk_left x (0 : ℂ)))
    have hnormal : ∀ v, (fderiv ℝ Ξ (x, 0) (0, v)).2 = B x v := fun v => by
      have h2 := ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp _ hd).comp (0 : ℂ)
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) x (0 : ℂ))
      refine congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (h2.unique ?_)
      by_cases hx : x ∈ K'
      · have hxW := hK'W hx
        have hξd := ((hξs.contDiffAt (hV.mem_nhds (hWfix x hxW).1)).differentiableAt
          (by simp)).hasFDerivAt
        have h3 : HasFDerivAt (fun u : ℂ => (ξ (x, rimPhase j x * u)).2)
            ((A x).comp (ContinuousLinearMap.mul ℝ ℂ (rimPhase j x))) 0 := by
          have h1 : HasFDerivAt (fun p => (ξ p).2)
              ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (fderiv ℝ ξ (x, 0)))
              ((fun u : ℂ => ((x, rimPhase j x * u) : ℂ × ℂ)) 0) := by
            simp only [mul_zero]
            exact (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp _ hξd
          refine (HasFDerivAt.comp (f := fun u : ℂ => ((x, rimPhase j x * u) : ℂ × ℂ)) (0 : ℂ) h1
            ((hasFDerivAt_const x (0 : ℂ)).prodMk
              (ContinuousLinearMap.mul ℝ ℂ (rimPhase j x)).hasFDerivAt)).congr_fderiv ?_
          ext v; simp [A]
        refine ((h3.const_smul (χ x)).add (((B x).hasFDerivAt (x := 0)).const_smul (1 - χ x))
          |>.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
        · refine ContinuousLinearMap.ext fun u => ?_
          show χ x • A x (rimPhase j x * u) + (1 - χ x) • B x u = B x u
          rw [← (hWA x hxW).1 u, ← add_smul, add_sub_cancel, one_smul]
        · simp [hΞdef, hτdef]
      · refine (B x).hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
        simp [hΞdef, show χ x = 0 from hχ0 fun h => hx (interior_subset h)]
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, v⟩ hav
    have hsplit : fderiv ℝ Ξ (x, 0) (a, v) = (a, 0) + fderiv ℝ Ξ (x, 0) (0, v) := by
      conv_lhs => rw [show ((a, v) : ℂ × ℂ) = (a, 0) + (0, v) by simp, map_add, hplane]
    rw [hsplit] at hav
    have hv : v = 0 := by
      refine hBinj x ?_
      rw [map_zero, ← hnormal]
      simpa using congrArg Prod.snd hav
    subst hv
    simpa [show ((0 : ℂ), (0 : ℂ)) = 0 from rfl, Prod.ext_iff] using hav
  -- a thin collar
  obtain ⟨d, hd, hdK⟩ := (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open
    isOpen_interior heK
  set ε := min ε₀ (d / 2) with hεdef
  have hε : 0 < ε := lt_min hε₀ (half_pos hd)
  have hεle : ε ≤ ε₀ := min_le_left _ _
  have hband : ∀ x : ℂ, |1 - ‖x‖| ≤ ε → x ∈ interior K := fun x hx => by
    have hn : ‖x‖ ≠ 0 := fun h => by
      rw [h, sub_zero, abs_one] at hx
      linarith
    refine hdK (mem_thickening_iff.2 ⟨(‖x‖⁻¹ : ℝ) • x, ?_, ?_⟩)
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    · rw [dist_eq_norm, show x - (‖x‖⁻¹ : ℝ) • x = (1 - ‖x‖⁻¹ : ℝ) • x by
        rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs]
      rw [show |1 - ‖x‖⁻¹| * ‖x‖ = |1 - ‖x‖| by
        rw [abs_sub_comm 1 ‖x‖, ← abs_norm x, ← abs_mul, abs_norm]; congr 1; field_simp]
      linarith [min_le_right ε₀ (d / 2)]
  set h : ℂ × ℂ → M := fun z =>
    if 1 - ‖z.1‖ < 5 * ε / 6 then rimModel j ε C z else G (Ξ z) with hh
  have hhg : ∀ x : ℂ, ¬ (1 - ‖x‖ < 5 * ε / 6) → x ∈ closedBall (0 : ℂ) 2 ∧ h (x, 0) = g x :=
    fun x hx => by
      have hx2 : x ∈ closedBall (0 : ℂ) 2 := mem_closedBall_zero_iff.2 (by linarith [not_lt.1 hx])
      exact ⟨hx2, by simp only [hh, if_neg hx, hΞ0, (hGg x hx2).1]⟩
  have hdist : Continuous fun z : ℂ × ℂ => 1 - ‖z.1‖ := continuous_const.sub continuous_fst.norm
  have hmodel : ∀ x : ℂ, 1 - ‖x‖ < ε → h =ᶠ[𝓝 (x, 0)] rimModel j ε C := fun x hx => by
    rcases lt_or_ge (1 - ‖x‖) (5 * ε / 6) with h1 | h1
    · filter_upwards [hdist.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds h1)] with z hz
      simp only [hh, if_pos (show 1 - ‖z.1‖ < 5 * ε / 6 from hz)]
    have hxK : x ∈ interior K := hband x (abs_le.2 ⟨by linarith, hx.le⟩)
    have hxW : x ∈ W := hKW (interior_subset hxK)
    filter_upwards [(isOpen_interior.preimage continuous_fst).mem_nhds (x := ((x, 0) : ℂ × ℂ)) hxK,
      (hτs (x, 0) hxW).continuousAt.preimage_mem_nhds (hV.mem_nhds (by
        rw [hτ0]; exact (hWfix x hxW).1)),
      hdist.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds
        (show 2 * ε / 3 < 1 - ‖x‖ by linarith))] with z hzK hzV hz
    simp only [hh]
    split_ifs
    · rfl
    rw [show Ξ z = ξ (τ z) by simp [hΞdef, show χ z.1 = 1 from hχ1 (interior_subset hzK)],
      hlift.apply_eq _ hzV, IsTube.rimModel_of_ge j hε (hW0 _ (hKW (interior_subset hzK)))
        (le_of_lt hz), rimModel_zero ε ε₀]
  have hinner : ∀ x : ℂ, 5 * ε / 6 < 1 - ‖x‖ → h =ᶠ[𝓝 (x, 0)] fun z => G (Ξ z) := fun x hx => by
    filter_upwards [hdist.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hx)] with z hz
    simp only [hh, if_neg (not_lt.2 (le_of_lt (show 5 * ε / 6 < 1 - ‖z.1‖ from hz)))]
  have hpt : ∀ x ∈ closedBall (0 : ℂ) 2, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ h (x, 0) ∧
      ∀ᶠ z in 𝓝 ((x, 0) : ℂ × ℂ), h z ∈ (𝓡∂ 4).interior M := fun x hx => by
    rcases lt_or_ge (1 - ‖x‖) ε with h1 | h1
    · have hx0 : x ≠ 0 := fun e => by
        rw [e, norm_zero, sub_zero] at h1
        linarith
      refine ⟨(hC.isLocalDiffeomorphAt_rimModel hdim hε hx0).congr_of_eventuallyEq (hmodel x h1),
        (hmodel x h1).mono fun z hz => ?_⟩
      rw [hz]
      exact hC.mem_interior _
    · have hΞd : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ Ξ (x, 0) :=
        isLocalDiffeomorphAt_of_injective_fderiv (hΞs x) (hΞinj x)
      have hxN : Ξ (x, 0) ∈ N := by rw [hΞ0]; exact hsub ⟨hx, rfl⟩
      have he := hinner x (by linarith)
      refine ⟨(IsLocalDiffeomorphAt.comp (f := Ξ) (g := G) _ _ hΞd (hG _ hxN)
        ).congr_of_eventuallyEq he, ?_⟩
      filter_upwards [he, hΞd.contMDiffAt.continuousAt.preimage_mem_nhds (hN.mem_nhds hxN)]
        with z hz hzN
      rw [hz]
      exact hOint (hGO hzN)
  have hsign : ∀ x ∈ closedBall (0 : ℂ) 2,
      (Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o h (x, 0) := fun x hx =>
    Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      ((convex_closedBall (0 : ℂ) 2).isPreconnected.prod isPreconnected_singleton)
      (fun z hz => by rw [show z = (z.1, 0) from Prod.ext rfl hz.2]; exact (hpt z.1 hz.1).1)
      (x₀ := ((1 : ℂ), (0 : ℂ))) ⟨by simp, rfl⟩
      ((hC.preservesAt_rimModel hdim hε o hpos one_ne_zero).congr_of_eventuallyEq
        (hmodel 1 (by simpa using hε)).symm) ⟨hx, rfl⟩
  have hev : ∀ z ∈ closedBall (0 : ℂ) 2 ×ˢ ({0} : Set ℂ), ∀ᶠ y in 𝓝 z,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ h y ∧ h y ∈ (𝓡∂ 4).interior M ∧
        (Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o h y := by
    rintro ⟨x, v⟩ ⟨hx, rfl : v = 0⟩
    obtain ⟨⟨Φ, hxΦ, hΦ⟩, hint⟩ := hpt x hx
    filter_upwards [Φ.open_source.mem_nhds hxΦ, hint,
      (hsign x hx).eventually ((hpt x hx).1.contMDiffAt.of_le (by simp))] with y hy h1 h2
    exact ⟨⟨Φ, hy, hΦ⟩, h1, h2⟩
  obtain ⟨U', V', hU', hV', hsU, hsV, hUV⟩ := generalized_tube_lemma (isCompact_closedBall (0 : ℂ) 2)
    isCompact_singleton isOpen_interior (fun z hz => mem_interior_iff_mem_nhds.2 (hev z hz))
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hV' 0 (hsV rfl)
  refine ⟨h, r, ε, j, hr, hε, hεle, fun z hz => ?_, fun x hx => ?_, fun s ρ v hρ => ?_⟩
  · have := interior_subset (hUV ⟨hsU (ball_subset_closedBall hz.1), hrV hz.2⟩)
    exact this
  · rcases lt_or_ge (1 - ‖x‖) (5 * ε / 6) with h1 | h1
    · exact Or.inl ⟨by linarith, by simp [hh, h1]⟩
    · exact Or.inr ⟨by linarith, (hhg x (not_lt.2 h1)).2⟩
  · have hn : ‖((1 - ρ : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I)‖ = 1 - ρ := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    simp only [hh, hn, if_pos (show 1 - (1 - ρ) < 5 * ε / 6 by linarith)]
    exact hC.rimModel_of_le j hε (p := ((⟨s, ρ⟩ : ℂ), v)) hρ
      (show ρ < 1 by linarith)

end DiscEmbedding
