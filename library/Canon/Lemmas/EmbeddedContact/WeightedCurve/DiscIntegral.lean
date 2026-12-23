/-
The integral over a disc of a spread out holomorphic curve.
-/
import Canon.Lemmas.Analysis.SignedAreaFormula
import Canon.Lemmas.EmbeddedContact.Index.Coordinates
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CurveCount
import Canon.Lemmas.EmbeddedContact.WeightedCurve.FourForm
import Canon.Lemmas.EmbeddedContact.WeightedCurve.InverseBox
import Canon.Lemmas.EmbeddedContact.WeightedCurve.PiecesInBoxes
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Positivity
import Canon.Lemmas.EmbeddedContact.WeightedCurve.SimplePoints
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Integrals over discs are numbers of intersections

The two-form dual to a holomorphic curve, spread out with a density, has an integral over each disc
whose boundary is far from the curve. By the area formula with signs it is the mean value of the
numbers of intersections of the curve with translates of the disc, and all these are equal.

## Main results

* `EmbeddedContact.IsBox.jacobianSign_eq`: the signs of intersections in coordinates.
* `EmbeddedContact.sum_finsum_sign_det_eq`: intersections are counted in pieces.
* `EmbeddedContact.hasDiscIntegral_of_isChartPartition`: the integral over a disc.
-/

open scoped Manifold ContDiff Topology
open Complex Set Filter Function Metric Manifold3 MeasureTheory SignedZeros FarFloer.Taubes

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {o : Manifold.Orientation (𝓡 3) M}
  {W : Set (ℂ × ℂ)} {Φ : ℂ × ℂ → ℝ × M} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K : ℝ}

/-- Coordinates preserve the orientation. -/
theorem IsBox.volume_pos (h : IsBox X W Φ J) (hX : IsTamedStructure α X)
    (hJ : IsNearlyStandard J K W) {p : ℂ × ℂ} (hp : p ∈ W) :
    0 < volume α (Φ p).2 (boxDeriv Φ p ∘ pairBasis) := by
  let f : (ℂ × ℂ) [⋀^Fin 4]→ₗ[ℝ] ℝ :=
    (volumeForm α (Φ p).2).toAlternatingMap.compLinearMap (boxDeriv Φ p).toLinearMap
  have hf (w : Fin 4 → ℂ × ℂ) : f w = volume α (Φ p).2 (boxDeriv Φ p ∘ w) :=
    volumeForm_apply _ _
  have h1 (w : Fin 4 → ℂ × ℂ) : f w = f pairBasis * fourForm w := by
    have h1 : fourForm pairBasis = 1 := by
      rw [pairBasis_eq, fourForm_apply, fourDet_eq]
      simp
    have h2 : fourForm w = fourForm pairBasis * pairBasis.det w :=
      congrArg (fun g : (ℂ × ℂ) [⋀^Fin 4]→ₗ[ℝ] ℝ => g w)
        (fourForm.toAlternatingMap.eq_smul_basis_det pairBasis)
    rw [h2, h1, one_mul]
    exact congrArg (fun g : (ℂ × ℂ) [⋀^Fin 4]→ₗ[ℝ] ℝ => g w) (f.eq_smul_basis_det pairBasis)
  have h2 : 0 < f ![(1, 0), J p (1, 0), (0, 1), J p (0, 1)] := by
    have h3 := hX.volume_pos (Φ p).2 (u := boxDeriv Φ p (1, 0)) (v := boxDeriv Φ p (0, 1))
      (fun h0 => ?_) fun a b h0 => ?_
    · rw [hf]
      refine h3.trans_eq (congrArg _ (funext fun i => ?_))
      fin_cases i
      · rfl
      · exact (h.boxDeriv_apply p hp _).symm
      · rfl
      · exact (h.boxDeriv_apply p hp _).symm
    · simpa using congrArg Prod.fst (h.injective_boxDeriv p hp (h0.trans (map_zero _).symm))
    · rw [← h.boxDeriv_apply p hp, ← map_smul, ← map_smul, ← map_add] at h0
      have h4 := h.injective_boxDeriv p hp h0
      have h5 := (norm_fst_le _).trans (hJ.norm_sub_smul_le p hp (1, 0))
      have h6 := congrArg (fun x : ℂ × ℂ => x.1.im) h4
      have h7 := (abs_le.1 ((abs_im_le_norm _).trans h5)).1
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, real_smul, mul_one, add_im, ofReal_im,
        im_ofReal_mul, zero_add, Prod.fst_sub, sub_im, I_im, Prod.norm_mk, norm_one, norm_zero]
        at h6 h7
      obtain rfl : b = 0 := by
        refine (mul_eq_zero.1 h6.symm).resolve_right fun h8 => ?_
        norm_num [h8] at h7
      simpa using congrArg Prod.snd h4
  rw [h1, fourForm_apply] at h2
  rw [← hf]
  exact pos_of_mul_pos_left h2 (fourDet_nonneg (hJ.apply_apply p hp) (hJ.norm_sub_smul_le p hp) _ _)

/-- **Intersections in coordinates**: signs of determinants. -/
theorem IsBox.jacobianSign_eq (h : IsBox X W Φ J) (hW : IsOpen W) (hX : IsTamedStructure α X)
    (hJ : IsNearlyStandard J K W) {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) ω S] {G : ℂ → ℂ × ℂ} {g : S → ℝ × M} {r : ℂ × S}
    (hG : ContDiffAt ℝ ∞ G r.1) (hGW : G r.1 ∈ W)
    (hg : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g r.2) (he : Φ (G r.1) = g r.2) :
    jacobianSign pairChart (fun r : ℂ × S => invFunOn Φ W (g r.2) - G r.1) r =
      intersectionSign α (Φ ∘ G) g r.1 r.2 := by
  have hΦG : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (Φ ∘ G) r.1 :=
    (h.contMDiffOn.contMDiffAt (hW.mem_nhds hGW)).comp r.1 hG.contMDiffAt
  rw [← jacobianSign_coordinates (Θ := h.chart hW)
    (fun x hx => (h.contMDiffAt_invFunOn hW hx).contMDiffWithinAt) h.contMDiffOn (fun q hq => ?_)
    (hΦG.of_le (by simp)) (hg.of_le (by simp)) he (mem_image_of_mem Φ hGW)]
  · refine isOrientedAtlas_pairChart.jacobianSign_congr ?_
    filter_upwards [(hG.continuousAt.comp (f := Prod.fst) continuousAt_fst).eventually_mem
      (hW.mem_nhds hGW)] with r' hr'
    exact congrArg (invFunOn Φ W (g r'.2) - ·) (h.injOn.leftInvOn_invFunOn hr').symm
  · have h1 := (h.contMDiffOn.contMDiffAt (hW.mem_nhds hq)).mdifferentiableAt (by simp)
    refine (h.volume_pos hX hJ hq).trans_eq (congrArg (volume α (Φ q).2) (funext fun i => ?_))
    rw [comp_apply, pairBasis_eq, boxDeriv, ← mfderiv_eq_fderiv]
    exact congrArg (fun L : ℂ × ℂ →L[ℝ] ℝ × Space => L _)
      (mfderiv_prodMk (mdifferentiableAt_fst.comp q h1) (mdifferentiableAt_snd.comp q h1)).symm

omit [IsManifold (𝓡 3) ∞ M] in
/-- Intersections with a disc do not change under small translations. -/
theorem IsBox.exists_add_const (h : IsBox X W Φ J) (hW : IsOpen W) {Z : Set (ℝ × M)}
    {c : (ℂ → ℝ × M) → ℤ} (hc : IsDiscCount Z c) {D : ℂ → ℂ × ℂ} (hD : ContDiff ℝ ∞ D) {y : ℂ × ℂ}
    (hy : ∀ z, ‖z‖ ≤ 1 → ∀ t ∈ Icc (0 : ℝ) 1, D z + t • y ∈ W)
    (hb : ∀ z, ‖z‖ = 1 → ∀ t ∈ Icc (0 : ℝ) 1, Φ (D z + t • y) ∉ Z) :
    ∃ G : ℂ → ℂ × ℂ, ContDiff ℝ ∞ G ∧ (∀ z, G z ∈ W) ∧
      (∀ z, ‖z‖ ≤ 1 → G =ᶠ[𝓝 z] fun z => D z + y) ∧ c (Φ ∘ D) = c (Φ ∘ G) := by
  let V : Set ℂ := {z | ∀ t ∈ Icc (0 : ℝ) 1, D z + t • y ∈ W}
  have hV : IsOpen V := isOpen_iff_eventually.2 fun z hz =>
    isCompact_Icc.eventually_forall_of_forall_eventually fun t ht =>
      (((hD.continuous.comp continuous_fst).add (continuous_snd.smul continuous_const)).tendsto
        (z, t)).eventually_mem (hW.mem_nhds (hz t ht))
  obtain ⟨r, hr, hrV, hr1⟩ := exists_contDiff_eventuallyEq_id hV
    fun z hz => hy z (mem_closedBall_zero_iff.1 hz)
  have h1 (z : ℂ) (hz : ‖z‖ ≤ 1) : r z = z := (hr1 z hz).self_of_nhds
  let τ := Real.smoothTransition
  have hτ (t : ℝ) : τ t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hτ0 : τ 0 = 0 := Real.smoothTransition.zero
  have hτ1 : τ 1 = 1 := Real.smoothTransition.one
  let H (q : ℝ × ℂ) : ℝ × M := Φ (D (r q.2) + τ q.1 • y)
  have hH : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ H :=
    h.contMDiffOn.comp_contMDiff (ContDiff.contMDiff ((hD.comp (hr.comp contDiff_snd)).add
      ((Real.smoothTransition.contDiff.comp contDiff_fst).smul contDiff_const)))
      fun q => hrV q.2 _ (hτ q.1)
  refine ⟨fun z => D (r z) + y, (hD.comp hr).add contDiff_const, fun z => ?_, fun z hz => ?_, ?_⟩
  · simpa using hrV z 1 ⟨zero_le_one, le_rfl⟩
  · exact (hr1 z hz).mono fun w hw => by simp only [hw, id]
  · have h2 := hc.eq_of_homotopy H hH fun t _ z hz => by
      simpa only [H, h1 z hz.le] using hb z hz _ (hτ t)
    simp only [H, hτ0, hτ1, zero_smul, add_zero, one_smul] at h2
    refine (hc.eq_of_eqOn _ _ fun z hz => ?_).trans h2
    simp only [comp_apply, h1 z (mem_closedBall_zero_iff.1 hz)]

variable {u : Parametrisation M} {N : ℕ} {b : Fin N → u.Domain} {A : Fin N → Set u.Domain}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
theorem IsChartPartition.subset_source (hA : IsChartPartition b A) (j : Fin N) :
    A j ⊆ (chartAt ℂ (b j)).source := by
  obtain ⟨K, -, h1, h2⟩ := hA.exists_isCompact j
  exact h1.trans h2

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The pieces of a surface without the punctures. -/
theorem IsChartPartition.measurableSet_sdiff (hA : IsChartPartition b A) (j : Fin N) :
    MeasurableSet (chartAt ℂ (b j) '' (A j \ u.punctures)) := by
  rw [← sdiff_self_inter, ((chartAt ℂ (b j)).injOn.mono
    (hA.subset_source j)).image_sdiff_subset inter_subset_left]
  exact (hA.measurableSet j).diff
    ((u.punctures.finite_toSet.inter_of_right _).image _).measurableSet

/-- The part of a piece of a curve over a compact set lies in a compact part of the chart. -/
theorem Parametrisation.IsTamedCurve.exists_isCompact_chart [T2Space M] (hu : u.IsTamedCurve α X)
    (hA : IsChartPartition b A) {L : Set (ℝ × M)} (hL : IsCompact L) (j : Fin N) :
    ∃ L', IsCompact L' ∧
      L' ⊆ (chartAt ℂ (b j)).target ∩ (chartAt ℂ (b j)).symm ⁻¹' (u.interior ∩ u.map ⁻¹' L) ∧
      ∀ ζ ∈ chartAt ℂ (b j) '' (A j \ u.punctures), u.map ((chartAt ℂ (b j)).symm ζ) ∈ L →
        ζ ∈ L' := by
  obtain ⟨R, hR⟩ := hL.exists_bound_of_continuousOn continuous_fst.continuousOn
  obtain ⟨K, hK, hAK, hKs⟩ := hA.exists_isCompact j
  have := hu.2.1
  let B : Set u.Domain := {w ∈ u.interior | |(u.map w).1| ≤ R}
  have h1 : IsClosed (B ∩ u.map ⁻¹' L) := (hu.2.2.2.2.1.continuousOn.mono fun w hw =>
    hw.1).preimage_isClosed_of_isClosed (hu.isCompact_height R).isClosed hL.isClosed
  refine ⟨chartAt ℂ (b j) '' (K ∩ (B ∩ u.map ⁻¹' L)), (hK.inter_right h1).image_of_continuousOn
    ((chartAt ℂ (b j)).continuousOn.mono (inter_subset_left.trans hKs)), ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    refine ⟨(chartAt ℂ (b j)).map_source (hKs hw.1), ?_⟩
    rw [mem_preimage, (chartAt ℂ (b j)).left_inv (hKs hw.1)]
    exact ⟨hw.2.1.1, hw.2.2⟩
  · rintro _ ⟨w, hw, rfl⟩ h2
    rw [(chartAt ℂ (b j)).left_inv (hKs (hAK hw.1))] at h2
    exact mem_image_of_mem _ ⟨hAK hw.1, ⟨hw.2, hR _ h2⟩, h2⟩

/-- **Intersections in pieces**: the intersections of a disc with a curve are counted in the charts
of a partition of its surface. -/
theorem sum_finsum_sign_det_eq [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hX : IsTamedStructure α X) (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hu : u.IsTamedCurve α X) (hA : IsChartPartition b A) {c : (ℂ → ℝ × M) → ℤ}
    (hc : IsIntersectionCount α u c) (hW : IsOpen W) (h : IsBox X W Φ J)
    (hJ : IsNearlyStandard J K W) {G : ℂ → ℂ × ℂ} (hG : ContDiff ℝ ∞ G) (hGW : ∀ z, G z ∈ W)
    (hb : ∀ z, ‖z‖ = 1 → Φ (G z) ∉ u.image) {f : Fin N → ℂ × ℂ → ℂ × ℂ}
    (hf : ∀ j x, f j x = invFunOn Φ W (u.map ((chartAt ℂ (b j)).symm x.2)) - G x.1)
    {S : Fin N → Set (ℂ × ℂ)} (hS : ∀ j, S j = {x | ‖x.1‖ < 1 ∧
      x.2 ∈ chartAt ℂ (b j) '' (A j \ u.punctures) ∧ u.map ((chartAt ℂ (b j)).symm x.2) ∈ Φ '' W ∧
      f j x = 0})
    (hreg : ∀ j, ∀ x ∈ S j, (fderiv ℝ (f j) x).det ≠ 0) (hfin : ∀ j, (S j).Finite) :
    ∑ j, ∑ᶠ x ∈ S j, (SignType.sign (fderiv ℝ (f j) x).det : ℤ) = c (Φ ∘ G) := by
  have hD := hu.2.2.2.1
  have hT2 := hu.2.1
  let Ω : Set (ℂ × u.Domain) := ball 0 1 ×ˢ u.interior
  let T (j : Fin N) : Set (ℂ × u.Domain) := {p ∈ Ω | Φ (G p.1) = u.map p.2 ∧ p.2 ∈ A j}
  have hΦG : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (Φ ∘ G) :=
    h.contMDiffOn.comp_contMDiff hG.contMDiff hGW
  have hus {w : u.Domain} (hw : w ∈ u.interior) := hu.2.2.2.2.1.contMDiffAt
    (u.isOpen_interior.mem_nhds hw)
  have key (j : Fin N) (p : ℂ × u.Domain) (hp : p ∈ T j) :
      intersectionSign α (Φ ∘ G) u.map p.1 p.2 =
        SignType.sign (fderiv ℝ (f j) (p.1, chartAt ℂ (b j) p.2)).det := by
    obtain ⟨⟨-, hw⟩, hpe, hpA⟩ := hp
    let F (r : ℂ × u.Domain) : ℂ × ℂ := invFunOn Φ W (u.map r.2) - G r.1
    have hF : SmoothAt pairChart F p := by
      have h1 := mem_chart_source ℂ p.2
      have h2 : (chartAt ℂ p.2).symm (chartAt ℂ p.2 p.2) = p.2 := (chartAt ℂ p.2).left_inv h1
      have h3 := (h.contDiffAt_invFunOn hW ((chartAt ℂ p.2).isOpen_inter_preimage_symm
        u.isOpen_interior) (hu.isHolomorphicMap_chart p.2) (ζ := chartAt ℂ p.2 p.2)
        ⟨mem_chart_target ℂ p.2, by rwa [mem_preimage, h2]⟩
        (by rw [comp_apply, h2]; exact ⟨_, hGW _, hpe⟩)).1
      exact (h3.comp (pairChart p p) contDiffAt_snd).sub (hG.contDiffAt.comp _ contDiffAt_fst)
    have hfF : f j = F ∘ (pairChart ((0 : ℂ), b j)).symm := funext fun x => hf j x
    rw [← h.jacobianSign_eq hW hX hJ hG.contDiffAt (hGW _) (hus hw) hpe, hfF]
    exact (isOrientedAtlas_pairChart.sign_det hF (x₀ := ((0 : ℂ), b j))
      ⟨mem_univ _, hA.subset_source j hpA⟩).symm
  have hbij (j : Fin N) :
      BijOn (fun p : ℂ × u.Domain => (p.1, chartAt ℂ (b j) p.2)) (T j) (S j) := by
    rw [hS]
    refine ⟨fun p hp => ?_, fun p hp p' hp' hpp => ?_, fun x hx => ?_⟩
    · have h1 := (chartAt ℂ (b j)).left_inv (hA.subset_source j hp.2.2)
      refine ⟨mem_ball_zero_iff.1 hp.1.1, mem_image_of_mem _ ⟨hp.2.2, hp.1.2⟩, ?_, ?_⟩
      · exact ⟨_, hGW p.1, by rw [h1, hp.2.1]⟩
      · rw [hf, h1, ← hp.2.1, h.injOn.leftInvOn_invFunOn (hGW _), sub_self]
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hpp
      exact Prod.ext h1 ((chartAt ℂ (b j)).injOn (hA.subset_source j hp.2.2)
        (hA.subset_source j hp'.2.2) h2)
    · obtain ⟨z, ζ⟩ := x
      obtain ⟨hz, ⟨w, hw, rfl⟩, hwW, h0⟩ := hx
      have h1 := (chartAt ℂ (b j)).left_inv (hA.subset_source j hw.1)
      simp only [h1] at hwW
      rw [hf, h1, sub_eq_zero] at h0
      exact ⟨(z, w), ⟨⟨mem_ball_zero_iff.2 hz, hw.2⟩, by rw [← h0, invFunOn_eq hwW], hw.1⟩, rfl⟩
  have htr : TransverseOn α (Φ ∘ G) u.map Ω := fun p hp hpe => by
    obtain ⟨j, hj, -⟩ := hA.existsUnique_mem p.2
    have hpT : p ∈ T j := ⟨hp, hpe, hj⟩
    have hs : ∀ s : SignType, s ≠ 0 → (s : ℤ) ≠ 0 := by decide
    rw [key j p hpT]
    exact hs _ (sign_ne_zero.2 (hreg j _ ((hbij j).mapsTo hpT)))
  have hgc : ContinuousOn (fun r : ℂ × u.Domain => ((Φ ∘ G) r.1, u.map r.2)) Ω :=
    (hΦG.continuous.comp continuous_fst).continuousOn.prodMk
      (hu.2.2.2.2.1.continuousOn.comp continuousOn_snd fun r hr => hr.2)
  have hcount := hasIntersectionNumber_of_transverse (isOpen_ball.prod u.isOpen_interior)
    (g := Φ ∘ G) (g' := u.map) hgc (by
      convert (hu.isCompact_common_disc (H := fun q => Φ (G q.2))
        (hΦG.continuous.comp continuous_snd) fun _ _ => hb).image continuous_snd using 1
      ext r
      exact ⟨fun h => ⟨(0, r), ⟨⟨le_rfl, zero_le_one⟩, h⟩, rfl⟩, by rintro ⟨_, h, rfl⟩; exact h.2⟩)
    (fun r hr _ => ⟨.of_forall fun z => hΦG z, (u.isOpen_interior.eventually_mem hr.2).mono
      fun w hw => hus hw⟩) htr
  refine Eq.trans ?_ (hcount.unique hα he (isOpen_ball.prod u.isOpen_interior) hgc
    (hc (Φ ∘ G) hΦG hb))
  have hT : Ω ∩ {p | (Φ ∘ G) p.1 = u.map p.2} = ⋃ j, T j := by
    ext p
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · obtain ⟨j, hj, -⟩ := hA.existsUnique_mem p.2
      exact mem_iUnion.2 ⟨j, hp.1, hp.2, hj⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hp
      exact ⟨hj.1, hj.2.1⟩
  have hTfin (j : Fin N) : (T j).Finite := (hbij j).finite_iff_finite.2 (hfin j)
  rw [intersectionCount, hT, finsum_mem_iUnion (fun i j hij => disjoint_left.2 fun p hp hp' =>
    hij ((hA.existsUnique_mem p.2).unique hp.2.2 hp'.2.2)) hTfin, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun j _ => (finsum_mem_eq_of_bijOn _ (hbij j) (key j)).symm

/-- The determinant of the difference of two maps of the plane. -/
theorem det_fderiv_sub {D y : ℂ → ℂ × ℂ} {x : ℂ × ℂ} (hD : DifferentiableAt ℝ D x.1)
    (hy : DifferentiableAt ℝ y x.2) : (fderiv ℝ (fun x : ℂ × ℂ => y x.2 - D x.1) x).det =
      fourDet (fderiv ℝ D x.1 1) (fderiv ℝ D x.1 I) (fderiv ℝ y x.2 1) (fderiv ℝ y x.2 I) := by
  have h1 : HasFDerivAt (fun x : ℂ × ℂ => y x.2 - D x.1)
      ((fderiv ℝ y x.2).comp (ContinuousLinearMap.snd ℝ ℂ ℂ) -
        (fderiv ℝ D x.1).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) x :=
    (hy.hasFDerivAt.comp (f := Prod.snd) x hasFDerivAt_snd).sub
      (hD.hasFDerivAt.comp (f := Prod.fst) x hasFDerivAt_fst)
  have h2 := fourDet_map (fderiv ℝ (fun x : ℂ × ℂ => y x.2 - D x.1) x) (1, 0) (I, 0) (0, 1) (0, I)
  have h3 : fourDet (1, 0) (I, 0) (0, 1) (0, I) = 1 := by
    rw [fourDet_eq]
    simp
  rw [h3, mul_one, h1.fderiv] at h2
  rw [h1.fderiv, ← h2, fourDet_eq, fourDet_eq]
  simp

/-- **The integral over a disc** of a spread out curve is the number of intersections. -/
theorem hasDiscIntegral_of_isChartPartition [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hX : IsTamedStructure α X) (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hu : u.IsTamedCurve α X) (hA : IsChartPartition b A) {c : (ℂ → ℝ × M) → ℤ}
    (hc : IsIntersectionCount α u c) (hc' : IsDiscCount u.image c) (hW : IsOpen W)
    (h : IsBox X W Φ J) (hJ : IsNearlyStandard J K W) {D : ℂ → ℂ × ℂ} (hD : ContDiff ℝ ∞ D) :
    let φ j := u.map ∘ (chartAt ℂ (b j)).symm
    HasDiscIntegral J W (Φ ⁻¹' u.image)
      (boxMeasure 1 (fun j => chartAt ℂ (b j) '' (A j \ u.punctures)) φ Φ W) (inBox φ Φ W)
      (boxVector φ Φ W) D (c (Φ ∘ D)) := by
  intro φ ρ ε hρ hρ0 hρε hρ1 hDW hDS
  let A' (j : Fin N) : Set ℂ := chartAt ℂ (b j) '' (A j \ u.punctures)
  let P := boxPart A' φ Φ W
  let y (j : Fin N) (ζ : ℂ) : ℂ × ℂ := invFunOn Φ W (φ j ζ)
  let f (j : Fin N) (x : ℂ × ℂ) : ℂ × ℂ := y j x.2 - D x.1
  let g (x : ℂ × ℂ) : ℝ := ρ (-x)
  let S (j : Fin N) : Set (ℂ × ℂ) := ball 0 1 ×ˢ P j
  let U (j : Fin N) : Set ℂ :=
    (chartAt ℂ (b j)).target ∩ (chartAt ℂ (b j)).symm ⁻¹' u.interior ∩ φ j ⁻¹' (Φ '' W)
  have hT2 := hu.2.1
  have hU0 (j : Fin N) := (chartAt ℂ (b j)).isOpen_inter_preimage_symm u.isOpen_interior
  have hφ (j : Fin N) := hu.isHolomorphicMap_chart (b j)
  have hU (j : Fin N) : IsOpen (U j) :=
    (hφ j).1.continuousOn.isOpen_inter_preimage (hU0 j) (h.isOpen_image hW hW subset_rfl)
  have hPU (j : Fin N) : P j = A' j ∩ U j := by
    ext ζ
    refine ⟨fun hζ => ⟨hζ.1, ?_, hζ.2⟩, fun hζ => ⟨hζ.1, hζ.2.2⟩⟩
    obtain ⟨w, hw, rfl⟩ := hζ.1
    have h1 := hA.subset_source j hw.1
    exact ⟨(chartAt ℂ (b j)).map_source h1, by
      rw [mem_preimage, (chartAt ℂ (b j)).left_inv h1]
      exact hw.2⟩
  have hA' (j : Fin N) : MeasurableSet (A' j) := hA.measurableSet_sdiff j
  have hP (j : Fin N) : MeasurableSet (P j) := hPU j ▸ (hA' j).inter (hU j).measurableSet
  have hS (j : Fin N) : MeasurableSet (S j) := measurableSet_ball.prod (hP j)
  have hy (j : Fin N) (ζ : ℂ) (hζ : ζ ∈ U j) : ContDiffAt ℝ ∞ (y j) ζ ∧
      fderiv ℝ (y j) ζ I = J (y j ζ) (fderiv ℝ (y j) ζ 1) := by
    have h1 := h.contDiffAt_invFunOn hW (hU0 j) (hφ j) hζ.1 hζ.2
    exact ⟨h1.1, h1.2.2⟩
  have hf (j : Fin N) (x : ℂ × ℂ) (hx : x.2 ∈ U j) : ContDiffAt ℝ ∞ (f j) x :=
    ((hy j x.2 hx).1.comp x contDiffAt_snd).sub (hD.contDiffAt.comp x contDiffAt_fst)
  have hfS (j : Fin N) (x : ℂ × ℂ) (hx : x ∈ S j) : DifferentiableAt ℝ (f j) x :=
    (hf j x ((hPU j).le hx.2).2).differentiableAt (by simp)
  have hcpt (j : Fin N) : ∃ L, IsCompact L ∧ L ⊆ U j ∧
      ∀ z, ‖z‖ ≤ 1 → ∀ ζ ∈ P j, g (f j (z, ζ)) ≠ 0 → ζ ∈ L := by
    have h1 : IsCompact ((fun q : ℂ × ℂ × ℂ => D q.1 - q.2) '' (closedBall 0 1 ×ˢ tsupport ρ)) :=
      ((isCompact_closedBall 0 1).prod (isCompact_of_isClosed_isBounded (isClosed_tsupport ρ)
        (isBounded_ball.subset hρε))).image ((hD.continuous.comp continuous_fst).sub continuous_snd)
    set L := (fun q : ℂ × ℂ × ℂ => D q.1 - q.2) '' (closedBall 0 1 ×ˢ tsupport ρ)
    have hLW : L ⊆ W := by
      rintro _ ⟨q, hq, rfl⟩
      exact hDW q.1 (mem_closedBall_zero_iff.1 hq.1) (by simpa using hρε hq.2)
    obtain ⟨L', hL', hLU, hL⟩ := hu.exists_isCompact_chart hA
      (h1.image_of_continuousOn (h.contMDiffOn.continuousOn.mono hLW)) j
    refine ⟨L', hL', fun ζ hζ => ?_, fun z hz ζ hζ h0 => hL ζ hζ.1 ⟨y j ζ, ⟨(z, D z - y j ζ),
      ⟨mem_closedBall_zero_iff.2 hz, subset_tsupport ρ ?_⟩, sub_sub_cancel _ _⟩, invFunOn_eq hζ.2⟩⟩
    · exact ⟨⟨(hLU hζ).1, (hLU hζ).2.1⟩, image_mono hLW (hLU hζ).2.2⟩
    · simpa [g, f] using h0
  have hi (j : Fin N) : IntegrableOn (fun x => (fderiv ℝ (f j) x).det * g (f j x)) (S j) := by
    obtain ⟨L, hL, hLU, hLg⟩ := hcpt j
    have h1 : ContinuousOn (fun x => (fderiv ℝ (f j) x).det * g (f j x)) (closedBall 0 1 ×ˢ L) :=
      fun x hx => ContinuousAt.continuousWithinAt <|
        (ContinuousLinearMap.continuous_det.continuousAt.comp
          ((hf j x (hLU hx.2)).fderiv_right (m := 0) (by simp)).continuousAt).mul
          ((hρ.continuous.comp continuous_neg).continuousAt.comp (hf j x (hLU hx.2)).continuousAt)
    refine (h1.integrableOn_compact ((isCompact_closedBall 0 1).prod hL)).of_forall_sdiff_eq_zero
      (hS j) fun x hx => ?_
    by_contra h3
    exact hx.2 ⟨ball_subset_closedBall hx.1.1,
      hLg x.1 (mem_ball_zero_iff.1 hx.1.1).le x.2 hx.1.2 (right_ne_zero_of_mul h3)⟩
  have h1 : ∫ z in ball 0 1, ∫ t, ρ (D z - inBox φ Φ W t) * fourDet (fderiv ℝ D z 1)
      (fderiv ℝ D z I) (boxVector φ Φ W t) (J (inBox φ Φ W t) (boxVector φ Φ W t))
      ∂boxMeasure 1 A' φ Φ W = ∑ j, ∫ x in S j, (fderiv ℝ (f j) x).det * g (f j x) := by
    have h2 (j : Fin N) : Integrable (fun x => (fderiv ℝ (f j) x).det * g (f j x))
        ((MeasureTheory.volume.restrict (ball (0 : ℂ) 1)).prod
          (MeasureTheory.volume.restrict (P j))) := by
      rw [Measure.prod_restrict]
      exact hi j
    have h3 (j : Fin N) : ∫ x in S j, (fderiv ℝ (f j) x).det * g (f j x) =
        ∫ z in ball 0 1, ∫ ζ in P j, (fderiv ℝ (f j) (z, ζ)).det * g (f j (z, ζ)) :=
      setIntegral_prod _ (hi j)
    simp only [h3]
    rw [← integral_finsetSum _ fun j _ => (h2 j).integral_prod_left]
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.2 fun j => (h2 j).prod_right_ae] with z hz
    have h4 (j : Fin N) (ζ : ℂ) (hζ : ζ ∈ P j) : ρ (D z - inBox φ Φ W (j, ζ)) *
        fourDet (fderiv ℝ D z 1) (fderiv ℝ D z I) (boxVector φ Φ W (j, ζ))
          (J (inBox φ Φ W (j, ζ)) (boxVector φ Φ W (j, ζ))) =
            (fderiv ℝ (f j) (z, ζ)).det * g (f j (z, ζ)) := by
      have h5 := hy j ζ ((hPU j).le hζ).2
      have h6 : (fderiv ℝ (f j) (z, ζ)).det = _ := det_fderiv_sub (x := (z, ζ))
        (hD.differentiable (by simp) z) (h5.1.differentiableAt (by simp))
      rw [h6, h5.2, mul_comm]
      simp only [g, f, neg_sub]
      rfl
    rw [integral_boxMeasure hA' (integrable_boxMeasure hA' fun j => (hz j).congr ?_)]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Pi.one_apply, Nat.cast_one, one_mul]
      exact setIntegral_congr_fun (hP j) (h4 j)
    · exact ae_restrict_of_forall_mem (hP j) fun ζ hζ => (h4 j ζ hζ).symm
  have : (MeasureTheory.volume : Measure (ℂ × ℂ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have h2 (j : Fin N) := FloerAnalysis.setIntegral_det_mul_eq (g := g) MeasureTheory.volume (hS j)
    (hfS j) (hρ.continuous.comp continuous_neg).measurable (fun x => hρ0 (-x)) (hi j)
  refine h1.trans ((Finset.sum_congr rfl fun j _ => (h2 j).2.2).trans ?_)
  rw [← integral_finsetSum _ fun j _ => (h2 j).2.1]
  have h3 : ∀ᵐ q, ∑ j, (∑ᶠ x ∈ S j ∩ f j ⁻¹' {q},
      ((SignType.sign (fderiv ℝ (f j) x).det : ℤ) : ℝ)) * g q = c (Φ ∘ D) * g q := by
    filter_upwards [ae_all_iff.2 fun j => (h2 j).1, ae_all_iff.2 fun j =>
      FloerAnalysis.ae_forall_det_ne_zero MeasureTheory.volume fun x hx =>
        (hfS j x hx).hasFDerivAt.hasFDerivWithinAt] with q hfin hreg
    rw [← Finset.sum_mul]
    by_cases hq : g q = 0
    · simp [hq]
    congr 1
    have hqε : ‖q‖ < ε := by
      simpa using hρε (subset_tsupport ρ hq)
    have hqt (z : ℂ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : dist (D z) (D z + t • q) < ε := by
      rw [dist_self_add_right, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg q) ht.2).trans_lt hqε
    have hqS (z : ℂ) (hz : ‖z‖ = 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Φ (D z + t • q) ∉ u.image :=
      fun hz' => (hDS z hz _ ⟨hDW z hz.le (mem_ball'.2 (hqt z ht)), hz'⟩).not_gt (hqt z ht)
    obtain ⟨G, hG, hGW, hGD, hcG⟩ := h.exists_add_const hW hc' hD (y := q)
      (fun z hz t ht => hDW z hz (mem_ball'.2 (hqt z ht))) hqS
    have hG1 (z : ℂ) (hz : ‖z‖ ≤ 1) : G z = D z + q := (hGD z hz).self_of_nhds
    let f' (j : Fin N) (x : ℂ × ℂ) : ℂ × ℂ := y j x.2 - G x.1
    have hfd (j : Fin N) (x : ℂ × ℂ) (hx : x ∈ S j) : fderiv ℝ (f' j) x = fderiv ℝ (f j) x := by
      have h3 : f' j =ᶠ[𝓝 x] fun x => f j x - q := by
        filter_upwards [(continuous_fst.tendsto x).eventually
          (hGD x.1 (mem_ball_zero_iff.1 hx.1).le)] with x' hx'
        simp only [f', f, hx', sub_sub]
      rw [h3.fderiv_eq, fderiv_sub_const]
    have h4 := sum_finsum_sign_det_eq hα hX he hu hA hc hW h hJ hG hGW (fun z hz => by
      simpa [hG1 z hz.le] using hqS z hz 1 ⟨zero_le_one, le_rfl⟩) (f := f') (fun _ _ => rfl)
      (S := fun j => S j ∩ f j ⁻¹' {q}) (fun j => ?_)
      (fun j x hx => by rw [hfd j x hx.1]; exact hreg j x hx.1 hx.2) fun j => hfin j hq
    · rw [hcG, ← h4, Int.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Eq.trans ?_ ((Int.castAddHom ℝ).map_finsum_mem _ (hfin j hq)).symm
      exact finsum_mem_congr rfl fun x hx => by rw [hfd j x hx.1]; rfl
    · ext x
      constructor
      · rintro ⟨⟨h5, h6⟩, h7⟩
        have h5 := mem_ball_zero_iff.1 h5
        refine ⟨h5, h6.1, h6.2, ?_⟩
        change y j x.2 - G x.1 = 0
        rw [hG1 _ h5.le, ← sub_sub, sub_eq_zero]
        exact h7
      · rintro ⟨h5, h6, h7, h8⟩
        change y j x.2 - G x.1 = 0 at h8
        rw [hG1 _ h5.le, ← sub_sub, sub_eq_zero] at h8
        exact ⟨⟨mem_ball_zero_iff.2 h5, h6, h7⟩, h8⟩
  rw [integral_congr_ae h3, integral_const_mul, integral_neg_eq_self (f := ρ)
    (μ := MeasureTheory.volume), hρ1, mul_one]

end EmbeddedContact
