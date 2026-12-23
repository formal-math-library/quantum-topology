/-
Collars at the ends of the strips of a banded graph drawn in the plane.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.Extraction.Band
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.Extraction.Collar
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Skein.StripGraph.EndChart
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlaneDiffeomorph

/-!
# Collars at the ends of strips

A banded graph is drawn in the plane by an embedding of its surface, with coordinates along its
strips.  Beyond the end of a strip these coordinates run into the open disc of the vertex, so a
short box round each end is a collar of the open disc, which is an embedded plane.

## Main results

* `Standardisation.Extraction.exists_openDisc_embedding`: an open disc as an embedded plane.
* `Standardisation.Extraction.eventually_mem_openDisc`: beyond an end is the open disc.
* `Standardisation.Extraction.exists_collars`: the collars.
-/

noncomputable section

open Set Filter Function Metric Complex
open scoped Manifold ContDiff Topology

namespace Standardisation.Extraction

/-- A short rectangle round the middle part of a band is in each open set that contains that
part. -/
theorem eventually_rect_subset {U : Set ℂ} (hU : IsOpen U) {ρ : ℝ}
    (hsub : Icc (0 : ℝ) 1 ×ℂ Icc (-ρ) ρ ⊆ U) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), Ioo (-δ) (1 + δ) ×ℂ Ioo (-ρ) ρ ⊆ U := by
  obtain ⟨ε, hε, hεU⟩ :=
    (isCompact_Icc.reProdIm isCompact_Icc).exists_thickening_subset_open hU hsub
  filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ z hz
  rw [mem_reProdIm, mem_Ioo, mem_Ioo] at hz
  refine hεU (mem_thickening_iff.2 ⟨⟨max 0 (min z.re 1), z.im⟩, ?_, ?_⟩)
  · exact mem_reProdIm.2 ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩,
      hz.2.1.le, hz.2.2.le⟩
  · rw [Complex.dist_eq]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    simp only [sub_re, sub_im, sub_self, abs_zero, add_zero]
    rcases le_total z.re 0 with h | h
    · rw [max_eq_left (min_le_of_left_le h), abs_lt]
      constructor <;> linarith [hδ.2, hz.1.1]
    · rw [max_eq_right (le_min h zero_le_one), abs_lt]
      rcases min_cases z.re 1 with ⟨h1, -⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> constructor <;>
        linarith [hδ.2, hz.1.2]

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  [IsManifold (𝓡 2) ∞ F] {nV nE : ℕ}

/-- **An open disc as a plane.**  The open cell of a disc, drawn in the plane, is the range of an
orientation preserving embedding of the plane. -/
theorem exists_openDisc_embedding {e : F → ℂ} (he : IsLocalDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) ∞ e)
    (heinj : Injective e) {c : ℂ → F} (hc : ContinuousOn c (closedBall 0 1))
    (hci : InjOn c (closedBall 0 1)) :
    ∃ φ : ℂ → ℂ, ContDiff ℝ ∞ φ ∧ Injective φ ∧ (∀ z, 0 < (fderiv ℝ φ z).det) ∧
      range φ = e '' (c '' ball 0 1) := by
  have := isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : ℂ) 1)
  have hemb : Topology.IsEmbedding fun z : closedBall (0 : ℂ) 1 => c z :=
    (hc.domRestrict.isClosedEmbedding fun z w h => Subtype.ext (hci z.2 w.2 h)).isEmbedding
  set D : TopologicalSpace.Opens F := ⟨c '' ball 0 1, Skein.isOpen_image_ball hc hci⟩
  let L : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  have hball : (D : Set F) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    ((Homeomorph.setCongr (by
      show c '' ball 0 1 = range fun z : ball (0 : ℂ) 1 => c z
      exact image_eq_range _ _)).trans
      (hemb.comp (Topology.IsEmbedding.inclusion ball_subset_closedBall)).toHomeomorph.symm).trans
      (Homeomorph.unitBall.symm.trans L.toHomeomorph)
  obtain ⟨Φ⟩ := Canon.nonempty_diffeomorph_plane (I := 𝓡 2) (D := D) ⟨hball⟩
  set φ₀ : ℂ → ℂ := fun z => e (Φ (L z))
  have hφ₀ : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ₀ := fun z =>
    (((L.toDiffeomorph.isLocalDiffeomorph z).comp (K := 𝓡 2) (P := D)
      (Φ.isLocalDiffeomorph (L z))).comp (K := 𝓡 2) (P := F)
        ((Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡 2) D) (Φ (L z)))).comp
          (K := 𝓘(ℝ, ℂ)) (P := ℂ) (he _)
  have hs : ContDiff ℝ ∞ φ₀ := contMDiff_iff_contDiff.1 hφ₀.contMDiff
  have hi : Injective φ₀ := fun z w h =>
    L.injective (Φ.injective (Subtype.ext (heinj h)))
  have hr : range φ₀ = e '' (c '' ball 0 1) := by
    ext w
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨_, (Φ (L z)).2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨u, hu⟩ := Φ.surjective ⟨x, hx⟩
      exact ⟨L.symm u, by simpa [φ₀] using congrArg (fun y : D => e y) hu⟩
  have hne : ∀ z, (fderiv ℝ φ₀ z).det ≠ 0 := fun z => by
    have h1 : Injective (fderiv ℝ φ₀ z) := by
      rw [← mfderiv_eq_fderiv]
      exact ((hφ₀ z).mfderivToContinuousLinearEquiv (by simp)).injective
    have h2 : IsUnit ((fderiv ℝ φ₀ z : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) :=
      (Module.End.isUnit_iff _).2 ⟨h1, LinearMap.surjective_of_injective h1⟩
    exact (LinearMap.isUnit_iff_isUnit_det _).1 h2 |>.ne_zero
  have hcont : Continuous fun z => (fderiv ℝ φ₀ z).det :=
    ContinuousLinearMap.continuous_det.comp (hs.continuous_fderiv (by simp))
  rcases (hne 0).lt_or_gt with h | h
  · have hneg : ∀ z, (fderiv ℝ φ₀ z).det < 0 := fun z => by
      by_contra hle
      obtain ⟨w, -, hw⟩ := isPreconnected_univ.intermediate_value (mem_univ (0 : ℂ)) (mem_univ z)
        hcont.continuousOn ⟨h.le, not_lt.1 hle⟩
      exact hne w hw
    refine ⟨φ₀ ∘ Complex.conjCLE, hs.comp Complex.conjCLE.contDiff,
      hi.comp Complex.conjCLE.injective, fun z => ?_, ?_⟩
    · rw [fderiv_comp z (hs.differentiable (by simp) _) Complex.conjCLE.differentiableAt,
        ContinuousLinearEquiv.fderiv, Canon.det_clm_comp]
      have hconj : (Complex.conjCLE : ℂ →L[ℝ] ℂ).det = -1 := Complex.det_conjAe
      rw [hconj]
      linarith [hneg (Complex.conjCLE z)]
    · rw [Complex.conjCLE.surjective.range_comp, hr]
  · refine ⟨φ₀, hs, hi, fun z => ?_, hr⟩
    by_contra hle
    obtain ⟨w, -, hw⟩ := isPreconnected_univ.intermediate_value (mem_univ z) (mem_univ (0 : ℂ))
      hcont.continuousOn ⟨not_lt.1 hle, h.le⟩
    exact hne w hw

/-- **Beyond an end is the disc.**  Near an inner point of an end of a strip, the coordinates
along the strip lead out of its rectangle into the open cell of the disc of the vertex. -/
theorem eventually_mem_openDisc (G : Skein.StripGraph F nV nE) {e : F → ℂ}
    (he : IsLocalDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) ∞ e) {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    {E : ℂ → ℂ} {O : Set ℂ} (hO : IsOpen O) (hcore : bandCore ⊆ O) (hE : ContinuousOn E O)
    (hEi : InjOn E O) (j : Fin nE)
    (hEval : ∀ z ∈ bandCore, E z = e (G.strip j (z.re, sgn * z.im))) (b : Bool) {c : ℂ → F}
    (hc : ContinuousOn c (closedBall 0 1)) (hci : InjOn c (closedBall 0 1))
    (hcim : c '' closedBall 0 1 = G.disc (G.ends j b))
    (hcd : ∀ k, Disjoint (c '' ball 0 1) (G.strip k '' (Icc 0 1 ×ˢ Icc (-1) 1))) {z₀ : ℂ}
    (hre : z₀.re = 0) (him : |z₀.im| < 1) :
    ∀ᶠ z in 𝓝 z₀, z.re < 0 → E (if b then 1 - z else z) ∈ e '' (c '' ball 0 1) := by
  set τ : ℂ → ℂ := fun z => if b then 1 - z else z with hτdef
  have hτ : Continuous τ := by cases b <;> simp [hτdef] <;> fun_prop
  have hw₀ : τ z₀ ∈ bandCore := by
    rw [abs_lt] at him
    rw [bandCore, mem_reProdIm]
    cases b <;> simp [τ, hre] <;> constructor <;> linarith
  set s₀ : ℝ := sgn * (τ z₀).im
  have hs₀ : s₀ ∈ Ioo (-1 : ℝ) 1 := by
    rw [abs_lt] at him
    rcases hsgn with rfl | rfl <;> cases b <;> simp [s₀, τ] <;> constructor <;> linarith
  obtain ⟨χ, -, -, h0, hχ0, hside⟩ := G.exists_endChart j b hc hci hcim hcd hs₀
  have hval₀ : E (τ z₀) = e (χ.symm 0) := by
    rw [hEval _ hw₀, hχ0]
    congr 3
    cases b <;> simp [τ, hre]
  have hW : ∀ᶠ z in 𝓝 z₀, τ z ∈ O ∧ E (τ z) ∈ e '' χ.source := by
    refine hτ.continuousAt.eventually (p := fun w => w ∈ O ∧ E w ∈ e '' χ.source) ?_
    exact (hE.isOpen_inter_preimage hO (he.isOpenMap _ χ.open_source)).mem_nhds
      ⟨hcore hw₀, _, χ.map_target h0, hval₀.symm⟩
  filter_upwards [hW] with z ⟨hzO, x, hx, hxE⟩ hz
  -- the point is not on the strip
  have hnot : x ∉ G.strip j '' (Icc 0 1 ×ˢ Icc (-1) 1) := by
    rintro ⟨q, hq, rfl⟩
    set w : ℂ := ⟨q.1, sgn * q.2⟩
    have hw : w ∈ bandCore := by
      rw [bandCore, mem_reProdIm]
      refine ⟨hq.1, ?_⟩
      rcases hsgn with rfl | rfl <;> simp [w] <;> constructor <;> linarith [hq.2.1, hq.2.2]
    have hwq : ((w.re, sgn * w.im) : ℝ × ℝ) = q := by
      rcases hsgn with rfl | rfl <;> simp [w]
    have heq : E w = E (τ z) := by rw [hEval w hw, hwq, hxE]
    have hre' := congrArg Complex.re (hEi (hcore hw) hzO heq)
    cases b <;> simp [τ, w] at hre' <;> linarith [hq.1.1, hq.1.2]
  have hy := χ.map_source hx
  refine ⟨x, ?_, hxE⟩
  rw [← χ.left_inv hx]
  rcases lt_trichotomy (χ x).re 0 with h | h | h
  · refine absurd ?_ hnot
    rw [← χ.left_inv hx]
    exact image_mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) ((hside _ hy).1.2 h)
  · refine absurd ?_ hnot
    rw [← χ.left_inv hx]
    have hcl : χ x ∈ closure (χ.target ∩ {u : ℂ | u.re < 0}) := by
      have : χ x ∈ χ.target ∩ closure {u : ℂ | u.re < 0} := by
        rw [Complex.closure_setOfPred_re_lt]
        exact ⟨hy, h.le⟩
      exact χ.open_target.inter_closure this
    refine ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (G.contMDiffOn_strip j).continuousOn).isClosed.closure_subset_iff.2 ?_
      (((χ.continuousOn_symm _ hy).mono inter_subset_left).mem_closure_image hcl)
    rintro _ ⟨u, hu, rfl⟩
    exact image_mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
      ((hside u hu.1).1.2 hu.2)
  · exact (hside _ hy).2.2 h

/-- **Collars at the ends.**  Short boxes round the ends of the strips, in the coordinates along
the strips, are disjoint for different strips, and at each vertex are collars of an embedded
plane in the disc. -/
theorem exists_collars (G : Skein.StripGraph F nV nE) {e : F → ℂ}
    (he : IsLocalDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) ∞ e) (heinj : Injective e) (sgn : Fin nE → ℝ)
    (hsgn : ∀ j, sgn j = 1 ∨ sgn j = -1) (E : Fin nE → ℂ → ℂ) (O : Fin nE → Set ℂ)
    (hO : ∀ j, IsOpen (O j)) (hcore : ∀ j, bandCore ⊆ O j)
    (hE : ∀ j, ContinuousOn (E j) (O j)) (hEi : ∀ j, InjOn (E j) (O j))
    (hEval : ∀ j, ∀ z ∈ bandCore, E j z = e (G.strip j (z.re, sgn j * z.im)))
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    ∃ δ, 0 < δ ∧ δ < 1 / 2 ∧ (∀ j, Ioo (-δ) (1 + δ) ×ℂ Ioo (-ρ) ρ ⊆ O j) ∧
      (∀ j j', j ≠ j' → Disjoint (E j '' (Ioo (-δ) (1 + δ) ×ℂ Ioo (-ρ) ρ))
        (E j' '' (Ioo (-δ) (1 + δ) ×ℂ Ioo (-ρ) ρ))) ∧
      ∀ v, ∃ φ : ℂ → ℂ, ContDiff ℝ ∞ φ ∧ Injective φ ∧ (∀ z, 0 < (fderiv ℝ φ z).det) ∧
        range φ ⊆ e '' G.disc v ∧ ∀ j b, G.ends j b = v → ∀ z ∈ box δ ρ,
          (E j (if b then 1 - z else z) ∈ range φ ↔ z.re < 0) ∧
          (E j (if b then 1 - z else z) ∈ e '' G.disc v ↔ z.re ≤ 0) := by
  choose c hc hci hcim hcd using fun v => G.exists_disc_param v
  choose φ hφ hφi hφd hφr using fun v => exists_openDisc_embedding he heinj (hc v) (hci v)
  have hsub : Icc (0 : ℝ) 1 ×ℂ Icc (-ρ) ρ ⊆ bandCore := fun z hz => by
    rw [bandCore, mem_reProdIm, mem_Icc, mem_Icc] at *
    exact ⟨hz.1, by linarith [hz.2.1, hρ.2], by linarith [hz.2.2, hρ.2]⟩
  have hq : ∀ j, ∀ z ∈ bandCore, (z.re, sgn j * z.im) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    intro j z hz
    rw [bandCore, mem_reProdIm] at hz
    refine ⟨hz.1, ?_⟩
    rcases hsgn j with h | h <;> simp only [h, mem_Icc, one_mul, neg_one_mul] <;>
      constructor <;> linarith [hz.2.1, hz.2.2]
  have h1 : ∀ j, ∀ᶠ δ in 𝓝[>] (0 : ℝ), Ioo (-δ) (1 + δ) ×ℂ Ioo (-ρ) ρ ⊆ O j :=
    fun j => eventually_rect_subset (hO j) (hsub.trans (hcore j))
  have h2 : ∀ j j', ∀ᶠ δ in 𝓝[>] (0 : ℝ), j ≠ j' →
      Disjoint (E j '' (Ioo (-δ) (1 + δ) ×ℂ Ioo (-ρ) ρ))
        (E j' '' (Ioo (-δ) (1 + δ) ×ℂ Ioo (-ρ) ρ)) := fun j j' => by
    by_cases hne : j = j'
    · exact Eventually.of_forall fun δ h => absurd hne h
    have hT : ∀ i, IsCompact (E i '' bandCore) := fun i =>
      isCompact_bandCore.image_of_continuousOn ((hE i).mono (hcore i))
    have hdis : Disjoint (E j '' bandCore) (E j' '' bandCore) := by
      rw [Set.disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
      rw [hEval j' w hw, hEval j z hz] at hwz
      exact hne (G.strip_injective j j' _ (hq j z hz) _ (hq j' w hw) (heinj hwz).symm).1
    obtain ⟨ε, hε, hεd⟩ := hdis.exists_thickenings (hT j) (hT j').isClosed
    have hsmall : ∀ i, ∀ᶠ δ in 𝓝[>] (0 : ℝ), Ioo (-δ) (1 + δ) ×ℂ Ioo (-ρ) ρ ⊆
        O i ∩ E i ⁻¹' thickening ε (E i '' bandCore) := fun i =>
      eventually_rect_subset ((hE i).isOpen_inter_preimage (hO i) isOpen_thickening)
        (hsub.trans fun z hz => ⟨hcore i hz, self_subset_thickening hε _ ⟨z, hz, rfl⟩⟩)
    filter_upwards [hsmall j, hsmall j'] with δ hδ hδ' _
    exact hεd.mono (image_subset_iff.2 fun z hz => (hδ hz).2)
      (image_subset_iff.2 fun z hz => (hδ' hz).2)
  have h3 : ∀ j b, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ z ∈ box δ ρ, z.re < 0 →
      E j (if b then 1 - z else z) ∈ range (φ (G.ends j b)) := fun j b => by
    have hseg : ({0} : Set ℝ) ×ℂ Icc (-ρ) ρ ⊆
        interior {z : ℂ | z.re < 0 → E j (if b then 1 - z else z) ∈ range (φ (G.ends j b))} :=
      fun z hz => mem_interior_iff_mem_nhds.2 (by
        rw [hφr]
        exact eventually_mem_openDisc G he (hsgn j) (hO j) (hcore j) (hE j) (hEi j) j (hEval j) b
          (hc _) (hci _) (hcim _) (hcd _) hz.1 ((abs_le.2 hz.2).trans_lt hρ.2))
    obtain ⟨ε, hε, hεU⟩ :=
      (isCompact_singleton.reProdIm isCompact_Icc).exists_thickening_subset_open
        isOpen_interior hseg
    filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ z hz hz0
    have hin : ∀ w ∈ thickening ε (({0} : Set ℝ) ×ℂ Icc (-ρ) ρ), w.re < 0 →
        E j (if b then 1 - w else w) ∈ range (φ (G.ends j b)) :=
      fun w hw => interior_subset (hεU hw)
    refine hin z (mem_thickening_iff.2 ⟨⟨0, z.im⟩, ⟨rfl, Ioo_subset_Icc_self hz.2⟩, ?_⟩) hz0
    rw [Complex.dist_eq]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    simp only [sub_re, sub_im, sub_zero, sub_self, abs_zero, add_zero, abs_lt]
    exact ⟨by linarith [hz.1.1, hδ.2], by linarith [hε]⟩
  obtain ⟨δ, hδ0, hδ1, hδO, hδd, hδs⟩ : ∃ δ, 0 < δ ∧ δ < 1 / 2 ∧
      (∀ j, Ioo (-δ) (1 + δ) ×ℂ Ioo (-ρ) ρ ⊆ O j) ∧
      (∀ j j', j ≠ j' → Disjoint (E j '' (Ioo (-δ) (1 + δ) ×ℂ Ioo (-ρ) ρ))
        (E j' '' (Ioo (-δ) (1 + δ) ×ℂ Ioo (-ρ) ρ))) ∧
      ∀ j b, ∀ z ∈ box δ ρ, z.re < 0 →
        E j (if b then 1 - z else z) ∈ range (φ (G.ends j b)) := by
    have hhalf : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ < 1 / 2 :=
      Ioo_mem_nhdsGT (by norm_num)
    obtain ⟨δ, ⟨⟨⟨hh, h1'⟩, h2'⟩, h3'⟩⟩ := (((hhalf.and (eventually_all.2 h1)).and
      (eventually_all.2 fun j => eventually_all.2 (h2 j))).and
      (eventually_all.2 fun j => eventually_all.2 (h3 j))).exists
    exact ⟨δ, hh.1, hh.2, h1', h2', h3'⟩
  refine ⟨δ, hδ0, hδ1, hδO, hδd, fun v => ⟨φ v, hφ v, hφi v, hφd v, ?_, ?_⟩⟩
  · rw [hφr, ← hcim v]
    exact image_mono (image_mono ball_subset_closedBall)
  rintro j b rfl z hz
  have hDo : range (φ (G.ends j b)) ⊆ e '' G.disc (G.ends j b) := by
    rw [hφr, ← hcim]
    exact image_mono (image_mono ball_subset_closedBall)
  rcases lt_or_ge z.re 0 with h | h
  · exact ⟨iff_of_true (hδs j b z hz h) h, iff_of_true (hDo (hδs j b z hz h)) h.le⟩
  set w : ℂ := if b then 1 - z else z
  obtain ⟨⟨hz1, hz2⟩, hz3, hz4⟩ := hz
  have hwre : w.re = if b then 1 - z.re else z.re := by cases b <;> simp [w]
  have hwc : w ∈ bandCore := by
    rw [bandCore, mem_reProdIm]
    cases b <;> simp [w] <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hρ.2]
  have hx := hEval j w hwc
  rw [hx, hφr]
  refine ⟨iff_of_false ?_ h.not_gt, ?_⟩
  · rintro ⟨x, hx', hxe⟩
    exact Set.disjoint_left.1 (hcd _ j) hx' ⟨_, hq j w hwc, (heinj hxe).symm⟩
  constructor
  · rintro ⟨x, hx', hxe⟩
    rw [heinj hxe] at hx'
    obtain ⟨b', -, hb'⟩ := G.exists_end_of_strip_mem_disc (hq j w hwc) hx'
    simp only [hwre] at hb'
    cases b <;> cases b' <;> simp at hb' <;> linarith
  · intro hle
    refine ⟨_, ?_, rfl⟩
    have hwb : w.re = if b then 1 else 0 := by
      rw [hwre, le_antisymm hle h]
      simp
    rw [hwb]
    exact G.strip_end_mem_disc j b (hq j w hwc).2

end Standardisation.Extraction
