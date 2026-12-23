/-
Changes of coordinates in a symplectisation.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxDeriv
import Canon.Lemmas.EmbeddedContact.WeightedCurve.GraphBox
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Changes of coordinates

Coordinates on an open set of `ℂ × ℂ` in which the structure of a symplectisation is read, composed
with a map between open sets of `ℂ × ℂ`, and smooth discs in these coordinates.

## Main results

* `EmbeddedContact.exists_leftInverse_and_map_nhds`: immersed maps have smooth left inverses.
* `EmbeddedContact.IsBox.comp`: the composition gives coordinates.
* `EmbeddedContact.IsBox.exists_leftInverse`: coordinates have smooth local inverses.
* `EmbeddedContact.IsBox.map_nhds`: coordinates are open maps.
* `EmbeddedContact.IsBox.exists_inverse`: their inverses are smooth.
* `EmbeddedContact.IsBox.isHolomorphicMap`: holomorphic discs in the coordinates.
* `EmbeddedContact.exists_contDiff_eventuallyEq_id`: a disc is part of a smooth map of the plane.
* `EmbeddedContact.isClosed_limitSet`: limit sets are closed.
-/

open scoped Manifold ContDiff Topology
open Complex Set Filter Metric FarFloer.Taubes

noncomputable section

namespace EmbeddedContact

/-- A smooth map of the plane to an open set which is the identity near the closed unit disc. -/
theorem exists_contDiff_eventuallyEq_id {W : Set ℂ} (hW : IsOpen W) (h : closedBall 0 1 ⊆ W) :
    ∃ g : ℂ → ℂ, ContDiff ℝ ∞ g ∧ (∀ z, g z ∈ W) ∧ ∀ z, ‖z‖ ≤ 1 → g =ᶠ[𝓝 z] id := by
  obtain ⟨δ, hδ, hδW⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hW h
  rw [thickening_closedBall hδ zero_le_one] at hδW
  let χ : ContDiffBump (0 : ℂ) := ⟨1 + δ / 3, 1 + δ / 2, by positivity, by linarith⟩
  refine ⟨fun z => χ z • z, χ.contDiff.smul contDiff_id, fun z => hδW (mem_ball_zero_iff.2 ?_),
    fun z hz => ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
    rcases lt_or_ge ‖z‖ (1 + δ / 2) with h | h
    · exact (mul_le_of_le_one_left (norm_nonneg z) χ.le_one).trans_lt (by linarith)
    · rw [χ.zero_of_le_dist (by simpa using h)]
      linarith
  · have : ball (0 : ℂ) (1 + δ / 3) ∈ 𝓝 z :=
      isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (by linarith))
    filter_upwards [this] with w hw
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hw), one_smul, id]

/-- The limit set is closed. -/
theorem isClosed_limitSet {Y : Type*} [TopologicalSpace Y] (Z : ℕ → Set Y) :
    IsClosed (limitSet Z) := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun q hq => ?_)
  simp only [limitSet, mem_compl_iff, mem_ofPred_eq, not_forall] at hq
  obtain ⟨U, hU, h⟩ := hq
  filter_upwards [eventually_mem_nhds_iff.2 hU] with p hp hpZ using h (hpZ U hp)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {Φ : ℂ × ℂ → ℝ × M} {Ψ : ℂ × ℂ → ℂ × ℂ}
  {J J₁ : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {V W : Set (ℂ × ℂ)} {p : ℂ × ℂ}

/-- Composed coordinates. -/
theorem IsBox.comp (h : IsBox X W Φ J) (hW : IsOpen W) (hV : IsOpen V) (hΨ : ContDiffOn ℝ ∞ Ψ V)
    (hi : InjOn Ψ V) (hVW : MapsTo Ψ V W) (h0 : ∀ p ∈ V, Function.Injective (fderiv ℝ Ψ p))
    (hJ : ContDiffOn ℝ ∞ J₁ V)
    (h1 : ∀ p ∈ V, ∀ u, fderiv ℝ Ψ p (J₁ p u) = J (Ψ p) (fderiv ℝ Ψ p u)) :
    IsBox X V (Φ ∘ Ψ) J₁ := by
  have hd (p) (hp : p ∈ V) : boxDeriv (Φ ∘ Ψ) p = boxDeriv Φ (Ψ p) ∘L fderiv ℝ Ψ p :=
    boxDeriv_comp ((h.contMDiffOn.contMDiffAt (hW.mem_nhds (hVW hp))).of_le (by simp))
      ((hΨ.contDiffAt (hV.mem_nhds hp)).differentiableAt (by simp))
  exact {
    contMDiffOn := h.contMDiffOn.comp hΨ.contMDiffOn hVW
    injOn := h.injOn.comp hi hVW
    injective_boxDeriv := fun p hp => by
      rw [hd p hp]
      exact (h.injective_boxDeriv _ (hVW hp)).comp (h0 p hp)
    contDiffOn := hJ
    boxDeriv_apply := fun p hp u => by
      rw [hd p hp]
      exact (congrArg _ (h1 p hp u)).trans (h.boxDeriv_apply _ (hVW hp) _) }

/-- Coordinates in a chart of the three-manifold are smooth with the differential `boxDeriv`. -/
theorem contDiffAt_chart [IsManifold (𝓡 3) ∞ M]
    (h : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ p) :
    ContDiffAt ℝ ∞ (fun q => ((Φ q).1, extChartAt (𝓡 3) (Φ p).2 (Φ q).2)) p ∧
      HasFDerivAt (fun q => ((Φ q).1, extChartAt (𝓡 3) (Φ p).2 (Φ q).2)) (boxDeriv Φ p) p := by
  have h2 : ContDiffAt ℝ ∞ (fun q => ((Φ q).1, extChartAt (𝓡 3) (Φ p).2 (Φ q).2)) p := by
    refine (contMDiffAt_iff_contDiffAt.1 h.fst).prodMk (contMDiffAt_iff_contDiffAt.1 ?_)
    exact (contMDiffAt_extChartAt (n := ∞) (I := 𝓡 3) (x := (Φ p).2)).comp p h.snd
  have h4 : (show ℂ × ℂ →L[ℝ] Space from mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡 3) (fun q => (Φ q).2) p) =
      fderiv ℝ (fun q => extChartAt (𝓡 3) (Φ p).2 (Φ q).2) p := by
    refine (h.snd.mdifferentiableAt (by simp)).mfderiv.trans ?_
    rw [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    rfl
  refine ⟨h2, ?_⟩
  rw [boxDeriv, h4]
  exact ((contMDiffAt_iff_contDiffAt.1 h.fst).differentiableAt (by simp)).hasFDerivAt.prodMk
    (h2.snd.differentiableAt (by simp)).hasFDerivAt

/-- Smooth maps that are immersed at a point have a smooth left inverse near it and are open. -/
theorem exists_leftInverse_and_map_nhds [IsManifold (𝓡 3) ∞ M]
    (h : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ p)
    (hi : Function.Injective (boxDeriv Φ p)) :
    (∃ Ψ : ℝ × M → ℂ × ℂ, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ × ℂ) ∞ Ψ (Φ p) ∧
      ∀ᶠ q in 𝓝 p, Ψ (Φ q) = q) ∧ map Φ (𝓝 p) = 𝓝 (Φ p) := by
  obtain ⟨h1, h2⟩ := contDiffAt_chart h
  set e := extChartAt (𝓡 3) (Φ p).2
  let A : (ℂ × ℂ) ≃L[ℝ] ℝ × Space :=
    (LinearEquiv.ofInjectiveOfFinrankEq (boxDeriv Φ p : ℂ × ℂ →ₗ[ℝ] ℝ × Space) hi
      (by simp [Module.finrank_prod])).toContinuousLinearEquiv
  have hA : HasFDerivAt (fun q => ((Φ q).1, e (Φ q).2)) (A : ℂ × ℂ →L[ℝ] ℝ × Space) p := h2
  have hA' := h1.hasStrictFDerivAt' hA (by simp)
  refine ⟨⟨fun r => h1.localInverse hA (by simp) (r.1, e r.2),
    (h1.to_localInverse hA (by simp)).contMDiffAt.comp (Φ p) (contMDiffAt_fst.prodMk_space
      ((contMDiffAt_extChartAt (n := ∞) (I := 𝓡 3) (x := (Φ p).2)).comp (Φ p) contMDiffAt_snd)),
    hA'.eventually_left_inverse⟩, ?_⟩
  have h3 : Φ =ᶠ[𝓝 p] Prod.map id e.symm ∘ fun q => ((Φ q).1, e (Φ q).2) := by
    filter_upwards [h.snd.continuousAt (extChartAt_source_mem_nhds (I := 𝓡 3) (Φ p).2)] with q hq
    exact Prod.ext rfl (e.left_inv hq).symm
  have h4 : map e.symm (𝓝 (e (Φ p).2)) = 𝓝 (Φ p).2 := by
    have := map_extChartAt_symm_nhdsWithin_range (I := 𝓡 3) (Φ p).2
    rwa [ModelWithCorners.range_eq_univ, nhdsWithin_univ] at this
  rw [map_congr h3, ← map_map, hA'.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 A.surjective),
    nhds_prod_eq, ← prod_map_map_eq', map_id, h4, ← nhds_prod_eq]

/-- Coordinates have a smooth left inverse near each point. -/
theorem IsBox.exists_leftInverse [IsManifold (𝓡 3) ∞ M] (h : IsBox X W Φ J) (hW : IsOpen W)
    (hp : p ∈ W) : ∃ Ψ : ℝ × M → ℂ × ℂ, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ × ℂ) ∞ Ψ (Φ p) ∧
      ∀ᶠ q in 𝓝 p, Ψ (Φ q) = q :=
  (exists_leftInverse_and_map_nhds (h.contMDiffOn.contMDiffAt (hW.mem_nhds hp))
    (h.injective_boxDeriv p hp)).1

/-- Coordinates are open maps. -/
theorem IsBox.map_nhds [IsManifold (𝓡 3) ∞ M] (h : IsBox X W Φ J) (hW : IsOpen W) (hp : p ∈ W) :
    map Φ (𝓝 p) = 𝓝 (Φ p) :=
  (exists_leftInverse_and_map_nhds (h.contMDiffOn.contMDiffAt (hW.mem_nhds hp))
    (h.injective_boxDeriv p hp)).2

/-- Coordinates have a smooth inverse. -/
theorem IsBox.exists_inverse [IsManifold (𝓡 3) ∞ M] (h : IsBox X W Φ J) (hW : IsOpen W) :
    ∃ Ψ : ℝ × M → ℂ × ℂ, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ × ℂ) ∞ Ψ (Φ '' W) ∧
      LeftInvOn Ψ Φ W := by
  refine ⟨Function.invFunOn Φ W, ?_, h.injOn.leftInvOn_invFunOn⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨Ψ, h1, h2⟩ := h.exists_leftInverse hW hp
  refine (h1.congr_of_eventuallyEq ?_).contMDiffWithinAt
  rw [← h.map_nhds hW hp]
  refine eventually_map.2 ?_
  filter_upwards [hW.mem_nhds hp, h2] with q hq h3
  exact (h.injOn.leftInvOn_invFunOn hq).trans h3.symm

/-- The differential of a disc in the coordinates. -/
theorem curveDeriv_planeMap_comp (hW : IsOpen W)
    (hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ W) {F : ℂ → ℂ × ℂ} {z : ℂ}
    (hz : F z ∈ W) (hF : DifferentiableAt ℝ F z) :
    curveDeriv (planeMap ∅ (Φ ∘ F)) z = boxDeriv Φ (F z) ∘L fderiv ℝ F z := by
  have h1 := hΦ.contMDiffAt (hW.mem_nhds hz)
  refine ContinuousLinearMap.ext fun u => Prod.ext ?_ ?_
  · have h2 : DifferentiableAt ℝ (fun q => (Φ q).1) (F z) :=
      (contMDiffAt_iff_contDiffAt.1 h1.fst).differentiableAt (by simp)
    have h3 := fderiv_comp z h2 hF
    rw [← mfderiv_eq_fderiv] at h3
    exact congrArg (fun A : ℂ →L[ℝ] ℝ => A u) h3
  · have h3 : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓡 3) (fun q => (Φ q).2) (F z) :=
      h1.snd.mdifferentiableAt (by simp)
    have h4 := mfderiv_comp z h3 hF.mdifferentiableAt
    rw [mfderiv_eq_fderiv] at h4
    exact congrArg (fun A => A u) h4

/-- Holomorphic discs in the coordinates. -/
theorem IsBox.isHolomorphicMap (h : IsBox X W Φ J) (hW : IsOpen W)
    (hJ : ∀ q ∈ W, ∀ u, J q (J q u) = -u) {F : ℂ → ℂ × ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F U) (hm : MapsTo F U W)
    (hI : ∀ ζ ∈ U, fderiv ℝ F ζ I = J (F ζ) (fderiv ℝ F ζ 1)) : IsHolomorphicMap X U (Φ ∘ F) := by
  refine ⟨h.contMDiffOn.comp hF.contMDiffOn hm, fun ζ hζ u => ?_⟩
  rw [curveDeriv_planeMap_comp hW h.contMDiffOn (hm hζ)
    ((hF.contDiffAt (hU.mem_nhds hζ)).differentiableAt (by simp))]
  have h1 (u : ℂ) : fderiv ℝ F ζ u = u.re • fderiv ℝ F ζ 1 + u.im • fderiv ℝ F ζ I := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp
  have h2 : fderiv ℝ F ζ (I * u) = J (F ζ) (fderiv ℝ F ζ u) := by
    rw [h1 (I * u), h1 u, map_add, map_smul, map_smul, hI ζ hζ, hJ _ (hm hζ)]
    simp
    abel
  exact (congrArg _ h2).trans (h.boxDeriv_apply _ (hm hζ) _)

end EmbeddedContact
