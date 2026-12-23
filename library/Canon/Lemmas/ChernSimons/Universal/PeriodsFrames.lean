/-
An invariant form with the periods of a level on the frames of finitely many coordinates.
-/
import Canon.Lemmas.ChernSimons.Universal.Bundle
import Canon.Lemmas.ChernSimons.Universal.Connection
import Canon.Lemmas.ChernSimons.Universal.FrameTowerSpace
import Canon.Lemmas.ChernSimons.Universal.PeriodsStage
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The periods of a level on the frames of `ℂ^N`

The polar normalisation and three steps of the tower of tubes map the frames of `ℂ^N` into the
tube over the frames of `ℂ^(8N)`, whose image in the orbit space has compact closure.  So the
Chern–Weil form of one invariant form has the periods of a level on the orbit space of `ℂ^N`.

## Main results

* `FrameSpace.isCompact_closure_image_tube`: the compact closure.
* `ChernSimons.Universal.exists_form_periods_frames`: the invariant form.
-/

open Bundle MulOpposite AlgebraicTopology Manifold ContinuousLinearMap TopologicalSpace
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons.Universal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] (R : FrameRep I G)

namespace FrameSpace

variable (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The action on the tube. -/
instance instMulActionTube : MulAction Gᵐᵒᵖ (tube R K) where
  smul g F := ⟨g • F.1, smul_mem_tube F.2 g⟩
  one_smul F := Subtype.ext (one_smul Gᵐᵒᵖ F.1)
  mul_smul g h F := Subtype.ext (mul_smul g h F.1)

omit [FiniteDimensional ℝ E] [CompactSpace G] in
/-- The action on the tube is smooth. -/
theorem contMDiff_smul_tube :
    ContMDiff (𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K).prod I)
      𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) ∞ fun z : tube R K × G => op z.2 • z.1 :=
  contMDiff_tube_iff.2 (contMDiff_comp_rep.comp
    ((contMDiff_tube_coe.comp contMDiff_fst).prodMk contMDiff_snd))

variable {K}

/-- The normalisation of a frame, in the tube. -/
def toTube (F : FrameSpace R K) : tube R K :=
  ⟨⟨normalise F.val, normalise_mem_frames F.2⟩,
    mem_frameTube_of_gram_eq_one (gram_normalise F.2)⟩

omit [FiniteDimensional ℝ E] [CompactSpace G] in
/-- The normalisation into the tube is smooth. -/
theorem contMDiff_toTube :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K)
      𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) ∞ (toTube R (K := K)) :=
  contMDiff_tube_iff.2 fun F =>
    (contDiffAt_normalise F.2).comp_contMDiffAt (contMDiff_coe F)

omit [FiniteDimensional ℝ E] [CompactSpace G] in
/-- The normalisation into the tube commutes with the action. -/
theorem toTube_smul (g : Gᵐᵒᵖ) (F : FrameSpace R K) : toTube R (g • F) = g • toTube R F :=
  Subtype.ext (FrameSpace.ext (normalise_comp_unitary F.val F.2 (R.rep_mem_unitary _)))

omit [FiniteDimensional ℝ E] in
/-- The image of the tube in the orbit space of finitely many coordinates has compact closure. -/
theorem isCompact_closure_image_tube [FiniteDimensional ℂ K] :
    IsCompact (closure (frameProj R K '' tube R K)) := by
  have : FiniteDimensional ℝ (EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) :=
    FiniteDimensional.complexToReal _
  have := FiniteDimensional.proper_real (EuclideanSpace ℂ (Fin R.n) →L[ℂ] K)
  let S : Set (EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) := {L | ‖gram L - 1‖ ≤ 1 / 2}
  have hS : IsCompact S := by
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_le (contDiff_gram.continuous.sub continuous_const).norm continuous_const) ?_
    refine (Metric.isBounded_closedBall (x := 0) (r := 2)).subset fun L hL => ?_
    replace hL : ‖gram L - 1‖ ≤ 1 / 2 := hL
    rw [mem_closedBall_zero_iff]
    have h1 : ‖gram L‖ ≤ 1 / 2 + 1 :=
      (norm_le_norm_sub_add (gram L) 1).trans (add_le_add hL ContinuousLinearMap.norm_id_le)
    rw [gram, norm_adjoint_comp_self] at h1
    nlinarith [norm_nonneg L]
  have hfr : S ⊆ Set.range (Subtype.val : FrameSpace R K → _) := fun L hL => by
    replace hL : ‖gram L - 1‖ ≤ 1 / 2 := hL
    refine ⟨⟨L, ?_⟩, rfl⟩
    show IsUnit (gram L)
    have h : ‖1 - gram L‖ < 1 := by
      rw [norm_sub_rev]
      linarith
    simpa using isUnit_one_sub_of_norm_lt_one h
  have hT : IsCompact (Subtype.val ⁻¹' S : Set (FrameSpace R K)) :=
    isOpenEmbedding_coe.isInducing.isCompact_preimage' hS hfr
  refine (hT.image (continuous_frameProj R K)).of_isClosed_subset isClosed_closure
    (closure_minimal (Set.image_mono fun F hF => ?_)
      (hT.image (continuous_frameProj R K)).isClosed)
  exact (mem_frameTube.1 hF).le

end FrameSpace

variable [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}

/-- **The periods of a level on the frames of `ℂ^N`.** -/
theorem exists_form_periods_frames (hξ : IsUniversalPrincipalBundle G ξ) {N : ℕ} (hN : R.n ≤ N)
    {γ : C(frameBase R (EuclideanSpace ℂ (Fin N)), BG)}
    (hγ : letI : MulAction G (frameBundle R (EuclideanSpace ℂ (Fin N))).E :=
        MulAction.compHom _ (MulEquiv.inv' G).toMonoidHom
      IsPrincipalBundle.IsClassifyingMap G ξ (frameBundle R (EuclideanSpace ℂ (Fin N))).proj γ)
    (α : singularCocyclesB ℤ BG ℤ 4) :
    ∃ pol : LieGroup.InvariantQuadraticForm I G,
      ∀ Ω : (b : frameBase R (EuclideanSpace ℂ (Fin N))) →
          TangentSpace 𝓘(ℝ, frameModel R (EuclideanSpace ℂ (Fin N))) b [⋀^Fin 4]→L[ℝ] ℝ,
        IsSmoothForm 𝓘(ℝ, frameModel R (EuclideanSpace ℂ (Fin N))) Ω →
        Manifold.pullback 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin N))
            𝓘(ℝ, frameModel R (EuclideanSpace ℂ (Fin N)))
            (frameBundle R (EuclideanSpace ℂ (Fin N))).proj Ω =
          LieGroup.invariantForms.chernWeilForm I
            𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin N)) pol
            (frameConnection R (EuclideanSpace ℂ (Fin N))) →
        ∀ z : SmoothSimplex 𝓘(ℝ, frameModel R (EuclideanSpace ℂ (Fin N)))
            (frameBase R (EuclideanSpace ℂ (Fin N))) 4 →₀ ℤ, chainBoundary 3 z = 0 →
          chainIntegral 𝓘(ℝ, frameModel R (EuclideanSpace ℂ (Fin N))) Ω z =
            (pulledCochain 𝓘(ℝ, frameModel R (EuclideanSpace ℂ (Fin N))) γ α.1 z : ℝ) := by
  have hfin : ∀ M : ℕ, FiniteDimensional ℝ
      (EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin M)) :=
    fun M => FiniteDimensional.complexToReal _
  have hmod : ∀ M : ℕ, FiniteDimensional ℝ (frameModel R (EuclideanSpace ℂ (Fin M))) :=
    fun M => finiteDimensional_frameModel R _
  have hN₂ : R.n ≤ N + N := by omega
  have hN₃ : R.n ≤ (N + N) + (N + N) := by omega
  let K₈ := EuclideanSpace ℂ (Fin (((N + N) + (N + N)) + ((N + N) + (N + N))))
  let O : Opens (frameBase R K₈) :=
    ⟨frameProj R K₈ '' FrameSpace.tube R K₈,
      (frameBundle R K₈).isOpenMap_proj _ (FrameSpace.tube R K₈).isOpen⟩
  have hR : RegularSpace (frameBundle R K₈).E :=
    FrameSpace.isOpenEmbedding_coe.isInducing.regularSpace
  have hΘ : (frameBundle R (EuclideanSpace ℂ (Fin N))).IsConnection I
      𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin N)) (frameBundle_isSmooth R _)
      (frameConnection R (EuclideanSpace ℂ (Fin N))) :=
    ⟨contMDiff_frameConnection R _, frameConnection_equivariant R _,
      frameConnection_vertical R _⟩
  refine exists_form_periods_of_tower hξ hΘ (frameBundle_isSmooth R K₈)
    (FrameSpace.contMDiff_smul_tube R _) (FrameSpace.contMDiff_smul_tube R _)
    (f₀ := fun F => FrameSpace.tubeStep R N (FrameSpace.toTube R F))
    (FrameSpace.contMDiff_tubeStep.comp (FrameSpace.contMDiff_toTube R))
    (fun g F => ?_) (f₁ := FrameSpace.tubeStep R (N + N)) FrameSpace.contMDiff_tubeStep
    (fun g F => Subtype.ext (FrameSpace.tubeStep_smul F (op g)))
    (f₂ := FrameSpace.tubeStep R ((N + N) + (N + N))) FrameSpace.contMDiff_tubeStep
    (fun g F => Subtype.ext (FrameSpace.tubeStep_smul F (op g)))
    (f₃ := fun F => F.1) contMDiff_subtype_val (fun g F => rfl) (O := O)
    (FrameSpace.isCompact_closure_image_tube R) (fun F => Set.mem_image_of_mem _ F.2)
    (fun τ hτ hdτ => ?_) (fun τ hτ hdτ => ?_) (fun φ hφ hdφ p q => ?_) hγ α
  · show FrameSpace.tubeStep R N (FrameSpace.toTube R (op g • F)) = _
    rw [FrameSpace.toTube_smul]
    exact Subtype.ext (FrameSpace.tubeStep_smul _ (op g))
  · obtain ⟨β, hβ⟩ := FrameSpace.pullback_tubeStep_mem_exactForms hN₃ hτ hdτ
    exact ⟨β.1, β.2, hβ⟩
  · obtain ⟨β, hβ⟩ := FrameSpace.pullback_tubeStep_mem_exactForms hN₂ hτ hdτ
    exact ⟨β.1, β.2, hβ⟩
  · obtain ⟨h, c, hs, h0, h1⟩ := FrameSpace.exists_nullHomotopy_tubeStep (R := R) hN
    have key : ∀ F, φ (FrameSpace.tubeStep R N F) = φ c := fun F => by
      rw [← h0 F, ← h1 F]
      have hg : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ fun t : ℝ => φ (h (F, t)) :=
        hφ.comp (hs.comp (contMDiff_const.prodMk contMDiff_id))
      refine is_const_of_fderiv_eq_zero (contMDiff_iff_contDiff.1 hg |>.differentiable (by simp))
        (fun t => ?_) _ _
      rw [← mfderiv_eq_fderiv]
      refine (mfderiv_comp t (g := φ) (f := fun t : ℝ => h (F, t))
        ((hφ.mdifferentiable (by simp)) _)
        ((hs.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp))).trans ?_
      rw [hdφ]
      exact ContinuousLinearMap.zero_comp _
    exact (key _).trans (key _).symm

end ChernSimons.Universal
