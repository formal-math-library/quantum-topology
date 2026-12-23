/-
The tower of tubes as open sets of the spaces of frames.
-/
import Canon.Lemmas.ChernSimons.Universal.FrameTower
import Canon.Lemmas.ChernSimons.Universal.Space
import Canon.Lemmas.Manifold.NullHomotopy

/-!
# The tower of tubes in the spaces of frames

For `N ≥ n` the first half `ℂ^N → ℂ^(N + N)` gives a smooth equivariant map of the tubes that
keeps the connection form and is smoothly homotopic to a constant.  So it pulls closed forms of
positive degree back to exact forms and closed functions back to constants.

## Main definitions and results

* `FrameSpace.tube R K`: the tube in the frames, `FrameSpace.smul_mem_tube`.
* `FrameSpace.tubeStep R N`: the step, `FrameSpace.tubeStep_smul`,
  `FrameSpace.frameForm_comp_tubeStep`.
* `FrameSpace.pullback_tubeStep_mem_exactForms`, `FrameSpace.apply_tubeStep_eq`.
-/

open ContinuousLinearMap MulOpposite TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.Universal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] (R : FrameRep I G)

namespace FrameSpace

variable (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The tube in the space of frames. -/
def tube : Opens (FrameSpace R K) :=
  ⟨{F | F.val ∈ frameTube (EuclideanSpace ℂ (Fin R.n)) K},
    (frameTube (EuclideanSpace ℂ (Fin R.n)) K).isOpen.preimage continuous_coe⟩

variable {R K}

/-- The tube is invariant under the action. -/
theorem smul_mem_tube {F : FrameSpace R K} (hF : F ∈ tube R K) (g : Gᵐᵒᵖ) : g • F ∈ tube R K :=
  comp_mem_frameTube hF (R.rep_mem_unitary _)

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*} [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]

/-- A map into the tube is smooth exactly when it is so as a map into the linear maps. -/
theorem contMDiff_tube_iff {f : X → tube R K} :
    ContMDiff IX 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) ∞ f ↔
      ContMDiff IX 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) ∞ fun x => (f x).1.val :=
  (ContMDiff.subtypeVal_comp_iff (I := IX)
    (I' := 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K)) (tube R K) f).symm.trans contMDiff_iff

/-- The inclusion of the tube into the linear maps is smooth. -/
theorem contMDiff_tube_coe :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K)
      𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) ∞ fun F : tube R K => F.1.val :=
  contMDiff_tube_iff.1 contMDiff_id

end FrameSpace

namespace FrameSpace

variable {R} {N : ℕ}

variable (R N) in
/-- The step of the tower, the inclusion by the first half. -/
def tubeStep (F : tube R (EuclideanSpace ℂ (Fin N))) :
    tube R (EuclideanSpace ℂ (Fin (N + N))) :=
  have h : (halfLeft N).toContinuousLinearMap ∘L F.1.val ∈
      frameTube (EuclideanSpace ℂ (Fin R.n)) (EuclideanSpace ℂ (Fin (N + N))) :=
    isometry_comp_mem_frameTube (adjoint_comp_self_of_isometry _) F.2
  ⟨⟨_, frameTube_le_frames h⟩, h⟩

/-- The step on linear maps. -/
@[simp]
theorem coe_tubeStep (F : tube R (EuclideanSpace ℂ (Fin N))) :
    (tubeStep R N F).1.val = (halfLeft N).toContinuousLinearMap ∘L F.1.val :=
  rfl

/-- The step commutes with the action. -/
theorem tubeStep_smul (F : tube R (EuclideanSpace ℂ (Fin N))) (g : Gᵐᵒᵖ) :
    (tubeStep R N ⟨g • F.1, smul_mem_tube F.2 g⟩).1 = g • (tubeStep R N F).1 :=
  FrameSpace.ext (ContinuousLinearMap.comp_assoc _ _ _).symm

/-- The step is smooth. -/
theorem contMDiff_tubeStep :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin N))
      𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin (N + N))) ∞ (tubeStep R N) :=
  contMDiff_tube_iff.2 ((((ContinuousLinearMap.compL ℂ (EuclideanSpace ℂ (Fin R.n))
    (EuclideanSpace ℂ (Fin N)) (EuclideanSpace ℂ (Fin (N + N)))
    (halfLeft N).toContinuousLinearMap).restrictScalars ℝ).contDiff).comp_contMDiff
      contMDiff_tube_coe)

/-- The step keeps the connection form. -/
theorem frameForm_comp_tubeStep (F : tube R (EuclideanSpace ℂ (Fin N)))
    (v : EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin N)) :
    frameForm R.proj (tubeStep R N F).1.val ((halfLeft N).toContinuousLinearMap ∘L v) =
      frameForm R.proj F.1.val v :=
  frameForm_isometry_comp _ (adjoint_comp_self_of_isometry _) F.1.2 v

/-- The step is smoothly homotopic to a constant. -/
theorem exists_nullHomotopy_tubeStep (hN : R.n ≤ N) :
    ∃ (h : tube R (EuclideanSpace ℂ (Fin N)) × ℝ → tube R (EuclideanSpace ℂ (Fin (N + N))))
      (c : tube R (EuclideanSpace ℂ (Fin (N + N)))),
      ContMDiff (𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin N)).prod 𝓘(ℝ))
        𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin (N + N))) ∞ h ∧
      (∀ F, h (F, 0) = tubeStep R N F) ∧ ∀ F, h (F, Real.pi / 2) = c := by
  let e := (coordIsometry (Fin.castLEEmb hN)).toContinuousLinearMap
  have he : gram e = 1 := adjoint_comp_self_of_isometry _
  let j := (halfLeft N).toContinuousLinearMap
  let j' := (halfRight N).toContinuousLinearMap
  have hmem : ∀ z : tube R (EuclideanSpace ℂ (Fin N)) × ℝ, tubePath j j' e (z.1.1.val, z.2) ∈
      frameTube (EuclideanSpace ℂ (Fin R.n)) (EuclideanSpace ℂ (Fin (N + N))) := fun z =>
    tubePath_mem_frameTube (adjoint_comp_self_of_isometry _) (adjoint_comp_self_of_isometry _)
      (adjoint_halfLeft_comp_halfRight N) he z.1.2 z.2
  have hc : j' ∘L e ∈ frameTube (EuclideanSpace ℂ (Fin R.n))
      (EuclideanSpace ℂ (Fin (N + N))) :=
    mem_frameTube_of_gram_eq_one
      ((gram_isometry_comp j' (adjoint_comp_self_of_isometry _) e).trans he)
  refine ⟨fun z => ⟨⟨_, frameTube_le_frames (hmem z)⟩, hmem z⟩,
    ⟨⟨_, frameTube_le_frames hc⟩, hc⟩, contMDiff_tube_iff.2 ?_,
    fun F => Subtype.ext (FrameSpace.ext (tubePath_zero _)),
    fun F => Subtype.ext (FrameSpace.ext (tubePath_pi_div_two _))⟩
  exact (contDiff_tubePath j j' e).comp_contMDiff
    ((contMDiff_tube_coe.comp contMDiff_fst).prodMk_space contMDiff_snd)

variable {q : ℕ}

/-- **Closed forms of positive degree become exact one step down the tower.** -/
theorem pullback_tubeStep_mem_exactForms (hN : R.n ≤ N)
    {η : (F : tube R (EuclideanSpace ℂ (Fin (N + N)))) →
      TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin (N + N))) F
        [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    (hη : Manifold.IsSmoothForm _ η) (hd : Manifold.extDeriv _ η = 0) :
    Manifold.pullback 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin N))
        𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin (N + N))) (tubeStep R N) η ∈
      Manifold.exactForms 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin N))
        (tube R (EuclideanSpace ℂ (Fin N))) (q + 1) := by
  obtain ⟨h, c, hs, h0, h1⟩ := exists_nullHomotopy_tubeStep hN
  exact Manifold.pullback_mem_exactForms_of_nullHomotopy hs h0 h1 hη hd

/-- Closed functions become constant one step down the tower. -/
theorem apply_tubeStep_eq (hN : R.n ≤ N)
    {η : (F : tube R (EuclideanSpace ℂ (Fin (N + N)))) →
      TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin (N + N))) F
        [⋀^Fin 0]→L[ℝ] ℝ}
    (hη : Manifold.IsSmoothForm _ η) (hd : Manifold.extDeriv _ η = 0)
    (F F' : tube R (EuclideanSpace ℂ (Fin N))) :
    η (tubeStep R N F) ![] = η (tubeStep R N F') ![] := by
  obtain ⟨h, c, hs, h0, h1⟩ := exists_nullHomotopy_tubeStep hN
  rw [Manifold.apply_eq_of_nullHomotopy hs h0 h1 hη hd,
    Manifold.apply_eq_of_nullHomotopy hs h0 h1 hη hd]

end FrameSpace

end ChernSimons.Universal
