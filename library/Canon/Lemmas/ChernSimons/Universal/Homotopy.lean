/-
Any two frame valued maps with the same form are homotopic keeping the form.
-/
import Canon.Lemmas.ChernSimons.Universal.ShiftPath
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt

/-!
# Homotopies of maps into the frames of `ℓ²`

Two smooth maps of a locally compact σ-compact manifold into the frames of `ℓ²` on which
`p (N^* dN)` takes the same values are joined: both are first normalised and shifted to the even
coordinates, the second is turned to the odd ones, and one is rotated into the other.  The
homotopy commutes with the unitary maps that relate two values of both ends.

## Main results

* `ChernSimons.Universal.exists_frameHomotopy`: the homotopy.
-/

open ContinuousLinearMap
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons.Universal

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
  (IM : ModelWithCorners ℝ EM HM) {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M] [LocallyCompactSpace M] [SigmaCompactSpace M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : (V →L[ℂ] V) →L[ℝ] E)

/-- **Two maps into the frames of `ℓ²` with the same form are homotopic keeping the form**, with
no component in time, through maps into the frames that keep common translates by unitary maps. -/
theorem exists_frameHomotopy {f₀ f₁ : M → V →L[ℂ] EllTwo}
    (h₀ : ContMDiff IM 𝓘(ℝ, V →L[ℂ] EllTwo) ∞ f₀) (h₁ : ContMDiff IM 𝓘(ℝ, V →L[ℂ] EllTwo) ∞ f₁)
    (hm₀ : ∀ m, f₀ m ∈ frames V EllTwo) (hm₁ : ∀ m, f₁ m ∈ frames V EllTwo)
    (hp : ∀ m v, frameForm p (f₀ m) (mfderiv IM 𝓘(ℝ, V →L[ℂ] EllTwo) f₀ m v) =
      frameForm p (f₁ m) (mfderiv IM 𝓘(ℝ, V →L[ℂ] EllTwo) f₁ m v)) :
    ∃ k : ℝ × M → V →L[ℂ] EllTwo, ContMDiff (𝓘(ℝ, ℝ).prod IM) 𝓘(ℝ, V →L[ℂ] EllTwo) ∞ k ∧
      (∀ z, k z ∈ frames V EllTwo) ∧ (∀ m, k (0, m) = f₀ m) ∧ (∀ m, k (1, m) = f₁ m) ∧
      (∀ u ∈ unitary (V →L[ℂ] V), ∀ m m', f₀ m' = f₀ m ∘L u → f₁ m' = f₁ m ∘L u →
        ∀ t, k (t, m') = k (t, m) ∘L u) ∧
      ∀ (t : ℝ) m (s : ℝ) v, frameForm p (k (t, m))
          (mfderiv (𝓘(ℝ, ℝ).prod IM) 𝓘(ℝ, V →L[ℂ] EllTwo) k (t, m) (s, v)) =
        frameForm p (f₀ m) (mfderiv IM 𝓘(ℝ, V →L[ℂ] EllTwo) f₀ m v) := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨fun z => isEmptyElim z.2, fun z => isEmptyElim z.2, fun z => isEmptyElim z.2,
      fun m => isEmptyElim m, fun m => isEmptyElim m, fun _ _ m => isEmptyElim m,
      fun _ m => isEmptyElim m⟩
  have : FiniteDimensional ℝ EM := FiniteDimensional.of_locallyCompact_manifold M IM
  let θ : M → EM → E := fun m v => frameForm p (f₀ m) (mfderiv IM 𝓘(ℝ, V →L[ℂ] EllTwo) f₀ m v)
  let r : M → M → (V →L[ℂ] V) → Prop := fun m m' u =>
    u ∈ unitary (V →L[ℂ] V) ∧ f₀ m' = f₀ m ∘L u ∧ f₁ m' = f₁ m ∘L u
  let S₀ := coordShift (evenShift 0)
  let S₁ := coordShift (oddShift 0 0)
  have hS₁ : adjoint S₁ ∘L S₀ = 0 := by
    have h := congrArg adjoint adjoint_evenShift_zero_comp_oddShift
    rwa [adjoint_comp, adjoint_adjoint, map_zero] at h
  -- the normalisation of a map with the form `θ`
  have hnorm : ∀ {f : M → V →L[ℂ] EllTwo}, ContMDiff IM 𝓘(ℝ, V →L[ℂ] EllTwo) ∞ f →
      (∀ m, f m ∈ frames V EllTwo) → (∀ m m' u, r m m' u → f m' = f m ∘L u) →
      (∀ m v, frameForm p (f m) (mfderiv IM 𝓘(ℝ, V →L[ℂ] EllTwo) f m v) = θ m v) →
      ∃ g : M → V →L[ℂ] EllTwo, FrameJoined IM p r θ f g ∧
        ContMDiff IM 𝓘(ℝ, V →L[ℂ] EllTwo) ∞ g ∧ (∀ m, gram (g m) = 1) ∧
        (∀ m m' u, r m m' u → g m' = g m ∘L u) ∧
        ∀ m v, p (adjointComp V EllTwo (g m) (@id (V →L[ℂ] EllTwo)
          (mfderiv IM 𝓘(ℝ, V →L[ℂ] EllTwo) g m v))) = θ m v := fun {f} hf hm hr hθ =>
    ⟨fun m => normalise (f m), frameJoined_normalise hf hm hr hθ,
      fun m => (contDiffAt_normalise (hm m)).comp_contMDiffAt (hf m),
      fun m => gram_normalise (hm m),
      fun m m' u h => by simp only [hr m m' u h, normalise_comp_unitary _ (hm m) h.1],
      fun m v => (frameForm_mfderiv p (hm m) (hf.mdifferentiableAt (by simp)) v).symm.trans
        (hθ m v)⟩
  -- an isometric map after an isometry
  have hmove : ∀ (A : EllTwo →L[ℂ] EllTwo) {g : M → V →L[ℂ] EllTwo},
      ContMDiff IM 𝓘(ℝ, V →L[ℂ] EllTwo) ∞ g →
      ContMDiff IM 𝓘(ℝ, V →L[ℂ] EllTwo) ∞ (fun m => A ∘L g m) ∧
      ∀ m v, @id (V →L[ℂ] EllTwo)
          (mfderiv IM 𝓘(ℝ, V →L[ℂ] EllTwo) (fun y => A ∘L g y) m v) =
        A ∘L @id (V →L[ℂ] EllTwo) (mfderiv IM 𝓘(ℝ, V →L[ℂ] EllTwo) g m v) := fun A g hg =>
    ⟨(leftComp V A).contMDiff.comp hg, fun m v =>
      congr($(((leftComp V A).hasMFDerivAt.comp m
        (hg.mdifferentiableAt (x := m) (by simp)).hasMFDerivAt).mfderiv) v)⟩
  have hzero : ∀ (A B : EllTwo →L[ℂ] EllTwo) (F G : V →L[ℂ] EllTwo), adjoint A ∘L B = 0 →
      adjointComp V EllTwo (A ∘L F) (B ∘L G) = 0 := fun A B F G h => by
    rw [adjointComp_apply, adjoint_comp, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc (adjoint A), h, zero_comp, comp_zero]
  have hsame : ∀ (A : EllTwo →L[ℂ] EllTwo) (F G : V →L[ℂ] EllTwo), adjoint A ∘L A = 1 →
      adjointComp V EllTwo (A ∘L F) (A ∘L G) = adjointComp V EllTwo F G := fun A F G h => by
    rw [adjointComp_apply, adjointComp_apply, adjoint_comp, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc (adjoint A), h, one_def, id_comp]
  obtain ⟨g₀, j₀, hg₀, hg₀1, hr₀, hθ₀⟩ := hnorm h₀ hm₀ (fun _ _ _ h => h.2.1) fun _ _ => rfl
  obtain ⟨g₁, j₁, hg₁, hg₁1, hr₁, hθ₁⟩ := hnorm h₁ hm₁ (fun _ _ _ h => h.2.2) fun m v =>
    (hp m v).symm
  have hrot : ∀ {g g' : M → V →L[ℂ] EllTwo}, ContMDiff IM 𝓘(ℝ, V →L[ℂ] EllTwo) ∞ g →
      ContMDiff IM 𝓘(ℝ, V →L[ℂ] EllTwo) ∞ g' → (∀ m, gram (g m) = 1) → (∀ m, gram (g' m) = 1) →
      (∀ m m' u, r m m' u → g m' = g m ∘L u) → (∀ m m' u, r m m' u → g' m' = g' m ∘L u) →
      (∀ m v, p (adjointComp V EllTwo (g m) (@id (V →L[ℂ] EllTwo)
        (mfderiv IM 𝓘(ℝ, V →L[ℂ] EllTwo) g m v))) = θ m v) →
      (∀ m v, p (adjointComp V EllTwo (g' m) (@id (V →L[ℂ] EllTwo)
        (mfderiv IM 𝓘(ℝ, V →L[ℂ] EllTwo) g' m v))) = θ m v) →
      FrameJoined IM p r θ (fun m => S₀ ∘L g m) fun m => S₁ ∘L g' m := by
    intro g g' hg hg' hg1 hg'1 hrg hrg' hθg hθg'
    refine frameJoined_rotation (hmove S₀ hg).1 (hmove S₁ hg').1
      (fun m => (gram_isometry_comp S₀ (adjoint_coordShift_comp_self _) _).trans (hg1 m))
      (fun m => (gram_isometry_comp S₁ (adjoint_coordShift_comp_self _) _).trans (hg'1 m))
      (fun m => hzero _ _ _ _ adjoint_evenShift_zero_comp_oddShift)
      (fun m => hzero _ _ _ _ hS₁) (fun m v => ?_) (fun m v => ?_)
      (fun m m' u h => ⟨?_, ?_⟩) (fun m v => ?_) (fun m v => ?_)
    · refine (congrArg (adjointComp V EllTwo (S₀ ∘L g m)) ((hmove S₁ hg').2 m v)).trans ?_
      exact hzero _ _ _ _ adjoint_evenShift_zero_comp_oddShift
    · refine (congrArg (adjointComp V EllTwo (S₁ ∘L g' m)) ((hmove S₀ hg).2 m v)).trans ?_
      exact hzero _ _ _ _ hS₁
    · rw [hrg m m' u h, ContinuousLinearMap.comp_assoc]
    · rw [hrg' m m' u h, ContinuousLinearMap.comp_assoc]
    · refine (congrArg (fun w => p (adjointComp V EllTwo (S₀ ∘L g m) w))
        ((hmove S₀ hg).2 m v)).trans ?_
      rw [hsame _ _ _ (adjoint_coordShift_comp_self _)]
      exact hθg m v
    · refine (congrArg (fun w => p (adjointComp V EllTwo (S₁ ∘L g' m) w))
        ((hmove S₁ hg').2 m v)).trans ?_
      rw [hsame _ _ _ (adjoint_coordShift_comp_self _)]
      exact hθg' m v
  obtain ⟨k, hk, hmem, hk₀, hk₁, hu, hkp⟩ :=
    ((j₀.trans (frameJoined_coordShift_evenShift hg₀ hg₀1 hr₀ hθ₀)).trans
      ((hrot hg₀ hg₁ hg₀1 hg₁1 hr₀ hr₁ hθ₀ hθ₁).trans
        (hrot hg₁ hg₁ hg₁1 hg₁1 hr₁ hr₁ hθ₁ hθ₁).symm)).trans
      (j₁.trans (frameJoined_coordShift_evenShift hg₁ hg₁1 hr₁ hθ₁)).symm
  exact ⟨k, hk, hmem, hk₀, hk₁, fun u hu' m m' e₀ e₁ t => hu u hu' m m' ⟨hu', e₀, e₁⟩ t, hkp⟩

end ChernSimons.Universal
