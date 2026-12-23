/-
The 2-sphere has a stable framing and no framing.
-/
import Canon.Lemmas.Tangle.Higher.SphereFraming
import Canon.Lemmas.Topology.SphereVectorField
import Canon.Manifold.ClosedTangentFramed

/-!
# Framings and stable framings of the 2-sphere

A framing of an `m`-manifold trivialises the tangent bundle itself; an `n`-framing, for `n ≥ m`,
trivialises the bundle stabilised by `n - m` trivial lines.  For `n = m` the two notions agree.  For
`n > m` they differ: the 2-sphere has a 3-framing but no framing, since the first vector field of a
framing would be a tangent vector field without zeros.

* `Checks.Framings.isTangentFraming_iff_exists_stableFraming`: the framings of an `n`-manifold are
  its `n`-framings.
* `Checks.Framings.isEmpty_diffeomorph_sphere`: no framed surface is diffeomorphic to the 2-sphere.
* `Checks.Framings.stableFraming_sphere`: the 2-sphere has a 3-framing and no framing.
-/

open scoped Manifold ContDiff
open Metric Module Manifold

namespace Checks.Framings

section Stable

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [IsManifold I 1 M]

/-- The framings of an `n`-manifold are its `n`-framings, the trivialisations of the tangent bundle
stabilised by no line. -/
theorem isTangentFraming_iff_exists_stableFraming
    (F : (p : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p) :
    IsTangentFraming F ↔
      ∃ τ : HigherTangle.StableFraming I M (Fin 0 → ℝ) (EuclideanSpace ℝ (Fin n)),
        ∀ p v, τ.1 p (F p v, 0) = v := by
  constructor
  · intro hF
    have hfd (p : M) : FiniteDimensional ℝ (TangentSpace I p) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
    have ht (p : M) : T2Space (TangentSpace I p) :=
      inferInstanceAs (T2Space (EuclideanSpace ℝ (Fin n)))
    let τ : ∀ p : M, (TangentSpace I p × (Fin 0 → ℝ)) ≃L[ℝ] EuclideanSpace ℝ (Fin n) := fun p =>
      (LinearEquiv.prodUnique.trans (F p).symm).toContinuousLinearEquiv
    have hτ (p : M) (x : TangentSpace I p × (Fin 0 → ℝ)) : τ p x = (F p).symm x.1 := rfl
    refine ⟨HigherTangle.StableFraming.ofContinuous τ ?_, fun p v => (F p).symm_apply_apply v⟩
    exact ((continuous_snd.comp hF.2).comp continuous_fst)
  · rintro ⟨τ, hτ⟩
    have h₁ (p : M) (v : EuclideanSpace ℝ (Fin n)) : (τ.1 p).symm v = (F p v, 0) := by
      rw [ContinuousLinearEquiv.symm_apply_eq, hτ]
    refine ⟨(continuous_fst.comp τ.2.2).congr fun q => ?_, ?_⟩
    · simp only [Function.comp_apply, h₁]
    · have h₂ : Continuous fun x : TangentBundle I M => τ.1 x.proj (x.2, 0) :=
        τ.2.1.comp (continuous_id.prodMk continuous_const)
      refine ((FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin n)) _).prodMk h₂).congr
        fun x => ?_
      obtain ⟨v, hv⟩ := (F x.proj).surjective x.2
      rw [← hv, hτ, LinearEquiv.symm_apply_apply]

end Stable

section Sphere

/-- The dimension of the 2-sphere. -/
local instance fact_finrank : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

/-- The differential of a diffeomorphism onto the sphere, seen in `ℝ³`. -/
theorem mvfderiv_coe_comp {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    (e : M ≃ₘ⟮𝓡 2, 𝓡 2⟯ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (p : M)
    (v : TangentSpace (𝓡 2) p) :
    mvfderiv (𝓡 2) (fun p => (e p : EuclideanSpace ℝ (Fin 3))) p v =
      mvfderiv (𝓡 2) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → _) (e p)
        (mfderiv (𝓡 2) (𝓡 2) e p v) := by
  have h₁ : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → _) (e p) :=
    (contMDiff_coe_sphere (n := 2) (m := ∞)).mdifferentiableAt (by simp)
  have h := mfderiv_comp p h₁ (e.contMDiff.mdifferentiableAt (by simp))
  exact congrArg (fun L => L v) h

/-- **No framed surface is diffeomorphic to the 2-sphere.** -/
theorem isEmpty_diffeomorph_sphere {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M] [IsManifold (𝓡 2) 1 M]
    {F : (p : M) → EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] TangentSpace (𝓡 2) p} (hF : IsTangentFraming F) :
    IsEmpty (M ≃ₘ⟮𝓡 2, 𝓡 2⟯ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  refine ⟨fun e => ?_⟩
  have hf : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      fun p => (e p : EuclideanSpace ℝ (Fin 3)) :=
    (contMDiff_coe_sphere (n := 2) (m := ∞)).comp e.contMDiff
  have hs : Continuous fun v => (⟨e.symm v, F (e.symm v) (EuclideanSpace.single 0 1)⟩ :
      TangentBundle (𝓡 2) M) :=
    hF.1.comp (e.symm.continuous.prodMk continuous_const)
  obtain ⟨v, hv⟩ := EuclideanSpace.exists_eq_zero_of_tangent_sphere
    ((HigherTangle.continuous_mvfderiv_apply hf).comp hs) fun v => by
      have h := HigherTangle.inner_mvfderiv_coe_sphere (e (e.symm v))
        (mfderiv (𝓡 2) (𝓡 2) e (e.symm v) (F (e.symm v) (EuclideanSpace.single 0 1)))
      rw [← mvfderiv_coe_comp, e.apply_symm_apply] at h
      exact h
  have h₁ : mfderiv (𝓡 2) (𝓡 2) e (e.symm v) (F (e.symm v) (EuclideanSpace.single 0 1)) = 0 :=
    injective_mvfderiv_subtypeVal_sphere (n := 2) (e (e.symm v))
      (((mvfderiv_coe_comp e (e.symm v) _).symm.trans hv).trans (map_zero _).symm)
  have h₂ := (e.mfderivToContinuousLinearEquiv (by simp) (e.symm v)).injective
    (h₁.trans (map_zero _).symm)
  simpa using congrArg (fun u => (F (e.symm v)).symm u 0) h₂

/-- The 2-sphere has a 3-framing, by the position vector, and no framing. -/
theorem stableFraming_sphere :
    Nonempty (HigherTangle.StableFraming (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℝ
        (EuclideanSpace ℝ (Fin 3))) ∧
      ∀ F : (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] TangentSpace (𝓡 2) p, ¬ IsTangentFraming F :=
  ⟨⟨HigherTangle.StableFraming.sphere 2⟩, fun _ hF =>
    (isEmpty_diffeomorph_sphere hF).elim (Diffeomorph.refl _ _ _)⟩

end Sphere

end Checks.Framings
