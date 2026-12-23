import Canon.FieldTheory.Galois.Descent
import Mathlib.Algebra.Polynomial.GroupRingAction
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Polynomial.Basic

namespace SemilinearAction.WideningProbe

open Polynomial

/-- Under the source's hypotheses (`L ⊇ k` finite Galois, `G = Gal(L/k)`, `W` an `L`-vector
space) a semilinear action is the printed notion: it is determined by its action map
`σ, w ↦ σw`, and a map `f : G → W → W` is the action map of a semilinear action exactly when it is
an action (`1` acts as the identity, `στ` as `σ` after `τ`) by additive maps with
`σ(ℓw) = (σℓ)(σw)`. -/
theorem semilinearAction_iff_printed (k L W : Type*) [Field k] [Field L] [Algebra k L]
    [FiniteDimensional k L] [IsGalois k L] [AddCommGroup W] [Module L W] :
    (∀ ρ ρ' : SemilinearAction (L ≃ₐ[k] L) L W,
        (∀ (σ : L ≃ₐ[k] L) (w : W), ρ.act σ w = ρ'.act σ w) → ρ = ρ') ∧
    ∀ f : (L ≃ₐ[k] L) → W → W,
      (∃ ρ : SemilinearAction (L ≃ₐ[k] L) L W, ∀ (σ : L ≃ₐ[k] L) (w : W), ρ.act σ w = f σ w) ↔
        (∀ w : W, f 1 w = w) ∧ (∀ (σ τ : L ≃ₐ[k] L) (w : W), f (σ * τ) w = f σ (f τ w)) ∧
        (∀ (σ : L ≃ₐ[k] L) (v w : W), f σ (v + w) = f σ v + f σ w) ∧
        (∀ (σ : L ≃ₐ[k] L) (ℓ : L) (w : W), f σ (ℓ • w) = σ ℓ • f σ w) := by
  refine ⟨fun ρ ρ' h => ?_, fun f => ⟨?_, ?_⟩⟩
  · cases ρ
    cases ρ'
    congr 1
    exact MonoidHom.ext fun σ => AddMonoidHom.ext fun w => h σ w
  · rintro ⟨ρ, hρ⟩
    refine ⟨fun w => ?_, fun σ τ w => ?_, fun σ v w => ?_, fun σ ℓ w => ?_⟩
    · rw [← hρ, map_one]
      rfl
    · rw [← hρ, ← hρ, ← hρ, map_mul]
      rfl
    · rw [← hρ, ← hρ, ← hρ, map_add]
    · rw [← hρ, ← hρ, ρ.map_smul]
      rfl
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨{ act := { toFun := fun σ => AddMonoidHom.mk' (f σ) (h3 σ)
                       map_one' := AddMonoidHom.ext fun w => h1 w
                       map_mul' := fun σ τ => AddMonoidHom.ext fun w => h2 σ τ w }
              map_smul := fun σ ℓ w => h4 σ ℓ w }, fun _ _ => rfl⟩

/-- At the printed case: `ℂ ⊇ ℝ` is a finite Galois extension, and `Gal(ℂ/ℝ)` acting on the
`ℂ`-vector space `ℂ` by `σ w = σ(w)`, an action by additive maps with `σ(ℓw) = (σℓ)(σw)`, is a
semilinear action. -/
theorem exists_semilinearAction_complex :
    FiniteDimensional ℝ ℂ ∧ IsGalois ℝ ℂ ∧
      ∃ ρ : SemilinearAction (ℂ ≃ₐ[ℝ] ℂ) ℂ ℂ, ∀ (σ : ℂ ≃ₐ[ℝ] ℂ) (w : ℂ), ρ.act σ w = σ w := by
  have : IsAlgClosure ℝ ℂ := ⟨Complex.isAlgClosed, inferInstance⟩
  have hG : IsGalois ℝ ℂ := inferInstance
  exact ⟨inferInstance, hG, ((semilinearAction_iff_printed ℝ ℂ ℂ).2 fun σ w => σ w).mpr
    ⟨fun _ => rfl, fun _ _ _ => rfl, fun σ v w => map_add σ v w, fun σ ℓ w => map_mul σ ℓ w⟩⟩

/-- Off the printed case: `Gal(ℂ/ℝ)` acting coefficientwise on the `ℂ[X]`-module `ℂ[X]`, where
`ℂ[X]` is not a field (so `W` is no vector space and `G` is not the Galois group of `ℂ[X]`), is a
semilinear action, and complex conjugation moves the constant `i`. -/
theorem exists_semilinearAction_polynomial :
    ¬ IsField ℂ[X] ∧
      ∃ ρ : SemilinearAction (ℂ ≃ₐ[ℝ] ℂ) ℂ[X] ℂ[X],
        ρ.act Complex.conjAe (C Complex.I) = C (-Complex.I) ∧ C (-Complex.I) ≠ C Complex.I := by
  refine ⟨Polynomial.not_isField ℂ,
    { act := DistribMulAction.toAddMonoidEnd (ℂ ≃ₐ[ℝ] ℂ) ℂ[X]
      map_smul := fun σ ℓ w => smul_mul' σ ℓ w }, ?_, ?_⟩
  · change Complex.conjAe • C Complex.I = C (-Complex.I)
    rw [smul_C, AlgEquiv.smul_def, Complex.conjAe_coe, Complex.conj_I]
  · intro h
    have h' := congrArg Complex.im (C_inj.mp h)
    norm_num at h'

end SemilinearAction.WideningProbe
