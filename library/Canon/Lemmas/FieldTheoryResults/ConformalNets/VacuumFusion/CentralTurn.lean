/-
Relative tensor products turned by a central unitary.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.Presentation

/-!
# Relative tensor products turned by a central unitary

A unitary of the standard bimodule of the middle algebra turns the bounded vectors of the first
bimodule, and with the products of turned vectors a relative tensor product is still one. Operators
act on the first or the second factor as before, so a horizontal fusion stays one.

## Main definitions

* `FieldTheoryResults.ConformalNets.turnedVector`: turned bounded vectors.
* `FieldTheoryResults.ConformalNets.turnedProduct`: relative tensor products of turned vectors.

## Main results

* `FieldTheoryResults.ConformalNets.isHorizontalFusionUnitary_turnedProduct`: horizontal fusions stay.
-/

open VonNeumannAlgebra ConformalNet
open scoped InnerProductSpace

noncomputable section

namespace FieldTheoryResults.ConformalNets

section Product

variable {M N P : VonNeumannAlgCat.{0}} {S : StandardForm N.alg} {X : Bimodule M.alg N.alg}
  {Y : Bimodule N.alg P.alg} {Q : S.space ≃ₗᵢ[ℂ] S.space}

/-- A bounded vector after a unitary of the standard bimodule. -/
def turnedVector (hQ : IsBimoduleUnitary S.toBimodule S.toBimodule Q) (ξ : S.boundedVectors X) :
    S.boundedVectors X :=
  ⟨ξ.1 ∘L (Q.toContinuousLinearEquiv : S.space →L[ℂ] S.space), fun y =>
    ContinuousLinearMap.ext fun v =>
      (congrArg ξ.1 (hQ.2 y v)).trans (DFunLike.congr_fun (ξ.2 y) (Q v))⟩

/-- The inverse of a unitary of the standard bimodule. -/
theorem isBimoduleUnitary_symm (hQ : IsBimoduleUnitary S.toBimodule S.toBimodule Q) :
    IsBimoduleUnitary S.toBimodule S.toBimodule Q.symm :=
  ⟨fun x v => Q.symm_apply_eq.2 ((hQ.1 x _).trans (congrArg (S.rep x) (Q.apply_symm_apply v))).symm,
    fun y v => Q.symm_apply_eq.2
      ((hQ.2 y _).trans (congrArg (S.right y).unop (Q.apply_symm_apply v))).symm⟩

theorem turnedVector_symm_turnedVector (hQ : IsBimoduleUnitary S.toBimodule S.toBimodule Q)
    (ξ : S.boundedVectors X) : turnedVector (isBimoduleUnitary_symm hQ) (turnedVector hQ ξ) = ξ :=
  Subtype.ext (ContinuousLinearMap.ext fun v => congrArg ξ.1 (Q.apply_symm_apply v))

theorem turnedVector_turnedVector_symm (hQ : IsBimoduleUnitary S.toBimodule S.toBimodule Q)
    (ξ : S.boundedVectors X) : turnedVector hQ (turnedVector (isBimoduleUnitary_symm hQ) ξ) = ξ :=
  Subtype.ext (ContinuousLinearMap.ext fun v => congrArg ξ.1 (Q.symm_apply_apply v))

/-- Turning vectors keeps their inner products. -/
theorem innerN_turnedVector (hQ : IsBimoduleUnitary S.toBimodule S.toBimodule Q)
    (ξ ξ' : S.boundedVectors X) :
    StandardForm.innerN (turnedVector hQ ξ) (turnedVector hQ ξ') = StandardForm.innerN ξ ξ' := by
  refine S.rep_injective (ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => ?_)
  have h : ξ.1.adjoint (ξ'.1 (Q v)) = Q (S.rep (StandardForm.innerN ξ ξ') v) := by
    rw [show Q (S.rep (StandardForm.innerN ξ ξ') v) = S.rep (StandardForm.innerN ξ ξ') (Q v) from
      hQ.1 _ v, StandardForm.rep_innerN]
    rfl
  rw [StandardForm.rep_innerN]
  show ⟪w, ContinuousLinearMap.adjoint (turnedVector hQ ξ).1 (ξ'.1 (Q v))⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  show ⟪ξ.1 (Q w), ξ'.1 (Q v)⟫_ℂ = _
  rw [← ContinuousLinearMap.adjoint_inner_right, h, Q.inner_map_map]

/-- The relative tensor product with the products of turned vectors. -/
def turnedProduct (hQ : IsBimoduleUnitary S.toBimodule S.toBimodule Q)
    (R : RelativeTensorProduct S X Y) : RelativeTensorProduct S X Y where
  toBimodule := R.toBimodule
  tmul ξ η := R.tmul (turnedVector hQ ξ) η
  inner_tmul ξ ξ' η η' := by rw [R.inner_tmul, innerN_turnedVector]
  dense_span := R.dense_span.mono (Submodule.span_mono (by
    rintro _ ⟨⟨ξ, η⟩, rfl⟩
    exact ⟨(turnedVector (isBimoduleUnitary_symm hQ) ξ, η),
      congrArg (R.tmul · η) (turnedVector_turnedVector_symm hQ ξ)⟩))
  left_tmul x ξ ξ' η h := R.left_tmul x _ _ η (ContinuousLinearMap.ext fun v =>
    DFunLike.congr_fun h (Q v))
  tmul_right z ξ η := R.tmul_right z _ η

end Product

section Fusion

variable {A B C : Net} {D₁ E₁ : BicolouredNet A B} {D₂ E₂ : BicolouredNet B C}
  {F E : BicolouredNet A C} {φ : BicolouredNet.Fusion D₁ D₂ F} {ψ : BicolouredNet.Fusion E₁ E₂ E}
  {H : Sector D₁ E₁} {K : Sector D₂ E₂} {V : Sector F E}
  {S : StandardForm (B.alg gluingInterval).alg} {Q : S.space ≃ₗᵢ[ℂ] S.space}

/-- A vector is positive for a unit if the turned one is positive for the turned unit. -/
theorem isPositiveVector_turnedVector (hQ : IsBimoduleUnitary S.toBimodule S.toBimodule Q)
    {G : BicolouredNet A B} {L : Sector G G} {SG : StandardForm (G.alg BiInterval.standard).alg}
    {S₀ : StandardForm ((BicolouredNet.identity B).alg BiInterval.standard).alg}
    (U : S.space ≃ₗᵢ[ℂ] S₀.space) (u : SG.space ≃ₗᵢ[ℂ] L.space)
    (ξ : S.boundedVectors L.firstBimodule) :
    IsPositiveVector (Q.trans U) u (turnedVector hQ ξ) ↔ IsPositiveVector U u ξ :=
  iff_of_eq (congrArg (IsConeMap S₀ SG) (ContinuousLinearMap.ext fun v =>
    congrArg (fun w => u.symm (ξ.1 w)) (Q.apply_symm_apply (U.symm v))))

/-- **A horizontal fusion with the products of turned vectors is one with the products
themselves.** -/
theorem isHorizontalFusionUnitary_turnedProduct
    (hQ : IsBimoduleUnitary S.toBimodule S.toBimodule Q)
    {R : RelativeTensorProduct S H.firstBimodule K.secondBimodule}
    {p : R.toBimodule.space ≃ₗᵢ[ℂ] V.space}
    (hp : IsHorizontalFusionUnitary φ ψ V (⟨S, turnedProduct hQ R⟩ : Sector.Gluing H K) p) :
    IsHorizontalFusionUnitary φ ψ V (⟨S, R⟩ : Sector.Gluing H K) p := by
  have first : ∀ {a : H.space →L[ℂ] H.space} {T : R.toBimodule.space →L[ℂ] R.toBimodule.space},
      (⟨S, turnedProduct hQ R⟩ : Sector.Gluing H K).ActsOnFirst a T →
        (⟨S, R⟩ : Sector.Gluing H K).ActsOnFirst a T := fun h ξ ξ' η e => by
    have h := h (turnedVector (isBimoduleUnitary_symm hQ) ξ)
      (turnedVector (isBimoduleUnitary_symm hQ) ξ') η
      (ContinuousLinearMap.ext fun v => DFunLike.congr_fun e (Q.symm v))
    exact ((congrArg _ (congrArg (R.tmul · η) (turnedVector_turnedVector_symm hQ ξ))).symm.trans
      h).trans (congrArg (R.tmul · η) (turnedVector_turnedVector_symm hQ ξ'))
  have second : ∀ {b : K.space →L[ℂ] K.space} {T : R.toBimodule.space →L[ℂ] R.toBimodule.space},
      (⟨S, turnedProduct hQ R⟩ : Sector.Gluing H K).ActsOnSecond b T →
        (⟨S, R⟩ : Sector.Gluing H K).ActsOnSecond b T := fun h ξ η => by
    have h := h (turnedVector (isBimoduleUnitary_symm hQ) ξ) η
    exact ((congrArg _ (congrArg (R.tmul · η) (turnedVector_turnedVector_symm hQ ξ))).symm.trans
      h).trans (congrArg (R.tmul · _) (turnedVector_turnedVector_symm hQ ξ))
  exact ⟨fun J hJ x => first (hp.white J hJ x), fun J hJ y => second (hp.black J hJ y),
    fun I hI x => first (hp.upper_first I hI x), fun I hI y => second (hp.upper_second I hI y),
    fun I hI x => first (hp.lower_first I hI x), fun I hI y => second (hp.lower_second I hI y)⟩

end Fusion

end FieldTheoryResults.ConformalNets
