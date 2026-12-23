import Canon.Lemmas.BandInsulator.FreeBand
import Canon.Lemmas.BandInsulator.PartialPolar

/-!
# Free systems are those with a trivial Bloch bundle

A system is free exactly when its Bloch bundle is a trivial complex vector bundle: the
trivialisation need not be isometric.

## Main results

* `AltlandZirnbauer.LatticeSystem.isFree_iff_exists_injective`
-/

noncomputable section

open KTheory Matrix
open scoped ComplexOrder InnerProductSpace

namespace AltlandZirnbauer.LatticeSystem

variable {d : ℕ} {σ : LatticeSymmetry d}

/-- A system is free when its Bloch bundle has a continuous orthonormal frame. -/
theorem isFree_of_conjTranspose_mul {S : LatticeSystem σ} {N : ℕ}
    {W : σ.Torus → Matrix (Fin S.rank) (Fin N) ℂ} (hW : Continuous W)
    (hl : ∀ χ, (W χ)ᴴ * W χ = 1) (hr : ∀ χ, W χ * (W χ)ᴴ = S.projMatrix χ) : S.IsFree := by
  have hP (χ v) : S.proj χ v = WithLp.toLp 2 (W χ *ᵥ ((W χ)ᴴ *ᵥ v.ofLp)) := by
    rw [mulVec_mulVec, hr]
    exact (σ.symbolMap_matrixOf S.proj χ v).symm
  refine ⟨N, ⟨fun χ => LinearMap.toContinuousLinearMap (toEuclideanLin (W χ)),
    (LinearMap.continuous_of_finiteDimensional
      ((toEuclideanLin (𝕜 := ℂ) (m := Fin S.rank) (n := Fin N)).trans
        LinearMap.toContinuousLinearMap).toLinearMap).comp hW⟩,
    fun χ => ⟨fun v w => ?_, Set.Subset.antisymm ?_ ?_⟩⟩
  · show ⟪toEuclideanLin (W χ) v, toEuclideanLin (W χ) w⟫_ℂ = ⟪v, w⟫_ℂ
    rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint]
    simp [toEuclideanLin, toLpLin_apply, mulVec_mulVec, hl χ]
  · rintro _ ⟨v, rfl⟩
    refine ⟨WithLp.toLp 2 (W χ *ᵥ v.ofLp), (hP χ _).trans (congrArg (WithLp.toLp 2) ?_)⟩
    show W χ *ᵥ ((W χ)ᴴ *ᵥ (W χ *ᵥ v.ofLp)) = _
    rw [mulVec_mulVec _ (W χ)ᴴ, hl, one_mulVec]
    rfl
  · rintro _ ⟨v, rfl⟩
    exact ⟨WithLp.toLp 2 ((W χ)ᴴ *ᵥ v.ofLp), (hP χ v).symm⟩

/-- A system is **free over the translations** exactly when its Bloch bundle is a trivial complex
vector bundle: a continuous family of injective linear maps carries `ℂ^N` onto it. -/
theorem isFree_iff_exists_injective (S : LatticeSystem σ) :
    S.IsFree ↔ ∃ (N : ℕ)
      (ψ : C(σ.Torus, EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin S.rank))),
        ∀ χ, Function.Injective (ψ χ) ∧ Set.range (ψ χ) = Set.range (S.proj χ) := by
  refine ⟨fun ⟨N, ψ, hψ⟩ => ⟨N, ψ, fun χ =>
    ⟨((ψ χ : EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin S.rank)).isometryOfInner
      (hψ χ).1).injective, (hψ χ).2⟩⟩, fun ⟨N, ψ, hψ⟩ => ?_⟩
  let R : C(σ.Torus, Matrix (Fin S.rank) (Fin N) ℂ) := σ.matrixOf ψ
  have hR (χ v) : R χ *ᵥ v = (ψ χ (WithLp.toLp 2 v)).ofLp :=
    congrArg WithLp.ofLp (σ.symbolMap_matrixOf ψ χ (WithLp.toLp 2 v))
  have hP (χ v) : S.projMatrix χ *ᵥ v = (S.proj χ (WithLp.toLp 2 v)).ofLp :=
    congrArg WithLp.ofLp (σ.symbolMap_matrixOf S.proj χ (WithLp.toLp 2 v))
  have hinj χ : Function.Injective (R χ).mulVec := fun v w h => by
    rw [hR, hR] at h
    exact congrArg WithLp.ofLp ((hψ χ).1 (WithLp.ofLp_injective 2 h))
  have hunit χ : IsUnit ((R χ)ᴴ * R χ) :=
    (PosDef.conjTranspose_mul_self _ (hinj χ)).isUnit
  have hleft χ : S.projMatrix χ * R χ = R χ := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    obtain ⟨w, hw⟩ : ψ χ (WithLp.toLp 2 (Pi.single i 1)) ∈ Set.range (S.proj χ) :=
      (hψ χ).2 ▸ ⟨_, rfl⟩
    rw [← mulVec_mulVec, hR, hP, WithLp.toLp_ofLp, ← hw, ← ContinuousLinearMap.comp_apply,
      (S.proj_isProjection χ).1]
  have hright χ : (R χ)ᴴ * S.projMatrix χ = (R χ)ᴴ := by
    rw [← (S.projMatrix_herm χ).eq, ← conjTranspose_mul, hleft]
  have h χ : FreeFermion.RangeInverse 1 (S.projMatrix χ) (R χ) (((R χ)ᴴ * R χ)⁻¹ * (R χ)ᴴ) := by
    refine ⟨isHermitian_one, S.projMatrix_herm χ, one_mul 1, S.projMatrix_idem χ, hleft χ,
      Matrix.mul_one _, Matrix.one_mul _, by rw [Matrix.mul_assoc, hright], by
        rw [Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 (hunit χ))], ?_⟩
    refine Matrix.ext_of_mulVec_single fun i => ?_
    obtain ⟨v, hv⟩ : S.proj χ (WithLp.toLp 2 (Pi.single i 1)) ∈ Set.range (ψ χ) :=
      (hψ χ).2.symm ▸ ⟨_, rfl⟩
    have e : S.projMatrix χ *ᵥ Pi.single i 1 = R χ *ᵥ v.ofLp := by
      rw [hP, ← hv, hR, WithLp.toLp_ofLp]
    have hG : R χ * (((R χ)ᴴ * R χ)⁻¹ * (R χ)ᴴ) =
        R χ * (((R χ)ᴴ * R χ)⁻¹ * (R χ)ᴴ) * S.projMatrix χ := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hright]
    rw [hG, ← mulVec_mulVec, e, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 (hunit χ)), Matrix.mul_one]
  exact isFree_of_conjTranspose_mul
    (FreeFermion.continuous_polar continuous_const S.projMatrix.continuous R.continuous h)
    (fun χ => (h χ).conjTranspose_mul_polar) fun χ => (h χ).polar_mul_conjTranspose

end AltlandZirnbauer.LatticeSystem

end
