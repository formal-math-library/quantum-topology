import Canon.BorderedFloer.CurveSum
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Sums of parallel decorated curves as block sums of matrices

The decorated curves `(γ, kᵢ, Aᵢ)` on one curve have the sum `(γ, ∑ kᵢ, ⨁ Aᵢ)`, whose matrix is the
block sum of theirs.

## Main results

* `BorderedFloer.DecoratedCurve.isDirectSum_iff_blockDiagonal`
-/

open Matrix

namespace BorderedFloer

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [CommRing F] {k : ι → ℕ} {n : ℕ}

/-- Vectors with components in the blocks of a decomposition of their indices. -/
def blockVectors (σ : (Σ i, Fin (k i)) ≃ Fin n) : (Fin n → F) ≃ₗ[F] ((i : ι) → Fin (k i) → F) :=
  (LinearEquiv.funCongrLeft F F σ).trans (LinearEquiv.piCurry F fun _ _ => F)

/-- A block sum of matrices acts in each block. -/
theorem blockVectors_mulVec (σ : (Σ i, Fin (k i)) ≃ Fin n) (A : ∀ i, GL (Fin (k i)) F)
    (v : Fin n → F) : blockVectors σ ((reindex σ σ (blockDiagonal' fun i => (A i).val)).mulVec v) =
      fun i => (A i).val.mulVec (blockVectors σ v i) := by
  ext i j
  change ∑ p : Fin n, reindex σ σ (blockDiagonal' fun i => (A i).val) (σ ⟨i, j⟩) p * v p =
    ∑ j' : Fin (k i), (A i).val j j' * v (σ ⟨i, j'⟩)
  rw [← σ.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp [blockDiagonal'_apply_eq]
  · intro l _ hl
    simp [blockDiagonal'_apply_ne _ _ _ hl.symm]
  · simp

/-- An isomorphism from a direct sum that carries the automorphisms of the summands to one of the
sum is a similarity with their block sum. -/
theorem exists_linearEquiv_single_iff [Nontrivial F] (A : ∀ i, GL (Fin (k i)) F)
    (B : GL (Fin n) F) :
    (∃ e : ((i : ι) → Fin (k i) → F) ≃ₗ[F] (Fin n → F),
      ∀ i v, e (Pi.single i ((A i).val.mulVec v)) = B.val.mulVec (e (Pi.single i v))) ↔
    ∃ (σ : (Σ i, Fin (k i)) ≃ Fin n) (P : GL (Fin n) F),
      (P * B * P⁻¹).val = reindex σ σ (blockDiagonal' fun i => (A i).val) := by
  have hsingle (i : ι) (v : Fin (k i) → F) :
      (fun j => (A j).val.mulVec ((Pi.single i v : (j : ι) → Fin (k j) → F) j)) =
        Pi.single i ((A i).val.mulVec v) := by
    ext1 j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  constructor
  · rintro ⟨e, he⟩
    have hcard : Fintype.card (Σ i, Fin (k i)) = Fintype.card (Fin n) := by
      have := e.finrank_eq
      simpa [Module.finrank_pi_fintype] using this
    let σ := Fintype.equivOfCardEq hcard
    let L := e.symm.trans (blockVectors (F := F) σ).symm
    let P : GL (Fin n) F := GeneralLinearGroup.toLin.symm
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv F (Fin n → F)).symm L)
    have hP (v : Fin n → F) : P.val.mulVec v = L v :=
      LinearMap.congr_fun (toLin'_toMatrix' (L : (Fin n → F) →ₗ[F] (Fin n → F))) v
    let T : ((i : ι) → Fin (k i) → F) →ₗ[F] ((i : ι) → Fin (k i) → F) :=
      LinearMap.pi fun j => (A j).val.mulVecLin ∘ₗ LinearMap.proj j
    have hB : B.val.mulVecLin ∘ₗ e.toLinearMap = e.toLinearMap ∘ₗ T := LinearMap.pi_ext fun i v =>
      (he i v).symm.trans (congrArg e (hsingle i v).symm)
    have key : P.val * B.val = reindex σ σ (blockDiagonal' fun i => (A i).val) * P.val := by
      refine toLin'.injective (LinearMap.ext fun v => ?_)
      obtain ⟨w, rfl⟩ := e.surjective v
      rw [toLin'_apply, toLin'_apply, ← mulVec_mulVec, ← mulVec_mulVec, hP, hP]
      refine (blockVectors (F := F) σ).injective ((blockVectors_mulVec σ A _).symm ▸ ?_)
      rw [show B.val.mulVec (e w) = e (T w) from LinearMap.congr_fun hB w]
      simp only [L, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
        LinearEquiv.apply_symm_apply]
      rfl
    refine ⟨σ, P, ?_⟩
    rw [Units.val_mul, Units.val_mul, key, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, Matrix.mul_one]
  · rintro ⟨σ, P, hP⟩
    refine ⟨(blockVectors σ).symm.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv F _
      (GeneralLinearGroup.toLin P⁻¹)), fun i v => ?_⟩
    have h := blockVectors_mulVec σ A ((blockVectors σ).symm (Pi.single i v))
    rw [← hP, LinearEquiv.apply_symm_apply, hsingle] at h
    change P⁻¹.val.mulVec ((blockVectors σ).symm (Pi.single i ((A i).val.mulVec v))) =
      B.val.mulVec (P⁻¹.val.mulVec ((blockVectors σ).symm (Pi.single i v)))
    rw [← h, LinearEquiv.symm_apply_apply, mulVec_mulVec, mulVec_mulVec, ← Units.val_mul,
      ← Units.val_mul, mul_assoc P, inv_mul_cancel_left]

/-- **The sum of decorated curves** `(γ, kᵢ, Aᵢ)` on one immersed curve `γ` is `(γ, ∑ kᵢ, ⨁ Aᵢ)`:
up to regular homotopy, reversal and similarity, `c` is the sum of the `C i` exactly when they lie
on one curve `γ` and the automorphism of `c` once round `γ` is the block sum of theirs. -/
theorem DecoratedCurve.isDirectSum_iff_blockDiagonal {C : ι → DecoratedCurve} {c : DecoratedCurve} :
    DecoratedCurve.IsDirectSum C c ↔ ∃ γ, IsImmersedCurve γ ∧
      ∃ (A : (i : ι) → GL (Fin (C i).rank) (ZMod 2)) (B : GL (Fin c.rank) (ZMod 2)),
        (∀ i, (C i).HasMonodromyAlong γ (A i)) ∧ c.HasMonodromyAlong γ B ∧
          ∃ (σ : (Σ i, Fin (C i).rank) ≃ Fin c.rank) (P : GL (Fin c.rank) (ZMod 2)),
            (P * B * P⁻¹).val = reindex σ σ (blockDiagonal' fun i => (A i).val) := by
  constructor
  · rintro ⟨γ, hγ, A, B, e, hA, hB, he⟩
    exact ⟨γ, hγ, A, B, hA, hB, (exists_linearEquiv_single_iff A B).1 ⟨e, he⟩⟩
  · rintro ⟨γ, hγ, A, B, hA, hB, h⟩
    obtain ⟨e, he⟩ := (exists_linearEquiv_single_iff A B).2 h
    exact ⟨γ, hγ, A, B, e, hA, hB, he⟩

end BorderedFloer
