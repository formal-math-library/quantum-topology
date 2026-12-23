import Canon.FurtherNotions.StronglyAmenable.Witnesses.Lamplighter
import Canon.FurtherNotions.StronglyAmenable.Witnesses.NormGrowth
import Canon.FurtherNotions.StronglyAmenable.Witnesses.PermutationInclusion
import Canon.FurtherNotions.StronglyAmenable.Witnesses.WordProjection

/-!
# The diagonal inclusion of the lamplighter group

The `32` generators of the lamplighter group over `ℤ⁴` act on the hyperfinite factor of the finitary
permutations of `ℕ` and define a diagonal inclusion of hyperfinite factors of index `32²`. It is
amenable, because so many words in the generators have equal values. The trace is not extremal on
the union of the relative commutants, because the lamp at the starting point is at last either on or
off.

## Main result

* `ComparisonTheorems.StronglyAmenable.DiagonalTower.exists_isAmenable_and_not_isExtremalTraceOn`
-/

open scoped TensorProduct ENNReal
open Subfactor VonNeumannAlgebra GroupVonNeumann

namespace ComparisonTheorems.StronglyAmenable

namespace DiagonalTower

section

variable {n : ℕ} [NeZero n] {G : Type*} [Group G] {σ : G →* Equiv.Perm ℕ} {g : Fin n → G}

/-- In the Jones tower of the inclusion that permutations of `ℕ` define, the dimension of the
relative commutant `(T 0)' ∩ T k` is the number of pairs of words of length `k` with equal
values. -/
theorem finrank_relativeCommutant_permCoeff (hσ : ∀ γ, γ ≠ 1 → σ γ ∉ finitaryPerm) (k : ℕ) :
    Module.finrank ℂ (relativeCommutant
        (wordLevel (permCoeff n) (fun p => (translation n).comp σ (g p)) 0)
        (wordLevel (permCoeff n) (fun p => (translation n).comp σ (g p)) k)) =
      Nat.card {q : (Fin k → Fin n) × (Fin k → Fin n) //
        word g k (Function.extend Fin.val q.1 0) = word g k (Function.extend Fin.val q.2 0)} := by
  have : Nontrivial (Coeff (permCoord n) (groupVN (⊤ : Subgroup (Equiv.Perm ℕ)))) :=
    ⟨1, 0, fun h => one_ne_zero (permCoeffTr_one.symm.trans ((congrArg _ h).trans (map_zero _)))⟩
  exact finrank_relativeCommutant_wordLevel (u := (translation n).comp σ)
    (fun γ => translation_mul_mul_star_mem (σ γ)) exists_eq_smul_one_of_mem_permCoeff
    (fun γ hγ => eq_zero_of_forall_mul_eq_mul_translation (hσ γ hγ)) exists_pos_permCoeffTr k

/-- The inclusion that permutations of `ℕ` define is amenable when the number of pairs of words with
equal values grows faster than every power of a number below `n²`. -/
theorem isAmenable_permSmall_permLarge (hσ : ∀ γ, γ ≠ 1 → σ γ ∉ finitaryPerm)
    (h : ∀ r : ℝ, r < n ^ 2 → ∃ k, 0 < k ∧ r ^ k <
      Nat.card {q : (Fin k → Fin n) × (Fin k → Fin n) //
        word g k (Function.extend Fin.val q.1 0) = word g k (Function.extend Fin.val q.2 0)}) :
    IsAmenable (permSmall n) (permLarge fun p => σ (g p)) := by
  refine isAmenable_of_lt_finrank (isJonesTower_permSmall_permLarge σ g) fun r hr hr' => ?_
  rw [jonesIndex_permSmall_permLarge, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_pow (Nat.cast_nonneg n), ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr] at hr'
  obtain ⟨k, hk, h⟩ := h r hr'
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  refine ⟨k, ?_⟩
  rwa [finrank_relativeCommutant_permCoeff hσ]

end

/-- **An amenable inclusion whose trace is not extremal.** Some amenable inclusion of hyperfinite
factors of type II₁ has a Jones tower whose trace is not extremal on the union of the relative
commutants. -/
theorem exists_isAmenable_and_not_isExtremalTraceOn :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), IsAmenable N M ∧ N.IsHyperfiniteB ∧ M.IsHyperfiniteB ∧
        ∃ (B : Type) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B) (_ : StarModule ℂ B)
          (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ), IsJonesTower N M T e tr ∧
          ¬ IsExtremalTraceOn tr (⨆ j, relativeCommutant (T 0) (T j)) := by
  obtain ⟨n, _, G, _, g, Z, _, _, hgrowth, hhalf, hset⟩ := Lamplighter.exists_word
  obtain ⟨σ, hσ⟩ := exists_hom_perm_notMem_finitaryPerm G
  exact ⟨_, _, _, _, _, _, isAmenable_permSmall_permLarge hσ hgrowth, isHyperfiniteB_permSmall,
    isHyperfiniteB_permLarge _, _, _, _, _, inferInstance, _, _, _,
    isJonesTower_permSmall_permLarge σ g,
    not_isExtremalTraceOn_wordLevel (u := (translation n).comp σ)
      (fun γ => translation_mul_mul_star_mem (σ γ)) exists_eq_smul_one_of_mem_permCoeff
      (fun γ hγ => eq_zero_of_forall_mul_eq_mul_translation (hσ γ hγ)) permCoeffTr_one
      permCoeffTr_mul_comm exists_pos_permCoeffTr hhalf hset⟩

end DiagonalTower

end ComparisonTheorems.StronglyAmenable
