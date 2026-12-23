/-
Residue ranks outside the box and at zero.
-/
import Canon.Lemmas.Cluster.ResidueRank.Move.Coinvariant

/-!
# Residue ranks outside the box

The residue pairing vanishes when some block has more variables than the positive part of its
exponent, and has rank one when there are no variables.

## Main results

* `Cluster.ResidueRank.rank_eq_zero_of_lt`, `Cluster.ResidueRank.graphRank_zero`.
-/

noncomputable section

open MvPolynomial

namespace Cluster.ResidueRank

variable {ι : Type*} [Fintype ι] {K : Type*} [Field K]

/-- More variables than exponents give rank zero. -/
theorem rank_eq_zero_of_lt {γ : ι → ℤ} {β : ι → ℕ} {k : ι} (h : (γ k).toNat < β k)
    (w : MvPolynomial (Var β) K) : rank K γ β w = 0 := by
  classical
  have hres : residue K γ β w = 0 := by
    by_cases hγ : ∀ v : Var β, 0 < γ v.1
    · obtain ⟨c, -, hc⟩ := exists_blockDiscriminant_eq (K := K) (β := β)
      refine LinearMap.ext fun p => ?_
      rw [residue_eq_coeffResidue, coeffResidue_apply hγ, LinearMap.zero_apply, hc, mul_assoc,
        mul_assoc, coeff_C_mul, mul_assoc]
      refine mul_eq_zero_of_right _ ?_
      rw [← alternation_staircase, alternation_apply, Finset.sum_mul, coeff_sum]
      refine Finset.sum_eq_zero fun e _ => ?_
      rw [smul_mul_assoc, coeff_smul, rename_monomial, coeff_monomial_mul', if_neg fun hle => ?_,
        smul_zero]
      have hlast : β k - 1 < β k := by omega
      have h' := hle (Equiv.sigmaCongrRight e ⟨k, ⟨β k - 1, hlast⟩⟩)
      rw [Finsupp.mapDomain_apply (Equiv.injective _), Finsupp.coe_equivFunOnFinite_symm,
        Finsupp.coe_equivFunOnFinite_symm] at h'
      simp only [Equiv.sigmaCongrRight_apply] at h'
      have : 0 < γ k := hγ ⟨k, ⟨β k - 1, hlast⟩⟩
      omega
    · rw [residue, if_neg hγ]
  have hp : pairing K γ β w = 0 := LinearMap.ext fun p => LinearMap.ext fun q => by
    simp [pairing, hres]
  rw [rank, hp, LinearMap.range_zero, finrank_bot]

/-- Outside the box the rank of a graph is zero. -/
theorem graphRank_eq_zero_of_lt {E : Finset (ι × ι)} {γ : ι → ℤ} {β : ι → ℕ} {k : ι}
    (h : (γ k).toNat < β k) : graphRank K E γ β = 0 :=
  rank_eq_zero_of_lt h _

/-- Without variables the rank is one. -/
theorem graphRank_zero (E : Finset (ι × ι)) (γ : ι → ℤ) : graphRank K E γ 0 = 1 := by
  have : IsEmpty (Var (0 : ι → ℕ)) := ⟨fun v => v.2.elim0⟩
  have h1 : ∀ p : blockSymmetric K (0 : ι → ℕ),
      p = coeff 0 (p : MvPolynomial (Var (0 : ι → ℕ)) K) • 1 := fun p => Subtype.ext (by
    rw [SetLike.val_smul, OneMemClass.coe_one, smul_eq_C_mul, mul_one]
    exact eq_C_of_isEmpty _)
  have h2 : pairing K γ 0 (linkWeight K E 0) 1 1 = 1 := by
    change residue K γ 0 _ (_ * _) = 1
    rw [residue, if_pos fun v : Var (0 : ι → ℕ) => v.2.elim0]
    simp [blockDiscriminant, linkWeight]
    exact (coeff_one _).trans (if_pos (Subsingleton.elim _ _))
  have h3 : LinearMap.range (pairing K γ 0 (linkWeight K E 0)) =
      K ∙ pairing K γ 0 (linkWeight K E 0) 1 := by
    refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).2 ⟨1, rfl⟩)
    rintro _ ⟨p, rfl⟩
    rw [h1 p, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  rw [graphRank, rank, h3]
  exact finrank_span_singleton fun h => by simp [h] at h2

end Cluster.ResidueRank

end
