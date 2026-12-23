/-
The theorems of Gekhtman, Shapiro and Vainshtein on compatible Poisson brackets.
-/
import Canon.Cluster.LogCanonical.Statements
import Canon.Lemmas.Cluster.LogCanonicalSeeds
import Canon.Lemmas.Cluster.PoissonPairExists
import Canon.Lemmas.Poisson.DerivationFamily

/-!
# Proofs of the theorems on compatible Poisson brackets
-/

open MvPolynomial

noncomputable section

namespace Cluster

variable (K L : Type*) [Field K] [Field L] (m : ℕ) [Algebra (MvPolynomial (Fin m) K) L]
  [IsFractionRing (MvPolynomial (Fin m) K) L] [Algebra K L]
  [IsScalarTower K (MvPolynomial (Fin m) K) L]

/-- The variables are a free generating set of the field of rational functions. -/
theorem algebraicIndependent_algebraMap_X :
    AlgebraicIndependent K fun i : Fin m => algebraMap (MvPolynomial (Fin m) K) L (X i) :=
  (algebraicIndependent_X (Fin m) K).map'
    (f := IsScalarTower.toAlgHom K (MvPolynomial (Fin m) K) L)
    (IsFractionRing.injective (MvPolynomial (Fin m) K) L)

/-- The variables generate the field of rational functions. -/
theorem adjoin_algebraMap_X :
    IntermediateField.adjoin K
      (Set.range fun i : Fin m => algebraMap (MvPolynomial (Fin m) K) L (X i)) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  have hpoly : ∀ p : MvPolynomial (Fin m) K, algebraMap (MvPolynomial (Fin m) K) L p ∈
      IntermediateField.adjoin K
        (Set.range fun i : Fin m => algebraMap (MvPolynomial (Fin m) K) L (X i)) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      exact IntermediateField.algebraMap_mem _ a
    | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      exact mul_mem hp (IntermediateField.subset_adjoin K _ (Set.mem_range_self i))
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin m) K) z
  exact div_mem (hpoly a) (hpoly b)

section Existence

-- the algebra structure in which the statement is read
attribute [local instance 10000] OreLocalization.instAlgebra

/-- **Existence of compatible Poisson brackets.** The bracket is `∑ Ω i j x i x j ∂i ∧ ∂j` for a
matrix `Ω` with `Bᵀ Ω = [D 0]`, `D` a symmetrizer of the principal part.

Route: Berenstein–Zelevinsky's compatible pairs at `q = 1`: such `Ω` exists for full rank
(`Cluster.exists_isPoissonPair`), gives a bracket (`PoissonAlgebra.exists_bracket_eq_smul_mul`), and
is carried by mutations (`Cluster.IsPoissonPair.mutate`,
`Cluster.SkewSymmetrizableSeed.isClusterCompatible_of_pair`). Departure: the cited page only refers
to Gekhtman, Shapiro and Vainshtein, who pass to other coordinates by an invertible monomial map
(their Lemma 1.1); here the computation stays with the cluster variables. -/
theorem exists_ne_zero_isClusterCompatible_proved {m : ℕ} {ex : Finset (Fin m)}
    (hex : ex.Nonempty) (B : Matrix (Fin m) ex ℤ) (hB : (principalPart B).IsSkewSymmetrizable)
    (hrank : (B.map (fun b : ℤ => (b : ℚ))).rank = ex.card) :
    ∃ P : PoissonAlgebra ℚ (FractionRing (MvPolynomial (Fin m) ℚ)),
      P.bracket ≠ 0 ∧
        P.IsClusterCompatible
          (fun i => algebraMap (MvPolynomial (Fin m) ℚ) (FractionRing (MvPolynomial (Fin m) ℚ))
            (X i)) B := by
  obtain ⟨d, hd, hdB⟩ := hB
  have hd' : ∀ l l' : ex, (d l : ℚ) * (B l l' : ℚ) = -((d l' : ℚ) * (B l' l : ℚ)) := fun l l' => by
    exact_mod_cast hdB l l'
  obtain ⟨Ω, hskew, hdiag, hpair⟩ := exists_isPoissonPair (f := fun j : ex => (j : Fin m)) B
    (hrank.trans (Fintype.card_coe ex).symm) (fun l => (d l : ℚ)) hd'
  obtain ⟨P, hP⟩ := PoissonAlgebra.exists_bracket_eq_smul_mul
    (algebraicIndependent_algebraMap_X ℚ (FractionRing (MvPolynomial (Fin m) ℚ)) m)
    (adjoin_algebraMap_X ℚ (FractionRing (MvPolynomial (Fin m) ℚ)) m) Ω hskew hdiag
  have hlc : P.IsLogCanonicalWith
      (fun i => algebraMap (MvPolynomial (Fin m) ℚ) (FractionRing (MvPolynomial (Fin m) ℚ)) (X i))
      (Matrix.of Ω) :=
    ⟨by ext i j; simp [← hskew j i], hP⟩
  refine ⟨P, fun h0 => ?_,
    SkewSymmetrizableSeed.isClusterCompatible_of_pair hlc hpair ⟨d, hd, hdB⟩⟩
  obtain ⟨l, hl⟩ := hex
  obtain ⟨i, j, hij⟩ := hpair.exists_ne_zero (l := ⟨l, hl⟩)
    (Int.cast_ne_zero.2 (hd ⟨l, hl⟩).ne')
  have h := hP i j
  simp only [h0, LinearMap.zero_apply] at h
  replace h := h.symm
  simp only [smul_eq_zero, mul_eq_zero] at h
  rcases h with h | h | h
  · exact hij h
  · exact (algebraicIndependent_algebraMap_X ℚ _ m).ne_zero i h
  · exact (algebraicIndependent_algebraMap_X ℚ _ m).ne_zero j h

end Existence

/-- **The characterisation of compatible Poisson brackets.**

Route: one mutation in each direction forces the condition
(`Cluster.SkewSymmetrizableSeed.sum_mul_eq_zero_of_isClusterCompatible`, using that no column
vanishes by `Cluster.exists_entry_ne_zero_of_rank`); the converse is
`Cluster.SkewSymmetrizableSeed.isClusterCompatible_of_pair`, as the condition passes to each mutated
seed by `Cluster.SkewSymmetrizableSeed.exists_pair_mutationAt`. Departure: the cited page only
refers to Gekhtman, Shapiro and Vainshtein; the computation is done directly. -/
theorem isClusterCompatible_iff_exists_diagonal_proved {m : ℕ} {ex : Finset (Fin m)}
    (_hex : ex.Nonempty) (B : Matrix (Fin m) ex ℤ) (hB : (principalPart B).IsSkewSymmetrizable)
    (hrank : (B.map (fun b : ℤ => (b : ℂ))).rank = ex.card)
    (P : PoissonAlgebra ℂ (FractionRing (MvPolynomial (Fin m) ℂ))) (Ω : Matrix (Fin m) (Fin m) ℂ)
    (hΩ : P.IsLogCanonicalWith
      (fun i => algebraMap (MvPolynomial (Fin m) ℂ) (FractionRing (MvPolynomial (Fin m) ℂ))
        (X i)) Ω) :
    P.IsClusterCompatible
        (fun i => algebraMap (MvPolynomial (Fin m) ℂ) (FractionRing (MvPolynomial (Fin m) ℂ))
          (X i)) B ↔
      ∃ D : ex → ℂ, ∀ (j : ex) (i : Fin m),
        ((B.map (fun b : ℤ => (b : ℂ))).transpose * Ω) j i =
          if i = (j : Fin m) then D j else 0 := by
  have hsum : ∀ (j : ex) (i : Fin m), ((B.map (fun b : ℤ => (b : ℂ))).transpose * Ω) j i =
      ∑ p, (B p j : ℂ) * Ω p i := fun j i => by
    simp [Matrix.mul_apply]
  constructor
  · intro hc
    refine ⟨fun j => ∑ p, (B p j : ℂ) * Ω p j, fun j i => ?_⟩
    rw [hsum]
    rcases eq_or_ne i (j : Fin m) with rfl | hi
    · simp
    · rw [if_neg hi]
      exact SkewSymmetrizableSeed.sum_mul_eq_zero_of_isClusterCompatible
        (algebraicIndependent_algebraMap_X ℂ _ m) hΩ hc
        (exists_entry_ne_zero_of_rank B (hrank.trans (Fintype.card_coe ex).symm)) j hi
  · rintro ⟨D, hD⟩
    refine SkewSymmetrizableSeed.isClusterCompatible_of_pair (D := D) hΩ (fun l i => ?_) hB
    rw [← hsum, hD]
    simp only [eq_comm]

end Cluster
