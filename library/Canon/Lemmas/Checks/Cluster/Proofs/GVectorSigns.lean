/-
Sign coherence of the g-vectors of the cluster variables of a seed.
-/
import Canon.Cluster.ThetaBases.Proofs.ThetaPositivity

/-!
# Sign coherence of g-vectors

The coordinates at one index of the g-vectors of all cluster variables of a seed are all
non-negative or all non-positive, for every skew-symmetrisable matrix: the hyperplanes of the
basis elements do not cut the cluster chamber.

## Main statement

* `Checks.GVectors.exists_sign_gVector`: Theorem 5.11 of Gross, Hacking, Keel and Kontsevich.
-/

noncomputable section

open Cluster Cluster.SkewSymmetrizableSeed MvPolynomial

namespace Checks.GVectors

variable {n : ℕ} {ε : Matrix (Fin n) (Fin n) ℤ} {d : Fin n → ℕ+}
  {S : (Fin (n + n) → FractionRing (MvPolynomial (Fin n ⊕ Fin n) ℚ)) ×
    Matrix (Fin (n + n)) (Finset.univ.map (Fin.castAddEmb n) : Finset (Fin (n + n))) ℤ}

/-- The least exponents of the coefficients in the members of a seed. -/
theorem hasTropicalValue_seed (hS : LabelledReachable (principalInitialSeed ε) S) (j : Fin n)
    (l : Fin (n + n)) :
    HasTropicalValue (Sum.inr j) (S.1 l) (if l = Fin.natAdd n j then 1 else 0) := by
  refine hasTropicalValue_of_labelledReachable (fun h => ?_) (fun l => ?_) hS l
  · rw [finSumFinEquiv_symm_mem_iff, finSumFinEquiv_symm_apply_natAdd] at h
    simp at h
  · have h := hasTropicalValue_X (σ := Fin n ⊕ Fin n) (Sum.inr j) (finSumFinEquiv.symm l)
    simpa only [principalInitialSeed, Equiv.symm_apply_eq, finSumFinEquiv_apply_right] using h

/-- **Sign coherence of g-vectors** (Theorem 5.11 of the source): the coordinates at `i` of the
g-vectors of the cluster variables of a seed have one sign. -/
theorem exists_sign_gVector (hε : ∀ i j, ((d i : ℕ) : ℤ) * ε i j = -(((d j : ℕ) : ℤ) * ε j i))
    (hS : LabelledReachable (principalInitialSeed ε) S) (i : Fin n) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      ∀ j g, IsGVector ε (S.1 (Fin.castAdd n j)) g → 0 ≤ s * g i := by
  have hB := isScaledFullRank_principalExchangeMatrix (ex := Finset.univ) fun i j _ => hε i j
  have hren : renameMatrix finSumFinEquiv.symm finSumFinEquiv_symm_mem_iff
      (principalInitialSeed ε).2 = principalExchangeMatrix Finset.univ ε := renameMatrix_principal ε
  obtain ⟨v, hv⟩ := exists_isChamberVectors (d := Sum.elim d d) finSumFinEquiv.symm
    finSumFinEquiv_symm_mem_iff hS
    (fun U hU l => (hasTropicalValue_seed hU ((finSumFinEquiv.symm l).elim id id) l).ne_zero)
    (by rwa [hren])
  have hx : (principalInitialSeed ε).1 ∘ finSumFinEquiv =
      fun l => algebraMap (MvPolynomial (Fin n ⊕ Fin n) ℚ) _ (X l) :=
    funext fun l => by simp [principalInitialSeed]
  rw [hren, Equiv.symm_symm, hx] at hv
  obtain ⟨f, hf, hsign⟩ := hv.exists_sign hB
    ⟨Sum.inl i, Finset.mem_map_of_mem Function.Embedding.inl (Finset.mem_univ i)⟩
  refine ⟨-f, by omega, fun j g hg => ?_⟩
  have h := (hv.isGVector (fun i j _ => hε i j) j fun a => ?_).2
  · rw [Function.comp_apply, finSumFinEquiv_apply_left] at h
    rw [hg.unique h]
    have := hsign (Sum.inl j)
    simp only [Function.comp_apply]
    linarith
  · have h := hasTropicalValue_seed hS a (Fin.castAdd n j)
    rw [if_neg fun h => ?_] at h
    · simpa only [Function.comp_apply, finSumFinEquiv_apply_left] using h
    · have := congrArg Fin.val h
      simp at this
      omega

end Checks.GVectors
