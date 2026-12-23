import Canon.FockGoncharov.DonaldsonThomas.Proofs.SignCoherence

/-!
# The matrix of a seed from the runs of the basic points

By sign coherence each mutation of a run is linear on the runs of the basic points, and the
mutated matrix is the transport of the matrix by that linear map.  So the runs of the basic points
determine the matrix at the end, and a run that negates them leads back to its matrix.

## Main statements

* `GarsideBaxter.DonaldsonThomas.foldl_matrixMutation_eq_dotProduct`: the matrix at the end.
* `GarsideBaxter.DonaldsonThomas.isClusterDTSequence_of_tropical`: negated basic points suffice
  for a cluster Donaldson–Thomas sequence.
-/

open Cluster Matrix

namespace GarsideBaxter.DonaldsonThomas

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The coordinates at `i` of the runs of the basic points. -/
def runCoordinates (ε : Matrix I I ℤ) (ks : List I) (i : I) : I → ℤ :=
  fun l => tropicalXRun ε ks (Pi.single l 1) i

/-- The matrix at the end of a run is the form of the first one at the runs of the basic points. -/
theorem foldl_matrixMutation_eq_dotProduct {ε : Matrix I I ℤ} (hε : ∀ i j, ε i j = -ε j i)
    (ks : List I) (i j : I) :
    ks.foldl (matrixMutation id) ε i j =
      runCoordinates ε ks i ⬝ᵥ ε *ᵥ runCoordinates ε ks j := by
  induction ks using List.reverseRecOn generalizing i j with
  | nil =>
    have h : ∀ i, runCoordinates ε [] i = Pi.single i 1 := fun i => funext fun l => by
      simp [runCoordinates, tropicalXRun, Pi.single_apply, eq_comm]
    simp [h, mulVec_single]
  | append_singleton ks k ih =>
    obtain ⟨s, hs, hsl⟩ := exists_sign_tropicalXRun hε ks k
    set ε' := ks.foldl (matrixMutation id) ε with hε'
    have hskew := foldl_matrixMutation_skew ks hε
    have hk : runCoordinates ε (ks ++ [k]) k = -runCoordinates ε ks k := funext fun l => by
      simp [runCoordinates, tropicalXRun_append, tropicalXRun, tropicalXMutation]
    have hne : ∀ i, i ≠ k → runCoordinates ε (ks ++ [k]) i =
        runCoordinates ε ks i + max (s * ε' i k) 0 • runCoordinates ε ks k := fun i hi => by
      funext l
      simp [runCoordinates, tropicalXRun_append, tropicalXRun, ← hε',
        tropicalXMutation_eq ε' k _ hi hs (hsl l)]
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ← hε']
    have hkk : ε' k k = 0 := by have := hskew k k; rw [← hε'] at this; omega
    by_cases hi : i = k <;> by_cases hj : j = k
    · rw [matrixMutation_of_eq id ε' k i j (.inl hi), hi, hj, hk]
      simp [mulVec_neg, ← ih, hkk]
    · rw [matrixMutation_of_eq id ε' k i j (.inl hi), hi, hk, hne j hj]
      simp only [mulVec_add, mulVec_smul, dotProduct_add, neg_dotProduct, dotProduct_smul,
        smul_eq_mul, ← ih, hkk, neg_zero, mul_zero, add_zero]
    · rw [matrixMutation_of_eq id ε' k i j (.inr hj), hj, hk, hne i hi]
      simp only [mulVec_neg, add_dotProduct, dotProduct_neg, smul_dotProduct, smul_eq_mul, ← ih,
        hkk, mul_zero, add_zero]
    · rw [matrixMutation_of_ne id ε' k i j hi hj, hne i hi, hne j hj]
      simp only [id_eq, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, ← ih, hkk, mul_zero, add_zero]
      rw [show ε' j k = -ε' k j from hskew j k]
      rcases hs with rfl | rfl
      · simp only [one_mul]; ring
      · simp only [neg_mul, one_mul, neg_neg]
        linear_combination ε' k j * max_zero_sub_max_neg_zero (ε' i k) -
          ε' i k * max_zero_sub_max_neg_zero (ε' k j)

/-- A run that negates the basic points, up to a relabelling, is a cluster Donaldson–Thomas
sequence. -/
theorem isClusterDTSequence_of_tropical {ε : Matrix I I ℤ} (hε : ∀ i j, ε i j = -ε j i)
    {ks : List I} {π : Equiv.Perm I}
    (h : ∀ l i, tropicalXRun ε ks (Pi.single l 1) (π i) = -(Pi.single l (1 : ℤ) : I → ℤ) i) :
    IsClusterDTSequence ε ks π := by
  refine ⟨fun i j => ?_, h⟩
  have hrow : ∀ i, runCoordinates ε ks (π i) = -Pi.single i 1 := fun i => funext fun l => by
    simp [runCoordinates, h, Pi.single_apply, eq_comm]
  simp [foldl_matrixMutation_eq_dotProduct hε, hrow, mulVec_neg, mulVec_single]

end GarsideBaxter.DonaldsonThomas
