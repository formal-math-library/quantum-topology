/-
Tropical points of a cluster Poisson variety as one more column of the exchange matrix.
-/
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.TropicalRun

/-!
# Tropical points and extensions of the exchange matrix

The integral tropical points of a cluster Poisson variety correspond to the extensions of the
skew-symmetric form of the quiver to a lattice with one more basis vector `e₀`: the coordinates of
the point are the entries `ε_i0`.  This needs that the entries `ε_i0` change under a mutation as the
coordinates of a tropical point do, which is shown here for the matrix mutation and the tropical
mutation of the library.  That the tropical mutation is the tropicalisation of the positive one is
`GarsideBaxter.DonaldsonThomas.hasTropicalValue_xMutationRun`.

## Main results

* `Checks.bijOn_extendColumn`: the skew-symmetric extensions of `ε` are given by their last column.
* `Checks.foldl_matrixMutation_extendColumn`: along any sequence of mutations the last column moves
  like a tropical point.
-/

open Cluster GarsideBaxter.DonaldsonThomas

namespace Checks

variable {I : Type*}

/-- The skew-symmetric extension of the matrix `ε` by one index with the column `x`. -/
def extendColumn (ε : Matrix I I ℤ) (x : I → ℤ) : Matrix (Option I) (Option I) ℤ :=
  Matrix.of fun a b => a.elim (b.elim 0 fun j => -x j) fun i => b.elim (x i) (ε i)

/-- **The extensions of a skew-symmetric form** to one more basis vector are given by the column of
this vector, any tuple of integers. -/
theorem bijOn_extendColumn {ε : Matrix I I ℤ} (hε : ∀ i j, ε i j = -ε j i) :
    Set.BijOn (extendColumn ε) Set.univ
      {B | (∀ a b, B a b = -B b a) ∧ ∀ i j, B (some i) (some j) = ε i j} := by
  refine ⟨fun x _ => ⟨?_, fun _ _ => rfl⟩,
    fun x _ y _ h => funext fun i => congrFun₂ h (some i) none,
    fun B hB => ⟨fun i => B (some i) none, trivial, ?_⟩⟩
  · rintro (_ | i) (_ | j)
    · rfl
    · rfl
    · exact (neg_neg _).symm
    · exact hε i j
  · ext (_ | i) (_ | j)
    · have := hB.1 none none
      simp only [extendColumn, Matrix.of_apply, Option.elim]
      omega
    · exact (hB.1 none (some j)).symm
    · rfl
    · exact (hB.2 i j).symm

variable [DecidableEq I]

/-- A mutation of an extended matrix mutates the matrix, and the new column as a tropical point. -/
theorem matrixMutation_extendColumn {ε : Matrix I I ℤ} (hε : ∀ i j, ε i j = -ε j i) (x : I → ℤ)
    (k : I) : matrixMutation id (extendColumn ε x) (some k) =
      extendColumn (matrixMutation id ε k) (tropicalXMutation ε k x) := by
  have hcol : ∀ i, matrixMutation id (extendColumn ε x) (some k) (some i) none =
      tropicalXMutation ε k x i := fun i => by
    by_cases hi : i = k
    · simp [matrixMutation, extendColumn, tropicalXMutation, hi]
    · rw [matrixMutation_of_ne _ _ _ _ _ (by simpa using hi) (by simp)]
      change x i + max (ε i k) 0 * x k + ε i k * max (-x k) 0 = _
      rcases le_total 0 (x k) with h | h
      · rw [tropicalXMutation_eq ε k x hi (.inl rfl) (by simpa using h), one_mul,
          max_eq_right (by omega : -x k ≤ 0), mul_zero, add_zero]
      · rw [tropicalXMutation_eq ε k x hi (.inr rfl) (by simpa using h), neg_one_mul,
          max_eq_left (by omega : 0 ≤ -x k)]
        linear_combination x k * max_zero_sub_max_neg_zero_eq_self (ε i k)
  have hskew := matrixMutation_apply_eq_neg _ ((bijOn_extendColumn hε).mapsTo (x := x) trivial).1
    (some k)
  ext (_ | i) (_ | j)
  · exact self_eq_neg.1 (hskew none none)
  · rw [hskew, hcol]
    rfl
  · exact hcol i
  · simp [matrixMutation, extendColumn]

/-- **A tropical point is one more column of the exchange matrix**, along any sequence of
mutations. -/
theorem foldl_matrixMutation_extendColumn (ks : List I) {ε : Matrix I I ℤ}
    (hε : ∀ i j, ε i j = -ε j i) (x : I → ℤ) :
    (ks.map some).foldl (matrixMutation id) (extendColumn ε x) =
      extendColumn (ks.foldl (matrixMutation id) ε) (tropicalXRun ε ks x) := by
  induction ks generalizing ε x with
  | nil => rfl
  | cons k ks ih =>
    rw [List.map_cons, List.foldl_cons, matrixMutation_extendColumn hε,
      ih fun i j => matrixMutation_apply_eq_neg ε hε k i j]
    rfl

end Checks
