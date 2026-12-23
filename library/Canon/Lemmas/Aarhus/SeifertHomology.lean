/-
The first homology of a surgery on a star: a circle with meridians.
-/
import Canon.Lemmas.Manifold3.RationalSurgeryHomology

/-!
# The first homology of a surgery on a star

A surgery with coefficient `c` on a circle and `p_i / q_i` on its meridians, for instance the
presentation of a Seifert fibred space over the sphere by a key chain with `c = -b`, has first
homology of order `|c - ∑ q_i / p_i| · ∏ p_i = |e₀| · ∏ p_i`.

## Main results

* `Matrix.det_eq_of_star`: the determinant of a matrix of star shape.
* `Manifold3.IsOrientedDehnSurgery.firstHomologyOrder_of_star`: the order of the first homology.
-/

universe u

open scoped Manifold ContDiff
open Metric

noncomputable section

/-- A matrix whose entries off the first row, the first column and the diagonal vanish, with ones
along the first row, has determinant `(A₀₀ - ∑ Aᵢ₀ / Aᵢᵢ) ∏ Aᵢᵢ`. -/
theorem Matrix.det_eq_of_star {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (h1 : ∀ i : Fin n, A 0 i.succ = 1) (h0 : ∀ i j : Fin n, i ≠ j → A i.succ j.succ = 0)
    (hd : ∀ i : Fin n, A i.succ i.succ ≠ 0) :
    A.det = (A 0 0 - ∑ i : Fin n, A i.succ 0 / A i.succ i.succ) *
      ∏ i : Fin n, A i.succ i.succ := by
  let v : Fin (n + 1) → K := Fin.cases 1 fun i => -(A i.succ 0 / A i.succ i.succ)
  let E : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
    (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K).updateCol 0 v
  have hE : E.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular (M := E)]
    · refine Finset.prod_eq_one fun i _ => ?_
      induction i using Fin.cases <;> simp [E, v]
    · intro i j hij
      have hj : j ≠ 0 := fun h => by
        subst h
        exact absurd (OrderDual.toDual_lt_toDual.1 hij) (Fin.not_lt_zero i)
      simp [E, Matrix.updateCol_ne hj, Matrix.one_apply_ne (ne_of_lt (by simpa using hij))]
  have hmul : ∀ i, (A * E) i 0 = ∑ k, A i k * v k := fun i => by simp [Matrix.mul_apply, E]
  have hne : ∀ i j, j ≠ 0 → (A * E) i j = A i j := fun i j hj => by
    simp [Matrix.mul_apply, E, Matrix.updateCol_ne hj, Matrix.one_apply]
  rw [← mul_one A.det, ← hE, ← Matrix.det_mul, Matrix.det_of_isUpperTriangular]
  · rw [Fin.prod_univ_succ]
    congr 1
    · rw [hmul, Fin.sum_univ_succ]
      simp [v, h1, sub_eq_add_neg]
    · exact Finset.prod_congr rfl fun i _ => hne _ _ (Fin.succ_ne_zero i)
  · intro i j hij
    induction i using Fin.cases with
    | zero => exact absurd hij (by simp)
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        rw [hmul, Fin.sum_univ_succ, Finset.sum_eq_single i]
        · simp only [v, Fin.cases_zero, Fin.cases_succ, mul_one, mul_neg]
          rw [mul_div_cancel₀ _ (hd i), add_neg_cancel]
        · intro j _ hj
          simp [h0 i j hj.symm]
        · simp
      | succ j =>
        rw [hne _ _ (Fin.succ_ne_zero j)]
        exact h0 i j fun h => by subst h; exact absurd hij (lt_irrefl _)

namespace Manifold3

/-- **The first homology of a surgery on a star.**  Let `L` be a link whose component `0` has
linking number `1` with every other component, and whose other components have linking number
`0` with each other.  The surgery with coefficient `c` on the component `0` and `p i / q i` on the
others, in a zero-framed tube, has first homology of order `|c - ∑ q_i / p_i| ∏ |p_i|`, `0`
standing for an infinite group. -/
theorem IsOrientedDehnSurgery.firstHomologyOrder_of_star {n : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)}
    (h1 : ∀ i : Fin n, L.linkingNumber 0 i.succ = 1)
    (h0 : ∀ i j : Fin n, i ≠ j → L.linkingNumber i.succ j.succ = 0)
    {T : Knot.Tube L.toSphere} (hT : T.IsZeroFramed) {c : ℤ} {p q : Fin n → ℤ}
    (hp : ∀ i, p i ≠ 0) {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M}
    (hs : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T
      (Fin.cons c p : Fin (n + 1) → ℤ) (Fin.cons 1 q : Fin (n + 1) → ℤ) o) :
    (firstHomologyOrder M : ℚ) = |(c : ℚ) - ∑ i, (q i : ℚ) / p i| * ∏ i, |(p i : ℚ)| := by
  rw [hs.firstHomologyOrder_eq_natAbs_det]
  set A := surgeryRelationMatrix T (Fin.cons c p : Fin (n + 1) → ℤ) (Fin.cons 1 q)
  have hT' : T.PreservesOrientation (Manifold.sphereOrientation 3) := hs.2.1
  have hdiag : ∀ i, A i i = (Fin.cons c p : Fin (n + 1) → ℤ) i := fun i => by
    have := (T.hasFraming_iff_corePair hT' i 0).1 (hT i)
    simp [A, surgeryRelationMatrix_apply, Knot.Link.linkingMatrix, this]
  have hoff : ∀ i j, i ≠ j → A i j =
      (Fin.cons 1 q : Fin (n + 1) → ℤ) i * L.linkingNumber i j := fun i j hij => by
    simp [A, surgeryRelationMatrix_apply, hij, Knot.Link.linkingMatrix,
      Knot.Link.sphereLinkingNumber_toSphere]
  have hd : ((A.det : ℤ) : ℚ) = ((c : ℚ) - ∑ i, (q i : ℚ) / p i) * ∏ i, (p i : ℚ) := by
    rw [Int.cast_det]
    rw [Matrix.det_eq_of_star (A.map fun x : ℤ => (x : ℚ))]
    · simp only [Matrix.map_apply, hdiag, Fin.cons_zero, Fin.cons_succ]
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hoff _ _ (Fin.succ_ne_zero i), Knot.Link.linkingNumber_symm, h1, Fin.cons_succ, mul_one]
    · intro i
      simp [hoff _ _ (Fin.succ_ne_zero i).symm, h1]
    · intro i j hij
      simp [hoff _ _ (fun h => hij (Fin.succ_injective n h)), h0 i j hij]
    · intro i
      simp [hdiag, hp i]
  rw [Nat.cast_natAbs, Int.cast_abs, hd, abs_mul, Finset.abs_prod]

end Manifold3
