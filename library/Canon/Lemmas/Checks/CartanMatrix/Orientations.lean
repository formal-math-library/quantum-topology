import Canon.Cluster.CartanCounterpart
import Canon.StandardForms.ClusterType.SignSkewSymmetric

/-!
# Matrices with a given Cartan counterpart are orientations of its Coxeter graph

The signs of the entries of a sign-skew-symmetric matrix `B` orient the edges of the Coxeter graph
of its Cartan counterpart `A(B)`.  By a remark of Fomin and Zelevinsky each orientation of the graph
of a Cartan matrix `A` arises in this way from exactly one `B` with `A(B) = A`.

## Main statement

* `Checks.CartanMatrix.bijOn_isOrientation`
-/

open Matrix StandardForms.ClusterType

namespace Checks.CartanMatrix

variable {I : Type*}

/-- An orientation of the Coxeter graph of `A`, whose edges join the distinct `i` and `j` with
`a_ij ≠ 0`: each edge has one of its two directions, and `r i j` says that it is the one from `i` to
`j`. -/
structure IsOrientation (A : Matrix I I ℤ) (r : I → I → Prop) : Prop where
  edge_iff : ∀ i j, r i j ∨ r j i ↔ i ≠ j ∧ A i j ≠ 0
  asymm : ∀ i j, r i j → ¬ r j i

/-- **The matrices with Cartan counterpart `A` are the orientations of its Coxeter graph.**  A
sign-skew-symmetric matrix `B` with `A(B) = A` goes to the orientation in which the edge of `i` and
`j` runs from `i` to `j` when `b_ij > 0`. -/
theorem bijOn_isOrientation [DecidableEq I] {A : Matrix I I ℤ} (hA : A.IsCartanMatrix) :
    Set.BijOn (fun (B : Matrix I I ℤ) i j => 0 < B i j)
      {B | IsSignSkewSymmetric B ∧ B.cartanCounterpart = A} {r | IsOrientation A r} := by
  have hne (B : Matrix I I ℤ) {i j : I} (hij : i ≠ j) : B.cartanCounterpart i j = -|B i j| :=
    if_neg hij
  refine ⟨?_, ?_, ?_⟩
  · rintro B ⟨hB, rfl⟩
    refine ⟨fun i j => ?_, fun i j hi hj => ?_⟩
    · rcases eq_or_ne i j with rfl | hij
      · have h : B i i = 0 := (hB i i).elim And.left fun h => absurd h (mul_self_nonneg _).not_gt
        simp [h]
      · rw [hne B hij, neg_ne_zero, abs_ne_zero]
        rcases hB i j with h | h
        · simp [h]
        · have h0 : B i j ≠ 0 := left_ne_zero_of_mul h.ne
          rcases h0.lt_or_gt with h1 | h1
          · simp [hij, h0, pos_of_mul_neg_right h h1.le]
          · simp [hij, h0, h1]
    · rcases hB i j with h | h
      · exact hi.ne' h.1
      · exact h.not_gt (mul_pos hi hj)
  · rintro B ⟨hB, hBA⟩ B' ⟨hB', hBA'⟩ h
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · have h0 (M : Matrix I I ℤ) (hM : IsSignSkewSymmetric M) : M i i = 0 :=
        (hM i i).elim And.left fun h => absurd h (mul_self_nonneg _).not_gt
      rw [h0 B hB, h0 B' hB']
    · have h1 : |B i j| = |B' i j| := by
        rw [← neg_inj, ← hne B hij, ← hne B' hij, hBA, hBA']
      have h2 : 0 < B i j ↔ 0 < B' i j := (congrFun (congrFun h i) j).to_iff
      by_cases h3 : 0 < B i j
      · rwa [abs_of_pos h3, abs_of_pos (h2.1 h3)] at h1
      · rwa [abs_of_nonpos (not_lt.1 h3), abs_of_nonpos (not_lt.1 (mt h2.2 h3)), neg_inj] at h1
  · intro r hr
    classical
    have hneg {i j : I} (h : r i j) : A i j < 0 ∧ A j i < 0 := by
      obtain ⟨hij, h0⟩ := (hr.edge_iff i j).1 (Or.inl h)
      exact ⟨(hA.nonpos i j hij).lt_of_ne h0,
        (hA.nonpos j i hij.symm).lt_of_ne fun h => h0 ((hA.eq_zero_iff i j).2 h)⟩
    refine ⟨of fun i j => if r i j then -A i j else if r j i then A i j else 0, ⟨fun i j => ?_, ?_⟩,
      ?_⟩
    · by_cases h : r i j
      · simpa [h, hr.asymm i j h] using Or.inr (mul_pos_of_neg_of_neg (hneg h).1 (hneg h).2)
      · by_cases h' : r j i
        · simpa [h, h'] using Or.inr (mul_pos_of_neg_of_neg (hneg h').2 (hneg h').1)
        · simp [h, h']
    · ext i j
      rcases eq_or_ne i j with rfl | hij
      · exact (if_pos rfl).trans (hA.diag i).symm
      · rw [hne _ hij]
        by_cases h : r i j
        · simp [h, abs_of_neg (hneg h).1]
        · by_cases h' : r j i
          · simp [h, h', abs_of_neg (hneg h').2]
          · have h0 := mt (hr.edge_iff i j).2 (not_or.2 ⟨h, h'⟩)
            simp [h, h', not_not.1 fun h1 => h0 ⟨hij, h1⟩]
    · ext i j
      by_cases h : r i j
      · simp [h, (hneg h).1]
      · by_cases h' : r j i
        · simp [h, h', (hneg h').2.le]
        · simp [h, h']

end Checks.CartanMatrix
