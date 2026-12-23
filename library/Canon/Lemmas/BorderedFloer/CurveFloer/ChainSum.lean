/-
Triangular matrices in characteristic two and the chains along two of them.
-/
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Matrix.Basis
import Mathlib.Order.Interval.Finset.Defs

/-!
# Chains along strictly lower matrices

For square matrices indexed by a finite linear order over a ring of characteristic two this file
has the strictly upper and lower parts, the projections to sets of indices and the matrix
`chainSum h X = h + h X h + h X h X h + ⋯`, which is finite when `h` and `X` are strictly lower and
is then the only solution of `K = h + h X K`.

It is the algebra behind the bigons between a line and a meander: `h` reverses the arcs on one
side of the line and `X` holds the bigons on the other side.

## Main definitions

* `BorderedFloer.CurveFloer.upperPart`, `BorderedFloer.CurveFloer.lowerPart`: the strict parts.
* `BorderedFloer.CurveFloer.proj`: the projection to a set of indices.
* `BorderedFloer.CurveFloer.chainSum`: the chains along two strictly lower matrices.
-/

open Matrix

namespace BorderedFloer.CurveFloer

variable {ι k : Type*} [Fintype ι] [LinearOrder ι] [CommRing k]

/-- The part of a matrix strictly above the diagonal. -/
def upperPart (M : Matrix ι ι k) : Matrix ι ι k :=
  Matrix.of fun i j => if i < j then M i j else 0

/-- The part of a matrix strictly below the diagonal. -/
def lowerPart (M : Matrix ι ι k) : Matrix ι ι k :=
  Matrix.of fun i j => if j < i then M i j else 0

/-- The projection to the indices in a finite set. -/
def proj (s : Finset ι) : Matrix ι ι k :=
  Matrix.diagonal fun i => if i ∈ s then 1 else 0

/-- The matrix lives strictly below the diagonal. -/
def IsLower (M : Matrix ι ι k) : Prop :=
  ∀ i j, i ≤ j → M i j = 0

/-- The sum `h + h X h + h X h X h + ⋯`. -/
def chainSum (h X : Matrix ι ι k) : Matrix ι ι k :=
  (∑ n ∈ Finset.range (Fintype.card ι), (h * X) ^ n) * h

omit [Fintype ι] in
/-- Taking the upper part is additive. -/
theorem upperPart_add (M N : Matrix ι ι k) :
    upperPart (M + N) = upperPart M + upperPart N := by
  ext i j
  by_cases h : i < j <;> simp [upperPart, h]

omit [Fintype ι] in
/-- Taking the lower part is additive. -/
theorem lowerPart_add (M N : Matrix ι ι k) :
    lowerPart (M + N) = lowerPart M + lowerPart N := by
  ext i j
  by_cases h : j < i <;> simp [lowerPart, h]

omit [Fintype ι] in
/-- The upper part of zero is zero. -/
@[simp]
theorem upperPart_zero : upperPart (0 : Matrix ι ι k) = 0 := by
  ext i j; simp [upperPart]

omit [Fintype ι] in
/-- The lower part of zero is zero. -/
@[simp]
theorem lowerPart_zero : lowerPart (0 : Matrix ι ι k) = 0 := by
  ext i j; simp [lowerPart]

omit [Fintype ι] in
/-- The lower part is strictly lower. -/
theorem isLower_lowerPart (M : Matrix ι ι k) : IsLower (lowerPart M) := fun _ _ h => by
  simp [lowerPart, not_lt.2 h]

/-- Multiplying by projections on both sides restricts to a rectangle. -/
theorem proj_mul_mul_apply (s t : Finset ι) (M : Matrix ι ι k) (i j : ι) :
    (proj s * M * proj t : Matrix ι ι k) i j = if i ∈ s ∧ j ∈ t then M i j else 0 := by
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ t <;>
    simp [proj, Matrix.mul_diagonal, Matrix.diagonal_mul, hi, hj]

/-- A projection on the left keeps the rows of the set. -/
theorem proj_mul_apply (s : Finset ι) (M : Matrix ι ι k) (i j : ι) :
    (proj s * M : Matrix ι ι k) i j = if i ∈ s then M i j else 0 := by
  by_cases hi : i ∈ s <;> simp [proj, Matrix.diagonal_mul, hi]

/-- A projection on the right keeps the columns of the set. -/
theorem mul_proj_apply (s : Finset ι) (M : Matrix ι ι k) (i j : ι) :
    (M * proj s : Matrix ι ι k) i j = if j ∈ s then M i j else 0 := by
  by_cases hj : j ∈ s <;> simp [proj, Matrix.mul_diagonal, hj]

/-- The product of two projections is the projection to the intersection. -/
theorem proj_mul_proj (s t : Finset ι) :
    (proj s * proj t : Matrix ι ι k) = proj (s ∩ t) := by
  ext i j
  rw [proj_mul_apply]
  by_cases h : i ∈ s <;> by_cases hij : i = j <;> simp [proj, Matrix.diagonal, h, hij] <;> aesop

/-- A projection is idempotent. -/
theorem proj_mul_self (s : Finset ι) : (proj s * proj s : Matrix ι ι k) = proj s := by
  rw [proj_mul_proj, Finset.inter_self]

omit [Fintype ι] in
/-- The projection to no index is zero. -/
@[simp]
theorem proj_empty : (proj ∅ : Matrix ι ι k) = 0 := by
  ext i j; simp [proj]

/-- Projections to disjoint sets are orthogonal. -/
theorem proj_mul_proj_of_disjoint {s t : Finset ι} (h : Disjoint s t) :
    (proj s * proj t : Matrix ι ι k) = 0 := by
  rw [proj_mul_proj, Finset.disjoint_iff_inter_eq_empty.1 h, proj_empty]

omit [Fintype ι] in
/-- The projection to a disjoint union is the sum of the projections. -/
theorem proj_union {s t : Finset ι} (h : Disjoint s t) :
    (proj (s ∪ t) : Matrix ι ι k) = proj s + proj t := by
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hs : i ∈ s
    · simp [proj, hs, Finset.disjoint_left.1 h hs]
    · simp [proj, hs]
  · simp [proj, hij]

/-- Taking the lower part commutes with a projection on the left. -/
theorem lowerPart_proj_mul (s : Finset ι) (M : Matrix ι ι k) :
    lowerPart (proj s * M) = proj s * lowerPart M := by
  ext i j
  by_cases hs : i ∈ s <;> simp [lowerPart, proj_mul_apply, hs]

/-- Taking the lower part commutes with a projection on the right. -/
theorem lowerPart_mul_proj (s : Finset ι) (M : Matrix ι ι k) :
    lowerPart (M * proj s) = lowerPart M * proj s := by
  ext i j
  by_cases hs : j ∈ s <;> simp [lowerPart, mul_proj_apply, hs]

/-- Taking the upper part commutes with a projection on the left. -/
theorem upperPart_proj_mul (s : Finset ι) (M : Matrix ι ι k) :
    upperPart (proj s * M) = proj s * upperPart M := by
  ext i j
  by_cases hs : i ∈ s <;> simp [upperPart, proj_mul_apply, hs]

/-- Taking the upper part commutes with a projection on the right. -/
theorem upperPart_mul_proj (s : Finset ι) (M : Matrix ι ι k) :
    upperPart (M * proj s) = upperPart M * proj s := by
  ext i j
  by_cases hs : j ∈ s <;> simp [upperPart, mul_proj_apply, hs]

/-- A block to the right of the diagonal is its own upper part. -/
theorem upperPart_proj_mul_mul {s t : Finset ι} (h : ∀ i ∈ s, ∀ j ∈ t, i < j)
    (M : Matrix ι ι k) : upperPart (proj s * M * proj t) = proj s * M * proj t := by
  ext i j
  simp only [upperPart, Matrix.of_apply, proj_mul_mul_apply]
  by_cases hij : i ∈ s ∧ j ∈ t
  · simp [hij, h i hij.1 j hij.2]
  · simp [hij]

/-- A block to the left of the diagonal has no upper part. -/
theorem upperPart_proj_mul_mul_eq_zero {s t : Finset ι} (h : ∀ i ∈ s, ∀ j ∈ t, j ≤ i)
    (M : Matrix ι ι k) : upperPart (proj s * M * proj t) = 0 := by
  ext i j
  simp only [upperPart, Matrix.of_apply, proj_mul_mul_apply, Matrix.zero_apply]
  by_cases hij : i ∈ s ∧ j ∈ t
  · simp [not_lt.2 (h i hij.1 j hij.2)]
  · simp [hij]

/-- A block to the left of the diagonal is its own lower part. -/
theorem lowerPart_proj_mul_mul {s t : Finset ι} (h : ∀ i ∈ s, ∀ j ∈ t, j < i)
    (M : Matrix ι ι k) : lowerPart (proj s * M * proj t) = proj s * M * proj t := by
  ext i j
  simp only [lowerPart, Matrix.of_apply, proj_mul_mul_apply]
  by_cases hij : i ∈ s ∧ j ∈ t
  · simp [hij, h i hij.1 j hij.2]
  · simp [hij]

/-- A block to the right of the diagonal has no lower part. -/
theorem lowerPart_proj_mul_mul_eq_zero {s t : Finset ι} (h : ∀ i ∈ s, ∀ j ∈ t, i ≤ j)
    (M : Matrix ι ι k) : lowerPart (proj s * M * proj t) = 0 := by
  ext i j
  simp only [lowerPart, Matrix.of_apply, proj_mul_mul_apply, Matrix.zero_apply]
  by_cases hij : i ∈ s ∧ j ∈ t
  · simp [not_lt.2 (h i hij.1 j hij.2)]
  · simp [hij]

/-- A product of strictly lower matrices is strictly lower. -/
theorem IsLower.mul {M N : Matrix ι ι k} (hM : IsLower M) (hN : IsLower N) :
    IsLower (M * N) := fun i j hij => by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  rcases le_or_gt i l with h | h
  · rw [hM i l h, zero_mul]
  · rw [hN l j (h.le.trans hij), mul_zero]

omit [Fintype ι] in
/-- A sum of strictly lower matrices is strictly lower. -/
theorem IsLower.add {M N : Matrix ι ι k} (hM : IsLower M) (hN : IsLower N) :
    IsLower (M + N) := fun i j hij => by simp [hM i j hij, hN i j hij]

/-- A strictly lower matrix is nilpotent. -/
theorem IsLower.pow_card_eq_zero {M : Matrix ι ι k} (hM : IsLower M) :
    M ^ Fintype.card ι = 0 := by
  have hrank : ∀ n : ℕ, ∀ i j, (M ^ n) i j ≠ 0 →
      n ≤ (Finset.univ.filter fun l => j < l ∧ l ≤ i).card := by
    intro n
    induction n with
    | zero => intros; exact Nat.zero_le _
    | succ n ih =>
      intro i j hne
      rw [pow_succ, Matrix.mul_apply] at hne
      obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have h1 : j < l := not_le.1 fun h => hl (by rw [hM l j h, mul_zero])
      have h2 : (M ^ n) i l ≠ 0 := fun h => hl (by rw [h, zero_mul])
      have h3 : l ≤ i := by
        by_contra hcon
        have h4 := ih i l h2
        rw [show (Finset.univ.filter fun u => l < u ∧ u ≤ i) = ∅ from
          Finset.filter_eq_empty_iff.2 fun u _ hu => hcon (hu.1.le.trans hu.2)] at h4
        have : n = 0 := by simpa using h4
        subst this
        exact h2 (by simp [(not_le.1 hcon).ne])
      refine Nat.succ_le_of_lt ((ih i l h2).trans_lt (Finset.card_lt_card ?_))
      refine Finset.ssubset_iff_of_subset (fun u hu => ?_) |>.2
        ⟨l, by simp [h1, h3], by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact ⟨h1.trans hu.1, hu.2⟩
  ext i j
  by_contra hne
  have h := hrank _ i j hne
  have hsub : (Finset.univ.filter fun l => j < l ∧ l ≤ i) ⊆ Finset.univ.erase j := fun u hu => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    simpa using hu.1.ne'
  have := h.trans (Finset.card_le_card hsub)
  rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ] at this
  have : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨j⟩
  omega

variable {h X : Matrix ι ι k}

/-- The chains satisfy their equation. -/
theorem chainSum_eq (hh : IsLower h) (hX : IsLower X) :
    chainSum h X = h + h * X * chainSum h X := by
  have hnil := (hh.mul hX).pow_card_eq_zero
  unfold chainSum
  rw [← mul_assoc (h * X), Finset.mul_sum]
  have h1 : (∑ n ∈ Finset.range (Fintype.card ι), h * X * (h * X) ^ n) + 1 =
      (∑ n ∈ Finset.range (Fintype.card ι), (h * X) ^ n) + (h * X) ^ Fintype.card ι := by
    rw [← Finset.sum_range_succ, Finset.sum_range_succ']
    simp [pow_succ']
  rw [hnil, add_zero] at h1
  conv_lhs => rw [← h1, add_mul, one_mul]
  exact add_comm _ _

/-- The chains are the only solution of their equation. -/
theorem eq_chainSum (hh : IsLower h) (hX : IsLower X) {K : Matrix ι ι k}
    (hK : K = h + h * X * K) : K = chainSum h X := by
  have h0 : K - chainSum h X = h * X * (K - chainSum h X) := by
    conv_lhs => rw [hK, chainSum_eq hh hX]
    rw [mul_sub, add_sub_add_left_eq_sub]
  have h1 : ∀ n, K - chainSum h X = (h * X) ^ n * (K - chainSum h X) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      conv_lhs => rw [h0, ih, ← mul_assoc, ← pow_succ']
  have h2 := h1 (Fintype.card ι)
  rw [(hh.mul hX).pow_card_eq_zero, zero_mul, sub_eq_zero] at h2
  exact h2

end BorderedFloer.CurveFloer
