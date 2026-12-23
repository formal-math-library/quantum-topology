/-
The degree normalisation of weighted grids under commutation and destabilisation.
-/
import Canon.Lemmas.Dowlin.CommuteDegree
import Canon.Lemmas.Dowlin.Crossingless
import Canon.Lemmas.Grid.GradingRect
import Canon.Lemmas.Grid.StabilizationInsert

/-!
# The normalised grading of a grid of degrees

For degrees `d` of the cells with all row and column totals two, `Grid.markGrading d` is a
grading of the states: across a rectangle of degree `e` it drops by `2 - 2 e`; it is
`2 J(x, x) - 2 J(x, d)`.  `Grid.markOffset d` is eight times the normalisation of this grading
that is kept by the two moves reducing a crossingless grid: exchanging two columns with disjoint
marks and deleting a row together with one of two adjacent columns holding all its marks.

## Main declarations

* `Grid.markGrading`, `Grid.markGrading_tgt`, `Grid.markOffset`.
* `Grid.pentDegree_markGrading`, `Grid.markOffset_swapWeight`: commutation.
* `Grid.markGrading_insertPoint`, `Grid.IsCrossingless.markOffset_deleteRowDegree`: deletion.
-/

open Finset Equiv

namespace Grid

variable {n : ℕ}

/-- The number of points of a state weakly below and to the left of a cell plus those strictly
above and to the right of it. -/
def quadCount (x : Equiv.Perm (Fin n)) (p : Fin n × Fin n) : ℤ :=
  ∑ i, ((if i ≤ p.1 ∧ x i ≤ p.2 then 1 else 0) + if p.1 < i ∧ p.2 < x i then 1 else 0)

/-- The grading `2 J(x, x) - 2 J(x, d)` of the states for degrees `d` of the cells. -/
def markGrading (d : Fin n × Fin n → ℕ) (x : Equiv.Perm (Fin n)) : ℤ :=
  2 * ∑ i, ∑ j, (if i < j ∧ x i < x j then 1 else 0) - ∑ p, (d p : ℤ) * quadCount x p

/-- `1` if `a` comes after `i`, `-1` if before. -/
def sideIndex (i a : Fin n) : ℤ :=
  if i < a then 1 else if a < i then -1 else 0

/-- The sides of the other marks of the row of a cell, added up. -/
def rowSide (d : Fin n × Fin n → ℕ) (p : Fin n × Fin n) : ℤ :=
  ∑ a, (d (a, p.2) : ℤ) * sideIndex p.1 a

/-- The sides of the other marks of the column of a cell, added up. -/
def colSide (d : Fin n × Fin n → ℕ) (p : Fin n × Fin n) : ℤ :=
  ∑ b, (d (p.1, b) : ℤ) * sideIndex p.2 b

/-- The indicator of a cell strictly below and to the left of another. -/
def pairIndex (p q : Fin n × Fin n) : ℤ :=
  if p.1 < q.1 ∧ p.2 < q.2 then 1 else 0

/-- Eight times the normalisation of `markGrading`: four times the number of pairs of marks, one
strictly below and to the left of the other, plus `10 n`, less the types of the corners and twice
the number of double cells. -/
def markOffset (d : Fin n × Fin n → ℕ) : ℤ :=
  4 * ∑ p, ∑ q, (d p : ℤ) * d q * pairIndex p q + 10 * n -
    ∑ p, (d p : ℤ) * rowSide d p * colSide d p - ∑ p, (d p : ℤ) * (d p - 1)

/-! ### The grading -/

/-- The total over the cells of the degree times a function of the column. -/
theorem sum_mul_fst (d : Fin n × Fin n → ℕ) (hcol : ∀ i, ∑ j, d (i, j) = 2) (f : Fin n → ℤ) :
    ∑ p, (d p : ℤ) * f p.1 = 2 * ∑ i, f i := by
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  change ∑ j, (d (i, j) : ℤ) * f i = _
  rw [← sum_mul]
  congr 1
  exact_mod_cast hcol i

/-- The total over the cells of the degree times a function of the row. -/
theorem sum_mul_snd (d : Fin n × Fin n → ℕ) (hrow : ∀ j, ∑ i, d (i, j) = 2) (f : Fin n → ℤ) :
    ∑ p, (d p : ℤ) * f p.2 = 2 * ∑ j, f j := by
  rw [Fintype.sum_prod_type_right, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  change ∑ i, (d (i, j) : ℤ) * f j = _
  rw [← sum_mul]
  congr 1
  exact_mod_cast hrow j

/-- **`markGrading` is a grading.** -/
theorem markGrading_tgt (d : Fin n × Fin n → ℕ) (hrow : ∀ j, ∑ i, d (i, j) = 2)
    (hcol : ∀ i, ∑ j, d (i, j) = 2) (r : EmptyRectB n) :
    markGrading d r.tgt =
      markGrading d r.src - 2 + 2 * cellDegree (fun p => (d p : ℤ)) r.rect.chain := by
  have hab := r.rect.left_ne_right
  have hcd := r.rect.bottom_ne_top
  have h1 := r.pairCount_statePoints_sub
  rw [pairCount_statePoints_statePoints, pairCount_statePoints_statePoints,
    sum_stepDiff_mul_stepDiff hab hcd r.src univ, sum_stepDiff_mul_stepDiff hab hcd r.tgt univ,
    r.sum_inArc_src, r.sum_inArc_tgt,
    Equiv.sum_comp r.src fun v => (if InArc r.rect.bottom r.rect.top v then 1 else 0 : ℤ),
    Equiv.sum_comp r.tgt fun v => (if InArc r.rect.bottom r.rect.top v then 1 else 0 : ℤ)] at h1
  have h2 : ∑ p, (d p : ℤ) * quadCount r.src p - ∑ p, (d p : ℤ) * quadCount r.tgt p =
      2 * ∑ p, (d p : ℤ) * (stepDiff r.rect.left r.rect.right p.1 *
        stepDiff r.rect.bottom r.rect.top p.2) := by
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    have h := r.sum_mark_src_sub_tgt p.1 p.2
    simp only [quadCount, sum_add_distrib]
    linear_combination (d p : ℤ) * h
  set εc : ℤ := if r.rect.right < r.rect.left then 1 else 0
  set εr : ℤ := if r.rect.top < r.rect.bottom then 1 else 0
  set A : Fin n → ℤ := fun i => if InArc r.rect.left r.rect.right i then 1 else 0
  set B : Fin n → ℤ := fun j => if InArc r.rect.bottom r.rect.top j then 1 else 0
  have h3 : ∑ p, (d p : ℤ) * (stepDiff r.rect.left r.rect.right p.1 *
        stepDiff r.rect.bottom r.rect.top p.2) =
      cellDegree (fun p => (d p : ℤ)) r.rect.chain - εr * (2 * ∑ i, A i) - εc * (2 * ∑ j, B j) +
        εc * εr * (2 * n) := by
    have hone := sum_mul_fst d hcol fun _ => 1
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hone
    rw [← hone, ← sum_mul_fst d hcol A, ← sum_mul_snd d hrow B, cellDegree, mul_sum, mul_sum,
      mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    have hch : r.rect.chain p = A p.1 * B p.2 := by
      change (if InArc r.rect.left r.rect.right p.1 ∧ InArc r.rect.bottom r.rect.top p.2
        then (1 : ℤ) else 0) = _
      rw [ite_and]
      simp only [A, B]
      split_ifs <;> simp
    rw [stepDiff_eq hab, stepDiff_eq hcd, hch]
    ring
  unfold markGrading
  simp only [card_univ, Fintype.card_fin] at h1
  linear_combination -2 * h1 + h2 + 2 * h3

/-! ### Commutation -/

section Swap

variable {d : Fin n × Fin n → ℕ} {i j : Fin n}

/-- The difference of the degrees of the columns `j` and `i` from the row `b` upwards. -/
def tailDegree (d : Fin n × Fin n → ℕ) (i j b : Fin n) : ℤ :=
  ∑ ρ, ((d (j, ρ) : ℤ) - d (i, ρ)) * if b ≤ ρ then 1 else 0

/-- An arc is the difference of two tails. -/
theorem arcDegree_eq_tailDegree (hi : ∑ ρ, d (i, ρ) = 2) (hj : ∑ ρ, d (j, ρ) = 2) (a b : Fin n) :
    arcDegree (fun p => (d p : ℤ)) i j a b = tailDegree d i j a - tailDegree d i j b := by
  have hz : ∑ ρ, ((d (j, ρ) : ℤ) - d (i, ρ)) = 0 := by
    rw [sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, hi, hj, sub_self]
  have h : ∀ ρ, arcInd a b ρ =
      (if a ≤ ρ then 1 else 0) - (if b ≤ ρ then 1 else 0) + if b < a then (1 : ℤ) else 0 := by
    intro ρ
    unfold arcInd InArc
    simp only [Fin.le_def, Fin.lt_def]
    split_ifs <;> omega
  simp only [arcDegree, tailDegree, h, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  rw [← sum_mul, hz, zero_mul, add_zero]

/-- The grading of exchanged degrees. -/
theorem markGrading_swapWeight (hij : (i : ℕ) + 1 = j) (hi : ∑ ρ, d (i, ρ) = 2)
    (hj : ∑ ρ, d (j, ρ) = 2) (x : Equiv.Perm (Fin n)) :
    markGrading (swapWeight i j d) x = markGrading d x + 2 * tailDegree d i j (x j) := by
  have hne : i ≠ j := fun e => by rw [e] at hij; omega
  have hreindex : ∑ p, ((swapWeight i j d p : ℕ) : ℤ) * quadCount x p =
      ∑ p, (d p : ℤ) * quadCount x (swap i j p.1, p.2) := by
    refine Fintype.sum_equiv ((swap i j).prodCongr (Equiv.refl _)) _ _ fun p => ?_
    simp [swapWeight, Prod.map]
  have hq : ∀ ρ, quadCount x (i, ρ) - quadCount x (j, ρ) = 1 - 2 * if x j ≤ ρ then 1 else 0 := by
    intro ρ
    rw [quadCount, quadCount, ← sum_sub_distrib, Fintype.sum_eq_single j fun l hl => by
      simp only [Fin.le_def, Fin.lt_def]
      have : (l : ℕ) ≠ j := fun e => hl (Fin.ext e)
      split_ifs <;> omega]
    simp only [Fin.le_def, Fin.lt_def]
    split_ifs <;> omega
  have hdiff : ∑ p, (d p : ℤ) * quadCount x p -
      ∑ p, (d p : ℤ) * quadCount x (swap i j p.1, p.2) =
      ∑ ρ, ((d (i, ρ) : ℤ) - d (j, ρ)) * (quadCount x (i, ρ) - quadCount x (j, ρ)) := by
    rw [← sum_sub_distrib, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun ρ _ => ?_
    rw [Fintype.sum_eq_add i j hne fun l hl => by
      rw [swap_apply_of_ne_of_ne hl.1 hl.2, sub_self], swap_apply_left, swap_apply_right]
    ring
  have hz : ∑ ρ, ((d (i, ρ) : ℤ) - d (j, ρ)) = 0 := by
    rw [sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, hi, hj, sub_self]
  have hsum : ∑ ρ, ((d (i, ρ) : ℤ) - d (j, ρ)) * (quadCount x (i, ρ) - quadCount x (j, ρ)) =
      2 * tailDegree d i j (x j) := by
    rw [sum_congr rfl (g := fun ρ => 2 * (((d (j, ρ) : ℤ) - d (i, ρ)) *
      if x j ≤ ρ then 1 else 0) + ((d (i, ρ) : ℤ) - d (j, ρ))) fun ρ _ => by rw [hq]; ring,
      sum_add_distrib, hz, add_zero, ← mul_sum]
    rfl
  unfold markGrading
  rw [hreindex]
  linear_combination hdiff + hsum

/-- **The grading across a commutation.** -/
theorem pentDegree_markGrading (hij : (i : ℕ) + 1 = j) (hi : ∑ ρ, d (i, ρ) = 2)
    (hj : ∑ ρ, d (j, ρ) = 2) (A : ℤ) (rb : Fin n) (x : Equiv.Perm (Fin n)) :
    pentDegree (fun p => ((swapWeight i j d p : ℕ) : ℤ)) i j rb
        (fun y => markGrading (swapWeight i j d) y + A) x =
      markGrading d x + (A + 2 + 2 * tailDegree d i j rb) := by
  have harc : arcDegree (fun p => ((swapWeight i j d p : ℕ) : ℤ)) i j (x j) rb =
      -arcDegree (fun p => (d p : ℤ)) i j (x j) rb := by
    rw [arcDegree, arcDegree, ← sum_neg_distrib]
    refine sum_congr rfl fun ρ _ => ?_
    simp only [swapWeight, swap_apply_left, swap_apply_right]
    ring
  rw [pentDegree, harc, markGrading_swapWeight hij hi hj, arcDegree_eq_tailDegree hi hj]
  ring

/-- **The normalisation across a commutation** of columns with marks in complementary arcs. -/
theorem markOffset_swapWeight (hij : (i : ℕ) + 1 = j) (hi : ∑ ρ, d (i, ρ) = 2)
    (hj : ∑ ρ, d (j, ρ) = 2) {ra rb : Fin n} (hab : ra ≠ rb)
    (hia : ∀ ρ, InArc ra rb ρ → d (i, ρ) = 0) (hjb : ∀ ρ, InArc rb ra ρ → d (j, ρ) = 0) :
    markOffset (swapWeight i j d) = markOffset d - 16 - 16 * tailDegree d i j rb := by
  have hne : i ≠ j := fun e => by rw [e] at hij; omega
  set σ := swap i j
  let σ₂ : (Fin n × Fin n) ≃ (Fin n × Fin n) := σ.prodCongr (Equiv.refl _)
  have hσ : ∀ p, swapWeight i j d p = d (σ₂ p) := fun p => rfl
  have hinv : ∀ p, σ₂ (σ₂ p) = p := fun p => by
    simp only [σ₂, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, σ, swap_apply_self]
  have hσ1 : ∀ p, (σ₂ p).1 = σ p.1 := fun p => rfl
  have hσ2 : ∀ p, (σ₂ p).2 = p.2 := fun p => rfl
  have hdisj : ∀ ρ, d (i, ρ) = 0 ∨ d (j, ρ) = 0 := fun ρ => by
    by_cases h : InArc ra rb ρ
    · exact Or.inl (hia ρ h)
    · refine Or.inr (hjb ρ ?_)
      unfold InArc at h ⊢
      omega
  -- the pairs
  have hpairs : ∑ p, ∑ q, (d p : ℤ) * d q * pairIndex p q -
      ∑ p, ∑ q, ((swapWeight i j d p : ℕ) : ℤ) * (swapWeight i j d q : ℕ) * pairIndex p q =
      4 + 4 * tailDegree d i j rb := by
    have h2 : ∑ p, ∑ q, ((swapWeight i j d p : ℕ) : ℤ) * (swapWeight i j d q : ℕ) *
        pairIndex p q = ∑ p, ∑ q, (d p : ℤ) * d q * pairIndex (σ₂ p) (σ₂ q) :=
      Fintype.sum_equiv σ₂ _ _ fun p => Fintype.sum_equiv σ₂ _ _ fun q => by
        simp only [hσ, hinv]
    have h3 : ∀ ρ ρ' : Fin n, (d (i, ρ) : ℤ) * d (j, ρ') *
        ((if ρ < ρ' then 1 else 0) - if ρ' < ρ then 1 else 0) =
        (d (i, ρ) : ℤ) * d (j, ρ') *
          (2 * (if rb ≤ ρ' then 1 else 0) - 2 * (if rb ≤ ρ then 1 else 0) + 1) := by
      intro ρ ρ'
      by_cases h : InArc ra rb ρ
      · simp [hia ρ h]
      · by_cases h' : InArc rb ra ρ'
        · simp [hjb ρ' h']
        · congr 1
          unfold InArc at h h'
          simp only [Fin.le_def, Fin.lt_def] at *
          split_ifs <;> omega
    have hi' : (∑ ρ, (d (i, ρ) : ℤ)) = 2 := by exact_mod_cast hi
    have hj' : (∑ ρ, (d (j, ρ) : ℤ)) = 2 := by exact_mod_cast hj
    calc _ = ∑ p, ∑ q, (d p : ℤ) * d q * (pairIndex p q - pairIndex (σ₂ p) (σ₂ q)) := by
            rw [h2, ← sum_sub_distrib]
            exact sum_congr rfl fun p _ => by
              rw [← sum_sub_distrib]
              exact sum_congr rfl fun q _ => (mul_sub _ _ _).symm
      _ = ∑ ρ, ∑ ρ', (d (i, ρ) : ℤ) * d (j, ρ') *
            ((if ρ < ρ' then 1 else 0) - if ρ' < ρ then 1 else 0) := by
          have key : ∀ p q : Fin n × Fin n, pairIndex p q - pairIndex (σ₂ p) (σ₂ q) =
              (if p.1 = i ∧ q.1 = j ∧ p.2 < q.2 then 1 else 0) -
                if p.1 = j ∧ q.1 = i ∧ p.2 < q.2 then 1 else 0 := by
            intro p q
            simp only [pairIndex, hσ1, hσ2, σ, Equiv.swap_apply_def, Fin.lt_def, Fin.ext_iff]
            split_ifs <;> omega
          simp only [key, mul_sub, sum_sub_distrib]
          congr 1
          · rw [Fintype.sum_prod_type, Fintype.sum_eq_single i fun l hl => by simp [hl]]
            refine sum_congr rfl fun ρ _ => ?_
            rw [Fintype.sum_prod_type, Fintype.sum_eq_single j fun l hl => by simp [hl]]
            exact sum_congr rfl fun ρ' _ => by simp
          · rw [Fintype.sum_prod_type, Fintype.sum_eq_single j fun l hl => by simp [hl],
              sum_comm (γ := Fin n) (α := Fin n)]
            refine sum_congr rfl fun ρ _ => ?_
            rw [Fintype.sum_prod_type, Fintype.sum_eq_single i fun l hl => by simp [hl]]
            exact sum_congr rfl fun ρ' _ => by simp [mul_comm (d (i, ρ') : ℤ)]
      _ = _ := by
          simp only [h3, mul_add, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib]
          have e₁ : ∑ ρ, ∑ ρ', (d (i, ρ) : ℤ) * d (j, ρ') * (2 * if rb ≤ ρ' then 1 else 0) =
              4 * ∑ ρ', (d (j, ρ') : ℤ) * if rb ≤ ρ' then 1 else 0 := by
            simp only [mul_assoc, ← mul_sum, ← sum_mul, hi', mul_left_comm _ (2 : ℤ)]
            ring
          have e₂ : ∑ ρ, ∑ ρ', (d (i, ρ) : ℤ) * d (j, ρ') * (2 * if rb ≤ ρ then 1 else 0) =
              4 * ∑ ρ, (d (i, ρ) : ℤ) * if rb ≤ ρ then 1 else 0 := by
            rw [mul_sum]
            refine sum_congr rfl fun ρ _ => ?_
            rw [← sum_mul, ← mul_sum, hj']
            ring
          have e₃ : ∑ ρ, ∑ ρ', (d (i, ρ) : ℤ) * d (j, ρ') = 4 := by
            rw [← sum_mul_sum, hi', hj']
            norm_num
          rw [e₁, e₂, e₃, tailDegree]
          simp only [sub_mul, sum_sub_distrib]
          ring
  -- the corners
  have hcorner : ∑ p, ((swapWeight i j d p : ℕ) : ℤ) * rowSide (swapWeight i j d) p *
      colSide (swapWeight i j d) p = ∑ p, (d p : ℤ) * rowSide d p * colSide d p := by
    refine Fintype.sum_equiv σ₂ _ _ fun p => ?_
    by_cases hp : d (σ₂ p) = 0
    · simp [hσ, hp]
    have hcol : colSide (swapWeight i j d) p = colSide d (σ₂ p) := rfl
    have hrow : rowSide (swapWeight i j d) p = rowSide d (σ₂ p) := by
      refine Fintype.sum_equiv σ _ _ fun a => ?_
      change (d (σ a, p.2) : ℤ) * _ = _
      rw [hσ2, hσ1]
      by_cases ha : d (σ a, p.2) = 0
      · simp [ha]
      congr 1
      have hmix : ¬(p.1 = i ∧ a = j) ∧ ¬(p.1 = j ∧ a = i) := by
        constructor <;> rintro ⟨e₁, e₂⟩
        · rcases hdisj p.2 with h | h
          · exact ha (by rwa [e₂, show σ j = i from swap_apply_right i j])
          · refine hp ?_
            change d (σ p.1, p.2) = 0
            rwa [e₁, show σ i = j from swap_apply_left i j]
        · rcases hdisj p.2 with h | h
          · refine hp ?_
            change d (σ p.1, p.2) = 0
            rwa [e₁, show σ j = i from swap_apply_right i j]
          · exact ha (by rwa [e₂, show σ i = j from swap_apply_left i j])
      simp only [sideIndex, σ, Equiv.swap_apply_def, Fin.lt_def, Fin.ext_iff] at hmix ⊢
      split_ifs <;> omega
    rw [hcol, hrow, hσ]
  have hdouble : ∑ p, ((swapWeight i j d p : ℕ) : ℤ) * ((swapWeight i j d p : ℕ) - 1) =
      ∑ p, (d p : ℤ) * (d p - 1) :=
    Fintype.sum_equiv σ₂ _ _ fun p => by simp [hσ]
  unfold markOffset
  rw [hcorner, hdouble]
  linear_combination -4 * hpairs

end Swap

/-! ### Deletion -/

/-- The value of the merge of two adjacent columns. -/
theorem val_predAbove_eq_ite (c : Fin n) (l : Fin (n + 1)) :
    (c.predAbove l : ℕ) = if (l : ℕ) ≤ c then (l : ℕ) else l - 1 := by
  by_cases h : (l : ℕ) ≤ c
  · rw [if_pos h, Fin.predAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using h),
      Fin.coe_castPred]
  · rw [if_neg h, Fin.predAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using Nat.not_le.1 h),
      Fin.val_pred]

/-- The value of a skipped index. -/
theorem val_succAbove_eq_ite (r : Fin (n + 1)) (y : Fin n) :
    (r.succAbove y : ℕ) = if (y : ℕ) < r then (y : ℕ) else y + 1 := by
  by_cases h : (y : ℕ) < r
  · rw [if_pos h, Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using h),
      Fin.val_castSucc]
  · rw [if_neg h, Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using Nat.not_lt.1 h),
      Fin.val_succ]

/-- The marks that lie beyond the deleted row and the merged columns, above and to the right or
below and to the left. -/
def offRowCount (c : Fin n) (r : Fin (n + 1)) (d : Fin (n + 1) × Fin (n + 1) → ℕ) : ℤ :=
  ∑ l, ∑ y, (d (l, r.succAbove y) : ℤ) *
    ((if c.castSucc < l ∧ r < r.succAbove y then 1 else 0) +
      if l ≤ c.castSucc ∧ r.succAbove y < r then 1 else 0)

section Delete

variable {d : Fin (n + 1) × Fin (n + 1) → ℕ} {c j : Fin n} {r : Fin (n + 1)}

/-- A sum over the merged degrees is the sum over the cells outside the deleted row. -/
theorem sum_deleteRowDegree (f : Fin n × Fin n → ℤ) :
    ∑ q, (deleteRowDegree c r d q : ℤ) * f q =
      ∑ l, ∑ y, (d (l, r.succAbove y) : ℤ) * f (c.predAbove l, y) := by
  rw [Fintype.sum_prod_type, sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_fiberwise univ c.predAbove fun l =>
    (d (l, r.succAbove y) : ℤ) * f (c.predAbove l, y)]
  refine sum_congr rfl fun x _ => ?_
  rw [deleteRowDegree, Nat.cast_sum, sum_mul]
  exact sum_congr rfl fun l hl => by rw [(mem_filter.1 hl).2]

/-- The row of the two merged columns holds all the marks of the row. -/
theorem IsCrossingless.eq_zero_of_row (h : IsCrossingless d)
    (hr : d (c.castSucc, r) + d (c.succ, r) = 2) {l : Fin (n + 1)} (h₁ : l ≠ c.castSucc)
    (h₂ : l ≠ c.succ) : d (l, r) = 0 := by
  have hne : c.castSucc ≠ c.succ := ne_of_lt Fin.castSucc_lt_succ
  have h3 : ∑ y ∈ ({c.castSucc, c.succ, l} : Finset (Fin (n + 1))), d (y, r) ≤ ∑ y, d (y, r) :=
    sum_le_sum_of_subset (subset_univ _)
  rw [sum_insert (by simp [hne, Ne.symm h₁]), sum_insert (by simp [Ne.symm h₂]),
    sum_singleton, h.row_sum r] at h3
  omega

/-- **The grading of the states through a deleted point.** -/
theorem markGrading_insertPoint (h : IsCrossingless d) (hrj : r = j.castSucc ∨ r = j.succ)
    (hr : d (c.castSucc, r) + d (c.succ, r) = 2) (x : Equiv.Perm (Fin n)) :
    markGrading d (insertPoint c.succ j.succ x) + offRowCount c r d +
        (if r = j.succ then (d (c.succ, r) : ℤ) else d (c.castSucc, r)) =
      markGrading (deleteRowDegree c r d) x := by
  set X := insertPoint c.succ j.succ x
  have hX₀ : X c.succ = j.succ := insertPoint_apply_self _ _ _
  have hX : ∀ i, X (c.succ.succAbove i) = j.succ.succAbove (x i) :=
    fun i => insertPoint_apply_succAbove _ _ _ _
  have hr' : (r : ℕ) = j ∨ (r : ℕ) = j + 1 := by rcases hrj with rfl | rfl <;> simp
  -- the pairs of points
  have hpairs : ∑ a, ∑ b, (if a < b ∧ X a < X b then 1 else 0 : ℤ) =
      ∑ a, ∑ b, (if a < b ∧ x a < x b then 1 else 0) +
        ∑ i : Fin n, ((if (c : ℕ) < i ∧ (j : ℕ) < x i then 1 else 0) +
          if (i : ℕ) ≤ c ∧ (x i : ℕ) ≤ j then 1 else 0 : ℤ) := by
    rw [Fin.sum_univ_succAbove _ c.succ]
    simp only [Fin.sum_univ_succAbove _ c.succ, hX₀, hX, lt_irrefl, false_and, if_false, zero_add,
      sum_add_distrib, Fin.succAbove_lt_succAbove_iff]
    have e₁ : ∀ i : Fin n, (c.succ < c.succ.succAbove i ∧ j.succ < j.succ.succAbove (x i)) ↔
        ((c : ℕ) < i ∧ (j : ℕ) < x i) := fun i => by
      simp only [Fin.lt_def, val_succAbove_eq_ite, Fin.val_succ]
      split_ifs <;> omega
    have e₂ : ∀ i : Fin n, (c.succ.succAbove i < c.succ ∧ j.succ.succAbove (x i) < j.succ) ↔
        ((i : ℕ) ≤ c ∧ (x i : ℕ) ≤ j) := fun i => by
      simp only [Fin.lt_def, val_succAbove_eq_ite, Fin.val_succ]
      split_ifs <;> omega
    simp only [e₁, e₂]
    ring
  -- the counts at the cells
  have hcell : ∀ l : Fin (n + 1), ∀ y : Fin n, quadCount X (l, r.succAbove y) =
      quadCount x (c.predAbove l, y) + ((if c.castSucc < l ∧ r < r.succAbove y then 1 else 0) +
        if l ≤ c.castSucc ∧ r.succAbove y < r then 1 else 0) := by
    intro l y
    rw [quadCount, Fin.sum_univ_succAbove _ c.succ, quadCount, add_comm]
    simp only [hX₀, hX]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      simp only [Fin.le_def, Fin.lt_def, val_succAbove_eq_ite, val_predAbove_eq_ite, Fin.val_succ]
      split_ifs <;> omega
    · simp only [Fin.le_def, Fin.lt_def, val_succAbove_eq_ite, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> omega
  have hrowcell : ∀ l, l = c.castSucc ∨ l = c.succ → quadCount X (l, r) =
      (∑ i : Fin n, ((if (c : ℕ) < i ∧ (j : ℕ) < x i then 1 else 0) +
          if (i : ℕ) ≤ c ∧ (x i : ℕ) ≤ j then 1 else 0 : ℤ)) +
        ((if c.succ ≤ l ∧ j.succ ≤ r then 1 else 0) +
          if l < c.succ ∧ r < j.succ then 1 else 0) := by
    intro l hl
    have hl' : (l : ℕ) = c ∨ (l : ℕ) = c + 1 := by rcases hl with rfl | rfl <;> simp
    rw [quadCount, Fin.sum_univ_succAbove _ c.succ, add_comm]
    simp only [hX₀, hX]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    simp only [Fin.le_def, Fin.lt_def, val_succAbove_eq_ite, Fin.val_succ]
    split_ifs <;> omega
  -- assemble
  have hsplit : ∑ p, (d p : ℤ) * quadCount X p =
      ∑ l, (d (l, r) : ℤ) * quadCount X (l, r) +
        ∑ l, ∑ y, (d (l, r.succAbove y) : ℤ) * quadCount X (l, r.succAbove y) := by
    rw [Fintype.sum_prod_type, ← sum_add_distrib]
    exact sum_congr rfl fun l _ => Fin.sum_univ_succAbove _ r
  have hrow : ∑ l, (d (l, r) : ℤ) * quadCount X (l, r) =
      2 * (∑ i : Fin n, ((if (c : ℕ) < i ∧ (j : ℕ) < x i then 1 else 0) +
          if (i : ℕ) ≤ c ∧ (x i : ℕ) ≤ j then 1 else 0 : ℤ)) +
        if r = j.succ then (d (c.succ, r) : ℤ) else d (c.castSucc, r) := by
    rw [Fintype.sum_eq_add c.castSucc c.succ (ne_of_lt Fin.castSucc_lt_succ) fun l hl => by
      rw [h.eq_zero_of_row hr hl.1 hl.2, Nat.cast_zero, zero_mul],
      hrowcell _ (Or.inl rfl), hrowcell _ (Or.inr rfl),
      if_neg (show ¬(c.succ ≤ c.castSucc ∧ j.succ ≤ r) by
        simp [Fin.le_def]),
      if_neg (show ¬(c.succ < c.succ ∧ r < j.succ) by simp)]
    simp only [Fin.castSucc_lt_succ, le_refl, true_and, zero_add, add_zero]
    have hsum : (d (c.castSucc, r) : ℤ) + d (c.succ, r) = 2 := by exact_mod_cast hr
    rcases hrj with rfl | rfl
    · rw [if_pos (Fin.castSucc_lt_succ (i := j)), if_neg (ne_of_lt Fin.castSucc_lt_succ),
        if_neg (not_le.2 Fin.castSucc_lt_succ)]
      linear_combination (∑ i : Fin n, ((if (c : ℕ) < i ∧ (j : ℕ) < x i then 1 else 0) +
        if (i : ℕ) ≤ c ∧ (x i : ℕ) ≤ j then 1 else 0 : ℤ)) * hsum
    · rw [if_neg (lt_irrefl _), if_pos rfl, if_pos (le_refl _)]
      linear_combination (∑ i : Fin n, ((if (c : ℕ) < i ∧ (j : ℕ) < x i then 1 else 0) +
        if (i : ℕ) ≤ c ∧ (x i : ℕ) ≤ j then 1 else 0 : ℤ)) * hsum
  unfold markGrading
  rw [hsplit, hrow, sum_deleteRowDegree, hpairs, offRowCount]
  simp only [hcell, mul_add, sum_add_distrib]
  ring

/-- Merging undoes skipping the right one of the merged columns. -/
theorem predAbove_succ_succAbove (x : Fin n) : c.predAbove (c.succ.succAbove x) = x := by
  apply Fin.ext
  simp only [val_predAbove_eq_ite, val_succAbove_eq_ite, Fin.val_succ]
  split_ifs <;> omega

/-- The row side at the merged column, on the large grid. -/
theorem rowSide_deleteRowDegree (y : Fin n) :
    rowSide (deleteRowDegree c r d) (c, y) =
      ∑ l, (d (l, r.succAbove y) : ℤ) * sideIndex c (c.predAbove l) := by
  simp only [rowSide, deleteRowDegree, Nat.cast_sum, sum_mul]
  rw [← sum_fiberwise univ c.predAbove fun l =>
    (d (l, r.succAbove y) : ℤ) * sideIndex c (c.predAbove l)]
  exact sum_congr rfl fun x _ => sum_congr rfl fun l hl => by rw [(mem_filter.1 hl).2]

/-- A sum over a new column is one over the old columns, the merged one counted in both. -/
theorem deleteRowDegree_eq (x y : Fin n) :
    deleteRowDegree c r d (x, y) = d (c.succ.succAbove x, r.succAbove y) +
      if x = c then d (c.succ, r.succAbove y) else 0 := by
  rw [deleteRowDegree, sum_filter, Fin.sum_univ_succAbove _ c.succ]
  simp only [Fin.predAbove_succ_self, predAbove_succ_succAbove, sum_ite_eq', mem_univ, if_true]
  rw [add_comm]
  congr 1
  exact if_congr eq_comm rfl rfl

/-- The other mark of a row whose mark in one merged column faces an interior point of the other
merged column lies on the outer side. -/
theorem IsCrossingless.rowSide_eq_neg_one (h : IsCrossingless d) {y : Fin n} {s t : Fin (n + 1)}
    (ha : d (c.castSucc, r.succAbove y) = 1) (hb : d (c.succ, r.succAbove y) = 0)
    (hs : 0 < d (c.succ, s)) (ht : 0 < d (c.succ, t)) (hsy : s < r.succAbove y)
    (hyt : r.succAbove y < t) :
    rowSide (Grid.deleteRowDegree c r d) (c, y) = -1 := by
  have key : ∀ l, (d (l, r.succAbove y) : ℤ) * sideIndex c (c.predAbove l) =
      -(d (l, r.succAbove y) : ℤ) + if l = c.castSucc then 1 else 0 := by
    intro l
    by_cases hl : l = c.castSucc
    · subst hl
      simp [sideIndex, ha]
    rw [if_neg hl, add_zero]
    rcases Nat.eq_zero_or_pos (d (l, r.succAbove y)) with h0 | h0
    · simp [h0]
    have hlt : l < c.castSucc := by
      refine lt_of_le_of_ne (le_of_not_gt fun hgt => ?_) hl
      have hne : l ≠ c.succ := fun e => by rw [e, hb] at h0; exact lt_irrefl _ h0
      exact h.noCrossing c.castSucc l c.succ s _ t (by omega) h0 hs ht Fin.castSucc_lt_succ
        (lt_of_le_of_ne (Fin.castSucc_lt_iff_succ_le.1 hgt) hne.symm) hsy hyt
    have h₁ : c.predAbove l < c := by
      simp only [Fin.lt_def, val_predAbove_eq_ite, Fin.val_castSucc] at hlt ⊢
      split_ifs <;> omega
    rw [sideIndex, if_neg (not_lt.2 h₁.le), if_pos h₁]
    ring
  rw [rowSide_deleteRowDegree, sum_congr rfl fun l _ => key l, sum_add_distrib, sum_neg_distrib,
    sum_ite_eq', if_pos (mem_univ _), ← Nat.cast_sum, h.row_sum]
  norm_num

/-- The mirror of `rowSide_eq_neg_one`. -/
theorem IsCrossingless.rowSide_eq_one (h : IsCrossingless d) {y : Fin n} {s t : Fin (n + 1)}
    (hb : d (c.succ, r.succAbove y) = 1) (ha : d (c.castSucc, r.succAbove y) = 0)
    (hs : 0 < d (c.castSucc, s)) (ht : 0 < d (c.castSucc, t)) (hsy : s < r.succAbove y)
    (hyt : r.succAbove y < t) :
    rowSide (Grid.deleteRowDegree c r d) (c, y) = 1 := by
  have key : ∀ l, (d (l, r.succAbove y) : ℤ) * sideIndex c (c.predAbove l) =
      (d (l, r.succAbove y) : ℤ) - if l = c.succ then 1 else 0 := by
    intro l
    by_cases hl : l = c.succ
    · subst hl
      simp [sideIndex, hb]
    rw [if_neg hl, sub_zero]
    rcases Nat.eq_zero_or_pos (d (l, r.succAbove y)) with h0 | h0
    · simp [h0]
    have hgt : c.succ < l := by
      refine lt_of_le_of_ne (le_of_not_gt fun hlt => ?_) (Ne.symm hl)
      have hne : l ≠ c.castSucc := fun e => by rw [e, ha] at h0; exact lt_irrefl _ h0
      exact h.noCrossing l c.succ c.castSucc s _ t h0 (by omega) hs ht
        (lt_of_le_of_ne (Fin.le_castSucc_iff.2 hlt) hne) Fin.castSucc_lt_succ hsy hyt
    have h₁ : c < c.predAbove l := by
      simp only [Fin.lt_def, val_predAbove_eq_ite, Fin.val_succ] at hgt ⊢
      split_ifs <;> omega
    rw [sideIndex, if_pos h₁, mul_one]
  rw [rowSide_deleteRowDegree, sum_congr rfl fun l _ => key l, sum_sub_distrib,
    sum_ite_eq', if_pos (mem_univ _), ← Nat.cast_sum, h.row_sum]
  norm_num

/-- The change of the pairs of marks under a deletion. -/
theorem sum_pairIndex_deleteRowDegree (h : IsCrossingless d)
    (hr : d (c.castSucc, r) + d (c.succ, r) = 2) :
    ∑ p, ∑ q, (d p : ℤ) * d q * pairIndex p q =
      ∑ p, ∑ q, (deleteRowDegree c r d p : ℤ) * deleteRowDegree c r d q * pairIndex p q +
        2 * offRowCount c r d +
        ∑ y, ∑ y', (d (c.castSucc, r.succAbove y) : ℤ) * d (c.succ, r.succAbove y') *
          (if y < y' then 1 else 0) -
        (d (c.castSucc, r) : ℤ) * ∑ y, (d (c.castSucc, r.succAbove y) : ℤ) *
          (if r.succAbove y < r then 1 else 0) -
        (d (c.succ, r) : ℤ) * ∑ y, (d (c.succ, r.succAbove y) : ℤ) *
          (if r < r.succAbove y then 1 else 0) := by
  have hne : c.castSucc ≠ c.succ := ne_of_lt Fin.castSucc_lt_succ
  have hsplit : ∀ f : Fin (n + 1) × Fin (n + 1) → ℤ, ∑ p, (d p : ℤ) * f p =
      (d (c.castSucc, r) : ℤ) * f (c.castSucc, r) + (d (c.succ, r) : ℤ) * f (c.succ, r) +
        ∑ l, ∑ y, (d (l, r.succAbove y) : ℤ) * f (l, r.succAbove y) := by
    intro f
    rw [Fintype.sum_prod_type, sum_congr rfl fun l _ =>
      Fin.sum_univ_succAbove (fun y => (d (l, y) : ℤ) * f (l, y)) r, sum_add_distrib,
      Fintype.sum_eq_add c.castSucc c.succ hne fun l hl => by
        rw [h.eq_zero_of_row hr hl.1 hl.2, Nat.cast_zero, zero_mul]]
  have hsmall : ∑ p, ∑ q, (deleteRowDegree c r d p : ℤ) * deleteRowDegree c r d q *
      pairIndex p q = ∑ l, ∑ y, (d (l, r.succAbove y) : ℤ) * ∑ l', ∑ y',
        (d (l', r.succAbove y') : ℤ) * pairIndex (c.predAbove l, y) (c.predAbove l', y') := by
    simp only [mul_assoc, ← mul_sum]
    simp only [sum_deleteRowDegree]
  have hoff : ∀ l y l' y', pairIndex (l, r.succAbove y) (l', r.succAbove y') =
      pairIndex (c.predAbove l, y) (c.predAbove l', y') +
        if l = c.castSucc then (if l' = c.succ then (if y < y' then 1 else 0) else 0) else 0 := by
    intro l y l' y'
    simp only [pairIndex, Fin.lt_def, Fin.ext_iff, val_succAbove_eq_ite, val_predAbove_eq_ite,
      Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega
  have hA : ∀ l y, pairIndex (c.castSucc, r) (l, r.succAbove y) +
      pairIndex (l, r.succAbove y) (c.castSucc, r) =
      ((if c.castSucc < l ∧ r < r.succAbove y then 1 else 0) +
        if l ≤ c.castSucc ∧ r.succAbove y < r then 1 else 0) -
        if l = c.castSucc then (if r.succAbove y < r then 1 else 0) else 0 := by
    intro l y
    simp only [pairIndex, Fin.lt_def, Fin.le_def, Fin.ext_iff, Fin.val_castSucc]
    split_ifs <;> omega
  have hB : ∀ l y, pairIndex (c.succ, r) (l, r.succAbove y) +
      pairIndex (l, r.succAbove y) (c.succ, r) =
      ((if c.castSucc < l ∧ r < r.succAbove y then 1 else 0) +
        if l ≤ c.castSucc ∧ r.succAbove y < r then 1 else 0) -
        if l = c.succ then (if r < r.succAbove y then 1 else 0) else 0 := by
    intro l y
    simp only [pairIndex, Fin.lt_def, Fin.le_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega
  have hrow : ∀ l l' : Fin (n + 1), pairIndex (l, r) (l', r) = 0 := fun l l' => by
    simp [pairIndex]
  have hA' : ∑ l, ∑ y, (d (l, r.succAbove y) : ℤ) * (pairIndex (c.castSucc, r) (l, r.succAbove y) +
      pairIndex (l, r.succAbove y) (c.castSucc, r)) = offRowCount c r d -
        ∑ y, (d (c.castSucc, r.succAbove y) : ℤ) * (if r.succAbove y < r then 1 else 0) := by
    simp only [hA, mul_sub, sum_sub_distrib, offRowCount]
    congr 1
    rw [Fintype.sum_eq_single c.castSucc fun l hl => by simp [hl]]
    simp
  have hB' : ∑ l, ∑ y, (d (l, r.succAbove y) : ℤ) * (pairIndex (c.succ, r) (l, r.succAbove y) +
      pairIndex (l, r.succAbove y) (c.succ, r)) = offRowCount c r d -
        ∑ y, (d (c.succ, r.succAbove y) : ℤ) * (if r < r.succAbove y then 1 else 0) := by
    simp only [hB, mul_sub, sum_sub_distrib, offRowCount]
    congr 1
    rw [Fintype.sum_eq_single c.succ fun l hl => by simp [hl]]
    simp
  have hO : ∑ l, ∑ y, (d (l, r.succAbove y) : ℤ) * ∑ l', ∑ y', (d (l', r.succAbove y') : ℤ) *
      pairIndex (l, r.succAbove y) (l', r.succAbove y') =
      ∑ l, ∑ y, (d (l, r.succAbove y) : ℤ) * ∑ l', ∑ y',
        (d (l', r.succAbove y') : ℤ) * pairIndex (c.predAbove l, y) (c.predAbove l', y') +
      ∑ y, ∑ y', (d (c.castSucc, r.succAbove y) : ℤ) * d (c.succ, r.succAbove y') *
        (if y < y' then 1 else 0) := by
    simp only [hoff, mul_add, sum_add_distrib]
    congr 1
    rw [Fintype.sum_eq_single c.castSucc fun l hl => by simp [hl]]
    refine sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_eq_single c.succ fun l' hl => by simp [hl]]
    simp [mul_sum]
  have hbig : ∑ p, ∑ q, (d p : ℤ) * d q * pairIndex p q =
      (d (c.castSucc, r) : ℤ) * ∑ l, ∑ y, (d (l, r.succAbove y) : ℤ) *
          (pairIndex (c.castSucc, r) (l, r.succAbove y) +
            pairIndex (l, r.succAbove y) (c.castSucc, r)) +
        (d (c.succ, r) : ℤ) * ∑ l, ∑ y, (d (l, r.succAbove y) : ℤ) *
          (pairIndex (c.succ, r) (l, r.succAbove y) +
            pairIndex (l, r.succAbove y) (c.succ, r)) +
        ∑ l, ∑ y, (d (l, r.succAbove y) : ℤ) * ∑ l', ∑ y', (d (l', r.succAbove y') : ℤ) *
          pairIndex (l, r.succAbove y) (l', r.succAbove y') := by
    simp only [mul_assoc, ← mul_sum]
    rw [hsplit]
    simp only [hsplit, hrow, mul_zero, zero_add, mul_add, sum_add_distrib,
      mul_left_comm _ (d (c.castSucc, r) : ℤ), mul_left_comm _ (d (c.succ, r) : ℤ), ← mul_sum]
    ring
  have hsum : (d (c.castSucc, r) : ℤ) + d (c.succ, r) = 2 := by exact_mod_cast hr
  rw [hbig, hsmall, hA', hB', hO]
  linear_combination offRowCount c r d * hsum

/-- The change of the double cells under a deletion. -/
theorem sum_double_deleteRowDegree (h : IsCrossingless d)
    (hr : d (c.castSucc, r) + d (c.succ, r) = 2) :
    ∑ p, (d p : ℤ) * (d p - 1) =
      ∑ q, (deleteRowDegree c r d q : ℤ) * (deleteRowDegree c r d q - 1) +
        (d (c.castSucc, r) : ℤ) * (d (c.castSucc, r) - 1) +
        (d (c.succ, r) : ℤ) * (d (c.succ, r) - 1) -
        2 * ∑ y, (d (c.castSucc, r.succAbove y) : ℤ) * d (c.succ, r.succAbove y) := by
  have hne : c.castSucc ≠ c.succ := ne_of_lt Fin.castSucc_lt_succ
  rw [Fintype.sum_prod_type, sum_congr rfl fun l _ =>
    Fin.sum_univ_succAbove (fun y => (d (l, y) : ℤ) * (d (l, y) - 1)) r, sum_add_distrib,
    Fintype.sum_eq_add c.castSucc c.succ hne fun l hl => by
      rw [h.eq_zero_of_row hr hl.1 hl.2, Nat.cast_zero, zero_mul],
    Fintype.sum_prod_type, sum_comm, sum_comm (γ := Fin n) (f := fun x y =>
      (deleteRowDegree c r d (x, y) : ℤ) * (deleteRowDegree c r d (x, y) - 1)), mul_sum]
  suffices hy : ∀ y, ∑ l, (d (l, r.succAbove y) : ℤ) * (d (l, r.succAbove y) - 1) =
      ∑ x, (deleteRowDegree c r d (x, y) : ℤ) * (deleteRowDegree c r d (x, y) - 1) -
        2 * ((d (c.castSucc, r.succAbove y) : ℤ) * d (c.succ, r.succAbove y)) by
    simp only [hy, sum_sub_distrib]
    ring
  intro y
  rw [Fin.sum_univ_succAbove _ c.succ,
    ← add_sum_erase univ _ (mem_univ c),
    ← add_sum_erase univ (fun x => (deleteRowDegree c r d (x, y) : ℤ) *
      (deleteRowDegree c r d (x, y) - 1)) (mem_univ c),
    sum_congr rfl fun x hx => show (deleteRowDegree c r d (x, y) : ℤ) *
      (deleteRowDegree c r d (x, y) - 1) = (d (c.succ.succAbove x, r.succAbove y) : ℤ) *
        (d (c.succ.succAbove x, r.succAbove y) - 1) by
      rw [deleteRowDegree_eq, if_neg (mem_erase.1 hx).1, add_zero],
    deleteRowDegree_eq, if_pos rfl, Fin.succAbove_succ_self]
  push_cast
  ring

/-- The change of the corner types under a deletion. -/
theorem sum_corner_deleteRowDegree (h : IsCrossingless d)
    (hr : d (c.castSucc, r) + d (c.succ, r) = 2) :
    ∑ p, (d p : ℤ) * rowSide d p * colSide d p =
      ∑ q, (deleteRowDegree c r d q : ℤ) * rowSide (deleteRowDegree c r d) q *
          colSide (deleteRowDegree c r d) q +
        (d (c.castSucc, r) : ℤ) * d (c.succ, r) *
          (∑ y, (d (c.castSucc, r.succAbove y) : ℤ) * sideIndex r (r.succAbove y) -
            ∑ y, (d (c.succ, r.succAbove y) : ℤ) * sideIndex r (r.succAbove y)) +
        ∑ y, ((d (c.castSucc, r.succAbove y) : ℤ) *
            (rowSide (deleteRowDegree c r d) (c, y) + d (c.succ, r.succAbove y)) *
            (∑ y', (d (c.castSucc, r.succAbove y') : ℤ) * sideIndex y y' +
              d (c.castSucc, r) * sideIndex (r.succAbove y) r) +
          (d (c.succ, r.succAbove y) : ℤ) *
            (rowSide (deleteRowDegree c r d) (c, y) - d (c.castSucc, r.succAbove y)) *
            (∑ y', (d (c.succ, r.succAbove y') : ℤ) * sideIndex y y' +
              d (c.succ, r) * sideIndex (r.succAbove y) r) -
          ((d (c.castSucc, r.succAbove y) : ℤ) + d (c.succ, r.succAbove y)) *
            rowSide (deleteRowDegree c r d) (c, y) *
            ∑ y', ((d (c.castSucc, r.succAbove y') : ℤ) + d (c.succ, r.succAbove y')) *
              sideIndex y y') := by
  have hne : c.castSucc ≠ c.succ := ne_of_lt Fin.castSucc_lt_succ
  have hside : ∀ a b, sideIndex (r.succAbove a) (r.succAbove b) = sideIndex a b := fun a b => by
    simp only [sideIndex, Fin.succAbove_lt_succAbove_iff]
  have hcol : ∀ l y, colSide d (l, r.succAbove y) =
      (d (l, r) : ℤ) * sideIndex (r.succAbove y) r +
        ∑ y', (d (l, r.succAbove y') : ℤ) * sideIndex y y' := fun l y => by
    rw [colSide, Fin.sum_univ_succAbove _ r]
    simp only [hside]
  have hcolr : ∀ l, colSide d (l, r) =
      ∑ y, (d (l, r.succAbove y) : ℤ) * sideIndex r (r.succAbove y) := fun l => by
    rw [colSide, Fin.sum_univ_succAbove _ r]
    simp [sideIndex]
  have hrowA : rowSide d (c.castSucc, r) = d (c.succ, r) := by
    rw [rowSide, Fintype.sum_eq_add c.castSucc c.succ hne fun l hl => by
      rw [h.eq_zero_of_row hr hl.1 hl.2, Nat.cast_zero, zero_mul]]
    simp [sideIndex]
  have hrowB : rowSide d (c.succ, r) = -d (c.castSucc, r) := by
    rw [rowSide, Fintype.sum_eq_add c.castSucc c.succ hne fun l hl => by
      rw [h.eq_zero_of_row hr hl.1 hl.2, Nat.cast_zero, zero_mul]]
    simp [sideIndex, not_lt.2 (Fin.castSucc_lt_succ (i := c)).le]
  have hr₁ : ∀ y, rowSide d (c.castSucc, r.succAbove y) =
      rowSide (deleteRowDegree c r d) (c, y) + d (c.succ, r.succAbove y) := by
    intro y
    rw [rowSide_deleteRowDegree, rowSide, ← sub_eq_iff_eq_add', ← sum_sub_distrib,
      Fintype.sum_eq_single c.succ fun l hl => by
        rw [← mul_sub]
        refine mul_eq_zero_of_right _ (sub_eq_zero.2 ?_)
        simp only [sideIndex, Fin.lt_def, val_predAbove_eq_ite, Fin.val_castSucc]
        have : (l : ℕ) ≠ c + 1 := fun e => hl (Fin.ext e)
        split_ifs <;> omega]
    simp [sideIndex]
  have hr₂ : ∀ y, rowSide d (c.succ, r.succAbove y) =
      rowSide (deleteRowDegree c r d) (c, y) - d (c.castSucc, r.succAbove y) := by
    intro y
    rw [rowSide_deleteRowDegree, rowSide, sub_eq_add_neg, ← sub_eq_iff_eq_add',
      ← sum_sub_distrib, Fintype.sum_eq_single c.castSucc fun l hl => by
        rw [← mul_sub]
        refine mul_eq_zero_of_right _ (sub_eq_zero.2 ?_)
        simp only [sideIndex, Fin.lt_def, val_predAbove_eq_ite, Fin.val_succ]
        have : (l : ℕ) ≠ c := fun e => hl (Fin.ext e)
        split_ifs <;> omega]
    simp [sideIndex, not_lt.2 (Fin.castSucc_lt_succ (i := c)).le]
  have hrest : ∀ x y, x ≠ c →
      (deleteRowDegree c r d (x, y) : ℤ) * rowSide (deleteRowDegree c r d) (x, y) *
          colSide (deleteRowDegree c r d) (x, y) =
        (d (c.succ.succAbove x, r.succAbove y) : ℤ) *
          rowSide d (c.succ.succAbove x, r.succAbove y) *
          colSide d (c.succ.succAbove x, r.succAbove y) := by
    intro x y hx
    have hne' : c.succ.succAbove x ≠ c.castSucc := fun e => hx (by
      simpa [predAbove_succ_succAbove] using congrArg c.predAbove e)
    have hzero : d (c.succ.succAbove x, r) = 0 :=
      h.eq_zero_of_row hr hne' (Fin.succAbove_ne _ _)
    have hd : ∀ y', deleteRowDegree c r d (x, y') = d (c.succ.succAbove x, r.succAbove y') :=
      fun y' => by rw [deleteRowDegree_eq, if_neg hx, add_zero]
    have hR : rowSide (deleteRowDegree c r d) (x, y) =
        rowSide d (c.succ.succAbove x, r.succAbove y) := by
      rw [rowSide, Fintype.sum_equiv (Equiv.refl _) _
        (fun a => ∑ l ∈ univ.filter (fun l => c.predAbove l = a),
          (d (l, r.succAbove y) : ℤ) * sideIndex x (c.predAbove l)) fun a => ?_,
        sum_fiberwise univ c.predAbove fun l =>
          (d (l, r.succAbove y) : ℤ) * sideIndex x (c.predAbove l)]
      · refine sum_congr rfl fun l _ => ?_
        congr 1
        simp only [sideIndex, Fin.lt_def, val_predAbove_eq_ite, val_succAbove_eq_ite, Fin.val_succ]
        have : (x : ℕ) ≠ c := fun e => hx (Fin.ext e)
        split_ifs <;> omega
      · rw [deleteRowDegree, Nat.cast_sum, sum_mul]
        exact sum_congr rfl fun l hl => by rw [(mem_filter.1 hl).2]; rfl
    have hC : colSide (deleteRowDegree c r d) (x, y) =
        colSide d (c.succ.succAbove x, r.succAbove y) := by
      rw [hcol, colSide]
      simp only [hd, hzero, Nat.cast_zero, zero_mul, zero_add]
    rw [hd, hR, hC]
  have hmerge : ∀ y, colSide (deleteRowDegree c r d) (c, y) =
      ∑ y', ((d (c.castSucc, r.succAbove y') : ℤ) + d (c.succ, r.succAbove y')) *
        sideIndex y y' := fun y => by
    simp only [colSide, deleteRowDegree_eq, if_pos, Fin.succAbove_succ_self, Nat.cast_add]
  rw [Fintype.sum_prod_type, sum_congr rfl fun l _ =>
    Fin.sum_univ_succAbove (fun y => (d (l, y) : ℤ) * rowSide d (l, y) * colSide d (l, y)) r,
    sum_add_distrib,
    Fintype.sum_eq_add c.castSucc c.succ hne fun l hl => by
      rw [h.eq_zero_of_row hr hl.1 hl.2, Nat.cast_zero, zero_mul, zero_mul],
    Fintype.sum_prod_type, sum_comm, sum_comm (γ := Fin n) (f := fun x y =>
      (deleteRowDegree c r d (x, y) : ℤ) * rowSide (deleteRowDegree c r d) (x, y) *
        colSide (deleteRowDegree c r d) (x, y)),
    hrowA, hrowB, hcolr, hcolr]
  have key : ∀ y, ∑ l, (d (l, r.succAbove y) : ℤ) * rowSide d (l, r.succAbove y) *
        colSide d (l, r.succAbove y) =
      ∑ x, (deleteRowDegree c r d (x, y) : ℤ) * rowSide (deleteRowDegree c r d) (x, y) *
          colSide (deleteRowDegree c r d) (x, y) +
        ((d (c.castSucc, r.succAbove y) : ℤ) *
            (rowSide (deleteRowDegree c r d) (c, y) + d (c.succ, r.succAbove y)) *
            (∑ y', (d (c.castSucc, r.succAbove y') : ℤ) * sideIndex y y' +
              d (c.castSucc, r) * sideIndex (r.succAbove y) r) +
          (d (c.succ, r.succAbove y) : ℤ) *
            (rowSide (deleteRowDegree c r d) (c, y) - d (c.castSucc, r.succAbove y)) *
            (∑ y', (d (c.succ, r.succAbove y') : ℤ) * sideIndex y y' +
              d (c.succ, r) * sideIndex (r.succAbove y) r) -
          ((d (c.castSucc, r.succAbove y) : ℤ) + d (c.succ, r.succAbove y)) *
            rowSide (deleteRowDegree c r d) (c, y) *
            ∑ y', ((d (c.castSucc, r.succAbove y') : ℤ) + d (c.succ, r.succAbove y')) *
              sideIndex y y') := by
    intro y
    rw [Fin.sum_univ_succAbove _ c.succ, ← add_sum_erase univ _ (mem_univ c),
      ← add_sum_erase univ (fun x => (deleteRowDegree c r d (x, y) : ℤ) *
        rowSide (deleteRowDegree c r d) (x, y) * colSide (deleteRowDegree c r d) (x, y))
        (mem_univ c),
      sum_congr rfl fun x hx => hrest x y (mem_erase.1 hx).1, hmerge, deleteRowDegree_eq,
      if_pos rfl, Fin.succAbove_succ_self, hcol, hcol, hr₁, hr₂]
    push_cast
    ring
  rw [sum_congr rfl fun y _ => key y, sum_add_distrib]
  ring

/-- **The normalisation across a deletion.** -/
theorem IsCrossingless.markOffset_deleteRowDegree (h : IsCrossingless d)
    (hr : d (c.castSucc, r) + d (c.succ, r) = 2) :
    markOffset d = markOffset (Grid.deleteRowDegree c r d) + 8 * (offRowCount c r d + 1) := by
  have hI := sum_pairIndex_deleteRowDegree h hr
  have hD := sum_double_deleteRowDegree h hr
  have hS := sum_corner_deleteRowDegree h hr
  have hcol : ∀ l, ∑ y, d (l, r.succAbove y) = 2 - d (l, r) := fun l => by
    have := Fin.sum_univ_succAbove (fun y => d (l, y)) r
    rw [h.col_sum l] at this
    omega
  unfold markOffset
  rw [hI, hD, hS]
  push_cast
  by_cases hone : d (c.castSucc, r) = 1
  · -- one mark in each of the two columns
    have hB : d (c.succ, r) = 1 := by omega
    have pick : ∀ l, d (l, r) = 1 →
        ∃ y₀, ∀ y, d (l, r.succAbove y) = if y = y₀ then 1 else 0 := by
      intro l hl
      have hs := hcol l
      rw [hl] at hs
      obtain ⟨y₀, -, hy₀⟩ := exists_ne_zero_of_sum_ne_zero (ne_of_eq_of_ne hs one_ne_zero)
      refine ⟨y₀, fun y => ?_⟩
      rw [← add_sum_erase univ _ (mem_univ y₀)] at hs
      split_ifs with e
      · subst e
        omega
      · have := single_le_sum (f := fun y => d (l, r.succAbove y)) (fun _ _ => Nat.zero_le _)
          (mem_erase.2 ⟨e, mem_univ y⟩)
        omega
    obtain ⟨y₁, ha⟩ := pick _ hone
    obtain ⟨y₂, hb⟩ := pick _ hB
    simp only [ha, hb, hone, hB, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul,
      zero_mul, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, sum_ite_irrel, sum_const_zero,
      sum_ite_eq', mem_univ, if_true]
    have hy₁ : d (c.castSucc, r.succAbove y₁) = 1 := by simp [ha]
    have hy₂ : d (c.succ, r.succAbove y₂) = 1 := by simp [hb]
    by_cases he : y₁ = y₂
    · subst he
      have hH : rowSide (Grid.deleteRowDegree c r d) (c, y₁) = 0 := by
        rw [rowSide_deleteRowDegree, sum_eq_zero fun l _ => ?_]
        by_cases h₁ : l = c.castSucc
        · subst h₁; simp [sideIndex]
        by_cases h₂ : l = c.succ
        · subst h₂; simp [sideIndex]
        rw [h.eq_zero_of_row (r := r.succAbove y₁) (by omega) h₁ h₂, Nat.cast_zero, zero_mul]
      simp only [hH, if_pos, sideIndex, Fin.lt_def, lt_irrefl, if_false]
      have := Fin.val_ne_of_ne (Fin.succAbove_ne r y₁)
      split_ifs <;> omega
    · have h₁ : d (c.succ, r.succAbove y₁) = 0 := by simp [hb, he]
      have h₂ : d (c.castSucc, r.succAbove y₂) = 0 := by simp [ha, Ne.symm he]
      simp only [if_neg he, if_neg (Ne.symm he)]
      have hne₁ := Fin.succAbove_ne r y₁
      have hne₂ := Fin.succAbove_ne r y₂
      rcases lt_or_gt_of_ne he with hlt | hlt <;>
        have hlt' := Fin.succAbove_lt_succAbove_iff (p := r).2 hlt
      · rcases lt_or_gt_of_ne hne₁ with h3 | h3 <;> rcases lt_or_gt_of_ne hne₂ with h4 | h4
        · have hH := h.rowSide_eq_one hy₂ h₂ (by omega) (by omega) hlt' h4
          simp only [hH, sideIndex, lt_irrefl, hlt, not_lt.2 hlt.le, h3, not_lt.2 h3.le, h4,
            not_lt.2 h4.le, if_true, if_false]
          ring
        · simp only [sideIndex, lt_irrefl, hlt, not_lt.2 hlt.le, h3, not_lt.2 h3.le, h4,
            not_lt.2 h4.le, if_true, if_false]
          ring
        · exact absurd (h3.trans (hlt'.trans h4)) (lt_irrefl r)
        · have hH := h.rowSide_eq_neg_one hy₁ h₁ (by omega) (by omega) h3 hlt'
          simp only [hH, sideIndex, lt_irrefl, hlt, not_lt.2 hlt.le, h3, not_lt.2 h3.le, h4,
            not_lt.2 h4.le, if_true, if_false]
          ring
      · rcases lt_or_gt_of_ne hne₁ with h3 | h3 <;> rcases lt_or_gt_of_ne hne₂ with h4 | h4
        · have hH := h.rowSide_eq_neg_one hy₁ h₁ (by omega) (by omega) hlt' h3
          simp only [hH, sideIndex, lt_irrefl, hlt, not_lt.2 hlt.le, h3, not_lt.2 h3.le, h4,
            not_lt.2 h4.le, if_true, if_false]
          ring
        · exact absurd (h4.trans (hlt'.trans h3)) (lt_irrefl r)
        · simp only [sideIndex, lt_irrefl, hlt, not_lt.2 hlt.le, h3, not_lt.2 h3.le, h4,
            not_lt.2 h4.le, if_true, if_false]
          ring
        · have hH := h.rowSide_eq_one hy₂ h₂ (by omega) (by omega) h4 hlt'
          simp only [hH, sideIndex, lt_irrefl, hlt, not_lt.2 hlt.le, h3, not_lt.2 h3.le, h4,
            not_lt.2 h4.le, if_true, if_false]
          ring
  · -- a double cell
    rcases (show d (c.castSucc, r) = 2 ∧ d (c.succ, r) = 0 ∨
        d (c.castSucc, r) = 0 ∧ d (c.succ, r) = 2 by omega) with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · have h0 : ∀ y, d (c.castSucc, r.succAbove y) = 0 := fun y => by
        have hs := hcol c.castSucc
        rw [hA, Nat.sub_self] at hs
        exact (sum_eq_zero_iff.1 hs) y (mem_univ y)
      simp [h0, hA, hB]
      ring
    · have h0 : ∀ y, d (c.succ, r.succAbove y) = 0 := fun y => by
        have hs := hcol c.succ
        rw [hB, Nat.sub_self] at hs
        exact (sum_eq_zero_iff.1 hs) y (mem_univ y)
      simp [h0, hA, hB]
      ring

end Delete

end Grid
