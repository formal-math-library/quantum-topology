/-
The non-negative two-chains of index one on a toroidal grid.
-/
import Canon.Lemmas.FloerAnalysis.Grid.DomainGrading
import Canon.Lemmas.Grid.EmptyRect

/-!
# Non-negative chains of index one are empty rectangles

A non-negative chain with the corners from the state `x` to the state `y` has cell sum at least
one at every point of `x` and of `y` on a circle where the states differ.  When the cell sums at
all points add up to four, the states differ on two circles only, the four sums there are one and
all others are zero; so the chain is constant on the four blocks cut out by these circles, and is
one of the two rectangles, which is then empty.  This is the combinatorial half of the
identification of the grid differential with the count of disks (Manolescu, Ozsváth and Sarkar,
proof of Theorem 1.1); it holds for `n = 2` too, and asks nothing at the decorations.

## Main results

* `FloerAnalysis.Grid.cornerDiff_chain`, `FloerAnalysis.Grid.pointSum_chain`: an empty rectangle
  is a chain of index one between its two states.
* `FloerAnalysis.Grid.existsUnique_emptyRectB_chain_eq`: conversely, such a non-negative chain is
  the chain of exactly one empty rectangle.
-/

namespace FloerAnalysis.Grid

open _root_.Grid

variable {n : ℕ}

/-- The indicator of an arc jumps up at its first point and down at its last. -/
theorem arcInd_sub_arcInd_prevCircle {a b : Fin n} (hab : a ≠ b) (i : Fin n) :
    arcInd a b i - arcInd a b (prevCircle i) =
      (if i = a then 1 else 0) - (if i = b then 1 else 0) := by
  have hp := coe_prevCircle i
  have h : (a : ℕ) ≠ b := fun e => hab (Fin.ext e)
  simp only [arcInd, InArc, Fin.le_def, Fin.lt_def, Fin.ext_iff]
  split_ifs at hp ⊢ <;> omega

/-- The indicator of an arc summed over the two sides of a point off its ends: twice whether
the point is inside. -/
theorem arcInd_add_arcInd_prevCircle {a b i : Fin n} (ha : i ≠ a) (hb : i ≠ b) :
    arcInd a b i + arcInd a b (prevCircle i) = if InOpenArc a b i then 2 else 0 := by
  have hp := coe_prevCircle i
  have ha' : (i : ℕ) ≠ a := fun e => ha (Fin.ext e)
  have hb' : (i : ℕ) ≠ b := fun e => hb (Fin.ext e)
  simp only [arcInd, InArc, InOpenArc, Fin.le_def, Fin.lt_def]
  split_ifs at hp ⊢ <;> omega

/-- The indicator of an arc summed over the two sides of one of its ends is one. -/
theorem arcInd_add_arcInd_prevCircle_end {a b i : Fin n} (hab : a ≠ b) (hi : i = a ∨ i = b) :
    arcInd a b i + arcInd a b (prevCircle i) = 1 := by
  have hp := coe_prevCircle i
  have h : (a : ℕ) ≠ b := fun e => hab (Fin.ext e)
  have hi' : (i : ℕ) = a ∨ (i : ℕ) = b := hi.imp (congrArg Fin.val) (congrArg Fin.val)
  simp only [arcInd, InArc, Fin.le_def, Fin.lt_def]
  split_ifs at hp ⊢ <;> omega

/-- The circle before the first point of an arc lies on the opposite arc. -/
theorem inArc_prevCircle {a b : Fin n} (hab : a ≠ b) : InArc b a (prevCircle a) := by
  have hp := coe_prevCircle a
  have h : (a : ℕ) ≠ b := fun e => hab (Fin.ext e)
  simp only [InArc, Fin.le_def, Fin.lt_def]
  split_ifs at hp <;> omega

/-- The corners of the chain of an empty rectangle are those from its initial to its final
state. -/
theorem cornerDiff_chain (r : EmptyRectB n) (i j : Fin n) :
    cornerDiff r.rect.chain i j = stateDiff r.src r.tgt i j := by
  have h1 := arcInd_sub_arcInd_prevCircle r.rect.left_ne_right i
  have h2 := arcInd_sub_arcInd_prevCircle r.rect.bottom_ne_top j
  have h : cornerDiff r.rect.chain i j =
      (arcInd r.rect.left r.rect.right i - arcInd r.rect.left r.rect.right (prevCircle i)) *
        (arcInd r.rect.bottom r.rect.top j - arcInd r.rect.bottom r.rect.top (prevCircle j)) := by
    simp only [cornerDiff, RectB.chain_apply]
    ring
  rw [h, h1, h2, stateDiff]
  by_cases hl : i = r.rect.left
  · subst hl
    simp [r.src_left, r.tgt_left, r.rect.left_ne_right, eq_comm]
  by_cases hr : i = r.rect.right
  · subst hr
    simp [r.src_right, r.tgt_right, r.rect.left_ne_right.symm, eq_comm]
  · simp [hl, hr, r.agree i hl hr]

/-- The point measures of an empty rectangle at its two states add up to one. -/
theorem pointSum_chain (r : EmptyRectB n) :
    pointSum r.rect.chain r.src + pointSum r.rect.chain r.tgt = 4 := by
  have hlr := r.rect.left_ne_right
  have hbt := r.rect.bottom_ne_top
  have h : ∀ i j, cellSum r.rect.chain i j =
      (arcInd r.rect.left r.rect.right i + arcInd r.rect.left r.rect.right (prevCircle i)) *
        (arcInd r.rect.bottom r.rect.top j + arcInd r.rect.bottom r.rect.top (prevCircle j)) := by
    intro i j
    simp only [cellSum, RectB.chain_apply]
    ring
  have hone : ∀ {i j}, (i = r.rect.left ∨ i = r.rect.right) →
      (j = r.rect.bottom ∨ j = r.rect.top) → cellSum r.rect.chain i j = 1 := fun hi hj => by
    rw [h, arcInd_add_arcInd_prevCircle_end hlr hi, arcInd_add_arcInd_prevCircle_end hbt hj,
      one_mul]
  rw [pointSum, pointSum, ← Finset.sum_add_distrib, Fintype.sum_eq_add _ _ hlr]
  · rw [hone (.inl rfl) (.inl r.src_left), hone (.inl rfl) (.inr r.tgt_left),
      hone (.inr rfl) (.inr r.src_right), hone (.inr rfl) (.inl r.tgt_right)]
    rfl
  · rintro i ⟨hl, hr⟩
    have hb : r.src i ≠ r.rect.bottom := fun e => hl (r.src.injective (e.trans r.src_left.symm))
    have ht : r.src i ≠ r.rect.top := fun e => hr (r.src.injective (e.trans r.src_right.symm))
    rw [r.agree i hl hr, h, arcInd_add_arcInd_prevCircle hl hr,
      arcInd_add_arcInd_prevCircle hb ht]
    have he := r.empty i
    split_ifs <;> simp_all

/-- Empty rectangles with the same initial state and the same chain are equal. -/
theorem eq_of_src_eq_of_chain_eq {r r' : EmptyRectB n} (hs : r.src = r'.src)
    (hc : r.rect.chain = r'.rect.chain) : r = r' := by
  have h : ∀ i, InArc r.rect.left r.rect.right i ↔ InArc r'.rect.left r'.rect.right i := by
    have h0 := congrFun hc (r.rect.left, r.rect.bottom)
    simp only [RectB.chain, inArc_left r.rect.left_ne_right, inArc_left r.rect.bottom_ne_top,
      and_self, if_true] at h0
    have hrow : InArc r'.rect.bottom r'.rect.top r.rect.bottom := by
      by_contra hne
      simp [hne] at h0
    intro i
    have h1 := congrFun hc (i, r.rect.bottom)
    simp only [RectB.chain, hrow, inArc_left r.rect.bottom_ne_top, and_true] at h1
    by_cases h2 : InArc r.rect.left r.rect.right i <;>
      by_cases h3 : InArc r'.rect.left r'.rect.right i <;> simp_all
  obtain ⟨hl, hr⟩ := inArc_ext r'.rect.left_ne_right h
  exact EmptyRectB.ext_cols hs hl hr

/-- The corners and the blocks give the rectangle: a chain that is constant across all circles
but those through `(a, x a)` and `(b, x b)`, vanishes at the other points of `x`, and is `1` on
the block up and to the right of `(a, x a)` and `0` on the others. -/
theorem exists_ofCols_chain_eq {D : Fin n × Fin n → ℤ} {x : Equiv.Perm (Fin n)} {a b : Fin n}
    (hab : a ≠ b) (hcol : ∀ i, i ≠ a → i ≠ b → ∀ j, D (i, j) = D (prevCircle i, j))
    (hrow : ∀ j, j ≠ x a → j ≠ x b → ∀ i, D (i, j) = D (i, prevCircle j))
    (hzero : ∀ i, i ≠ a → i ≠ b → D (i, x i) = 0) (hA : D (a, x a) = 1)
    (hB : D (b, x a) = 0) (hC : D (a, x b) = 0) (hE : D (b, x b) = 0) :
    ∃ h : EmptyAt x a b, (EmptyRectB.ofCols x a b hab h).rect.chain = D := by
  have hxab : x a ≠ x b := fun e => hab (x.injective e)
  have hval : ∀ i j, D (i, j) = D (if InArc a b i then a else b,
      if InArc (x a) (x b) j then x a else x b) := by
    intro i j
    have h1 : D (i, j) = D (if InArc a b i then a else b, j) := by
      split_ifs with hi
      · refine eq_left_of_inArc (f := fun k => D (k, j)) (fun k hk hk' => hcol k hk ?_ j) hi
        rintro rfl
        exact not_inArc_right hk'
      · refine eq_left_of_inArc (f := fun k => D (k, j)) (fun k hk hk' => hcol k ?_ hk j)
          ((inArc_compl hab).2 hi)
        rintro rfl
        exact not_inArc_right hk'
    rw [h1]
    generalize (if InArc a b i then a else b) = i'
    split_ifs with hj
    · refine eq_left_of_inArc (f := fun k => D (i', k)) (fun k hk hk' => hrow k hk ?_ i') hj
      rintro rfl
      exact not_inArc_right hk'
    · refine eq_left_of_inArc (f := fun k => D (i', k)) (fun k hk hk' => hrow k ?_ hk i')
        ((inArc_compl hxab).2 hj)
      rintro rfl
      exact not_inArc_right hk'
  have hchain : ∀ i j, D (i, j) = if InArc a b i ∧ InArc (x a) (x b) j then 1 else 0 := by
    intro i j
    rw [hval i j]
    by_cases h1 : InArc a b i <;> by_cases h2 : InArc (x a) (x b) j <;>
      simp only [h1, h2, if_true, if_false, and_self, and_true, and_false,
        hA, hB, hC, hE]
  suffices he : EmptyAt x a b from ⟨he, funext fun p =>
    (EmptyRectB.chain_ofCols x a b hab he p).trans (hchain p.1 p.2).symm⟩
  intro i hi hi'
  have h := hzero i hi.ne_left hi.ne_right
  have h1 : InArc a b i := by simp only [InArc, InOpenArc] at hi ⊢; omega
  have h2 : InArc (x a) (x b) (x i) := by simp only [InArc, InOpenArc] at hi' ⊢; omega
  rw [hchain, if_pos ⟨h1, h2⟩] at h
  exact one_ne_zero h

/-- **Non-negative chains of index one are empty rectangles.**  A non-negative chain with the
corners from `x` to `y` whose point measures at `x` and at `y` add up to one is the chain of
exactly one empty rectangle, and this rectangle goes from `x` to `y`. -/
theorem existsUnique_emptyRectB_chain_eq {D : Fin n × Fin n → ℤ} {x y : Equiv.Perm (Fin n)}
    (h : ∀ i j, cornerDiff D i j = stateDiff x y i j) (hpos : ∀ p, 0 ≤ D p)
    (hone : pointSum D x + pointSum D y = 4) :
    ∃! r : EmptyRectB n, r.src = x ∧ r.tgt = y ∧ r.rect.chain = D := by
  suffices ∃ r : EmptyRectB n, r.src = x ∧ r.tgt = y ∧ r.rect.chain = D by
    obtain ⟨r, hr⟩ := this
    exact ⟨r, hr, fun r' hr' =>
      eq_of_src_eq_of_chain_eq (hr'.1.trans hr.1.symm) (hr'.2.2.trans hr.2.2.symm)⟩
  have hnn : ∀ i j, 0 ≤ cellSum D i j := fun i j => by
    have := hpos (i, j); have := hpos (prevCircle i, j); have := hpos (i, prevCircle j)
    have := hpos (prevCircle i, prevCircle j)
    simp only [cellSum]
    omega
  have hge : ∀ i, x i ≠ y i → 1 ≤ cellSum D i (x i) ∧ 1 ≤ cellSum D i (y i) := by
    intro i hi
    have h1 := h i (x i)
    have h2 := h i (y i)
    simp [stateDiff, cornerDiff, hi, Ne.symm hi] at h1 h2
    have := hpos (i, x i); have := hpos (prevCircle i, x i); have := hpos (i, prevCircle (x i))
    have := hpos (prevCircle i, prevCircle (x i))
    have := hpos (i, y i); have := hpos (prevCircle i, y i); have := hpos (i, prevCircle (y i))
    have := hpos (prevCircle i, prevCircle (y i))
    simp only [cellSum]
    omega
  obtain ⟨a, ha⟩ : ∃ a, x a ≠ y a := by
    by_contra hne
    push Not at hne
    obtain rfl : x = y := Equiv.ext hne
    obtain ⟨g, k, hgk⟩ := exists_add_of_cornerDiff_eq_zero fun i j =>
      (h i j).trans (sub_self _)
    obtain rfl : D = fun p => g p.1 + k p.2 := funext fun p => hgk p.1 p.2
    rw [pointSum_add_fun] at hone
    omega
  set b := x.symm (y a) with hb_def
  have hxb : x b = y a := x.apply_symm_apply _
  have hab : a ≠ b := fun e => ha (by rw [← hxb, ← e])
  have hb : x b ≠ y b := fun e => hab (y.injective (hxb.symm.trans e))
  let T : Fin n → ℤ := fun i => cellSum D i (x i) + cellSum D i (y i)
  have hT : ∑ i, T i = 4 := by rw [← hone, pointSum, pointSum, ← Finset.sum_add_distrib]
  have hTa := hge a ha
  have hTb := hge b hb
  have hrest : ∀ i, i ≠ a → i ≠ b →
      x i = y i ∧ cellSum D i (x i) = 0 := by
    intro i hia hib
    have hle : ∑ k ∈ ({i, a, b} : Finset (Fin n)), T k ≤ ∑ k, T k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun k _ _ => add_nonneg (hnn _ _) (hnn _ _)
    rw [Finset.sum_insert (by simp [hia, hib]), Finset.sum_pair hab, hT] at hle
    have := hnn i (x i); have := hnn i (y i)
    simp only [T] at hle
    refine ⟨?_, by omega⟩
    by_contra hi
    have := hge i hi
    omega
  have hTab : T a + T b = 4 := by
    rw [← hT]
    exact (Fintype.sum_eq_add a b hab fun i hi => by
      have h1 := hrest i hi.1 hi.2
      simp only [T, ← h1.1, h1.2, add_zero]).symm
  have hyb : y b = x a := by
    obtain ⟨k, hk⟩ := x.surjective (y b)
    by_cases hka : k = a
    · rw [← hk, hka]
    by_cases hkb : k = b
    · exact absurd (hkb ▸ hk) hb
    exact absurd (y.injective ((hrest k hka hkb).1.symm.trans hk)) hkb
  have hy : y = x * Equiv.swap a b := by
    refine Equiv.ext fun i => ?_
    by_cases hia : i = a
    · rw [hia, mul_swap_apply_left, hxb]
    by_cases hib : i = b
    · rw [hib, mul_swap_apply_right, hyb]
    · rw [mul_swap_apply_of_ne x hia hib, (hrest i hia hib).1]
  have hz : ∀ i, i ≠ a → i ≠ b → D (i, x i) = 0 ∧ D (prevCircle i, x i) = 0 ∧
      D (i, prevCircle (x i)) = 0 := by
    intro i hia hib
    have hc := (hrest i hia hib).2
    have := hpos (i, x i); have := hpos (prevCircle i, x i); have := hpos (i, prevCircle (x i))
    have := hpos (prevCircle i, prevCircle (x i))
    simp only [cellSum] at hc
    omega
  have hcol : ∀ i, i ≠ a → i ≠ b → ∀ j, D (i, j) = D (prevCircle i, j) := by
    intro i hia hib j
    have hj := eq_of_eq_prevCircle (f := fun j => D (i, j) - D (prevCircle i, j))
      (fun j => by
        have := h i j
        simp only [stateDiff, cornerDiff, (hrest i hia hib).1] at this
        split_ifs at this <;> omega) j (x i)
    obtain ⟨h0, h1, -⟩ := hz i hia hib
    simp only [h0, h1] at hj
    omega
  have hrow : ∀ j, j ≠ x a → j ≠ x b → ∀ i, D (i, j) = D (i, prevCircle j) := by
    intro j hja hjb i
    obtain ⟨k, rfl⟩ := x.surjective j
    have hka : k ≠ a := fun e => hja (by rw [e])
    have hkb : k ≠ b := fun e => hjb (by rw [e])
    have hi := eq_of_eq_prevCircle (f := fun i => D (i, x k) - D (i, prevCircle (x k)))
      (fun i => by
        have := h i (x k)
        have hiff : y i = x k ↔ x i = x k :=
          ⟨fun e => by rw [y.injective (e.trans (hrest k hka hkb).1)],
            fun e => by rw [x.injective e, (hrest k hka hkb).1]⟩
        simp only [stateDiff, cornerDiff, hiff, sub_self] at this
        omega) i k
    obtain ⟨h0, -, h2⟩ := hz k hka hkb
    simp only [h0, h2] at hi
    omega
  -- the four cells around `(a, x a)` represent the four blocks
  have hxab : x a ≠ x b := fun e => hab (x.injective e)
  have hpc : ∀ j, D (prevCircle a, j) = D (b, j) := fun j =>
    eq_left_of_inArc (f := fun k => D (k, j))
      (fun k hk hk' => hcol k (fun e => not_inArc_right (e ▸ hk')) hk j) (inArc_prevCircle hab)
  have hpr : ∀ i, D (i, prevCircle (x a)) = D (i, x b) := fun i =>
    eq_left_of_inArc (f := fun k => D (i, k))
      (fun k hk hk' => hrow k (fun e => not_inArc_right (e ▸ hk')) hk i) (inArc_prevCircle hxab)
  have hc1 := h a (x a)
  have hS : cellSum D a (x a) = 1 := by
    simp only [T] at hTab
    omega
  simp [stateDiff, cornerDiff, hpc, hpr, Ne.symm ha] at hc1
  simp [cellSum, hpc, hpr] at hS
  have := hpos (a, x a); have := hpos (b, x a); have := hpos (a, x b); have := hpos (b, x b)
  by_cases hA : D (a, x a) = 1
  · obtain ⟨he, hchain⟩ := exists_ofCols_chain_eq hab hcol hrow (fun i h1 h2 => (hz i h1 h2).1)
      hA (by omega) (by omega) (by omega)
    exact ⟨_, rfl, hy.symm, hchain⟩
  · obtain ⟨he, hchain⟩ := exists_ofCols_chain_eq hab.symm
      (fun i h1 h2 => hcol i h2 h1) (fun j h1 h2 => hrow j h2 h1)
      (fun i h1 h2 => (hz i h2 h1).1) (by omega) (by omega) (by omega) (by omega)
    refine ⟨_, rfl, ?_, hchain⟩
    rw [hy, Equiv.swap_comm]
    rfl

end FloerAnalysis.Grid
