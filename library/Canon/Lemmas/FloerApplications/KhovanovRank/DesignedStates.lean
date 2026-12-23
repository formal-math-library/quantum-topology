/-
Lemmas only: the weighted grids at the states of the designed grid and their relations.
-/
import Canon.Lemmas.Dowlin.MergePotential
import Canon.Lemmas.FloerApplications.KhovanovRank.BoxSlot
import Canon.Lemmas.FloerApplications.KhovanovRank.DesignedBoxes

/-!
# The states of the designed grid with weights along the arcs

In every state the marks of a row of the designed grid weigh `y` and `y + T`, and the two marks of
a column weigh `u`, `v` with `u + v + T` zero outside the boxes and the scalar of the state at a
box.  So the relations of the weighted grid are spanned by these scalars and by the differences of
`y * (y + T)`, and the potential plus the square of the sum of the scalars vanishes.

## Main declarations

* `Grid.BraidGrid.stateWeight`, `Grid.BraidGrid.boxSum`.
* `Grid.BraidGrid.slotWeight_designedBox`, `Grid.BraidGrid.slotScalar_designedBox`: these are the
  weights and the scalar of the slots of the boxes.
* `Grid.BraidGrid.potential_stateWeight`, `Grid.BraidGrid.relationIdeal_stateWeight`.
-/

open Finset Function FarFloer.KhovanovRank

namespace Grid

namespace BraidGrid

variable {m : ℕ} (w : List (Fin (m - 1) × Bool)) {R : Type} [CommRing R]
  (y : Fin m → ℕ → R) (T : R) (b : Fin w.length → Bool)

/-- The weight of a cell in the state `b`. -/
def stateWeight (p : Fin (size w) × Fin (size w)) : R :=
  if slotColO w b ((rowIdx w).symm p.2) = (colIdx w).symm p.1 then rowVar w y ((rowIdx w).symm p.2)
  else if slotColX w b ((rowIdx w).symm p.2) = (colIdx w).symm p.1 then
    rowVar w y ((rowIdx w).symm p.2) + T
  else 1

/-- The lower of the marks in the left column of a box. -/
def slotLow (t : Fin w.length) : Fin 4 :=
  boxBase w t + if b t then 1 else 0

/-- The scalar of a box in a state: the weights of the marks in one column plus `T`. -/
def boxSum (t : Fin w.length) : R :=
  boxVar w y T t (slotLow w b t) + boxVar w y T t (slotLow w b t + 1) + T

/-- The weight of a cell, by its row and column. -/
theorem stateWeight_apply (c : Col w) (x : Row w) :
    stateWeight w y T b (colIdx w c, rowIdx w x) =
      if slotColO w b x = c then rowVar w y x
      else if slotColX w b x = c then rowVar w y x + T else 1 := by
  simp [stateWeight]

/-- Cells without marks weigh one. -/
theorem stateWeight_of_slotDegree_eq_zero {p : Fin (size w) × Fin (size w)}
    (h : slotDegree w b p = 0) : stateWeight w y T b p = 1 := by
  simp only [slotDegree] at h
  simp only [stateWeight]
  split_ifs at h ⊢ <;> simp at h ⊢

/-- A cell has one mark at most. -/
theorem slotDegree_le_one (p : Fin (size w) × Fin (size w)) : slotDegree w b p ≤ 1 := by
  simp only [slotDegree]
  split_ifs with h₁ h₂ <;> simp
  exact slotColO_ne_slotColX w b _ (h₁.trans h₂.symm)

/-- The weight of a mark is the scalar of the strand of its row, plus `T` or not. -/
theorem stateWeight_of_slotDegree_eq_one {p : Fin (size w) × Fin (size w)}
    (h : slotDegree w b p = 1) : stateWeight w y T b p = rowVar w y ((rowIdx w).symm p.2) ∨
      stateWeight w y T b p = rowVar w y ((rowIdx w).symm p.2) + T := by
  simp only [slotDegree] at h
  simp only [stateWeight]
  split_ifs at h ⊢ <;> simp at h ⊢

/-- The product of a row in a state: its two marks. -/
theorem prod_stateWeight_row (x : Row w) :
    ∏ c, stateWeight w y T b (c, rowIdx w x) = rowVar w y x * (rowVar w y x + T) := by
  rw [← (colIdx w).toEquiv.prod_comp]
  simp only [RelIso.coe_fn_toEquiv, stateWeight_apply]
  rw [Fintype.prod_eq_mul _ _ (slotColO_ne_slotColX w b x) fun c hc => by
    rw [if_neg (Ne.symm hc.1), if_neg (Ne.symm hc.2)]]
  rw [if_pos rfl, if_neg (slotColO_ne_slotColX w b x), if_pos rfl]

/-- The four marks of a box by their weights. -/
theorem stateWeight_box (t : Fin w.length) (k : Fin 4) (e : Bool) :
    stateWeight w y T b (colIdx w (.exit t e), rowIdx w (boxRow w t k)) =
      if slotRight w b t k = e then boxVar w y T t k else 1 := by
  obtain ⟨h0, h1, h2, h3⟩ := slotCol_boxRow w b t
  rw [stateWeight_apply]
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [h0, show slotColX w b (boxRow w t 0) = colX w (crossings w) (boxRow w t 0) from rfl]
    simp only [boxRow, colX, boxVar, Col.exit.injEq, true_and]
    split_ifs <;> first | rfl | contradiction
  · simp only [h1, boxVar, Col.exit.injEq, true_and]
    simp [boxRow, slotColO]
  · simp only [h2, boxVar, Col.exit.injEq, true_and]
    simp [boxRow, slotColO]
  · rw [h3, show slotColX w b (boxRow w t 3) = colX w (crossings w) (boxRow w t 3) from rfl]
    simp only [boxRow, colX, boxVar, Col.exit.injEq, true_and]
    split_ifs <;> first | rfl | contradiction

/-- The two marks in a column of a box are in consecutive rows of the box. -/
theorem boxColumn (t : Fin w.length) (e : Bool) {k : Fin 4}
    (hk : k = slotLow w b t + if e then 2 else 0) :
    boxRow w t k ≠ boxRow w t (k + 1) ∧ slotRight w b t k = e ∧ slotRight w b t (k + 1) = e ∧
      ∀ x, x ≠ boxRow w t k → x ≠ boxRow w t (k + 1) →
        stateWeight w y T b (colIdx w (.exit t e), rowIdx w x) = 1 := by
  have hside : ∀ i : Fin 4, slotRight w b t i = e ↔ i = k ∨ i = k + 1 := by
    intro i
    subst hk
    simp only [slotRight, slotLow, boxBase]
    cases sgn w t <;> cases b t <;> cases e <;> fin_cases i <;> decide
  refine ⟨?_, (hside _).2 (Or.inl rfl), (hside _).2 (Or.inr rfl), fun x h₁ h₂ => ?_⟩
  · fin_cases k <;> simp [boxRow, (lo_ne_hi w t).symm]
  have : ∀ i, slotRight w b t i = e → boxRow w t i ≠ x := fun i hi h =>
    ((hside i).1 hi).elim (fun he => h₁ (by rw [← h, he])) fun he => h₂ (by rw [← h, he])
  rw [stateWeight_apply, if_neg, if_neg]
  · intro h
    rcases eq_boxRow_of_slotColX w b h with ⟨hx, hi⟩ | ⟨hx, hi⟩ <;> exact this _ hi hx.symm
  · intro h
    rcases eq_boxRow_of_slotColO w b h with ⟨hx, hi⟩ | ⟨hx, hi⟩ <;> exact this _ hi hx.symm

variable {y}

/-- **The two marks of a column.**  Their weights `u`, `v` have `u + v + T` zero outside the
boxes and the scalar of the state at a box. -/
theorem exists_colRows [CharP R 2] (hy : HeightRelations w y) (c : Col w) :
    ∃ a a' : Row w, a ≠ a' ∧ (slotColO w b a = c ∨ slotColX w b a = c) ∧
      (slotColO w b a' = c ∨ slotColX w b a' = c) ∧
      (∀ x, x ≠ a → x ≠ a' → stateWeight w y T b (colIdx w c, rowIdx w x) = 1) ∧
      ((∀ t e, c ≠ .exit t e) ∧ stateWeight w y T b (colIdx w c, rowIdx w a) +
          stateWeight w y T b (colIdx w c, rowIdx w a') + T = 0 ∨
        ∃ t e, c = .exit t e ∧ stateWeight w y T b (colIdx w c, rowIdx w a) +
          stateWeight w y T b (colIdx w c, rowIdx w a') + T = boxSum w y T b t) := by
  have h2 := CharTwo.two_eq_zero (R := R)
  by_cases hc : ∀ t e, c ≠ .exit t e
  · have hO := (slotColO_eq_iff w b hc (rowO w c)).2 rfl
    have hX := (slotColX_eq_iff w b hc (rowX w (crossings w) c)).2 rfl
    have hne : rowO w c ≠ rowX w (crossings w) c := rowO_ne_rowX w _ c
    refine ⟨_, _, hne, Or.inl hO, Or.inr hX, fun x h₁ h₂ => ?_, Or.inl ⟨hc, ?_⟩⟩
    · rw [stateWeight_apply, if_neg (mt (slotColO_eq_iff w b hc x).1 h₁),
        if_neg (mt (slotColX_eq_iff w b hc x).1 h₂)]
    · rw [stateWeight_apply, if_pos hO, stateWeight_apply,
        if_neg (mt (slotColO_eq_iff w b hc _).1 hne.symm), if_pos hX, (colVar_eq w hy hc).1,
        (colVar_eq w hy hc).2]
      linear_combination (colVar w y c + T) * h2
  · push Not at hc
    obtain ⟨t, e, rfl⟩ := hc
    obtain ⟨k, hk⟩ : ∃ k, k = slotLow w b t + if e then 2 else 0 := ⟨_, rfl⟩
    obtain ⟨hne, hs₁, hs₂, hone⟩ := boxColumn w y T b t e hk
    obtain ⟨h0, h1, h2', h3⟩ := slotCol_boxRow w b t
    have hmark : ∀ i, slotRight w b t i = e → slotColO w b (boxRow w t i) = .exit t e ∨
        slotColX w b (boxRow w t i) = .exit t e := by
      intro i hi
      fin_cases i
      exacts [Or.inl (h0.trans (congrArg _ hi)), Or.inr (h1.trans (congrArg _ hi)),
        Or.inr (h2'.trans (congrArg _ hi)), Or.inl (h3.trans (congrArg _ hi))]
    refine ⟨boxRow w t k, boxRow w t (k + 1), hne, hmark _ hs₁, hmark _ hs₂, hone,
      Or.inr ⟨t, e, rfl, ?_⟩⟩
    rw [stateWeight_box, if_pos hs₁, stateWeight_box, if_pos hs₂]
    subst hk
    cases e
    · simp [boxSum]
    · have h := hy.balance t
      simp only [boxSum, slotLow, boxBase]
      cases sgn w t <;> cases b t <;>
        simp [boxVar, boxRow, rowVar, side] <;>
        linear_combination (norm := (ring_nf; simp [h2])) h

/-- The product of a column from its two marks. -/
theorem prod_stateWeight_col {c : Col w} {a a' : Row w} (hne : a ≠ a')
    (hone : ∀ x, x ≠ a → x ≠ a' → stateWeight w y T b (colIdx w c, rowIdx w x) = 1) :
    ∏ j, stateWeight w y T b (colIdx w c, j) =
      stateWeight w y T b (colIdx w c, rowIdx w a) *
        stateWeight w y T b (colIdx w c, rowIdx w a') := by
  rw [← (rowIdx w).toEquiv.prod_comp]
  exact Fintype.prod_eq_mul _ _ hne fun x hx => hone x hx.1 hx.2

/-- A mark weighs `u` with `u * (u + T)` the product of its row. -/
theorem stateWeight_mul_add [CharP R 2] {c : Col w} {x : Row w}
    (h : slotColO w b x = c ∨ slotColX w b x = c) :
    stateWeight w y T b (colIdx w c, rowIdx w x) *
        (stateWeight w y T b (colIdx w c, rowIdx w x) + T) =
      rowVar w y x * (rowVar w y x + T) := by
  have h2 := CharTwo.two_eq_zero (R := R)
  rw [stateWeight_apply]
  split_ifs with h₁ h₂
  · rfl
  · linear_combination (rowVar w y x * T + T * T) * h2
  · exact (h.elim h₁ h₂).elim

variable [CharP R 2] (hy : HeightRelations w y)

include hy in
/-- **The potential in a state and the square of the scalar cancel.** -/
theorem potential_stateWeight :
    potential (stateWeight w y T b) + (∑ t, boxSum w y T b t) * ∑ t, boxSum w y T b t = 0 := by
  classical
  set P : Row w → R := fun x => rowVar w y x * (rowVar w y x + T)
  rw [sum_mul_sum_self_of_commute CharTwo.add_self_eq_zero _ _ fun i j => mul_comm _ _, potential]
  simp only [CharTwo.sub_eq_add]
  rw [sum_add_distrib, ← (rowIdx w).toEquiv.sum_comp, ← (colIdx w).toEquiv.sum_comp]
  simp only [RelIso.coe_fn_toEquiv, prod_stateWeight_row]
  have hrow : ∑ x, P x = ∑ c, P (rowX w (crossings w) c) := (Equiv.sum_comp
    ⟨rowX w (crossings w), colX w (crossings w), colX_rowX w _, rowX_colX w _⟩ P).symm
  rw [show ∑ x, rowVar w y x * (rowVar w y x + T) = ∑ x, P x from rfl, hrow, ← sum_add_distrib,
    ← Fintype.sum_of_injective (fun p : Fin w.length × Bool => Col.exit p.1 p.2)
      (fun a b h => Prod.ext_iff.2 (Col.exit.inj h))
      (fun p => P (rowX w (crossings w) (.exit p.1 p.2)) +
        ∏ j, stateWeight w y T b (colIdx w (.exit p.1 p.2), j)) _ ?_ fun p => rfl,
    Fintype.sum_prod_type, ← sum_add_distrib]
  · have hQ : ∀ t, ∑ e : Bool, (P (rowX w (crossings w) (.exit t e)) +
        ∏ j, stateWeight w y T b (colIdx w (.exit t e), j)) + boxSum w y T b t * boxSum w y T b t =
        boxScalar ((designedBox w y T).wt t 0) ((designedBox w y T).wt t 1)
          ((designedBox w y T).wt t 2) T 0 + 1 +
        ∑ u : Bool, rowVar w y (.block t u) * (rowVar w y (.block t u) + T) := by
      intro t
      have hside : ∀ e, ∏ j, stateWeight w y T b (colIdx w (.exit t e), j) =
          boxVar w y T t (slotLow w b t + if e then 2 else 0) *
            boxVar w y T t (slotLow w b t + (if e then 2 else 0) + 1) := by
        intro e
        obtain ⟨hne, hs₁, hs₂, hone⟩ := boxColumn w y T b t e rfl
        rw [prod_stateWeight_col w T b hne hone, stateWeight_box, stateWeight_box, if_pos hs₁,
          if_pos hs₂]
      rw [Fintype.sum_bool, Fintype.sum_bool, hside, hside]
      have h := hy.balance t
      have h' : y (hi w t) (t.val + 1) =
          y (lo w t) t.val + y (hi w t) t.val + y (lo w t) (t.val + 1) :=
        (CharTwo.add_eq_zero.1 h).symm
      obtain ⟨h2, h3, h4⟩ := numerals_eq_zero (R := R)
      simp only [P, designedBox, boxScalar, boxSum, slotLow, boxBase, rowX, crossings]
      cases sgn w t <;> cases b t <;> simp [boxVar, boxRow, rowVar, side, h'] <;> ring_nf <;>
        simp [h2, h3, h4, show (5 : R) = 1 by linear_combination 2 * h2,
          show (6 : R) = 0 by linear_combination 3 * h2,
          show (8 : R) = 0 by linear_combination 4 * h2,
          show (10 : R) = 0 by linear_combination 5 * h2]
    simp only [hQ, boxScalar_designedBox w T hy]
    set Q : ℕ → R := fun t => ∑ k, y k t * ∑ j ∈ Iio k, y j t
    simp only [sum_add_distrib]
    show ∑ t : Fin w.length, Q (t.val + 1) + ∑ t : Fin w.length, Q t.val = 0
    rw [Fin.sum_univ_eq_sum_range (fun t => Q (t + 1)), Fin.sum_univ_eq_sum_range Q]
    have h1 := sum_range_succ Q w.length
    have h1' := sum_range_succ' Q w.length
    have hQ : Q w.length = Q 0 := by simp [Q, hy.wrap]
    linear_combination h1 - h1' + hQ + (∑ t ∈ range w.length, Q t) * CharTwo.two_eq_zero (R := R)
  · intro c hc
    have hce : ∀ t e, c ≠ .exit t e := fun t e h => hc ⟨(t, e), h.symm⟩
    obtain ⟨a, a', hne, -, -, hone, -⟩ := exists_colRows w T b hy c
    have hO := (slotColO_eq_iff w b hce (rowO w c)).2 rfl
    have hX := (slotColX_eq_iff w b hce (rowX w (crossings w) c)).2 rfl
    have hne' : rowO w c ≠ rowX w (crossings w) c := rowO_ne_rowX w _ c
    rw [prod_stateWeight_col w T b hne' fun x h₁ h₂ => by
        rw [stateWeight_apply, if_neg (mt (slotColO_eq_iff w b hce x).1 h₁),
          if_neg (mt (slotColX_eq_iff w b hce x).1 h₂)],
      stateWeight_apply, if_pos hO, stateWeight_apply,
      if_neg (mt (slotColO_eq_iff w b hce _).1 hne'.symm), if_pos hX]
    simp only [P, (colVar_eq w hy hce).1, (colVar_eq w hy hce).2, CharTwo.add_self_eq_zero]

include hy in
/-- **The relations of a state**: the scalars of the boxes and the differences of the products of
the rows. -/
theorem relationIdeal_stateWeight :
    relationIdeal (stateWeight w y T b) =
      Ideal.span (Set.range (boxSum w y T b)) ⊔ Ideal.span (Set.range fun p : Row w × Row w =>
        rowVar w y p.1 * (rowVar w y p.1 + T) + rowVar w y p.2 * (rowVar w y p.2 + T)) := by
  classical
  set I := relationIdeal (stateWeight w y T b)
  set J := Ideal.span (Set.range (boxSum w y T b)) ⊔ Ideal.span (Set.range fun p : Row w × Row w =>
    rowVar w y p.1 * (rowVar w y p.1 + T) + rowVar w y p.2 * (rowVar w y p.2 + T))
  have h2 := CharTwo.two_eq_zero (R := R)
  have hderiv : ∀ c x, slotColO w b x = c ∨ slotColX w b x = c → ∀ a', a' ≠ x →
      (∀ z, z ≠ x → z ≠ a' → stateWeight w y T b (colIdx w c, rowIdx w z) = 1) →
      potentialDerivative (stateWeight w y T b) (colIdx w c, rowIdx w x) =
        stateWeight w y T b (colIdx w c, rowIdx w x) +
          stateWeight w y T b (colIdx w c, rowIdx w a') + T := by
    intro c x hm a' ha hone
    rw [potentialDerivative, CharTwo.sub_eq_add, ← (colIdx w).toEquiv.prod_comp,
      ← (rowIdx w).toEquiv.prod_comp]
    simp only [RelIso.coe_fn_toEquiv]
    rw [Fintype.prod_eq_mul x a' ha.symm fun z hz => by
      rw [update_of_ne (by simp [hz.1]), hone z hz.1 hz.2]]
    rw [update_self, one_mul, update_of_ne (by simp [ha])]
    have hne := slotColO_ne_slotColX w b x
    rw [Fintype.prod_eq_mul (slotColO w b x) (slotColX w b x) hne fun z hz => by
      rcases eq_or_ne z c with rfl | hz'
      · rw [update_self]
      · rw [update_of_ne (by simp [hz']), stateWeight_apply, if_neg (Ne.symm hz.1),
          if_neg (Ne.symm hz.2)]]
    rcases hm with rfl | rfl
    · rw [update_self, one_mul, update_of_ne (by simp [hne.symm]), stateWeight_apply (x := x),
        if_neg hne, if_pos rfl, stateWeight_apply (x := x), if_pos rfl]
      linear_combination (0 : R) * h2
    · rw [update_self, mul_one, update_of_ne (by simp [hne]), stateWeight_apply (x := x),
        if_pos rfl,
        stateWeight_apply (x := x), if_neg hne, if_pos rfl]
      linear_combination -T * h2
  refine le_antisymm ?_ (sup_le (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_))
  · refine Ideal.span_le.2 ?_
    rintro _ ⟨⟨i, j⟩, rfl⟩
    obtain ⟨c, rfl⟩ := (colIdx w).surjective i
    obtain ⟨x, rfl⟩ := (rowIdx w).surjective j
    obtain ⟨a, a', hne, ha, ha', hone, hsum⟩ := exists_colRows w T b hy c
    have hE : stateWeight w y T b (colIdx w c, rowIdx w a) +
        stateWeight w y T b (colIdx w c, rowIdx w a') + T ∈ J := by
      rcases hsum with ⟨-, h⟩ | ⟨t, e, -, h⟩ <;> rw [h]
      exacts [zero_mem _, Ideal.mem_sup_left (Ideal.subset_span ⟨t, rfl⟩)]
    rcases eq_or_ne x a with rfl | hxa
    · exact (hderiv c x ha a' hne.symm hone).symm ▸ hE
    rcases eq_or_ne x a' with rfl | hxa'
    · rw [SetLike.mem_coe, hderiv c x ha' a hne fun z h₁ h₂ => hone z h₂ h₁]
      rwa [add_comm (stateWeight w y T b (colIdx w c, rowIdx w x))]
    have hd := mul_potentialDerivative (stateWeight w y T b) (colIdx w c, rowIdx w x)
    rw [hone x hxa hxa', one_mul, prod_stateWeight_row w y T b,
      prod_stateWeight_col w T b hne hone,
      CharTwo.sub_eq_add] at hd
    have e : stateWeight w y T b (colIdx w c, rowIdx w a) *
        stateWeight w y T b (colIdx w c, rowIdx w a') =
        rowVar w y a * (rowVar w y a + T) + stateWeight w y T b (colIdx w c, rowIdx w a) *
          (stateWeight w y T b (colIdx w c, rowIdx w a) +
            stateWeight w y T b (colIdx w c, rowIdx w a') + T) := by
      rw [← stateWeight_mul_add w T b ha]
      linear_combination -(stateWeight w y T b (colIdx w c, rowIdx w a) *
        (stateWeight w y T b (colIdx w c, rowIdx w a) + T)) * h2
    rw [SetLike.mem_coe, hd, e, ← add_assoc]
    exact add_mem (Ideal.mem_sup_right (Ideal.subset_span ⟨(x, a), rfl⟩))
      (Ideal.mul_mem_left _ _ hE)
  · rintro _ ⟨t, rfl⟩
    obtain ⟨a, a', hne, ha, -, hone, hsum⟩ := exists_colRows w T b hy (.exit t false)
    rcases hsum with ⟨h, -⟩ | ⟨s, e, hse, h⟩
    · exact absurd rfl (h t false)
    · obtain ⟨rfl, -⟩ := Col.exit.inj hse
      rw [SetLike.mem_coe, ← h, ← hderiv _ a ha a' hne.symm hone]
      exact potentialDerivative_mem_relationIdeal _ _
  · rintro _ ⟨⟨x, x'⟩, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c : Col w, c = slotColO w b x := ⟨_, rfl⟩
    have key : ∀ z, rowVar w y z * (rowVar w y z + T) + ∏ j, stateWeight w y T b (colIdx w c, j)
        ∈ I := by
      intro z
      rw [← prod_stateWeight_row w y T b, ← CharTwo.sub_eq_add,
        ← mul_potentialDerivative (stateWeight w y T b) (colIdx w c, rowIdx w z)]
      exact Ideal.mul_mem_left _ _ (potentialDerivative_mem_relationIdeal _ _)
    have h := add_mem (key x) (key x')
    rwa [add_add_add_comm, CharTwo.add_self_eq_zero, add_zero] at h

omit hy

/-- The slot of a state. -/
theorem slotWeight_designedBox (hy : HeightRelations w y) {σ : Fin (size w) → Fin 3}
    (hσ : ∀ t, σ (colE w t) = if b t then 1 else 0) :
    (designedBox w y T).slotWeight σ = stateWeight w y T b := by
  classical
  set G := designedBox w y T
  funext ⟨i, j⟩
  obtain ⟨c, rfl⟩ := (colIdx w).surjective i
  obtain ⟨x, rfl⟩ := (rowIdx w).surjective j
  by_cases hc : ∀ t e, c ≠ .exit t e
  · rw [G.slotWeight_of_ne σ fun t => ⟨fun h => hc t true ((colIdx w).injective h).symm, fun h =>
      hc t false ((colIdx w).injective ((finRotate (size w)).injective
        (h.symm.trans (finRotate_colW w t).symm)))⟩, stateWeight_apply]
    simp only [G, designedBox, OrderIso.symm_apply_apply, crossingWeight]
    have hO : slotColO w b x = c ↔ colO w x = c := (slotColO_eq_iff w b hc x).trans
      ⟨fun h => by rw [h, colO_rowO], fun h => by rw [← h, rowO_colO]⟩
    have hX : slotColX w b x = c ↔ colX w (crossings w) x = c := (slotColX_eq_iff w b hc x).trans
      ⟨fun h => by rw [h, colX_rowX], fun h => by rw [← h, rowX_colX]⟩
    simp only [hO, hX]
  · push Not at hc
    obtain ⟨t, e, rfl⟩ := hc
    by_cases hk : ∃ k, x = boxRow w t k
    · obtain ⟨k, rfl⟩ := hk
      obtain ⟨i, rfl⟩ : ∃ i, k = i + boxBase w t := ⟨k - boxBase w t, (sub_add_cancel ..).symm⟩
      have hrow : rowIdx w (boxRow w t (i + boxBase w t)) = (G.marks t).row i :=
        (row_boxMarks w t i).symm
      have hw : boxWeight (G.wt t 0) (G.wt t 1) (G.wt t 2) i =
          boxVar w y T t (i + boxBase w t) := boxWeight_designedBox w T hy t i
      have hleft : i ∈ BoxGrid.leftMarks (σ (G.mid t)) ↔
          slotRight w b t (i + boxBase w t) = false := by
        rw [show σ (G.mid t) = if b t then 1 else 0 from hσ t]
        simp only [slotRight, boxBase, BoxGrid.leftMarks]
        cases sgn w t <;> cases b t <;> fin_cases i <;> decide
      rw [stateWeight_box, hrow]
      cases e
      · rw [show colIdx w (.exit t false) = (finRotate (size w)).symm (G.mid t) from
          (Equiv.symm_apply_eq _).2 (finRotate_colW w t).symm |>.symm, G.slotWeight_left,
          FourMarks.next_row, if_pos rfl]
        by_cases h : i ∈ BoxGrid.leftMarks (σ (G.mid t))
        · rw [if_pos h, if_pos (hleft.1 h), hw]
        · rw [if_neg h, if_neg (mt hleft.2 h)]
      · rw [show colIdx w (.exit t true) = G.mid t from rfl, G.slotWeight_mid,
          FourMarks.next_row, if_pos rfl]
        by_cases h : i ∈ BoxGrid.leftMarks (σ (G.mid t))
        · rw [if_pos h, if_neg (by simp [hleft.1 h])]
        · rw [if_neg h, if_pos (by simpa using mt hleft.2 h), hw]
    · have hne : (G.marks t).row ((G.marks t).next (rowIdx w x)) ≠ rowIdx w x := by
        rw [show G.marks t = boxMarks w t from rfl, row_boxMarks]
        exact fun h => hk ⟨_, ((rowIdx w).injective h).symm⟩
      have hone : stateWeight w y T b (colIdx w (.exit t e), rowIdx w x) = 1 := by
        rw [stateWeight_apply, if_neg, if_neg]
        · intro h
          rcases eq_boxRow_of_slotColX w b h with ⟨h, -⟩ | ⟨h, -⟩ <;> exact hk ⟨_, h⟩
        · intro h
          rcases eq_boxRow_of_slotColO w b h with ⟨h, -⟩ | ⟨h, -⟩ <;> exact hk ⟨_, h⟩
      cases e
      · rw [show colIdx w (.exit t false) = (finRotate (size w)).symm (G.mid t) from
          (Equiv.symm_apply_eq _).2 (finRotate_colW w t).symm |>.symm] at hone ⊢
        rw [G.slotWeight_left, if_neg hne, hone]
      · rw [show colIdx w (.exit t true) = G.mid t from rfl] at hone ⊢
        rw [G.slotWeight_mid, if_neg hne, hone]

omit [CharP R 2] in
/-- The scalar of the slot of a state. -/
theorem slotScalar_designedBox {σ : Fin (size w) → Fin 3}
    (hσ : ∀ t, σ (colE w t) = if b t then 1 else 0) :
    (designedBox w y T).slotScalar σ = ∑ t, boxSum w y T b t := by
  refine sum_congr rfl fun t _ => ?_
  rw [show σ ((designedBox w y T).mid t) = if b t then 1 else 0 from hσ t]
  simp only [boxSum, slotLow, designedBox, boxBase]
  cases sgn w t <;> cases b t <;> simp <;> ring

end BraidGrid

end Grid
