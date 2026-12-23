import Canon.Lemmas.BMW.MarkovModel.OrthogonalRule
import Canon.Lemmas.BMW.MarkovModel.OrthogonalWeight

/-!
# The steps between orthogonal diagrams in highest weights

A box added to the row `i` or removed from its partner raises the entry `i` of the highest weight,
and exactly one of the two occurs when the weight stays in the alcove; likewise for lowering,
except that at the last entry `1` in type D both occur.  A box in the middle row keeps the weight.

## Main results

* `BMW.Orthogonal.up_lo_iff`, `BMW.Orthogonal.down_rev_iff`, `BMW.Orthogonal.down_count`,
  `BMW.Orthogonal.middle_count`.
-/

open Finset

namespace BMW

namespace Orthogonal

open DiagramRule

variable {m l : ℕ} {f g : Fin m → ℕ} {i u : Fin (m / 2)}

/-- The middle row, for an odd number of rows. -/
def mid (j : Fin (m % 2)) : Fin m :=
  ⟨m / 2, by have := j.2; omega⟩

/-- The middle row is its own partner. -/
theorem rev_mid (j : Fin (m % 2)) : (mid j).rev = mid j := by
  have := j.2
  refine Fin.ext ?_
  simp only [mid, Fin.val_rev]
  omega

/-- Every row is in the first half, a partner of one, or the middle row. -/
theorem row_cases (w : Fin m) :
    (∃ i, w = lo i ∨ w = (lo i).rev) ∨ ∃ j : Fin (m % 2), w = mid j := by
  have := w.2
  rcases lt_trichotomy (w : ℕ) (m / 2) with h | h | h
  · exact Or.inl ⟨⟨w, h⟩, Or.inl (Fin.ext rfl)⟩
  · by_cases hodd : m % 2 = 1
    · exact Or.inr ⟨⟨0, by omega⟩, Fin.ext h⟩
    · refine Or.inl ⟨⟨m - 1 - w, by omega⟩, Or.inr (Fin.ext ?_)⟩
      simp only [Fin.val_rev, val_lo]
      omega
  · refine Or.inl ⟨⟨m - 1 - w, by omega⟩, Or.inr (Fin.ext ?_)⟩
    simp only [Fin.val_rev, val_lo]
    omega

/-- A sum over the rows, by pairs and the middle. -/
theorem sum_rows {M : Type*} [AddCommMonoid M] (F : Fin m → M) :
    ∑ w, F w = ∑ i : Fin (m / 2), (F (lo i) + F (lo i).rev) + ∑ j : Fin (m % 2), F (mid j) := by
  classical
  let e : (Fin (m / 2) ⊕ Fin (m / 2)) ⊕ Fin (m % 2) → Fin m :=
    Sum.elim (Sum.elim lo fun i => (lo i).rev) mid
  have hsurj : Function.Surjective e := fun w => by
    rcases row_cases w with ⟨i, rfl | rfl⟩ | ⟨j, rfl⟩
    · exact ⟨Sum.inl (Sum.inl i), rfl⟩
    · exact ⟨Sum.inl (Sum.inr i), rfl⟩
    · exact ⟨Sum.inr j, rfl⟩
  have hbij : Function.Bijective e := (Fintype.bijective_iff_surjective_and_card e).2
    ⟨hsurj, by simp only [Fintype.card_sum, Fintype.card_fin]; omega⟩
  rw [← hbij.sum_comp F, Fintype.sum_sum_type, Fintype.sum_sum_type, ← sum_add_distrib]
  rfl

/-- The highest weight of an allowed diagram is in the alcove. -/
theorem inAlcove_of_allowed (hf : Allowed m l f) : InAlcove m l (weightRow f) :=
  ⟨fun _ _ h => weightRow_anti hf.1 h, hf.2.2.1, hf.2.2.2⟩

/-- A diagram with weight in the alcove and the other conditions is allowed. -/
theorem allowed_of_inAlcove (hg : Antitone g) (hcols : ∀ w, 2 ≤ g w → g w.rev = 0)
    (h : InAlcove m l (weightRow g)) : Allowed m l g :=
  ⟨hg, hcols, h.2.1, h.2.2⟩

/-- An entry of the weight depends on two rows. -/
theorem weightRow_congr (h1 : g (lo u) = f (lo u)) (h2 : g (lo u).rev = f (lo u).rev) :
    weightRow g u = weightRow f u := by
  rw [weightRow, weightRow, h1, h2]

/-- The rows of two different pairs are different. -/
theorem pair_ne (h : u ≠ i) :
    lo u ≠ lo i ∧ lo u ≠ (lo i).rev ∧ (lo u).rev ≠ lo i ∧ (lo u).rev ≠ (lo i).rev := by
  have := u.2
  have := i.2
  have : (u : ℕ) ≠ i := fun e => h (Fin.ext e)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [ne_eq, Fin.ext_iff, Fin.val_rev, val_lo] <;> omega

/-- The middle row is in no pair. -/
theorem mid_ne (j : Fin (m % 2)) (u : Fin (m / 2)) : lo u ≠ mid j ∧ (lo u).rev ≠ mid j := by
  have := u.2
  have := j.2
  constructor <;> simp only [ne_eq, mid, Fin.ext_iff, Fin.val_rev, val_lo] <;> omega

/-- A change in one pair changes one entry of the weight. -/
theorem weightRow_eq_update {w : Fin m} (hw : w = lo i ∨ w = (lo i).rev)
    (hg : ∀ v, v ≠ w → g v = f v) {c : ℕ} (hc : weightRow g i = c) :
    weightRow g = Function.update (weightRow f) i c := by
  funext u
  rcases eq_or_ne u i with rfl | hu
  · rw [Function.update_self, hc]
  · rw [Function.update_of_ne hu]
    obtain ⟨h1, h2, h3, h4⟩ := pair_ne hu
    rcases hw with rfl | rfl
    · exact weightRow_congr (hg _ h1) (hg _ h3)
    · exact weightRow_congr (hg _ h2) (hg _ h4)

/-- A removed box leaves the other rows. -/
theorem removeBox_of_ne (f : Fin m → ℕ) {v w : Fin m} (h : v ≠ w) : removeBox f w v = f v :=
  Function.update_of_ne h ..

/-- A removed box shortens its row. -/
theorem removeBox_same (f : Fin m → ℕ) (w : Fin m) : removeBox f w w = f w - 1 :=
  Function.update_self ..

/-- The partner of a row of the first half has at most one box. -/
theorem rev_le_one (hf : Allowed m l f) (i : Fin (m / 2)) : f (lo i).rev ≤ 1 := by
  by_contra h
  have h1 := hf.2.1 (lo i).rev (by omega)
  rw [Fin.rev_rev] at h1
  have := hf.1 (lo_lt_rev i).le
  omega

/-- An entry with an occupied partner vanishes. -/
theorem weightRow_eq_zero (h : f (lo i).rev ≠ 0) : weightRow f i = 0 :=
  if_neg h

/-- An entry that does not vanish is its row. -/
theorem eq_of_weightRow_ne_zero (h : weightRow f i ≠ 0) :
    f (lo i).rev = 0 ∧ f (lo i) = weightRow f i := by
  by_cases h0 : f (lo i).rev = 0
  · exact ⟨h0, (if_pos h0).symm⟩
  · exact absurd (weightRow_eq_zero h0) h

/-- The weight after a box in the row `i`. -/
theorem weightRow_up_lo (h0 : f (lo i).rev = 0) :
    weightRow (addBox f (lo i)) = Function.update (weightRow f) i (weightRow f i + 1) := by
  refine weightRow_eq_update (Or.inl rfl) (fun v hv => addBox_of_ne f hv) ?_
  rw [weightRow, addBox_of_ne f (lo_lt_rev i).ne', if_pos h0, addBox_same, weightRow, if_pos h0]

/-- A box can be added to the row `i` exactly when the partner is empty and the weight stays in
the alcove. -/
theorem up_lo_iff (hf : Allowed m l f) (i : Fin (m / 2)) :
    Allowed m l (addBox f (lo i)) ↔ f (lo i).rev = 0 ∧
      InAlcove m l (Function.update (weightRow f) i (weightRow f i + 1)) := by
  constructor
  · intro h
    have h0 : f (lo i).rev = 0 := by
      by_contra h1
      have h2 := le_one_of_rev_ne_zero h (i := lo i) (by rwa [addBox_of_ne f (lo_lt_rev i).ne'])
      rw [addBox_same] at h2
      have := hf.1 (lo_lt_rev i).le
      omega
    exact ⟨h0, weightRow_up_lo h0 ▸ inAlcove_of_allowed h⟩
  · rintro ⟨h0, h⟩
    refine allowed_of_inAlcove (antitone_addBox hf.1 fun v hv => ?_) (fun w hw => ?_)
      (weightRow_up_lo h0 ▸ h)
    · have hvi : (v : ℕ) < i := hv
      let o : Fin (m / 2) := ⟨v, hvi.trans i.2⟩
      have hov : lo o = v := Fin.ext rfl
      have hoi : o < i := hvi
      have hro : f (lo o).rev = 0 := Nat.eq_zero_of_le_zero
        ((hf.1 (Fin.rev_le_rev.2 (show lo o ≤ lo i from hvi.le))).trans h0.le)
      have h1 := h.1 hoi.le
      rw [Function.update_self, Function.update_of_ne hoi.ne] at h1
      simp only [weightRow] at h1
      rw [if_pos h0, if_pos hro, hov] at h1
      omega
    · rcases eq_or_ne w (lo i) with rfl | hwi
      · rwa [addBox_of_ne f (lo_lt_rev i).ne']
      · rw [addBox_of_ne f hwi] at hw
        have h1 := hf.2.1 w hw
        rwa [addBox_of_ne f fun e => ?_]
        rw [← Fin.rev_rev w, e, h0] at hw
        omega

/-- The weight after the removal of the box in the partner of the row `i`. -/
theorem weightRow_down_rev (hf : Allowed m l f) (h1 : f (lo i).rev = 1) :
    weightRow (removeBox f (lo i).rev) =
      Function.update (weightRow f) i (weightRow f i + 1) := by
  refine weightRow_eq_update (Or.inr rfl) (fun v hv => removeBox_of_ne f hv) ?_
  have h2 := le_one_of_rev_ne_zero hf (i := lo i) (by omega)
  have := hf.1 (lo_lt_rev i).le
  rw [weightRow, removeBox_same, h1, if_pos rfl, removeBox_of_ne f (lo_lt_rev i).ne,
    weightRow_eq_zero (by omega)]
  omega

/-- The box in the partner of the row `i` can be removed exactly when it is there and the weight
stays in the alcove. -/
theorem down_rev_iff (hf : Allowed m l f) (i : Fin (m / 2)) :
    (0 < f (lo i).rev ∧ Allowed m l (removeBox f (lo i).rev)) ↔ f (lo i).rev = 1 ∧
      InAlcove m l (Function.update (weightRow f) i (weightRow f i + 1)) := by
  constructor
  · rintro ⟨hpos, h⟩
    have h1 : f (lo i).rev = 1 := le_antisymm (rev_le_one hf i) hpos
    exact ⟨h1, weightRow_down_rev hf h1 ▸ inAlcove_of_allowed h⟩
  · rintro ⟨h1, h⟩
    refine ⟨by omega, allowed_of_inAlcove (antitone_removeBox hf.1 fun v hv => ?_)
      (cols_of_le hf fun v => ?_) (weightRow_down_rev hf h1 ▸ h)⟩
    · have hvi : m < (v : ℕ) + (i : ℕ) + 1 := by
        have := Fin.lt_def.1 hv
        rw [Fin.val_rev, val_lo] at this
        have := i.2
        omega
      let o : Fin (m / 2) := ⟨m - 1 - v, by have := i.2; omega⟩
      have hov : (lo o).rev = v := Fin.ext (by
        simp only [Fin.val_rev, val_lo, o]; have := v.2; omega)
      have hoi : o < i := show m - 1 - (v : ℕ) < i by have := v.2; omega
      have h2 := h.1 hoi.le
      rw [Function.update_self, Function.update_of_ne hoi.ne] at h2
      have h3 := eq_of_weightRow_ne_zero (f := f) (i := o) (by omega)
      rw [hov] at h3
      omega
    · rcases eq_or_ne v (lo i).rev with rfl | hv
      · rw [removeBox_same]; exact Nat.sub_le _ _
      · rw [removeBox_of_ne f hv]

/-- The weight after the removal of a box in the row `i`. -/
theorem weightRow_down_lo (hf : Allowed m l f) (hpos : 0 < f (lo i))
    (h : Allowed m l (removeBox f (lo i))) :
    0 < weightRow f i ∧
      weightRow (removeBox f (lo i)) = Function.update (weightRow f) i (weightRow f i - 1) := by
  have h0 : f (lo i).rev = 0 := by
    by_contra h1
    have h2 := le_one_of_rev_ne_zero hf (i := lo i) h1
    have h3 := h.1 (lo_lt_rev i).le
    rw [removeBox_same, removeBox_of_ne f (lo_lt_rev i).ne'] at h3
    omega
  refine ⟨by rwa [weightRow, if_pos h0], ?_⟩
  refine weightRow_eq_update (Or.inl rfl) (fun v hv => removeBox_of_ne f hv) ?_
  rw [weightRow, removeBox_of_ne f (lo_lt_rev i).ne', if_pos h0, removeBox_same, weightRow,
    if_pos h0]

/-- The weight after a box in the partner of the row `i`. -/
theorem weightRow_up_rev (h : Allowed m l (addBox f (lo i).rev)) :
    weightRow f i = 1 ∧ f (lo i).rev = 0 ∧
      weightRow (addBox f (lo i).rev) = Function.update (weightRow f) i (weightRow f i - 1) := by
  have h1 := rev_le_one h i
  rw [addBox_same] at h1
  have h0 : f (lo i).rev = 0 := by omega
  have h2 : addBox f (lo i).rev (lo i) ≤ 1 :=
    le_one_of_rev_ne_zero h (by rw [addBox_same]; exact Nat.succ_ne_zero _)
  have h3 := h.1 (lo_lt_rev i).le
  rw [addBox_same, addBox_of_ne f (lo_lt_rev i).ne] at h3
  rw [addBox_of_ne f (lo_lt_rev i).ne] at h2
  have hw : weightRow f i = 1 := by rw [weightRow, if_pos h0]; omega
  refine ⟨hw, h0, weightRow_eq_update (Or.inr rfl) (fun v hv => addBox_of_ne f hv) ?_⟩
  rw [hw, weightRow_eq_zero (by rw [addBox_same]; exact Nat.succ_ne_zero _)]

open scoped Classical in
/-- **The count of the steps that lower the entry `i`.** -/
theorem down_count (hf : Allowed m l f) (hpos : 0 < weightRow f i)
    (h : InAlcove m l (Function.update (weightRow f) i (weightRow f i - 1))) :
    (if 0 < f (lo i) ∧ Allowed m l (removeBox f (lo i)) then 1 else 0) +
        (if Allowed m l (addBox f (lo i).rev) then 1 else 0) =
      (if AtWall (Function.update (weightRow f) i (weightRow f i - 1)) i then (2 : ℝ) else 1) := by
  have hwall : AtWall (Function.update (weightRow f) i (weightRow f i - 1)) i ↔
      Even m ∧ (i : ℕ) + 1 = m / 2 ∧ weightRow f i = 1 := by
    unfold AtWall
    rw [Function.update_self]
    exact and_congr_right fun _ => and_congr_right fun _ => by omega
  obtain ⟨h0, he⟩ := eq_of_weightRow_ne_zero hpos.ne'
  have hi := i.2
  let first : Fin m := ⟨(i : ℕ) + 1, by omega⟩
  have hfirst : lo i < first := show (i : ℕ) < (i : ℕ) + 1 by omega
  have hbelow : ∀ v, lo i < v → f v < weightRow f i ∨ f v ≤ 1 := fun v hv => by
    rcases le_or_gt (f v) 1 with h1 | h1
    · exact Or.inr h1
    · left
      have h2 := hf.2.1 v (by omega)
      have hv' : (i : ℕ) < v := hv
      have hvhalf : (v : ℕ) < m / 2 := by
        by_contra hc
        have h3 := hf.1 (show v.rev ≤ v by rw [Fin.le_def, Fin.val_rev]; omega)
        rw [h2] at h3
        omega
      let o : Fin (m / 2) := ⟨v, hvhalf⟩
      have hio : i < o := hv'
      have h3 := h.1 hio.le
      rw [Function.update_self, Function.update_of_ne hio.ne'] at h3
      simp only [weightRow] at h3 ⊢
      rw [show (lo o).rev = v.rev from rfl, if_pos h2, show lo o = v from rfl] at h3
      omega
  have hremove : Allowed m l (removeBox f (lo i)) ↔ (2 ≤ weightRow f i ∨ f first = 0) := by
    constructor
    · intro hg
      refine or_iff_not_imp_left.2 fun h2 => ?_
      have h3 := hg.1 hfirst.le
      rw [removeBox_same, removeBox_of_ne f hfirst.ne'] at h3
      omega
    · intro hcase
      refine allowed_of_inAlcove (antitone_removeBox hf.1 fun v hv => ?_)
        (cols_of_le hf fun v => ?_) ?_
      · have := hbelow v hv
        have := hf.1 (show first ≤ v from (show (i : ℕ) + 1 ≤ v from Fin.lt_def.1 hv))
        omega
      · rcases eq_or_ne v (lo i) with rfl | hv
        · rw [removeBox_same]; exact Nat.sub_le _ _
        · rw [removeBox_of_ne f hv]
      · rw [weightRow_eq_update (f := f) (i := i) (Or.inl rfl)
          (fun v hv => removeBox_of_ne f hv) (c := weightRow f i - 1) ?_]
        · exact h
        · rw [weightRow, removeBox_of_ne f (lo_lt_rev i).ne', if_pos h0, removeBox_same, he]
  have hadd : Allowed m l (addBox f (lo i).rev) ↔
      weightRow f i = 1 ∧ ∀ v, v < (lo i).rev → 1 ≤ f v := by
    constructor
    · intro hg
      refine ⟨(weightRow_up_rev hg).1, fun v hv => ?_⟩
      have h3 := hg.1 hv.le
      rw [addBox_same, addBox_of_ne f hv.ne] at h3
      omega
    · rintro ⟨hone, habove⟩
      refine allowed_of_inAlcove (antitone_addBox hf.1 fun v hv => by
        have := habove v hv
        omega) (fun w hw => ?_) ?_
      · rcases eq_or_ne w (lo i).rev with rfl | hwi
        · rw [addBox_same] at hw; omega
        · rw [addBox_of_ne f hwi] at hw
          have h1 := hf.2.1 w hw
          rwa [addBox_of_ne f fun e => ?_]
          rw [Fin.rev_inj] at e
          rw [e, he] at hw
          omega
      · rw [weightRow_eq_update (f := f) (i := i) (Or.inr rfl)
          (fun v hv => addBox_of_ne f hv) (c := weightRow f i - 1) ?_]
        · exact h
        · rw [weightRow_eq_zero (by rw [addBox_same]; exact Nat.succ_ne_zero _)]
          omega
  rcases Nat.lt_or_ge (weightRow f i) 2 with h1 | h2
  · have hone : weightRow f i = 1 := by omega
    have hrev : (((lo i).rev : Fin m) : ℕ) = m - 1 - i := by
      simp only [Fin.val_rev, val_lo]; omega
    by_cases hwall' : Even m ∧ (i : ℕ) + 1 = m / 2
    · obtain ⟨⟨k, hk⟩, hlast⟩ := hwall'
      have hfr : first = (lo i).rev := Fin.ext (by rw [hrev]; simp only [first]; omega)
      rw [if_pos ⟨by omega, hremove.2 (Or.inr (hfr ▸ h0))⟩, if_pos (hadd.2 ⟨hone, fun v hv => ?_⟩),
        if_pos (hwall.2 ⟨⟨k, hk⟩, hlast, hone⟩)]
      · norm_num
      · have := hf.1 (show v ≤ lo i from by
          have := Fin.lt_def.1 hv
          rw [Fin.le_def, val_lo]; omega)
        omega
    · have hne : (i : ℕ) + 1 < m - 1 - i := by
        by_contra hc
        exact hwall' ⟨⟨m / 2, by omega⟩, by omega⟩
      let last : Fin m := ⟨m - 2 - i, by omega⟩
      have hlr : last < (lo i).rev := by rw [Fin.lt_def, hrev]; simp only [last]; omega
      rw [if_neg (mt hwall.1 fun hh => hwall' ⟨hh.1, hh.2.1⟩)]
      by_cases hz : f first = 0
      · rw [if_pos ⟨by omega, hremove.2 (Or.inr hz)⟩, if_neg (mt hadd.1 fun hh => ?_), add_zero]
        have := hh.2 first (show first < (lo i).rev by rw [Fin.lt_def, hrev]; exact hne)
        omega
      · have hno : ¬(0 < f (lo i) ∧ Allowed m l (removeBox f (lo i))) := fun hh => by
          rcases hremove.1 hh.2 with h3 | h3 <;> omega
        rw [if_neg hno, if_pos (hadd.2 ⟨hone, fun v hv => ?_⟩), zero_add]
        · have hvl : v ≤ last := by
            rw [Fin.le_def]; have := Fin.lt_def.1 hv; simp only [last]; omega
          refine le_trans ?_ (hf.1 hvl)
          by_contra hl0
          have hfl : first.rev = last := Fin.ext (by
            simp only [first, last, Fin.val_rev]; omega)
          by_cases hhalf : (i : ℕ) + 1 < m / 2
          · let o : Fin (m / 2) := ⟨(i : ℕ) + 1, hhalf⟩
            have hio : i < o := show (i : ℕ) < (i : ℕ) + 1 by omega
            have h3 := h.1 hio.le
            rw [Function.update_self, Function.update_of_ne hio.ne', hone] at h3
            rw [weightRow, show lo o = first from rfl, hfl, if_pos (by omega)] at h3
            omega
          · have hfirstlast : first = last := Fin.ext (by simp only [first, last]; omega)
            rw [hfirstlast] at hz
            omega
  · rw [if_pos ⟨by omega, hremove.2 (Or.inl h2)⟩, if_neg (mt hadd.1 fun hh => by omega),
      if_neg (mt hwall.1 fun hh => by omega), add_zero]

/-- A box in the middle row keeps the weight. -/
theorem weightRow_mid (j : Fin (m % 2)) :
    weightRow (addBox f (mid j)) = weightRow f ∧ weightRow (removeBox f (mid j)) = weightRow f :=
  ⟨funext fun u => weightRow_congr (addBox_of_ne f (mid_ne j u).1) (addBox_of_ne f (mid_ne j u).2),
    funext fun u =>
      weightRow_congr (removeBox_of_ne f (mid_ne j u).1) (removeBox_of_ne f (mid_ne j u).2)⟩

open scoped Classical in
/-- **The count of the steps that keep the weight.** -/
theorem middle_count (hf : Allowed m l f) (j : Fin (m % 2)) (hlast : (i : ℕ) + 1 = m / 2) :
    (if Allowed m l (addBox f (mid j)) then 1 else 0) +
        (if 0 < f (mid j) ∧ Allowed m l (removeBox f (mid j)) then 1 else 0) =
      (if weightRow f i = 0 then (0 : ℝ) else 1) := by
  have hj := j.2
  have hmid1 : f (mid j) ≤ 1 := by
    by_contra hc
    have h1 := hf.2.1 (mid j) (by omega)
    rw [rev_mid] at h1
    omega
  have hlm : lo i < mid j := show (i : ℕ) < m / 2 from i.2
  have hmr : mid j < (lo i).rev := by
    rw [Fin.lt_def, Fin.val_rev, val_lo]; simp only [mid]; omega
  have hw := inAlcove_of_allowed hf
  have hadd : Allowed m l (addBox f (mid j)) ↔ f (mid j) = 0 ∧ 1 ≤ f (lo i) := by
    constructor
    · intro hg
      have h1 : addBox f (mid j) (mid j) ≤ 1 := by
        by_contra hc
        have h1 := hg.2.1 (mid j) (by omega)
        rw [rev_mid] at h1
        omega
      have h2 := hg.1 hlm.le
      rw [addBox_same] at h1 h2
      rw [addBox_of_ne f hlm.ne] at h2
      omega
    · rintro ⟨h0, h1⟩
      refine allowed_of_inAlcove (antitone_addBox hf.1 fun v hv => ?_) (fun w hw2 => ?_)
        (by rw [(weightRow_mid j).1]; exact hw)
      · have := hf.1 (show v ≤ lo i from by
          have : (v : ℕ) < m / 2 := hv
          rw [Fin.le_def, val_lo]; omega)
        omega
      · rcases eq_or_ne w (mid j) with rfl | hwj
        · rw [addBox_same, h0] at hw2; omega
        · rw [addBox_of_ne f hwj] at hw2
          have h2 := hf.2.1 w hw2
          rwa [addBox_of_ne f fun e => hwj (by rw [← Fin.rev_rev w, e, rev_mid])]
  have hrem : (0 < f (mid j) ∧ Allowed m l (removeBox f (mid j))) ↔
      f (mid j) = 1 ∧ f (lo i).rev = 0 := by
    constructor
    · rintro ⟨hp, hg⟩
      have h2 := hg.1 hmr.le
      rw [removeBox_same, removeBox_of_ne f hmr.ne'] at h2
      omega
    · rintro ⟨h1, h0⟩
      refine ⟨by omega, allowed_of_inAlcove (antitone_removeBox hf.1 fun v hv => ?_)
        (cols_of_le hf fun v => ?_) (by rw [(weightRow_mid j).2]; exact hw)⟩
      · have := hf.1 (show (lo i).rev ≤ v from by
          have : m / 2 < (v : ℕ) := hv
          rw [Fin.le_def, Fin.val_rev, val_lo]; omega)
        omega
      · rcases eq_or_ne v (mid j) with rfl | hv
        · rw [removeBox_same]; exact Nat.sub_le _ _
        · rw [removeBox_of_ne f hv]
  have h01 := hf.1 hlm.le
  have h12 := hf.1 hmr.le
  by_cases hz : weightRow f i = 0
  · rw [if_pos hz, if_neg (mt hadd.1 fun hh => ?_), if_neg (mt hrem.1 fun hh => ?_), add_zero]
    · rw [weightRow] at hz
      split_ifs at hz with hr
      · omega
      · omega
    · rw [weightRow] at hz
      split_ifs at hz with hr <;> omega
  · obtain ⟨h0, he⟩ := eq_of_weightRow_ne_zero hz
    rw [if_neg hz]
    rcases Nat.eq_zero_or_pos (f (mid j)) with hm0 | hm1
    · rw [if_pos (hadd.2 ⟨hm0, by omega⟩), if_neg (mt hrem.1 fun hh => by omega), add_zero]
    · rw [if_neg (mt hadd.1 fun hh => by omega), if_pos (hrem.2 ⟨by omega, h0⟩), zero_add]

/-- A step that changes the weight always occurs. -/
theorem edge_of_weightRow_ne (h : weightRow g i ≠ weightRow f i) : Edge m l f g := by
  intro hm u h1 h2
  have hui : u = i := Fin.ext (by have := u.2; have := i.2; omega)
  subst hui
  omega

/-- A step that keeps the weight occurs except at the top for three rows. -/
theorem edge_of_weightRow_eq (h : weightRow g = weightRow f) (i : Fin (m / 2)) :
    Edge m l f g ↔ ¬(m = 3 ∧ weightRow f i + 1 = l) := by
  constructor
  · rintro hE ⟨hm, htop⟩
    exact hE hm i htop (by rw [h]; exact htop)
  · intro hno hm u h1 _
    have hui : u = i := Fin.ext (by have := u.2; have := i.2; omega)
    exact hno ⟨hm, hui ▸ h1⟩

end Orthogonal

end BMW
