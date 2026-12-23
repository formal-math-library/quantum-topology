import Canon.Lemmas.BMW.MarkovModel.DiagramWeights
import Mathlib.Data.Fin.Rev

/-!
# The diagrams of the orthogonal series

The irreducible representations of `O(m)` are indexed by the diagrams with at most `m` rows whose
first two columns have at most `m` boxes together.  The row `i` and the row `m - 1 - i` are
paired: the highest weight of the restriction to `SO(m)` has `i`-th entry `f i` if the row
`m - 1 - i` is empty and `0` otherwise.  The diagrams occurring at `q = exp (π i / l)` are those
with this weight in the alcove, joined by one box, save one pair for `m = 3`.

## Main definitions

* `BMW.Orthogonal.weightRow`: the entries of the weight of the restriction.
* `BMW.Orthogonal.Allowed`, `BMW.Orthogonal.Edge`, `BMW.Orthogonal.rule`: the rule.
-/

open Finset

namespace BMW

namespace Orthogonal

open DiagramRule

variable {m l : ℕ}

/-- The row `i` among the first half. -/
def lo (i : Fin (m / 2)) : Fin m :=
  ⟨i, lt_of_lt_of_le i.2 (Nat.div_le_self m 2)⟩

/-- The value of a row of the first half. -/
@[simp]
theorem val_lo (i : Fin (m / 2)) : (lo i : ℕ) = i :=
  rfl

/-- The entry `i` of the weight of the restriction to the special orthogonal group. -/
def weightRow (f : Fin m → ℕ) (i : Fin (m / 2)) : ℕ :=
  if f (lo i).rev = 0 then f (lo i) else 0

/-- The diagrams in the alcove at `l`. -/
def Allowed (m l : ℕ) (f : Fin m → ℕ) : Prop :=
  Antitone f ∧ (∀ i, 2 ≤ f i → f i.rev = 0) ∧
    (∀ i j : Fin (m / 2), i ≠ j → weightRow f i + weightRow f j + m < l + 3) ∧
    ∀ i : Fin (m / 2), weightRow f i + m < l + 3

/-- The steps that occur: for `m = 3` the largest weight is not joined to itself. -/
def Edge (m l : ℕ) (f g : Fin m → ℕ) : Prop :=
  m = 3 → ∀ i : Fin (m / 2), weightRow f i + 1 = l → weightRow g i + 1 ≠ l

/-- A row of the first half is above its partner. -/
theorem lo_lt_rev (i : Fin (m / 2)) : lo i < (lo i).rev := by
  have := i.2
  rw [Fin.lt_def, Fin.val_rev, val_lo]
  omega

/-- An entry of the weight is at most its row. -/
theorem weightRow_le (f : Fin m → ℕ) (i : Fin (m / 2)) : weightRow f i ≤ f (lo i) := by
  unfold weightRow; split <;> omega

/-- Rows whose paired row is occupied have one box. -/
theorem le_one_of_rev_ne_zero {f : Fin m → ℕ} (hf : Allowed m l f) {i : Fin m}
    (h : f i.rev ≠ 0) : f i ≤ 1 := by
  by_contra h2
  exact h (hf.2.1 i (by omega))

/-- The entries of the weight decrease. -/
theorem weightRow_anti {f : Fin m → ℕ} (hf : Antitone f) {i j : Fin (m / 2)} (h : i ≤ j) :
    weightRow f j ≤ weightRow f i := by
  unfold weightRow
  by_cases hj : f (lo j).rev = 0
  · have hi : f (lo i).rev = 0 := Nat.eq_zero_of_le_zero
      ((hf (Fin.rev_le_rev.2 (show lo i ≤ lo j from h))).trans hj.le)
    rw [if_pos hj, if_pos hi]
    exact hf (show lo i ≤ lo j from h)
  · rw [if_neg hj]
    exact Nat.zero_le _

/-- The top row is the first entry of the weight, or it has at most one box. -/
theorem top_le {f : Fin m → ℕ} (hf : Allowed m l f) (hm : 3 ≤ m) :
    f ⟨0, by omega⟩ ≤ max (weightRow f ⟨0, by omega⟩) 1 := by
  unfold weightRow
  by_cases h : f (lo (⟨0, by omega⟩ : Fin (m / 2))).rev = 0
  · rw [if_pos h]; exact le_max_left _ _
  · exact le_max_of_le_right (le_one_of_rev_ne_zero hf (i := ⟨0, by omega⟩) h)

/-- The hook of the first box: it is at most `l + 1`, and equality needs a column of `m - 1`
boxes. -/
theorem hook {f : Fin m → ℕ} (hf : Allowed m l f) (hm : 3 ≤ m) (hl : m + 1 ≤ l) {j : Fin m}
    (hj : 0 < f j) : f ⟨0, by omega⟩ + j ≤ l ∧ (f ⟨0, by omega⟩ + j < l ∨ (j : ℕ) + 2 = m) := by
  have h0 := top_le hf hm
  have hw := hf.2.2.2 ⟨0, by omega⟩
  have hjm := j.2
  by_cases hbig : f ⟨0, by omega⟩ ≤ 1
  · omega
  have hrev : f (⟨0, by omega⟩ : Fin m).rev = 0 := hf.2.1 _ (by omega)
  have hjm' : (j : ℕ) + 1 < m := by
    by_contra hcon
    have : j = (⟨0, by omega⟩ : Fin m).rev := Fin.ext (by simp [Fin.val_rev]; omega)
    rw [this, hrev] at hj
    exact lt_irrefl _ hj
  omega

/-- An entry of the weight of a smaller diagram is at most that of the larger one, except where
the paired row is emptied: there it is at most one. -/
theorem weightRow_le_or {g c : Fin m → ℕ} (hc : Allowed m l c) (hle : ∀ w, g w ≤ c w)
    (u : Fin (m / 2)) :
    weightRow g u ≤ weightRow c u ∨
      (weightRow g u ≤ 1 ∧ g (lo u).rev = 0 ∧ c (lo u).rev ≠ 0 ∧ weightRow c u = 0) := by
  by_cases hc0 : c (lo u).rev = 0
  · left
    rw [weightRow, weightRow, if_pos hc0, if_pos (Nat.eq_zero_of_le_zero ((hle _).trans hc0.le))]
    exact hle _
  · by_cases hg0 : g (lo u).rev = 0
    · refine Or.inr ⟨?_, hg0, hc0, if_neg hc0⟩
      rw [weightRow, if_pos hg0]
      exact (hle _).trans (le_one_of_rev_ne_zero hc hc0)
    · left
      rw [weightRow, if_neg hg0]
      exact Nat.zero_le _

/-- The two-column condition passes to smaller diagrams. -/
theorem cols_of_le {g c : Fin m → ℕ} (hc : Allowed m l c) (hle : ∀ w, g w ≤ c w) (w : Fin m)
    (hw : 2 ≤ g w) : g w.rev = 0 :=
  Nat.eq_zero_of_le_zero ((hle _).trans (hc.2.1 w (hw.trans (hle w))).le)

/-- A diagram with entries of the weight at most those of an allowed one is allowed. -/
theorem allowed_of_weightRow_le {g c : Fin m → ℕ} (hg : Antitone g) (hc : Allowed m l c)
    (hcols : ∀ w, 2 ≤ g w → g w.rev = 0) (h : ∀ u, weightRow g u ≤ weightRow c u) :
    Allowed m l g := by
  refine ⟨hg, hcols, fun u w huw => ?_, fun u => ?_⟩
  · have := hc.2.2.1 u w huw
    have := h u
    have := h w
    omega
  · have := hc.2.2.2 u
    have := h u
    omega

/-- Adding a box makes a diagram larger. -/
theorem le_addBox (f : Fin m → ℕ) (i w : Fin m) : f w ≤ addBox f i w := by
  rcases eq_or_ne w i with rfl | hw
  · rw [addBox_same]; exact Nat.le_succ _
  · rw [addBox_of_ne f hw]

/-- A weight entry of at least two is its row and the paired row is empty. -/
theorem eq_of_two_le_weightRow {f : Fin m → ℕ} {i : Fin (m / 2)} (h : 2 ≤ weightRow f i) :
    f (lo i) = weightRow f i ∧ f (lo i).rev = 0 := by
  by_cases h0 : f (lo i).rev = 0
  · exact ⟨(if_pos h0).symm, h0⟩
  · rw [weightRow, if_neg h0] at h
    omega

/-- For three rows the first half is the top row. -/
theorem lo_eq_zero (hm : m = 3) (u : Fin (m / 2)) : (lo u : ℕ) = 0 := by
  have := u.2
  rw [val_lo]
  omega

/-- The step from below: some box can be removed. -/
theorem exists_lower (hl : m + 1 ≤ l) {g : Fin m → ℕ} (hg : Allowed m l g) (h0 : g ≠ 0) :
    ∃ f i, Allowed m l f ∧ g = addBox f i ∧ Edge m l f g := by
  classical
  by_cases hbig : ∃ i, 2 ≤ g i
  · have hne : (univ.filter fun i => 2 ≤ g i).Nonempty :=
      hbig.elim fun i hi => ⟨i, mem_filter.2 ⟨mem_univ i, hi⟩⟩
    obtain ⟨i, hi', himax⟩ : ∃ i ∈ univ.filter fun i => 2 ≤ g i,
        ∀ v ∈ univ.filter fun i => 2 ≤ g i, v ≤ i := ⟨_, max'_mem _ hne, le_max' _⟩
    have hi : 2 ≤ g i := (mem_filter.1 hi').2
    have hlt : i < i.rev := by
      by_contra hle
      have := hg.1 (not_lt.1 hle)
      rw [hg.2.1 i hi] at this
      omega
    have hanti : Antitone (removeBox g i) := antitone_removeBox hg.1 fun v hv => by
      by_contra hv2
      exact (himax v (mem_filter.2 ⟨mem_univ v, (le_trans hi (not_lt.1 hv2))⟩)).not_gt hv
    have hle : ∀ w, removeBox g i w ≤ g w := fun w =>
      (le_addBox _ i w).trans_eq (congrFun (addBox_removeBox (by omega : 0 < g i)) w)
    refine ⟨removeBox g i, i, allowed_of_weightRow_le hanti hg (cols_of_le hg hle) fun u => ?_,
      (addBox_removeBox (by omega)).symm, fun hm3 u h1 h2 => ?_⟩
    · refine (weightRow_le_or hg hle u).resolve_right fun hu => hu.2.2.1 ?_
      rcases eq_or_ne (lo u).rev i with e | e
      · have := hu.2.1
        rw [e, removeBox, Function.update_self] at this
        omega
      · have := hu.2.1
        rwa [removeBox, Function.update_of_ne e] at this
    · have e1 := eq_of_two_le_weightRow (f := removeBox g i) (i := u) (by omega)
      have e2 := eq_of_two_le_weightRow (f := g) (i := u) (by omega)
      have hu : i = lo u := Fin.ext (by
        have := lo_eq_zero hm3 u
        have := Fin.lt_def.1 hlt
        rw [Fin.val_rev] at this
        omega)
      have := e2.1
      have h3 : removeBox g i (lo u) + 1 = g (lo u) := by
        rw [← hu, removeBox, Function.update_self]; omega
      have := e1.1
      omega
  · simp only [not_exists, not_le] at hbig
    obtain ⟨i, hi, hlast⟩ := exists_last_row h0
    have hanti : Antitone (removeBox g i) :=
      antitone_removeBox hg.1 fun v hv => by rw [hlast v hv]; exact hi
    have hle : ∀ w, removeBox g i w ≤ g w := fun w =>
      (le_addBox _ i w).trans_eq (congrFun (addBox_removeBox hi) w)
    have hone : ∀ u, weightRow (removeBox g i) u ≤ 1 := fun u => by
      have := (weightRow_le (removeBox g i) u).trans (hle _)
      have := hbig (lo u)
      omega
    refine ⟨removeBox g i, i, ⟨hanti, cols_of_le hg hle, fun u w _ => ?_, fun u => ?_⟩,
      (addBox_removeBox hi).symm, fun hm3 u h1 => ?_⟩
    · have := hone u
      have := hone w
      omega
    · have := hone u
      omega
    · have := hone u
      omega

/-- The bound on two entries of the weight of a diagram with two boxes in the other order, at a
row whose partner is emptied. -/
theorem swap_pair_bound (hl : m + 1 ≤ l) {f : Fin m → ℕ} {i j : Fin m} (hf : Allowed m l f)
    (hb : Allowed m l (addBox f i)) (hc : Allowed m l (addBox (addBox f i) j)) (hij : i ≠ j)
    (hanti : Antitone (addBox f j))
    (hd : |((f j : ℤ) - (j : ℕ)) - ((f i : ℤ) - (i : ℕ))| + 2 ≤ l) {u w : Fin (m / 2)}
    (huw : u ≠ w) (hu1 : weightRow (addBox f j) u ≤ 1) (hu2 : addBox f j (lo u).rev = 0)
    (hu3 : addBox (addBox f i) j (lo u).rev ≠ 0)
    (hu4 : weightRow (addBox (addBox f i) j) u = 0) :
    weightRow (addBox f j) u + weightRow (addBox f j) w + m < l + 3 := by
  have hcg : addBox (addBox f i) j = addBox (addBox f j) i := addBox_comm f hij
  have hle : ∀ w, addBox f j w ≤ addBox (addBox f i) j w := fun w => by
    rw [hcg]; exact le_addBox _ i w
  have hiu : (lo u).rev = i := by
    by_contra hne
    rw [hcg, addBox_of_ne _ hne] at hu3
    exact hu3 hu2
  have hci : addBox (addBox f i) j i ≠ 0 := hiu ▸ hu3
  rcases weightRow_le_or hc hle w with hw | ⟨-, hw2, hw3, -⟩
  · have hw0 := hc.2.2.2 w
    rcases lt_or_gt_of_ne huw with hlt | hlt
    · have := weightRow_anti hc.1 hlt.le
      omega
    · have hu0 : 0 < (u : ℕ) := (Nat.zero_le _).trans_lt hlt
      have hu2' := u.2
      by_cases hu : 2 ≤ (u : ℕ)
      · let o : Fin (m / 2) := ⟨1, by omega⟩
        let z : Fin (m / 2) := ⟨0, by omega⟩
        have hou : (lo o).rev > (lo u).rev := Fin.rev_lt_rev.2 (show 1 < (u : ℕ) by omega)
        have ho : addBox (addBox f i) j (lo o).rev = 0 := by
          rw [hcg, addBox_of_ne _ (hiu ▸ hou.ne'), ← Nat.le_zero, ← hu2]
          exact hanti hou.le
        have ho1 : 1 ≤ weightRow (addBox (addBox f i) j) o := by
          rw [weightRow, if_pos ho]
          exact (Nat.one_le_iff_ne_zero.2 hci).trans (hc.1 (by
            rw [Fin.le_def, val_lo, ← hiu, Fin.val_rev, val_lo]
            change 1 ≤ _
            omega))
        have := hc.2.2.1 z o (by simp [z, o, Fin.ext_iff])
        have := weightRow_anti hc.1 (show z ≤ w from Nat.zero_le _)
        omega
      · have hu' : (u : ℕ) = 1 := by omega
        have hw' : (w : ℕ) = 0 := by
          have : (w : ℕ) < u := hlt
          omega
        have hival : (i : ℕ) + 2 = m := by
          rw [← hiu, Fin.val_rev, val_lo]
          omega
        have hgw : weightRow (addBox f j) w ≤ addBox f j (lo w) := weightRow_le _ _
        have hfi : f i = 0 := by
          have := hu2
          rwa [hiu, addBox_of_ne f hij] at this
        rcases eq_or_ne (j : ℕ) 0 with hj0 | hj0
        · have hjw : lo w = j := Fin.ext (by rw [val_lo]; omega)
          rw [hjw, addBox_same] at hgw
          have habs := le_abs_self (((f j : ℤ) - (j : ℕ)) - ((f i : ℤ) - (i : ℕ)))
          omega
        · rw [addBox_of_ne f (fun e => hj0 (by rw [← e, val_lo]; omega))] at hgw
          by_cases hbig : f (lo w) ≤ 1
          · omega
          have hfw : weightRow f w = f (lo w) := if_pos (hf.2.1 _ (by omega))
          have hfu : 1 ≤ weightRow f u := by
            rw [weightRow, if_pos (by rw [hiu, hfi])]
            have h1 := hb.1 (show lo u ≤ i by rw [Fin.le_def, val_lo]; omega)
            rwa [addBox_same, hfi,
              addBox_of_ne f (fun e => by simp [Fin.ext_iff] at e; omega)] at h1
          have := hf.2.2.1 w u huw.symm
          omega
  · refine absurd ?_ huw
    have hwi : (lo w).rev = i := by
      by_contra hne
      rw [hcg, addBox_of_ne _ hne] at hw3
      exact hw3 hw2
    exact Fin.ext (by
      have h1 := congrArg Fin.val (Fin.rev_injective (hiu.trans hwi.symm))
      rwa [val_lo, val_lo] at h1)

/-- Two boxes in the other order give an allowed diagram. -/
theorem allowed_swap (hl : m + 1 ≤ l) {f : Fin m → ℕ} {i j : Fin m} (hf : Allowed m l f)
    (hb : Allowed m l (addBox f i)) (hc : Allowed m l (addBox (addBox f i) j)) (hij : i ≠ j)
    (hanti : Antitone (addBox f j))
    (hd : |((f j : ℤ) - (j : ℕ)) - ((f i : ℤ) - (i : ℕ))| + 2 ≤ l) :
    Allowed m l (addBox f j) := by
  have hcg : addBox (addBox f i) j = addBox (addBox f j) i := addBox_comm f hij
  have hle : ∀ w, addBox f j w ≤ addBox (addBox f i) j w := fun w => by
    rw [hcg]; exact le_addBox _ i w
  refine ⟨hanti, cols_of_le hc hle, fun u w huw => ?_, fun u => ?_⟩
  · rcases weightRow_le_or hc hle u with hu | ⟨hu1, hu2, hu3, hu4⟩
    · rcases weightRow_le_or hc hle w with hw | ⟨hw1, hw2, hw3, hw4⟩
      · have := hc.2.2.1 u w huw
        omega
      · have := swap_pair_bound hl hf hb hc hij hanti hd huw.symm hw1 hw2 hw3 hw4
        omega
    · exact swap_pair_bound hl hf hb hc hij hanti hd huw hu1 hu2 hu3 hu4
  · have := hc.2.2.2 u
    rcases weightRow_le_or hc hle u with hu | hu
    · omega
    · have := hu.1
      omega

/-- The rule of the orthogonal series. -/
def rule (m l : ℕ) (hm : 3 ≤ m) (hl : m + 1 ≤ l) : DiagramRule m l where
  P := Allowed m l
  E := Edge m l
  antitone h := h.1
  P_zero := ⟨fun _ _ _ => le_rfl, fun i h => by simp at h,
    fun i j _ => by simp [weightRow]; omega, fun i => by simp [weightRow]; omega⟩
  exists_lower hg h0 := exists_lower hl hg h0
  inj_bound {f i j} hf hi _ hj _ hij := by
    have key : ∀ {i j : Fin m}, Allowed m l (addBox f i) → Allowed m l (addBox f j) → i < j →
        |((f i : ℤ) - (i : ℕ)) - ((f j : ℤ) - (j : ℕ))| < l := by
      intro i j hi hj hij
      have hlt := content_lt_content hf.1 hij
      have hij' : (i : ℕ) < j := hij
      rw [abs_of_pos (by omega)]
      have htop : f i ≤ f ⟨0, by omega⟩ := hf.1 (show (⟨0, by omega⟩ : Fin m) ≤ i from Nat.zero_le (i : ℕ))
      obtain ⟨h1, h2⟩ := hook hj hm hl (j := j) (by rw [addBox_same]; omega)
      rw [addBox_of_ne f (fun e => by simp [Fin.ext_iff] at e; omega)] at h1 h2
      rcases eq_or_ne (i : ℕ) 0 with hi0 | hi0
      · have hiz : i = ⟨0, by omega⟩ := Fin.ext hi0
        rcases Nat.eq_zero_or_pos (f j) with hfj | hfj
        · have hjm := j.2
          by_cases hj1 : (j : ℕ) = 1
          · have := top_le hi hm
            have := hi.2.2.2 ⟨0, by omega⟩
            rw [hiz, addBox_same] at *
            omega
          · let p : Fin m := ⟨(j : ℕ) - 1, by omega⟩
            have hp : 0 < addBox f i p := by
              have h3 := hj.1 (show p ≤ j from Nat.sub_le _ _)
              rw [addBox_same, addBox_of_ne f (fun e => by simp [p, Fin.ext_iff] at e; omega)] at h3
              exact lt_of_lt_of_le (by omega) (le_addBox f i p)
            obtain ⟨h3, h4⟩ := hook hi hm hl hp
            rw [hiz, addBox_same] at h3 h4
            rw [hiz]
            change _ + ((j : ℕ) - 1) ≤ l at h3
            change _ + ((j : ℕ) - 1) < l ∨ (j : ℕ) - 1 + 2 = m at h4
            rcases h4 with h4 | h4
            · push_cast; omega
            · have hjl : j = (⟨0, by omega⟩ : Fin m).rev :=
                Fin.ext (by rw [Fin.val_rev]; change (j : ℕ) = m - (0 + 1); omega)
              have h5 : addBox f j (⟨0, by omega⟩ : Fin m) ≤ 1 := le_one_of_rev_ne_zero hj (by
                rw [← hjl, addBox_same]; exact Nat.succ_ne_zero _)
              rw [addBox_of_ne f (fun e => by simp [Fin.ext_iff] at e; omega)] at h5
              push_cast
              omega
        · obtain ⟨h3, h4⟩ := hook hi hm hl (hfj.trans_le (le_addBox f i j))
          rw [hiz, addBox_same] at h3
          rw [hiz]
          push_cast
          omega
      · omega
    rcases lt_or_gt_of_ne hij with h | h
    · exact key hi hj h
    · rw [abs_sub_comm]; exact key hj hi h
  step_bound {f i j} _ hi _ hc _ := by
    have hi' : 0 < addBox (addBox f i) j i :=
      lt_of_lt_of_le (by rw [addBox_same]; omega) (le_addBox _ j i)
    obtain ⟨h1, -⟩ := hook hc hm hl hi'
    obtain ⟨h2, -⟩ := hook hc hm hl (j := j) (by rw [addBox_same]; omega)
    have h3 := hc.1 (show (⟨0, by omega⟩ : Fin m) ≤ i from Nat.zero_le (i : ℕ))
    have h4 := hc.1 (show (⟨0, by omega⟩ : Fin m) ≤ j from Nat.zero_le (j : ℕ))
    have h5 := le_addBox (addBox f i) j i
    rw [addBox_same] at h4 h5
    rw [abs_lt]
    omega
  swap {f i j} hf hi _ hc hE hij hanti hd := by
    refine ⟨allowed_swap hl hf hi hc hij hanti hd, fun hm3 u h1 h2 => ?_, fun hm3 u h1 h2 => ?_⟩
    · obtain ⟨e1, e2⟩ := eq_of_two_le_weightRow (f := f) (i := u) (by omega)
      obtain ⟨e3, e4⟩ := eq_of_two_le_weightRow (f := addBox f j) (i := u) (by omega)
      have hu := lo_eq_zero hm3 u
      have hj0 : (j : ℕ) ≠ 0 := fun e => by
        rw [show lo u = j from Fin.ext (by omega), addBox_same] at e3
        rw [show lo u = j from Fin.ext (by omega)] at e1
        omega
      have hj1 : (j : ℕ) = 1 := by
        have := j.2
        by_contra hne
        rw [show (lo u).rev = j from Fin.ext (by rw [Fin.val_rev]; omega), addBox_same] at e4
        omega
      rcases eq_or_ne (i : ℕ) 0 with hi0 | hi0
      · have := hi.2.2.2 u
        have hiu : i = lo u := Fin.ext (by omega)
        rw [weightRow, hiu, if_pos (by
          rw [addBox_of_ne f (fun e => by simp [Fin.ext_iff] at e; omega)]; exact e2),
          addBox_same] at this
        omega
      · have hival : (i : ℕ) = 2 := by
          have := i.2
          have : (i : ℕ) ≠ j := fun e => hij (Fin.ext e)
          omega
        have h5 := hi.1 (show j ≤ i by rw [Fin.le_def]; omega)
        rw [addBox_same, addBox_of_ne f hij.symm] at h5
        have h6 : addBox f j j ≤ 1 := le_one_of_rev_ne_zero (allowed_swap hl hf hi hc hij hanti hd)
          (by rw [show j.rev = j from Fin.ext (by rw [Fin.val_rev]; omega), addBox_same]
              exact Nat.succ_ne_zero _)
        rw [addBox_same] at h6
        omega
    · obtain ⟨e1, e2⟩ := eq_of_two_le_weightRow (f := addBox f j) (i := u) (by omega)
      obtain ⟨e3, e4⟩ := eq_of_two_le_weightRow (f := addBox (addBox f i) j) (i := u) (by omega)
      rw [addBox_comm f hij] at e3 e4
      have hu := lo_eq_zero hm3 u
      have hi1 : (i : ℕ) = 1 := by
        have := i.2
        rcases eq_or_ne i (lo u) with rfl | h0
        · rw [addBox_same, e1] at e3
          rw [addBox_comm f hij] at h2
          omega
        rcases eq_or_ne i (lo u).rev with rfl | h1
        · rw [addBox_same] at e4
          omega
        rw [Ne, Fin.ext_iff, Fin.val_rev] at h1
        rw [Ne, Fin.ext_iff] at h0
        omega
      have hj0 : (j : ℕ) = 0 := by
        have := j.2
        have : (i : ℕ) ≠ j := fun e => hij (Fin.ext e)
        by_contra hne
        have h5 : (lo u).rev = j := Fin.ext (by rw [Fin.val_rev]; omega)
        rw [h5, addBox_same] at e2
        omega
      rw [show lo u = j from Fin.ext (by omega), addBox_same] at e1
      have hfi : f i ≤ 1 := by
        by_contra h7
        have h8 := hf.2.1 i (by omega)
        rw [show i.rev = i from Fin.ext (by rw [Fin.val_rev]; omega)] at h8
        omega
      have hfi' : addBox f i i ≤ 1 := le_one_of_rev_ne_zero hi (by
        rw [show i.rev = i from Fin.ext (by rw [Fin.val_rev]; omega), addBox_same]
        exact Nat.succ_ne_zero _)
      rw [addBox_same] at hfi'
      have := le_abs_self (((f j : ℤ) - (j : ℕ)) - ((f i : ℤ) - (i : ℕ)))
      omega
  diamond {f i j} hf hi hj hc hEi hEj hlt := by
    have hij : i ≠ j := hlt.ne
    have hlt' : (i : ℕ) < j := hlt
    have hjm := j.2
    have hA : Allowed m l f := by
      refine allowed_of_weightRow_le hf hi (cols_of_le hi (le_addBox f i)) fun u => ?_
      refine (weightRow_le_or hi (le_addBox f i) u).resolve_right fun hu => ?_
      obtain ⟨-, hu2, hu3, -⟩ := hu
      rcases eq_or_ne (lo u).rev i with hui | hui
      · have h1 := hj.1 hlt.le
        rw [addBox_same, addBox_of_ne f hij, ← hui, hu2] at h1
        omega
      · exact hu3 (by rwa [addBox_of_ne f hui])
    refine ⟨hA, fun hm3 u h1 h2 => ?_, fun hm3 u h1 h2 => ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := eq_of_two_le_weightRow (f := f) (i := u) (by omega)
      obtain ⟨e3, e4⟩ := eq_of_two_le_weightRow (f := addBox f i) (i := u) (by omega)
      have hu := lo_eq_zero hm3 u
      have hi1 : (i : ℕ) = 1 := by
        by_contra hne
        have hiu : lo u = i := Fin.ext (by omega)
        rw [hiu, addBox_same] at e3
        rw [hiu] at e1
        omega
      have h5 := hj.1 hlt.le
      rw [addBox_same, addBox_of_ne f hij] at h5
      have h6 : addBox f i i ≤ 1 := le_one_of_rev_ne_zero hi (by
        rw [show i.rev = i from Fin.ext (by rw [Fin.val_rev]; omega), addBox_same]
        exact Nat.succ_ne_zero _)
      rw [addBox_same] at h6
      omega
    · obtain ⟨e1, e2⟩ := eq_of_two_le_weightRow (f := f) (i := u) (by omega)
      obtain ⟨e3, e4⟩ := eq_of_two_le_weightRow (f := addBox f j) (i := u) (by omega)
      have hu := lo_eq_zero hm3 u
      have hj1 : (j : ℕ) = 1 := by
        by_contra hne
        rw [show (lo u).rev = j from Fin.ext (by rw [Fin.val_rev]; omega), addBox_same] at e4
        omega
      have hiu : lo u = i := Fin.ext (by omega)
      have h5 := hi.2.2.2 u
      rw [weightRow, if_pos (by
        rw [addBox_of_ne f (fun e => by simp [Fin.ext_iff] at e; omega)]; exact e2), hiu,
        addBox_same] at h5
      rw [hiu] at e1
      omega
    · obtain ⟨h1, h2⟩ := hook hc hm hl (j := j) (by rw [addBox_same]; omega)
      have htop := hf (show (⟨0, by omega⟩ : Fin m) ≤ i from Nat.zero_le (i : ℕ))
      rw [addBox_of_ne _ (fun e => by simp [Fin.ext_iff] at e; omega)] at h1 h2
      rcases eq_or_ne (i : ℕ) 0 with hi0 | hi0
      · have hiz : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hiz, addBox_same] at h1 h2
        rw [hiz]
        rcases Nat.eq_zero_or_pos (f j) with hfj | hfj
        · rcases h2 with h2 | h2
          · push_cast; omega
          · let z : Fin (m / 2) := ⟨0, by omega⟩
            have hzi : lo z = i := hiz.symm
            have hz : weightRow (addBox f i) z = f i + 1 := by
              have h6 : f (lo z).rev ≤ f j := hf (by
                rw [Fin.le_def, Fin.val_rev, val_lo]
                change (j : ℕ) ≤ m - (0 + 1)
                omega)
              rw [weightRow, hzi, addBox_same, ← hzi, if_pos ?_]
              rw [addBox_of_ne f (ne_of_gt (lo_lt_rev z))]
              omega
            by_cases hm3 : m = 3
            · by_cases htop' : f i + 2 = l
              · refine absurd ?_ (hEi hm3 z (by rw [hz]; omega))
                rw [weightRow, hzi, addBox_of_ne _ hij, addBox_same, ← hzi, if_pos ?_]
                · rw [hzi]; omega
                · have h6 : f (lo z).rev ≤ f j := hf (by
                    rw [Fin.le_def, Fin.val_rev, val_lo]
                    change (j : ℕ) ≤ m - (0 + 1)
                    omega)
                  have hne : (lo z).rev ≠ j := fun e => by
                    simp [Fin.ext_iff, Fin.val_rev, z] at e; omega
                  rw [addBox_of_ne _ hne, addBox_of_ne f (ne_of_gt (lo_lt_rev z))]
                  omega
              · have := hi.2.2.2 z
                rw [hz, hiz] at this
                rw [hiz] at htop'
                push_cast
                omega
            · let o : Fin (m / 2) := ⟨1, by omega⟩
              have hoj : (lo o).rev = j := Fin.ext (by
                rw [Fin.val_rev, val_lo]; change m - (1 + 1) = _; omega)
              have ho : 1 ≤ weightRow (addBox f i) o := by
                rw [weightRow, hoj, if_pos (by rw [addBox_of_ne f hij.symm]; exact hfj)]
                have h7 := hj.1 (show lo o ≤ j from by
                  rw [Fin.le_def, val_lo]; change 1 ≤ (j : ℕ); omega)
                rw [addBox_same, addBox_of_ne f (hoj ▸ (lo_lt_rev o).ne)] at h7
                exact (show 1 ≤ f (lo o) by omega).trans (le_addBox f i _)
              have := hi.2.2.1 z o (by simp [z, o, Fin.ext_iff])
              rw [hz] at this
              have hfi : f i = f ⟨0, by omega⟩ := congrArg f hiz
              push_cast
              omega
        · push_cast; omega
      · rcases Nat.eq_zero_or_pos (f j) with hfj | hfj
        · have h8 := hi.1 (show (⟨0, by omega⟩ : Fin m) ≤ i from Nat.zero_le (i : ℕ))
          rw [addBox_same, addBox_of_ne f (fun e => hi0 (by rw [← e]))] at h8
          rw [addBox_of_ne f (fun e => hi0 (by rw [← e]))] at h1
          omega
        · rw [addBox_of_ne f (fun e => hi0 (by rw [← e]))] at h1
          omega

end Orthogonal

end BMW
