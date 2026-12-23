/-
Elements at the legs of a leftmost minimum and a crossing away from it.
-/
import Canon.Lemmas.BorderedKnot.CrossingRule
import Canon.Lemmas.BorderedKnot.Invariance.Minimum.LegWalk
import Canon.Lemmas.BorderedKnot.Invariance.MinimumFirstCrossing.States
import Canon.Lemmas.BorderedKnot.Invariance.MinimumFirstLetters

/-!
# Elements at the legs of a leftmost minimum pass a crossing away from it

A crossing of the points `d + 2`, `d + 3` keeps an element with weights and exterior generators at
the first two points only, and its corner.  Only such elements give it outputs that are not clear
of the legs.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.MinimumQuotient.AtLegs`: elements at the legs only.
* `BorderedKnot.MinimumQuotient.Passed`: elements with the same weights and exterior generators.

## Main results

* `BorderedKnot.MinimumQuotient.steps_atLegs`, `BorderedKnot.MinimumQuotient.steps_unique`,
  `BorderedKnot.MinimumQuotient.exists_steps`: the steps on which a minimum has a path.
-/

namespace BorderedKnot

open SliceState SliceAlgebra DAOperations CrossingLocal

attribute [local instance] Classical.propDecidable

namespace MinimumQuotient

open LegWalk MinimumVertex

variable {m k d : ℕ} {S T T₂ : Finset ℕ}

/-- An element that is at the legs of a leftmost minimum only, and not at both with a full
turn. -/
def AtLegs (a : PureElement m k S) : Prop :=
  ¬ ClearLegs a ∧ (∀ t, 2 < t → a.weight t = 0 ∧ t ∉ a.gens) ∧ (a.weight 1 = 0 ∨ a.weight 2 = 0)

/-- Two elements, possibly over different upward points, with the same weights and exterior
generators. -/
def Passed (a : PureElement m k S) (b : PureElement m k T) : Prop :=
  b.weight = a.weight ∧ b.gens = a.gens

/-- A letter with a partner has nothing at the legs or is at the legs only. -/
theorem clearLegs_or_atLegs (h12 : 1 ∈ S ↔ 2 ∉ S) {a : PureElement m k S}
    (h : ∃ u, a.partner = some u) : ClearLegs a ∨ AtLegs a := by
  by_cases hc : ClearLegs a
  · exact .inl hc
  have hup : up (decide (2 ∈ S)) ∈ S := by
    by_cases h2 : 2 ∈ S <;> simp [up, h2, h12]
  obtain h' | ⟨hfar, hq⟩ := letter_at_legs (dn_notMem h12) hup h
  · exact absurd h' hc
  refine .inr ⟨hc, hfar, ?_⟩
  by_cases h2 : 2 ∈ S <;> simp [up, dn, h2] at hq <;> omega

/-- An element at the legs has the same counts at both ends beyond them. -/
theorem AtLegs.countFrom_eq {a : PureElement m k S} (ha : AtLegs a) {t : ℕ} (ht : 3 ≤ t) :
    countFrom a.left.1 t = countFrom a.right.1 t := by
  have := abs_le.1 (a.min_le t)
  rw [(ha.2.1 t (by omega)).1] at this
  omega

/-- An element at the legs has the same intervals at both ends beyond them. -/
theorem AtLegs.mem_iff {a : PureElement m k S} (ha : AtLegs a) {t : ℕ} (ht : 3 ≤ t) :
    t ∈ a.left.1 ↔ t ∈ a.right.1 := by
  have e1 := countFrom_eq_succ_add_ind a.left.1 t
  have e2 := countFrom_eq_succ_add_ind a.right.1 t
  rw [ha.countFrom_eq ht, ha.countFrom_eq (by omega)] at e1
  have : ind a.left.1 t = ind a.right.1 t := by omega
  unfold ind at this
  split_ifs at this <;> simp_all

/-- What a crossing puts out for inputs with nothing at the legs has nothing there. -/
theorem clearLegs_output (hd : 1 ≤ d) {X X' : CrossingState m k (d + 2)}
    {u : List (PureElement m k S)}
    {b : PureElement m k (S.image (Equiv.swap (d + 2) (d + 2 + 1)))}
    (hu : ∀ a ∈ u, ClearLegs a)
    (h : coeff ((positiveCrossing m k S (d + 2)).op X u X') b ≠ 0) : ClearLegs b := by
  obtain ⟨-, -, -, ht, -⟩ := positiveCrossing_coeff_cases h
  have hz : ∀ t, t = 1 ∨ t = 2 → b.totalWeight t = 0 := fun t ht12 => by
    have e := ht t
    rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), crossingShift, if_neg (by omega),
      if_neg (by omega), add_zero, Nat.cast_inj] at e
    rw [e, inputWeight, List.sum_eq_zero_iff]
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    obtain ⟨h1, h2, g1, g2⟩ := hu a ha
    rcases ht12 with rfl | rfl <;> simp [PureElement.totalWeight, *]
  have z1 := hz 1 (.inl rfl)
  have z2 := hz 2 (.inr rfl)
  simp only [PureElement.totalWeight] at z1 z2
  refine ⟨?_, ?_, fun hg => ?_, fun hg => ?_⟩ <;> simp_all

/-- A crossing reads no pair whose first input has equal weights there, or whose weights compare
as those of the first. -/
theorem op_pair_eq_zero {X X' : CrossingState m k (d + 2)} {a c : PureElement m k S}
    (h : a.weight (d + 2) = a.weight (d + 2 + 1) ∨
      compare (a.weight (d + 2) + c.weight (d + 2))
          (a.weight (d + 2 + 1) + c.weight (d + 2 + 1)) =
        compare (a.weight (d + 2)) (a.weight (d + 2 + 1))) :
    (positiveCrossing m k S (d + 2)).op X [a, c] X' = 0 := by
  simp only [positiveCrossing, crossingTwo]
  split_ifs with _ hh
  · obtain ⟨-, -, -, hne, hcase⟩ := hh
    rcases h with h | h
    · exact absurd (by rw [h, compare_eq_iff_eq]) hne
    · rw [h] at hcase
      rcases hcase with ⟨-, hb⟩ | ⟨hb, -⟩
      exacts [absurd rfl hb, absurd hb hne]
  · rfl
  · rfl

/-- An element at the legs passes the crossing, which keeps its corner. -/
theorem op_atLegs (hd : 1 ≤ d) {X X' : CrossingState m k (d + 2)} {a : PureElement m k S}
    (ha : AtLegs a) :
    (positiveCrossing m k S (d + 2)).op X [a] X' =
      if a.left = X.upper ∧ a.right = X'.upper ∧ X'.corner = X.corner then
        ofOption (PureElement.ofData X.lower X'.lower a.weight a.gens)
      else 0 := by
  rw [op_single]
  by_cases hc : a.left = X.upper ∧ a.right = X'.upper
  swap
  · rw [if_neg hc, if_neg fun h => hc ⟨h.1, h.2.1⟩]
  obtain ⟨hl, hr⟩ := hc
  have hp := (ha.2.1 (d + 2) (by omega))
  have hq := (ha.2.1 (d + 2 + 1) (by omega))
  have g₁ : gapI (windowAt (d + 2) X.upper.1) (windowAt (d + 2) X'.upper.1) = 0 := by
    simp only [gapI, atMid_windowAt, ← hl, ← hr, ha.countFrom_eq (show 3 ≤ d + 2 by omega),
      sub_self]
  have g₂ : gapJ (windowAt (d + 2) X.upper.1) (windowAt (d + 2) X'.upper.1) = 0 := by
    show countFrom _ _ - countFrom _ _ = 0
    rw [← hl, ← hr, ha.countFrom_eq (by omega), sub_self]
  have hone : HasOne X X' a.weight ↔ X'.corner = X.corner := by
    have f := fitsWindow_upper X'
    simp only [HasOne, OneInput, g₁, g₂, f, true_and, hp.1, hq.1]
    cases X.corner <;> cases X'.corner <;> simp [Initial]
  rw [if_pos ⟨hl, hr⟩, oneTerms, Finset.sum_eq_zero fun b _ => if_neg fun h => ?_, add_zero]
  swap
  · cases b
    exacts [hq.2 h.1, hp.2 h.1]
  by_cases hcor : X'.corner = X.corner
  swap
  · rw [if_neg fun h => hcor (hone.1 h), if_neg fun h => hcor h.2.2]
  rw [if_pos (hone.2 hcor), if_pos ⟨hl, hr, hcor⟩, termOut]
  congr 2
  · funext t
    simp only [CrossingLocal.outWeight, hcor, outI, outJ, hp.1, hq.1]
    split_ifs with e e'
    · subst e; simp [hp.1]
    · subst e'; simp [hq.1]
    · rfl
  · conv_rhs => rw [← Finset.image_id (s := a.gens)]
    refine Finset.image_congr fun t ht => ?_
    have : t ≤ 2 := by
      by_contra hlt
      exact (ha.2.1 t (by omega)).2 ht
    exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)

/-- A step that reads an element at the legs reads it alone. -/
theorem step_atLegs (hd : 1 ≤ d) {X X' : CrossingState m k (d + 2)}
    {u : List (PureElement m k S)}
    {b : PureElement m k (S.image (Equiv.swap (d + 2) (d + 2 + 1)))}
    (hu : ∃ c ∈ u, AtLegs c)
    (h : coeff ((positiveCrossing m k S (d + 2)).op X u X') b ≠ 0) :
    ∃ a, u = [a] ∧ AtLegs a ∧ a.left = X.upper ∧ a.right = X'.upper ∧
      X'.corner = X.corner ∧ b.left = X.lower ∧ b.right = X'.lower ∧ Passed a b := by
  obtain ⟨c, hc, hleg⟩ := hu
  rcases u with _ | ⟨a, _ | ⟨a', _ | ⟨a'', r⟩⟩⟩
  · simp at hc
  · obtain rfl := List.mem_singleton.1 hc
    rw [op_atLegs hd hleg] at h
    split_ifs at h with hh
    · obtain ⟨e1, e2, e3, e4⟩ := PureElement.data_of_ofData (eq_some_of_coeff_ne_zero h)
      exact ⟨c, rfl, hleg, hh.1, hh.2.1, hh.2.2, e1, e2, e3, e4⟩
    · exact absurd rfl h
  · refine absurd ?_ h
    rw [op_pair_eq_zero]
    · rfl
    rcases List.mem_pair.1 hc with rfl | rfl
    · exact .inl ((hleg.2.1 _ (by omega)).1.trans (hleg.2.1 _ (by omega)).1.symm)
    · exact .inr (by rw [(hleg.2.1 _ (by omega)).1, (hleg.2.1 _ (by omega)).1, add_zero, add_zero])
  · exact absurd (by rw [op_long _ _ _ (by simp)]; rfl) h

/-- A step whose output is not clear of the legs reads an element at the legs. -/
theorem exists_atLegs_of_output (hd : 1 ≤ d) {X X' : CrossingState m k (d + 2)}
    {u : List (PureElement m k S)}
    {b : PureElement m k (S.image (Equiv.swap (d + 2) (d + 2 + 1)))}
    (hu : ∀ a ∈ u, ClearLegs a ∨ AtLegs a)
    (h : coeff ((positiveCrossing m k S (d + 2)).op X u X') b ≠ 0) (hb : ¬ ClearLegs b) :
    ∃ c ∈ u, AtLegs c := by
  by_contra hh
  exact hb (clearLegs_output hd (fun a ha => (hu a ha).resolve_right fun e => hh ⟨a, ha, e⟩) h)

/-- Steps whose outputs are not clear of the legs read elements at the legs, one each, and keep
the corner. -/
theorem steps_atLegs (hd : 1 ≤ d) :
    ∀ (steps : List (positiveCrossing m k S (d + 2)).Step) (X X' : CrossingState m k (d + 2))
      (as : List (PureElement m k S)), (steps.map fun s => s.1).flatten = as →
      (∀ a ∈ as, ClearLegs a ∨ AtLegs a) →
      (positiveCrossing m k S (d + 2)).pathCoeff X steps X' ≠ 0 →
      (∀ b ∈ (positiveCrossing m k S (d + 2)).outputsOf steps, ¬ ClearLegs b) →
      (∀ a ∈ as, AtLegs a) ∧ X'.corner = X.corner ∧ Composable X.upper as X'.upper ∧
        List.Forall₂ Passed as ((positiveCrossing m k S (d + 2)).outputsOf steps) ∧
        Composable X.lower ((positiveCrossing m k S (d + 2)).outputsOf steps) X'.lower
  | [], X, X', as, hfl, _, hc, _ => by
    obtain rfl : X = X' := by
      by_contra hne
      exact hc (if_neg hne)
    obtain rfl : as = [] := hfl.symm
    exact ⟨by simp, rfl, rfl, .nil, rfl⟩
  | (u, b, Z) :: r, X, X', as, hfl, hl, hc, hb => by
    obtain ⟨hc1, hc2⟩ := mul_ne_zero_iff.1 hc
    subst hfl
    simp only [List.map_cons, List.flatten_cons] at hl ⊢
    simp only [outputsOf, List.map_cons, List.forall_mem_cons] at hb
    obtain ⟨a, rfl, ha, e1, e2, e3, e4, e5, e6⟩ := step_atLegs hd
      (exists_atLegs_of_output hd (fun a ha => hl a (List.mem_append_left _ ha)) hc1 hb.1) hc1
    obtain ⟨i1, i2, i3, i4, i5⟩ := steps_atLegs hd r Z X' _ rfl
      (fun a ha => hl a (List.mem_append_right _ ha)) hc2 hb.2
    exact ⟨List.forall_mem_cons.2 ⟨ha, i1⟩, i2.trans e3, ⟨e1, e2.symm ▸ i3⟩, .cons e6 i4,
      ⟨e4, e5.symm ▸ i5⟩⟩

/-- Elements at the legs are read along one sequence of such steps. -/
theorem steps_unique (hd : 1 ≤ d) :
    ∀ (s s' : List (positiveCrossing m k S (d + 2)).Step) (X X' : CrossingState m k (d + 2)),
      (s'.map fun s => s.1).flatten = (s.map fun s => s.1).flatten →
      (∀ a ∈ (s.map fun s => s.1).flatten, ClearLegs a ∨ AtLegs a) →
      (positiveCrossing m k S (d + 2)).pathCoeff X s X' ≠ 0 →
      (positiveCrossing m k S (d + 2)).pathCoeff X s' X' ≠ 0 →
      (∀ b ∈ (positiveCrossing m k S (d + 2)).outputsOf s, ¬ ClearLegs b) →
      (∀ b ∈ (positiveCrossing m k S (d + 2)).outputsOf s', ¬ ClearLegs b) → s = s'
  | [], [], _, _, _, _, _, _, _, _ => rfl
  | [], (u, b, Z) :: r, X, X', hfl, _, _, hc', _, hb' => by
    simp only [List.map_nil, List.flatten_nil, List.map_cons, List.flatten_cons,
      List.append_eq_nil_iff] at hfl
    obtain ⟨rfl, -⟩ := hfl
    simp only [outputsOf, List.map_cons, List.forall_mem_cons] at hb'
    exact absurd (clearLegs_output hd (by simp) (mul_ne_zero_iff.1 hc').1) hb'.1
  | (u, b, Z) :: r, s', X, X', hfl, hl, hc, hc', hb, hb' => by
    obtain ⟨hc1, hc2⟩ := mul_ne_zero_iff.1 hc
    simp only [List.map_cons, List.flatten_cons] at hl hfl
    simp only [outputsOf, List.map_cons, List.forall_mem_cons] at hb
    obtain ⟨a, rfl, -, -, e2, e3, e4, e5, e6⟩ := step_atLegs hd
      (exists_atLegs_of_output hd (fun a ha => hl a (List.mem_append_left _ ha)) hc1 hb.1) hc1
    rcases s' with _ | ⟨⟨u', b', Z'⟩, r'⟩
    · simp at hfl
    obtain ⟨hc1', hc2'⟩ := mul_ne_zero_iff.1 hc'
    simp only [List.map_cons, List.flatten_cons] at hfl
    simp only [outputsOf, List.map_cons, List.forall_mem_cons] at hb'
    obtain ⟨a', rfl, -, -, f2, f3, f4, f5, f6⟩ := step_atLegs hd
      (exists_atLegs_of_output hd (fun c hc => hl c (hfl ▸ List.mem_append_left _ hc)) hc1' hb'.1)
      hc1'
    simp only [List.singleton_append, List.cons.injEq] at hfl
    obtain ⟨rfl, hfl⟩ := hfl
    obtain rfl : Z = Z' :=
      CrossingState.eq_of_corner (e3.trans f3.symm) (e2.symm.trans f2)
    obtain rfl : b = b' :=
      PureElement.ext (e4.trans f4.symm) (e5.trans f5.symm) (e6.1.trans f6.1.symm)
        (e6.2.trans f6.2.symm)
    rw [steps_unique hd r r' Z X' hfl (fun c hc => hl c (List.mem_append_right _ hc)) hc2 hc2'
      hb.2 hb'.2]

/-- Data passed by the crossing do not vanish where the pieces of a path are. -/
theorem not_vanishes_lower (hd : 1 ≤ d) {X X' : CrossingState m k (d + 2)}
    {a : PureElement m k S} (ha : AtLegs a) (hl : a.left = X.upper) (hr : a.right = X'.upper)
    (hcor : X'.corner = X.corner)
    (h1 : d = 1 → X.corner = .west → 2 ≤ a.weight 2 → 1 ∈ a.left.1) :
    ¬ Vanishes m X.lower.1 X'.lower.1 a.weight := by
  have hX : X.corner.Fits (d + 2) X.upper.1 := X.2.2
  have hX' : X.corner.Fits (d + 2) X'.upper.1 := hcor ▸ X'.2.2
  have cX : ∀ t, countFrom X.lower.1 t = countFrom a.left.1 t +
      (if t = d + 2 then (if X.corner = .west then 1 else 0)
        else if t = d + 2 + 1 then (if X.corner = .east then -1 else 0) else 0) := fun t => by
    rw [hl]; exact countFrom_lowerState (by omega) hX t
  have cX' : ∀ t, countFrom X'.lower.1 t = countFrom a.right.1 t +
      (if t = d + 2 then (if X.corner = .west then 1 else 0)
        else if t = d + 2 + 1 then (if X.corner = .east then -1 else 0) else 0) := fun t => by
    rw [hr, ← hcor]; exact countFrom_lowerState (by omega) X'.2.2 t
  have hwest : X.corner = .west → d + 1 ∈ a.left.1 ∧ d + 1 ∈ a.right.1 := fun h => by
    rw [h] at hX hX'
    exact ⟨hl ▸ hX.2, hr ▸ hX'.2⟩
  rintro (hc | ⟨i, j, hij, hjm, hi, hj, h⟩)
  · refine hc fun t => ?_
    rcases lt_or_ge 2 t with ht | ht
    · have e : ∀ s, 3 ≤ s → countFrom X.lower.1 s = countFrom X'.lower.1 s := fun s hs => by
        rw [cX, cX', ha.countFrom_eq hs]
      have e1 := countFrom_eq_succ_add_ind X.lower.1 t
      have e2 := countFrom_eq_succ_add_ind X'.lower.1 t
      have b1 : 0 ≤ ind X.lower.1 t ∧ 0 ≤ ind X'.lower.1 t := by
        simp only [ind]; split_ifs <;> omega
      have := e (t + 1) (by omega)
      constructor <;> have := e t (by omega) <;> omega
    · obtain ⟨c1, c2⟩ : countFrom a.left.1 (t + 1) ≤ countFrom a.right.1 t ∧
          countFrom a.right.1 (t + 1) ≤ countFrom a.left.1 t :=
        (Classical.not_not.1 fun hh => a.not_vanishes (Or.inl hh)) t
      rw [cX (t + 1), cX' t, cX' (t + 1), cX t, if_neg (show t ≠ d + 2 by omega),
        if_neg (show t ≠ d + 2 + 1 by omega), if_neg (show t + 1 ≠ d + 2 + 1 by omega), add_zero,
        add_zero]
      by_cases hw : X.corner = .west ∧ t + 1 = d + 2
      · obtain ⟨hw, ht1⟩ := hw
        obtain ⟨m1, m2⟩ := hwest hw
        rw [show d + 1 = t by omega] at m1 m2
        have e1 := countFrom_eq_succ_add_ind a.left.1 t
        have e2 := countFrom_eq_succ_add_ind a.right.1 t
        rw [show ind a.left.1 t = 1 from if_pos m1] at e1
        rw [show ind a.right.1 t = 1 from if_pos m2] at e2
        have e3 := ha.countFrom_eq (show 3 ≤ t + 1 by omega)
        rw [if_pos ht1, if_pos hw]
        constructor <;> omega
      · constructor <;> split_ifs with e1 e2 <;> first | omega | exact absurd ⟨e2, e1⟩ hw
  · have hle : ∀ t, i < t → t ≤ j → t = 1 ∨ t = 2 := fun t t1 t2 => by
      by_contra hh
      have := (h t t1 t2).2
      rw [(ha.2.1 t (by omega)).1] at this
      omega
    obtain rfl : j = i + 1 := by
      by_contra hne
      have w1 := (h (i + 1) (by omega) (by omega)).2
      have w2 := (h (i + 2) (by omega) (by omega)).2
      obtain rfl : i = 0 := by
        have := hle (i + 2) (by omega) (by omega)
        omega
      rcases ha.2.2 with e | e <;> simp [e] at w1 w2
    have hi2 : i ≤ 1 := by
      have := hle (i + 1) (by omega) le_rfl
      omega
    obtain ⟨hcount, hw2⟩ := h (i + 1) (by omega) le_rfl
    rw [cX, cX', if_neg (show i + 1 ≠ d + 2 by omega), if_neg (show i + 1 ≠ d + 2 + 1 by omega),
      add_zero, add_zero] at hcount
    have same : ∀ (q : Corner) (y : Finset ℕ) (t : ℕ), t ≤ 2 → (q = .west → t ≠ d + 1) →
        (t ∈ q.lowerState (d + 2) y ↔ t ∈ y) := fun q y t ht hw => by
      cases q <;> simp only [Corner.lowerState, Finset.mem_insert, Finset.mem_erase] <;> grind
    have upL : ∀ t, t ∈ a.left.1 → t ∈ X.1.2.1 := fun t => by rw [hl]; exact id
    have upR : ∀ t, t ∈ a.right.1 → t ∈ X'.1.2.1 := fun t => by rw [hr]; exact id
    by_cases hsp : X.corner = .west ∧ i + 1 = d + 1
    · obtain ⟨hw, rfl⟩ : X.corner = .west ∧ i = d := ⟨hsp.1, by omega⟩
      obtain rfl : i = 1 := by omega
      have h1l := h1 rfl hw hw2
      have hz : a.weight 1 = 0 := by
        rcases ha.2.2 with e | e
        · exact e
        · rw [e] at hw2; omega
      have h1r : 1 ∈ a.right.1 := by
        have e := abs_le.1 (a.min_le 1)
        rw [hz] at e
        have e1 := countFrom_eq_succ_add_ind a.left.1 1
        have e2 := countFrom_eq_succ_add_ind a.right.1 1
        rw [show ind a.left.1 1 = 1 from if_pos h1l] at e1
        unfold ind at e2
        split_ifs at e2 with hh
        · exact hh
        · omega
      refine hi (Finset.mem_inter.2 ⟨?_, ?_⟩)
      · exact (same X.corner _ 1 (by omega) fun _ => by omega).2 (upL 1 h1l)
      · exact (same X'.corner _ 1 (by omega) fun _ => by omega).2 (upR 1 h1r)
    · refine a.not_vanishes (Or.inr ⟨i, i + 1, hij, hjm, fun hm => hi ?_, fun hm => hj ?_,
        fun t t1 t2 => ?_⟩)
      · simp only [Finset.mem_inter] at hm ⊢
        exact ⟨(same X.corner _ i (by omega) fun _ => by omega).2 (upL i hm.1),
          (same X'.corner _ i (by omega) fun _ => by omega).2 (upR i hm.2)⟩
      · simp only [Finset.mem_inter] at hm ⊢
        exact ⟨(same X.corner _ (i + 1) (by omega) fun hw e => hsp ⟨hw, e⟩).2 (upL _ hm.1),
          (same X'.corner _ (i + 1) (by omega) fun hw e => hsp ⟨hcor ▸ hw, e⟩).2 (upR _ hm.2)⟩
      · obtain rfl : t = i + 1 := by omega
        exact ⟨hcount, hw2⟩

/-- Elements at the legs on a path are read by the crossing, which keeps its corner. -/
theorem exists_steps (hd : 1 ≤ d) :
    ∀ (as : List (PureElement m k S)) (X X' : CrossingState m k (d + 2)),
      (∀ a ∈ as, AtLegs a ∧ Free a.left.1 a.weight ∧ ¬ (0 ∈ a.left.1 ∧ 1 ∈ a.left.1)) →
      X'.corner = X.corner → Composable X.upper as X'.upper →
      (d = 1 → X.corner = .west → countFrom X.upper.1 3 + 2 = k) →
      ∃ steps : List (positiveCrossing m k S (d + 2)).Step,
        (steps.map fun s => s.1).flatten = as ∧
        (positiveCrossing m k S (d + 2)).pathCoeff X steps X' = 1 ∧
        (∀ b ∈ (positiveCrossing m k S (d + 2)).outputsOf steps, ¬ ClearLegs b)
  | [], X, X', _, hcor, hc, _ => by
    obtain rfl : X = X' := CrossingState.eq_of_corner hcor.symm hc
    exact ⟨[], rfl, if_pos rfl, by simp [outputsOf]⟩
  | a :: as, X, X', hl, hcor, ⟨e1, e2⟩, hk => by
    obtain ⟨⟨ha, hfree, h01⟩, hl'⟩ := List.forall_mem_cons.1 hl
    have two : d = 1 → X.corner = .west → ∀ v : IdemState m k,
        countFrom v.1 3 = countFrom X.upper.1 3 → ind v.1 0 + ind v.1 1 + ind v.1 2 = 2 :=
      fun h h' v hv => by
        have x0 := countFrom_eq_succ_add_ind v.1 0
        have x1 := countFrom_eq_succ_add_ind v.1 1
        have x2 := countFrom_eq_succ_add_ind v.1 2
        have := hk h h'
        simp only [zero_add, Nat.reduceAdd, countFrom_zero, v.card] at x0 x1 x2
        omega
    have hfit : X.corner.Fits (d + 2) a.right.1 := by
      cases as with
      | nil => exact hcor ▸ (show a.right = X'.upper from e2) ▸ X'.2.2
      | cons b as =>
        obtain ⟨-, -, hb01⟩ := hl' b (List.mem_cons_self ..)
        rw [show b.left = a.right from e2.1] at hb01
        have hX : X.corner.Fits (d + 2) a.left.1 := e1 ▸ X.2.2
        cases hq : X.corner <;> rw [hq] at hX <;>
          simp only [Corner.Fits, ← ha.mem_iff (show 3 ≤ d + 2 by omega),
            ← ha.mem_iff (show 3 ≤ d + 2 + 1 by omega)] at hX ⊢
        · exact hX
        · exact hX
        · refine ⟨hX.1, ?_⟩
          rcases Nat.eq_or_lt_of_le hd with rfl | h2
          · have h2' := two rfl hq a.right (by rw [← ha.countFrom_eq le_rfl, e1])
            show 2 ∈ a.right.1
            by_contra hn
            simp only [ind, hn, if_false, add_zero] at h2'
            split_ifs at h2' <;> first | omega | exact hb01 ⟨‹_›, ‹_›⟩
          · exact (ha.mem_iff (show 3 ≤ d + 2 - 1 by omega)).1 hX.2
        · exact hX
    let Z : CrossingState m k (d + 2) := ⟨(X.corner, a.right), X.2.1, hfit⟩
    obtain ⟨r, hr1, hr2, hr3⟩ := exists_steps hd as Z X' hl' hcor e2 fun h h' => by
      show countFrom a.right.1 3 + 2 = k
      rw [← ha.countFrom_eq le_rfl, e1]
      exact hk h h'
    have hnv : ¬ Vanishes m X.lower.1 Z.lower.1 a.weight :=
      not_vanishes_lower hd ha e1 rfl rfl fun h h' hw => by
        have h2 := two h h' a.left (by rw [e1])
        rcases hfree with ⟨hg, -⟩ | ⟨-, hz⟩
        · simp only [legGap, if_true] at hg
          rw [hg] at h2
          unfold ind at h2
          split_ifs at h2 with h1 <;> first | exact h1 | omega
        · omega
    have hop := op_atLegs hd (X := X) (X' := Z) ha
    rw [if_pos ⟨e1, rfl, rfl⟩] at hop
    have hP : Possible m X.lower.1 Z.lower.1 a.weight := by
      have cq : ∀ t, countFrom X.lower.1 t - countFrom Z.lower.1 t =
          countFrom a.left.1 t - countFrom a.right.1 t := fun t => by
        have c1 : countFrom X.lower.1 t = _ := countFrom_lowerState (by omega) X.2.2 t
        have c2 : countFrom Z.lower.1 t = _ := countFrom_lowerState (by omega) Z.2.2 t
        rw [c1, c2, show X.1.2 = a.left from e1.symm]
        show _ + _ - (countFrom a.right.1 t + _) = _
        rw [show Z.1.1 = X.1.1 from rfl]
        ring
      exact ⟨fun t => by rw [cq]; exact a.min_le t, fun t => by rw [cq]; exact a.parity t,
        a.support⟩
    have hJ : a.gens ⊆ S.image (Equiv.swap (d + 2) (d + 2 + 1)) ∩ Finset.Icc 1 m := fun t ht => by
      have ht2 : t ≤ 2 := by
        by_contra hlt
        exact (ha.2.1 t (by omega)).2 ht
      obtain ⟨hS, hm⟩ := Finset.mem_inter.1 (a.gens_subset ht)
      exact Finset.mem_inter.2 ⟨Finset.mem_image.2
        ⟨t, hS, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)⟩, hm⟩
    rcases ofData_cases hP hJ with ⟨hv, -⟩ | ⟨p, e, p1, p2, p3, p4⟩
    · exact absurd hv hnv
    refine ⟨([a], p, Z) :: r, by simp [hr1], ?_, ?_⟩
    · simp only [pathCoeff, hr2, mul_one, hop, e, ofOption]
      exact Finsupp.single_eq_same
    · simp only [outputsOf, List.map_cons, List.forall_mem_cons]
      refine ⟨fun hh => ha.1 ?_, hr3⟩
      simpa [ClearLegs, p3, p4] using hh

/-- What passes for elements at the legs has nothing beyond them. -/
theorem far_of_passed {as : List (PureElement m k S)} {l : List (PureElement m k T)}
    (h : List.Forall₂ Passed as l) (ha : ∀ a ∈ as, AtLegs a) :
    ∀ b ∈ l, ∀ t, 2 < t → b.weight t = 0 ∧ t ∉ b.gens := by
  induction h with
  | nil => simp
  | cons e _ ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 ha
    refine List.forall_mem_cons.2 ⟨fun t ht => ?_, ih h2⟩
    rw [e.1, e.2]
    exact h1.2.1 t ht

/-- Passed elements spell the same paths. -/
theorem spells_passed {r : Bool} {as : List (PureElement m k S)} {l : List (PureElement m k T)}
    (h : List.Forall₂ Passed as l) (v : MinimumVertex) : Spells r v l ↔ Spells r v as := by
  have hedge : ∀ {a : PureElement m k S} {b : PureElement m k T}, Passed a b →
      ∀ u, edgeOf r b u = edgeOf r a u := fun e u => by simp only [edgeOf, e.1, e.2]
  have hpath : ∀ v w, IsPath r v l w ↔ IsPath r v as w := by
    induction h with
    | nil => exact fun _ _ => Iff.rfl
    | cons e h ih =>
      intro v w
      cases h with
      | nil => simp only [IsPath, hedge e]
      | cons e' h' => simp only [IsPath, hedge e, ih]
  refine exists_congr fun w => or_congr ?_ (hpath v w)
  cases h with
  | nil => simp [IsLoop]
  | cons e h =>
    cases h with
    | nil => simp [IsLoop, e.1, e.2]
    | cons => simp [IsLoop]

/-- On elements with nothing beyond the legs a leftmost minimum puts out an idempotent, if
anything. -/
theorem firstMinimum_op_atLegs (x y : MinGen m k) {as : List (PureElement m k T)} (hne : as ≠ [])
    (h : ∀ a ∈ as, ∀ t, 2 < t → a.weight t = 0 ∧ t ∉ a.gens) :
    (firstMinimum m k T₂ T).op x as y =
      if Composable x.1 as y.1 ∧ Spells (decide (2 ∈ T)) (ofState (decide (2 ∈ T)) x.1.1) as then
        ofOption (PureElement.ofData (belowMinimum x.1 x.2) (belowMinimum y.1 y.2) (fun _ => 0) ∅)
      else 0 := by
  cases as with
  | nil => exact absurd rfl hne
  | cons a l =>
    have eW : MinimumQuotient.outWeight (a :: l) = fun _ => 0 := by
      funext t
      simp only [MinimumQuotient.outWeight]
      split_ifs
      · rfl
      · rw [List.sum_eq_zero_iff]
        intro x hx
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
        exact (h b hb _ (by omega)).1
    have eJ : outGens (a :: l) = ∅ := by
      ext j
      simp only [mem_outGens, Finset.notMem_empty, iff_false, not_and, not_exists]
      exact fun hj b hb => (h b hb _ (by omega)).2
    rw [firstMinimum_op_cons, eW, eJ]
    refine if_congr ⟨fun hh => ⟨(composable_iff l a x.1 y.1).2 ⟨hh.1.1, hh.2.1⟩, hh.2.2⟩,
      fun hh => ?_⟩ rfl rfl
    obtain ⟨h1, h2⟩ := (composable_iff l a x.1 y.1).1 hh.1
    exact ⟨⟨h1, List.pairwise_of_forall_mem_list fun b hb c _ j hj hj2 =>
      absurd hj (h b hb j hj2).2, by simp⟩, h2, hh.2⟩

end MinimumQuotient

end BorderedKnot
