/-
A diagram that falls into parts with four ends.
-/
import Mathlib.Combinatorics.Colex
import Canon.Lemmas.Diagram.Boxes
import Canon.Lemmas.Diagram.LargestPart

/-!
# Tilings of a diagram

The crossings of a diagram fall into parts, and all but one of them have four ends.  The arcs at
known parts get numbers, so that the arcs that lead out of several parts together are the digits of
one number, the code of these parts: the code of two parts together is the exclusive disjunction
of their codes, and the number of the arcs is what the code leaves modulo `127`.

## Main definitions

* `RefinedNotions.IsTiling`: the crossings fall into parts with four ends and one more part.
* `RefinedNotions.code`: the arcs that lead out of a part, as digits of a number.
* `RefinedNotions.IsKnown`: some parts and the arcs at them are known.

## Main results

* `RefinedNotions.IsNumbering.code_union`: the code of two parts together.
* `RefinedNotions.IsNumbering.code_mod`: the number of arcs.
* `RefinedNotions.IsKnown.exists_cons`: one more part becomes known.
* `RefinedNotions.IsTiling.exists_content`: a hole between known parts is filled with other parts.
-/

open Diagram

namespace RefinedNotions

/-- The number whose digits to the base `128` are `1` at the places in `I` and `0` elsewhere. -/
def spread (I : Finset ℕ) : ℕ := ∑ i ∈ I, 128 ^ i

theorem testBit_spread (I : Finset ℕ) (j : ℕ) :
    (spread I).testBit j = true ↔ ∃ i ∈ I, 7 * i = j := by
  have h : spread I = ∑ i ∈ I.map ⟨(7 * ·), fun a b h => by simpa using h⟩, 2 ^ i := by
    rw [Finset.sum_map, spread]
    exact Finset.sum_congr rfl fun i _ => by
      rw [show 128 = 2 ^ 7 by norm_num, ← pow_mul]
      rfl
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, h, Finset.toFinset_bitIndices_sum_two_pow,
    Finset.mem_map]
  rfl

/-- Places that occur twice cancel. -/
theorem spread_xor_spread (I J : Finset ℕ) : spread I ^^^ spread J = spread (symmDiff I J) := by
  have key (I : Finset ℕ) (i : ℕ) : (spread I).testBit (7 * i) = decide (i ∈ I) := by
    rw [Bool.eq_iff_iff, testBit_spread, decide_eq_true_iff]
    exact ⟨fun ⟨k, hk, h⟩ => Nat.mul_left_cancel (by norm_num) h ▸ hk, fun h => ⟨i, h, rfl⟩⟩
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_xor]
  by_cases hj : ∃ i, 7 * i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [key, key, key]
    by_cases hI : i ∈ I <;> by_cases hJ : i ∈ J <;> simp [Finset.mem_symmDiff, hI, hJ]
  · have h (I : Finset ℕ) : (spread I).testBit j = false := by
      rw [Bool.eq_false_iff, ne_eq, testBit_spread]
      exact fun ⟨i, _, hi⟩ => hj ⟨i, hi⟩
    rw [h, h, h]
    rfl

/-- The number of places is what is left modulo `127`. -/
theorem spread_mod (I : Finset ℕ) : spread I % 127 = I.card % 127 := by
  rw [spread, Finset.sum_nat_mod, Finset.sum_congr rfl fun i _ => show 128 ^ i % 127 = 1 by
    rw [Nat.pow_mod, show 128 % 127 = 1 from rfl, one_pow]; rfl, Finset.sum_const, smul_eq_mul,
      mul_one]

variable {D : PD} {w : D.Dart → ℕ} {K : Set D.Dart} {Y Z : Set D.Crossing} {l : List D.Dart}

/-- The darts at which arcs lead out of a part of a diagram. -/
def outer (D : PD) (Y : Set D.Crossing) : Set D.Dart := {d | d.1 ∈ Y ∧ (D.edge d).1 ∉ Y}

/-- The two darts of an arc have the same number, and different arcs with darts in `K` have
different numbers. -/
structure IsNumbering (D : PD) (w : D.Dart → ℕ) (K : Set D.Dart) : Prop where
  /-- The number belongs to the arc. -/
  edge : ∀ d, w (D.edge d) = w d
  /-- Different arcs have different numbers. -/
  eq_or_eq : ∀ d ∈ K, ∀ e ∈ K, w e = w d → e = d ∨ e = D.edge d

/-- The numbers of the arcs that lead out of a part, as digits of a number. -/
noncomputable def code (D : PD) (w : D.Dart → ℕ) (Y : Set D.Crossing) : ℕ :=
  spread (Set.toFinite (w '' outer D Y)).toFinset

/-- The code of two parts together. -/
theorem IsNumbering.code_union (h : IsNumbering D w K) (hY : outer D Y ⊆ K) (hZ : outer D Z ⊆ K)
    (hYZ : Disjoint Y Z) : code D w (Y ∪ Z) = code D w Y ^^^ code D w Z := by
  rw [code, code, code, spread_xor_spread]
  congr 1
  ext i
  simp only [Finset.mem_symmDiff, Set.Finite.mem_toFinset, Set.mem_image]
  have hne : ∀ {c}, c ∈ Y → c ∉ Z := fun hc => Set.disjoint_left.1 hYZ hc
  constructor
  · rintro ⟨d, ⟨hd | hd, hd'⟩, rfl⟩
    · refine Or.inl ⟨⟨d, ⟨hd, fun h1 => hd' (Or.inl h1)⟩, rfl⟩, ?_⟩
      rintro ⟨e, he, hed⟩
      rcases h.eq_or_eq d (hY ⟨hd, fun h1 => hd' (Or.inl h1)⟩) e (hZ he) hed with rfl | rfl
      · exact hne hd he.1
      · exact hd' (Or.inr he.1)
    · refine Or.inr ⟨⟨d, ⟨hd, fun h1 => hd' (Or.inr h1)⟩, rfl⟩, ?_⟩
      rintro ⟨e, he, hed⟩
      rcases h.eq_or_eq d (hZ ⟨hd, fun h1 => hd' (Or.inr h1)⟩) e (hY he) hed with rfl | rfl
      · exact hne he.1 hd
      · exact hd' (Or.inl he.1)
  · rintro (⟨⟨d, hd, rfl⟩, h1⟩ | ⟨⟨d, hd, rfl⟩, h1⟩)
    · refine ⟨d, ⟨Or.inl hd.1, fun h2 => h2.elim hd.2 fun h2 => h1 ⟨D.edge d, ⟨h2, ?_⟩, h.edge d⟩⟩,
        rfl⟩
      rw [D.edge_edge]
      exact hne hd.1
    · refine ⟨d, ⟨Or.inr hd.1, fun h2 => h2.elim (fun h2 =>
        h1 ⟨D.edge d, ⟨h2, ?_⟩, h.edge d⟩) hd.2⟩, rfl⟩
      rw [D.edge_edge]
      exact fun h3 => hne h3 hd.1

/-- Different darts at which arcs lead out of a part have different numbers. -/
theorem IsNumbering.injOn (h : IsNumbering D w K) (hY : outer D Y ⊆ K) : Set.InjOn w (outer D Y) :=
  fun d hd e he hde => (h.eq_or_eq e (hY he) d (hY hd) hde).resolve_right fun h1 =>
    he.2 (h1 ▸ hd.1)

/-- The number of arcs that lead out of a part. -/
theorem IsNumbering.code_mod (h : IsNumbering D w K) (hY : outer D Y ⊆ K) :
    code D w Y % 127 = D.numOut Y % 127 := by
  rw [code, spread_mod, ← Set.ncard_eq_toFinset_card _ _, (h.injOn hY).ncard_image]
  rfl

/-- The digits of the numbers of darts. -/
def weights (w : D.Dart → ℕ) (l : List D.Dart) : List ℕ := l.map fun d => 128 ^ w d

/-- The code of a part whose outer darts are listed. -/
theorem IsNumbering.code_eq_sum (h : IsNumbering D w K) (hY : outer D Y ⊆ K) (hl : l.Nodup)
    (hl' : ∀ d, d ∈ l ↔ d ∈ outer D Y) : code D w Y = (weights w l).sum := by
  classical
  have h1 : (Set.toFinite (w '' outer D Y)).toFinset = (l.map w).toFinset := by
    ext i
    simp [← hl']
  have h2 : (l.map w).Nodup := (List.nodup_map_iff_inj_on hl).2 fun d hd e he =>
    h.injOn hY ((hl' d).1 hd) ((hl' e).1 he)
  rw [code, spread, h1, List.sum_toFinset _ h2, List.map_map]
  rfl

/-- The crossings of a diagram fall into parts with the numbers `0`, …, `M`.  All of them but the
first one are connected and have four ends. -/
structure IsTiling (D : PD) (t : D.Crossing → ℕ) (M : ℕ) : Prop where
  /-- The numbers are at most `M`. -/
  le (c : D.Crossing) : t c ≤ M
  /-- The parts are connected. -/
  preconnected {i : ℕ} : 0 < i → i ≤ M →
    ((SimpleGraph.fromRel D.Adj).induce (t ⁻¹' {i})).Preconnected
  /-- The parts have four ends. -/
  exists_isRim {i : ℕ} : 0 < i → i ≤ M → ∃ l, D.IsRim (t ⁻¹' {i}) l ∧ l.length = 4

variable {t : D.Crossing → ℕ} {M i : ℕ} {N : Set ℕ} {u s : List D.Dart} {x y : D.Dart}
  {V : List (ℕ × List D.Dart)} {L : List (List D.Dart)}

/-- Four arcs lead out of each part, and so at most four times as many out of several ones. -/
theorem IsTiling.numOut_le (h : IsTiling D t M) {J : Finset ℕ} (hJ : 0 ∉ J) :
    D.numOut (t ⁻¹' J) ≤ 4 * J.card := by
  induction J using Finset.induction_on with
  | empty => simp [PD.numOut]
  | insert i J hi ih =>
    rw [Finset.mem_insert, not_or] at hJ
    have h1 := D.numOut_union_add_numOut_inter_le (t ⁻¹' {i}) (t ⁻¹' J)
    have h2 : D.numOut (t ⁻¹' {i}) ≤ 4 := by
      rcases le_or_gt i M with hM | hM
      · obtain ⟨l, hl, hl'⟩ := h.exists_isRim (Nat.pos_of_ne_zero (Ne.symm hJ.1)) hM
        rw [← hl.length_eq, hl']
      · have h3 : t ⁻¹' {i} = ∅ := Set.eq_empty_of_forall_notMem fun c hc =>
          (h.le c).not_gt (hM.trans_eq hc.symm)
        simp [h3, PD.numOut]
    have h3 := ih hJ.2
    rw [Finset.coe_insert, ← Set.singleton_union, Set.preimage_union,
      Finset.card_insert_of_notMem hi]
    omega

/-- The darts of the arcs between different parts, one of which has a number in `N`. -/
def seen (D : PD) (t : D.Crossing → ℕ) (N : Set ℕ) : Set D.Dart :=
  {d | t d.1 ≠ t (D.edge d).1 ∧ (t d.1 ∈ N ∨ t (D.edge d).1 ∈ N)}

/-- The numbers of the part `0` and of the parts in a list. -/
def numbers (V : List (ℕ × List D.Dart)) : Set ℕ := {i | i ∈ 0 :: V.map Prod.fst}

theorem numbers_cons (v : ℕ × List D.Dart) (V : List (ℕ × List D.Dart)) :
    numbers (v :: V) = insert v.1 (numbers V) := by
  ext i
  simp only [numbers, List.map_cons, List.mem_cons, Set.mem_ofPred_eq, Set.mem_insert_iff]
  tauto

/-- The parts in the list `V` are known, with their rims.  The arcs at them and at the part `0` have
numbers. -/
structure IsKnown (D : PD) (t : D.Crossing → ℕ) (u : List D.Dart) (w : D.Dart → ℕ)
    (V : List (ℕ × List D.Dart)) : Prop where
  /-- The parts are different. -/
  nodup : (0 :: V.map Prod.fst).Nodup
  /-- The parts have four ends. -/
  isRim : ∀ v ∈ V, D.IsRim (t ⁻¹' {v.1}) v.2 ∧ v.2.length = 4
  /-- The arcs at known parts have different numbers. -/
  isNumbering : IsNumbering D w (seen D t (numbers V))
  /-- Each new part needs three numbers at most. -/
  lt : ∀ d ∈ seen D t (numbers V), w d < u.length + 3 * V.length
  /-- The arcs at the part `0` have the first numbers. -/
  map_eq : u.map w = List.range u.length

/-- **One more part becomes known.**  The arcs that lead from it to parts that are not known get the
next numbers. -/
theorem IsKnown.exists_cons (h : IsKnown D t u w V) (hu : D.IsRim (t ⁻¹' {0}) u)
    (hi : i ∉ numbers V) (hl : D.IsRim (t ⁻¹' {i}) (y :: s.reverse)) (hs : s.length = 3)
    (hy : t (D.edge y).1 ∈ numbers V) :
    ∃ w', (∀ d ∈ seen D t (numbers V), w' d = w d) ∧
      IsKnown D t u w' ((i, s.reverse ++ [y]) :: V) ∧
        ∀ j (hj : j < s.length), t (D.edge s[j]).1 ∉ numbers V →
          w' s[j] = u.length + 3 * V.length + j := by
  classical
  set N := numbers V
  set q := u.length + 3 * V.length
  have hnd : s.Nodup := List.nodup_reverse.1 (List.nodup_cons.1 hl.nodup).2
  -- the arcs that get numbers
  set F : Set D.Dart := {d | d ∈ s ∧ t (D.edge d).1 ∉ N}
  have hF : ∀ {d}, d ∈ F → t d.1 = i ∧ t (D.edge d).1 ≠ i := fun hd =>
    (hl.mem_iff _).1 (List.mem_cons_of_mem _ (List.mem_reverse.2 hd.1))
  have hFF : ∀ {d}, D.edge d ∈ F → d ∉ F := fun hd hd' => (hF hd').2 (hF hd).1
  have hFN : ∀ {d}, d ∈ F ∨ D.edge d ∈ F → d ∉ seen D t N := by
    rintro d (hd | hd) ⟨-, h1 | h1⟩
    · exact hi ((hF hd).1 ▸ h1)
    · exact hd.2 h1
    · exact hd.2 (by rwa [D.edge_edge])
    · exact hi ((hF hd).1 ▸ h1)
  set w' : D.Dart → ℕ := fun d => if d ∈ F then q + s.idxOf d else
    if D.edge d ∈ F then q + s.idxOf (D.edge d) else w d
  have h1 : ∀ {d}, d ∈ F → w' d = q + s.idxOf d := fun hd => if_pos hd
  have h2 : ∀ {d}, D.edge d ∈ F → w' d = q + s.idxOf (D.edge d) := fun hd =>
    (if_neg (hFF hd)).trans (if_pos hd)
  have h3 : ∀ {d}, d ∈ seen D t N → w' d = w d := fun hd =>
    (if_neg fun h => hFN (Or.inl h) hd).trans (if_neg fun h => hFN (Or.inr h) hd)
  have hedge : ∀ d, w' (D.edge d) = w' d := by
    intro d
    by_cases h4 : d ∈ F
    · rw [h1 h4, h2 (by rwa [D.edge_edge]), D.edge_edge]
    by_cases h5 : D.edge d ∈ F
    · rw [h1 h5, h2 h5]
    · simp [w', h4, h5, D.edge_edge, h.isNumbering.edge]
  have hseen : ∀ d ∈ seen D t (insert i N), d ∈ F ∨ D.edge d ∈ F ∨ d ∈ seen D t N := by
    have key : ∀ d, t d.1 = i → t (D.edge d).1 ≠ i → d ∈ F ∨ t (D.edge d).1 ∈ N := by
      intro d h4 h5
      by_cases h6 : t (D.edge d).1 ∈ N
      · exact Or.inr h6
      refine Or.inl ⟨?_, h6⟩
      have h7 := (List.mem_cons.1 ((hl.mem_iff d).2 ⟨h4, h5⟩)).resolve_left fun h7 => h6 (h7 ▸ hy)
      exact List.mem_reverse.1 h7
    rintro d ⟨h4, (h5 | h5) | (h5 | h5)⟩
    · rcases key d h5 fun h6 => h4 (h5.trans h6.symm) with h6 | h6
      · exact Or.inl h6
      · exact Or.inr (Or.inr ⟨h4, Or.inr h6⟩)
    · exact Or.inr (Or.inr ⟨h4, Or.inl h5⟩)
    · rcases key (D.edge d) h5 fun h6 => h4 (by rw [D.edge_edge] at h6; exact h6.trans h5.symm)
        with h6 | h6
      · exact Or.inr (Or.inl h6)
      · exact Or.inr (Or.inr ⟨h4, Or.inl (by rwa [D.edge_edge] at h6)⟩)
    · exact Or.inr (Or.inr ⟨h4, Or.inr h5⟩)
  have hlt : ∀ {d}, d ∈ F ∨ d ∈ seen D t N → w' d < q + 3 ∧ (w' d < q → d ∈ seen D t N) := by
    rintro d (hd | hd)
    · have h4 := List.idxOf_lt_length_iff.2 hd.1
      rw [h1 hd]
      exact ⟨by omega, fun h5 => by omega⟩
    · rw [h3 hd]
      exact ⟨(h.lt d hd).trans_le (Nat.le_add_right _ _), fun _ => hd⟩
  have key : ∀ {d e}, d ∈ F ∨ d ∈ seen D t N → e ∈ F ∨ e ∈ seen D t N → w' e = w' d →
      e = d ∨ e = D.edge d := by
    intro d e hd he hde
    by_cases h4 : w' d < q
    · have h5 := (hlt hd).2 h4
      have h6 := (hlt he).2 (hde ▸ h4)
      rw [h3 h5, h3 h6] at hde
      exact h.isNumbering.eq_or_eq d h5 e h6 hde
    · have h5 : d ∈ F := hd.resolve_right fun h5 => h4 (h3 h5 ▸ h.lt d h5)
      have h6 : e ∈ F := he.resolve_right fun h6 => h4 (hde ▸ h3 h6 ▸ h.lt e h6)
      rw [h1 h5, h1 h6] at hde
      exact Or.inl ((List.idxOf_inj h6.1).1 (Nat.add_left_cancel hde))
  have hor : ∀ d ∈ seen D t (insert i N), (d ∈ F ∨ d ∈ seen D t N) ∨ D.edge d ∈ F := fun d hd => by
    have := hseen d hd
    tauto
  have hV : numbers ((i, s.reverse ++ [y]) :: V) = insert i N := numbers_cons _ _
  refine ⟨w', fun d hd => h3 hd, ⟨?_, ?_, ⟨hedge, ?_⟩, ?_, ?_⟩, fun j hj hj' => ?_⟩
  · exact (List.Perm.swap _ _ _).nodup_iff.1 (List.nodup_cons.2 ⟨hi, h.nodup⟩)
  · intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ⟨hl.of_isRotated (List.isRotated_append (l := [y])), by simp [hs]⟩
    · exact h.isRim v hv
  · rw [hV]
    intro d hd e he hde
    rcases hor d hd with h4 | h4 <;> rcases hor e he with h5 | h5
    · exact key h4 h5 hde
    · rcases key h4 (Or.inl h5) ((hedge e).trans hde) with h6 | h6
      · exact Or.inr (by rw [← h6, D.edge_edge])
      · exact Or.inl (by rw [← D.edge_edge e, h6, D.edge_edge])
    · rcases key (Or.inl h4) h5 (hde.trans (hedge d).symm) with h6 | h6
      · exact Or.inr h6
      · exact Or.inl (by rw [h6, D.edge_edge])
    · rcases key (Or.inl h4) (Or.inl h5) ((hedge e).trans (hde.trans (hedge d).symm)) with h6 | h6
      · exact Or.inl (by rw [← D.edge_edge e, h6, D.edge_edge])
      · exact Or.inr (by rw [← D.edge_edge e, h6, D.edge_edge])
  · rw [hV]
    intro d hd
    rw [List.length_cons, Nat.mul_succ, ← Nat.add_assoc]
    rcases hor d hd with h4 | h4
    · exact (hlt h4).1
    · exact hedge d ▸ (hlt (Or.inl h4)).1
  · rw [← h.map_eq]
    refine List.map_congr_left fun d hd => h3 ?_
    have h4 := (hu.mem_iff d).1 hd
    have h5 : t d.1 = 0 := h4.1
    exact ⟨fun h6 => h4.2 (h6.symm.trans h5), Or.inl (by rw [h5]; exact .head _)⟩
  · rw [h1 ⟨List.getElem_mem hj, hj'⟩, hnd.idxOf_getElem]

/-- **A hole between known parts is filled with other parts.** -/
theorem IsTiling.exists_content (h : IsTiling D t M) (hD : D.numPieces ≤ 1) (h0 : 0 ∈ N)
    (hX : (t ⁻¹' N).Nonempty) (hL : HasHoles D (t ⁻¹' N) (l :: L))
    (hl : ∀ d ∈ l, t (D.edge d).1 ∉ N) :
    ∃ J : Finset ℕ, (∀ j ∈ J, j ∉ N ∧ j ≤ M) ∧ HasHoles D (t ⁻¹' (N ∪ J)) L ∧
      (∀ d, d ∈ outer D (t ⁻¹' J) ↔ D.edge d ∈ l) ∧ l.length ≤ 4 * J.card := by
  classical
  obtain ⟨C, hC, hC1, hC2, hC3⟩ := hL.fill hD hX
  have hlN : ∀ d ∈ l, t d.1 ∈ N := fun d hd =>
    hL.fst_mem d (List.mem_flatten_of_mem List.mem_cons_self hd)
  have hCN : ∀ c ∈ C, t c ∉ N := fun c hc hc' => Set.disjoint_left.1 hC hc' hc
  have hCt : ∀ c ∈ C, ∀ b, t b = t c → b ∈ C := by
    intro c hc b hb
    have h1 : 0 < t c := Nat.pos_of_ne_zero fun h1 => hCN c hc (h1 ▸ h0)
    have h2 := SimpleGraph.preconnected_iff_closed.1 (h.preconnected h1 (h.le c))
      {a | a ∈ C ∧ t a = t c} (fun a ha => ha.2) ⟨c, hc, rfl⟩ ?_
    · exact (h2.ge hb).1
    · rintro a ⟨ha, ha'⟩ b hb hab
      obtain ⟨j, rfl⟩ : D.Adj a b := by
        rcases ((SimpleGraph.fromRel_adj _ _ _).1 hab).2 with h | h
        · exact h
        · exact D.adj_symm h
      refine ⟨by_contra fun h3 => hCN c hc ?_, hb⟩
      have h4 := hlN _ (hC2 (a, j) ha h3)
      rwa [show t (D.edge (a, j)).1 = t c from hb] at h4
  set J : Finset ℕ := (Finset.range (M + 1)).filter fun j => ∃ c ∈ C, t c = j
  have hJ : ∀ c, t c ∈ J ↔ c ∈ C := fun c => by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun ⟨_, b, hb, hb'⟩ => hCt b hb c hb'.symm, fun hc => ⟨Nat.lt_succ_of_le (h.le c), c, hc,
      rfl⟩⟩
  have hJC : t ⁻¹' J = C := Set.ext hJ
  have hJN : ∀ j ∈ J, j ∉ N ∧ j ≤ M := fun j hj => by
    obtain ⟨h1, c, hc, rfl⟩ := Finset.mem_filter.1 hj
    exact ⟨hCN c hc, h.le c⟩
  have hout : ∀ d, d ∈ outer D (t ⁻¹' J) ↔ D.edge d ∈ l := fun d => by
    rw [hJC]
    refine ⟨fun hd => hC2 d hd.1 hd.2, fun hd => ?_⟩
    have h2 : (D.edge d).1 ∉ C := fun h2 => hCN _ h2 (hlN _ hd)
    refine ⟨by_contra fun h3 => hl _ hd ?_, h2⟩
    exact hlN _ (hC3 (D.edge d) hd (by rwa [D.edge_edge]))
  refine ⟨J, hJN, by rwa [Set.preimage_union, hJC], hout, ?_⟩
  have h1 : l.Nodup := hL.nodup.sublist (List.sublist_append_left _ _)
  have h2 : outer D (t ⁻¹' J) = D.edge '' (l.toFinset : Set D.Dart) := Set.ext fun d => by
    rw [hout]
    exact ⟨fun h => ⟨_, by simpa using h, D.edge_edge d⟩, fun ⟨e, he, hd⟩ => by
      rw [← hd, D.edge_edge]
      simpa using he⟩
  have h3 : Function.Injective D.edge := fun a b h => by rw [← D.edge_edge a, h, D.edge_edge]
  have h4 := h.numOut_le (J := J) fun h0' => (hJN 0 h0').1 h0
  change (outer D _).ncard ≤ _ at h4
  rwa [h2, Set.ncard_image_of_injective _ h3, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup h1] at h4

end RefinedNotions
