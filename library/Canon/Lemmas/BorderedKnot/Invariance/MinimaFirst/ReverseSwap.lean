/-
The moves back across the cup of a minimum.
-/
import Canon.Lemmas.BorderedKnot.Invariance.MinimaFirst.Weights

/-!
# The moves back across the cup of a minimum

A minimum at `c` puts out the idempotent on the two moves that take an occupied interval `c - 1`
across the cup, when no interval further to the left is occupied.  For the leftmost minimum this
is a path of the graph.  Behind a minimum at `p` the two crossings turn the moves into a move
back, a variable and a move forward, and the structure equation makes the value of the minimum on
these the product of the two swaps at `p`.  No zigzag through the cancelled pairs has weight zero.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.HasReverseSwap`: the operation on the two moves.

## Main results

* `BorderedKnot.minimum_reverseSwap`: a minimum has it.
-/

namespace BorderedKnot

open SliceState SliceAlgebra DAOperations

attribute [local instance] Classical.propDecidable

variable {m k : ℕ} {S : Finset ℕ}

/-- The operation of a minimum on the two moves that take the leftmost occupied interval, just
left of the cup, to its other side. -/
def HasReverseSwap {S₂ : Finset ℕ} (c : ℕ) (M : DAOperations (m - 2) (k - 1) S₂ m k S) : Prop :=
  ∀ x y, c - 1 ∈ (M.right x).1 → c ∉ (M.right x).1 → c + 1 ∉ (M.right x).1 →
    (∀ t, t + 1 < c → t ∉ (M.right x).1) →
    (M.right y).1 = insert (c + 1) ((M.right x).1.erase (c - 1)) →
    ∀ e₁ e₂ : PureElement m k S, IsMove c e₁ → IsMove (c + 1) e₂ →
      e₁.left = M.right x → e₁.right.1 = insert c ((M.right x).1.erase (c - 1)) →
      e₁.right = e₂.left → e₂.right = M.right y →
        coeff (M.op x [e₁, e₂] y) (PureElement.idem (M.left x)) = 1

/-- The product of two elements that jump over an interval is zero. -/
theorem mul_eq_none_of_jump {a b : PureElement m k S} {r : ℕ} (hr : 1 ≤ r)
    (h : (r + 1 ∈ a.left.1 ∧ r - 1 ∉ a.left.1 ∧
        b.right.1 = insert (r - 1) (a.left.1.erase (r + 1))) ∨
      (r - 1 ∈ a.left.1 ∧ r + 1 ∉ a.left.1 ∧
        b.right.1 = insert (r + 1) (a.left.1.erase (r - 1))))
    (hmid : r ∉ a.left.1) : PureElement.mul a b = none := by
  unfold PureElement.mul
  split_ifs
  swap
  · rfl
  rw [PureElement.ofData, dif_neg]
  intro ha
  refine ha.2.2.2.2 (Or.inl fun hc => ?_)
  have hi : ind a.left.1 r = 0 := if_neg hmid
  have e := countFrom_eq_succ_add_ind a.left.1 r
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have := (hc r).1
    have e' := countFrom_move h1 h2 r
    rw [← h3, if_pos (by omega), if_neg (by omega)] at e'
    omega
  · have := (hc r).2
    have e' := countFrom_move h1 h2 (r + 1)
    rw [← h3, if_neg (by omega), if_pos le_rfl] at e'
    omega

/-- A variable at a point with an occupied interval next to it. -/
theorem exists_variable (z : IdemState m k) {t : ℕ} (ht : t ∈ Finset.Icc 1 m)
    (h : t - 1 ∈ z.1 ∨ t ∈ z.1) :
    ∃ u : PureElement m k S, u.left = z ∧ u.right = z ∧ u.gens = ∅ ∧
      ∀ s, u.weight s = if s = t then 2 else 0 := by
  rw [Finset.mem_Icc] at ht
  refine ⟨⟨z, z, fun s => if s = t then 2 else 0, ∅,
    fun s => by simp only [sub_self, abs_zero]; exact_mod_cast Nat.zero_le _, fun s => ?_,
    fun s hs => if_neg (by omega), Finset.empty_subset _, ?_⟩, rfl, rfl, rfl, fun _ => rfl⟩
  · split <;> simp [even_two]
  · rintro (hc | ⟨i, j, hij, -, hi, hj, hrun⟩)
    · exact hc (Close.refl _)
    · have h1 : i + 1 = t := by
        by_contra hne
        have := (hrun (i + 1) (by omega) hij).2
        simp [hne] at this
      have h2 : j = t := by
        by_contra hne
        have := (hrun j hij le_rfl).2
        simp [hne] at this
      subst h1 h2
      rcases h with h | h
      · exact hi (Finset.mem_inter.2 ⟨by simpa using h, by simpa using h⟩)
      · exact hj (Finset.mem_inter.2 ⟨h, h⟩)

/-- A term of a flat minimum on inputs with weight at the two legs only is an idempotent. -/
theorem eq_idem_of_flat {S₂ : Finset ℕ} {c : ℕ} {M : DAOperations (m - 2) (k - 1) S₂ m k S}
    (hM : M.IsDABimodule) (hflat : IsFlatMinimum c M) {x y : M.Gen}
    {as : List (PureElement m k S)}
    (hw : ∀ t, t ≠ c → t ≠ c + 1 → inputWeight as t = 0)
    {b : PureElement (m - 2) (k - 1) S₂} (hb : coeff (M.op x as y) b ≠ 0) :
    b = PureElement.idem (M.left x) := by
  rw [← (hM.outgoing x as y b hb).1]
  refine eq_idem_of_weight fun t ht => ?_
  rw [(hflat x as y b hb).2 t ht]
  exact hw _ (by simp only [shiftUp]; split_ifs <;> omega)
    (by simp only [shiftUp]; split_ifs <;> omega)

/-- An operation that takes the value of the swap. -/
theorem op_eq_idem_of_flat {S₂ : Finset ℕ} {c : ℕ} {M : DAOperations (m - 2) (k - 1) S₂ m k S}
    (hM : M.IsDABimodule) (hflat : IsFlatMinimum c M) {x y : M.Gen}
    {as : List (PureElement m k S)}
    (hw : ∀ t, t ≠ c → t ≠ c + 1 → inputWeight as t = 0)
    (h : coeff (M.op x as y) (PureElement.idem (M.left x)) = 1) :
    M.op x as y = basisElem (PureElement.idem (M.left x)) := by
  refine Finsupp.ext fun b => ?_
  by_cases hb : b = PureElement.idem (M.left x)
  · subst hb
    exact h.trans Finsupp.single_eq_same.symm
  · exact (by_contra fun hne => hb (eq_idem_of_flat hM hflat hw hne) :
      coeff (M.op x as y) b = 0).trans (Finsupp.single_eq_of_ne hb).symm

/-- A minimum with the swap and the moves back takes a move back, a variable and a move forward
to the idempotent. -/
theorem op_back_turn_forward {S₂ : Finset ℕ} {p : ℕ}
    {M : DAOperations (m - 2) (k - 1) S₂ m k S} (hp : 1 ≤ p) (hM : M.IsDABimodule)
    (hflat : IsFlatMinimum p M) (hswap : HasSwap p M) (hrev : HasReverseSwap p M)
    (hgr : ∀ v, M.maslov v = 0) (hone : p ∈ S ↔ p + 1 ∉ S) (hm : p + 1 ≤ m)
    (hgen : ∀ s : IdemState m k, IsPreferred m p s.1 → ∃ w, M.right w = s)
    (huniq : ∀ v w, M.right v = M.right w → v = w) (z : M.Gen)
    (hz : p + 1 ∈ (M.right z).1) (hz' : p ∉ (M.right z).1)
    (hlow : ∀ t, t < p → t ∉ (M.right z).1) {a u b : PureElement m k S}
    (ha : IsMove (p + 1) a) (hb : IsMove (p + 1) b) (hal : a.left = M.right z)
    (har : a.right.1 = insert p ((M.right z).1.erase (p + 1))) (hul : u.left = a.right)
    (hur : u.right = a.right) (hug : u.gens = ∅) (huw : ∀ s, u.weight s = if s = p then 2 else 0)
    (hbl : b.left = a.right) (hbr : b.right = M.right z) :
    M.op z [a, u, b] z = basisElem (PureElement.idem (M.left z)) := by
  -- the state in the middle
  have hpm : p - 1 ∉ (M.right z).1 := hlow _ (by omega)
  let s : Finset ℕ := insert (p - 1) ((M.right z).1.erase (p + 1))
  have hs : s ∈ (Finset.range (m + 1)).powersetCard k := Finset.mem_powersetCard.2
    ⟨fun t ht => Finset.mem_range.2 (by
      rcases Finset.mem_insert.1 ht with rfl | ht
      · omega
      · exact Nat.lt_succ_of_le ((M.right z).le t (Finset.mem_of_mem_erase ht))),
    by rw [Finset.card_insert_of_notMem (fun h => hpm (Finset.mem_of_mem_erase h)),
      Finset.card_erase_add_one hz, (M.right z).card]⟩
  obtain ⟨w, hw⟩ := hgen ⟨s, hs⟩ ⟨⟨hp, hm⟩, by simp [s, hz']; omega, Or.inl (by simp [s])⟩
  have hws : (M.right w).1 = s := congrArg Subtype.val hw
  obtain ⟨e, hel, her, he⟩ := exists_move (S := S) (x := a.right) (y := M.right w) (a := p - 1)
    (b := p) (t := p) (by rw [har]; simp) (by rw [har]; simp [hpm]; omega)
    (by rw [hws, har]; ext t; simp [s]; grind) (Or.inr ⟨rfl, by omega⟩)
    (Finset.mem_Icc.2 ⟨hp, by omega⟩)
  obtain ⟨e', he'l, he'r, he'⟩ := exists_move (S := S) (x := M.right w) (y := a.right) (a := p)
    (b := p - 1) (t := p) (by rw [hws]; simp [s]) (by rw [hws]; simp [s, hz']; omega)
    (by rw [hws, har]; ext t; simp [s]; grind) (Or.inl ⟨rfl, by omega⟩)
    (Finset.mem_Icc.2 ⟨hp, by omega⟩)
  -- the four inputs
  have hae : PureElement.mul a e = none := mul_eq_none_of_jump hp
    (Or.inl ⟨by rw [hal]; exact hz, by rw [hal]; exact hpm, by rw [her, hal, hws]⟩)
    (by rw [hal]; exact hz')
  have he'b : PureElement.mul e' b = none := mul_eq_none_of_jump hp
    (Or.inr ⟨by rw [he'l, hws]; simp [s], by rw [he'l, hws]; simp [s]; omega,
      by rw [hbr, he'l, hws]; ext t; simp [s]; grind⟩)
    (by rw [he'l, hws]; simp [s, hz']; omega)
  have hee' : PureElement.mul e e' = some u := by
    rw [PureElement.mul, if_pos ⟨her.trans he'l.symm, by simp [he.2, he'.2]⟩]
    refine Eq.trans ?_ (PureElement.ofData_self u)
    rw [hel, he'r, hul, hur, hug, he.2, he'.2, Finset.empty_union]
    congr 1
    funext t
    rw [he.1, he'.1, huw]
    split_ifs <;> rfl
  have hwa := ha.totalWeight
  have hwb := hb.totalWeight
  have hwe := he.totalWeight
  have hwe' := he'.totalWeight
  have hmas : ∀ {v : PureElement m k S} {t : ℕ}, IsMove t v → t ≤ m → 1 ≤ t →
      v.maslov = -(if t ∈ S then 1 else 0) := fun {v t} hv htm ht => by
    simp only [PureElement.maslov, hv.2, hv.totalWeight, Finset.card_empty, Nat.cast_zero,
      Nat.cast_ite, Nat.cast_one, Finset.sum_ite_eq', Finset.mem_inter, Finset.mem_Icc, ht, htm,
      and_true]
    ring
  have hzero : ∀ (x y : M.Gen) (as : List (PureElement m k S)),
      inputWeight as p ≠ inputWeight as (p + 1) → M.op x as y = 0 := fun x y as h =>
    by_contra fun hne => by
      obtain ⟨v, hv⟩ := exists_coeff_ne_zero hne
      exact h (hflat x as y v hv).1
  have hfour : M.op z [a, e, e', b] z = 0 := by_contra fun hne => by
    obtain ⟨v, hv⟩ := exists_coeff_ne_zero hne
    have h1 := hM.maslov_op z _ z v hv
    rw [hgr] at h1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
      List.length_nil, hmas ha hm (by omega), hmas he (by omega) hp, hmas he' (by omega) hp,
      hmas hb hm (by omega)] at h1
    have h2 := v.upward_cost.1
    by_cases hS : p ∈ S <;> simp_all
  have hnil : ∀ x y, M.op x [] y = 0 := fun x y => by_contra fun hne => by
    obtain ⟨v, hv⟩ := exists_coeff_ne_zero hne
    have h1 := hM.maslov_op x [] y v hv
    have := eq_idem_of_flat hM hflat (fun t _ _ => by simp [inputWeight]) hv
    subst this
    simp [hgr, (PureElement.idem_gradings (M.left x)).1] at h1
  have hrel := hM.structure_eq z [a, e, e', b] z
  simp only [relation, hfour, map_zero, zero_add, List.length_cons, List.length_nil] at hrel
  rw [Finset.sum_eq_zero (fun j _ => ?_), zero_add, Fin.sum_univ_three,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at hrel
  swap
  · fin_cases j <;> simp [differential_basisElem, ha.2, hb.2, he.2, he'.2]
  simp only [mul_def, mulHom_basisElem] at hrel
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_zero, Fin.val_one,
    Fin.val_two, hae, he'b, hee', ofOption, map_zero, extend_basisElem, zero_add, add_zero,
    List.take, List.drop, List.nil_append, List.cons_append] at hrel
  simp only [← mul_def, hnil, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add,
    hzero _ _ [a] (by simp [inputWeight, hwa]), hzero _ _ [b] (by simp [inputWeight, hwb])]
    at hrel
  rw [Finset.sum_eq_single w (fun v _ hne => ?_) (by simp)] at hrel
  swap
  · by_cases hv : M.op z [a, e] v = 0
    · rw [hv, zero_mul]
    · have hc := (hM.incoming z [a, e] v hv).2.2
      exact absurd (huniq v w (hc.symm.trans her)) hne
  have h1 : M.op z [a, e] w = basisElem (PureElement.idem (M.left z)) :=
    op_eq_idem_of_flat hM hflat
      (fun t h h' => by simp [inputWeight, hwa, hwe, h, h'])
      (hswap z w hz hpm hws a e ha he hal har hel.symm her)
  have h2 : M.op w [e', b] z = basisElem (PureElement.idem (M.left w)) :=
    op_eq_idem_of_flat hM hflat
      (fun t h h' => by simp [inputWeight, hwb, hwe', h, h'])
      (hrev w z (by rw [hws]; simp [s]) (by rw [hws]; simp [s, hz']; omega)
        (by rw [hws]; simp [s]; omega)
        (fun t ht => by rw [hws]; simp [s, show t ≠ p - 1 by omega, hlow t (by omega)])
        (by rw [hws]; ext t; simp [s]; grind) e' b he' hb he'l
        (by rw [he'r, hws, har]; ext t; simp [s]; grind) (he'r.trans hbl.symm) hbr)
  have hl : M.left w = M.left z :=
    (hM.outgoing z [a, e] w _ (by rw [h1]; exact (Finsupp.single_eq_same).trans_ne one_ne_zero)).2
      |>.symm
  rw [h1, h2, hl, mul_def, mulHom_basisElem, SliceAlgebra.idem_mul, if_pos (by rfl)] at hrel
  exact eq_of_sub_eq_zero (by rw [ZModModule.sub_eq_add]; exact hrel)

open MinimumQuotient MinimumVertex in
/-- A leftmost minimum takes an interval across its cup. -/
theorem minimum_one_reverseSwap :
    HasReverseSwap 1 (reducedMinimumOver m k (minimumPoints 1 S) 1 S) := by
  intro x y h1 h2 h3 _ hy' e₁ e₂ he₁ he₂ h4 h5 h6 h7
  change coeff ((firstMinimum m k (minimumPoints 1 S) S).op x (e₁ :: [e₂]) y) _ = 1
  have hx : 0 ∈ x.1.1 ∧ 2 ∉ x.1.1 := ⟨h1, h3⟩
  have hy : y.1.1 = insert 2 (x.1.1.erase 0) := hy'
  have hbelow : belowMinimum y.1 y.2 = belowMinimum x.1 x.2 := by
    refine Subtype.ext (congrArg (Finset.image (mergeInterval 1)) ?_)
    rw [if_neg (show (1 : ℕ) + 1 ∉ x.1.1 from hx.2),
      if_pos (show (1 : ℕ) + 1 ∈ y.1.1 by rw [hy]; simp), hy]
    ext v
    simp
    grind
  have hspell : Spells (decide (2 ∈ S)) (ofState (decide (2 ∈ S)) x.1.1) [e₁, e₂] := by
    by_cases hr : 2 ∈ S
    · exact ⟨.boundaryR, Or.inr ⟨.power 0,
        by simp [edgeOf, edge, ofState, hr, hx.1, he₁.1, he₁.2],
        by simp [IsBoundary], by simp [edgeOf, edge, hr, he₂.1, he₂.2], trivial⟩⟩
    · exact ⟨.boundaryLC, Or.inr ⟨.innerC,
        by simp [edgeOf, edge, ofState, hr, hx.1, he₁.1, he₁.2],
        by simp [IsBoundary], by simp [edgeOf, edge, hr, he₂.1, he₂.2], trivial⟩⟩
  refine (congrArg (coeff · _) ((firstMinimum_op_cons x y e₁ [e₂]).trans
    (if_pos ⟨⟨⟨h4, h6.symm, rfl⟩, by simp [he₁.2, he₂.2], by simp⟩, h7.symm, hspell⟩))).trans ?_
  have hW : outWeight [e₁, e₂] = fun _ => 0 := by
    funext t
    simp [outWeight, he₁.1, he₂.1]
  have hG : outGens [e₁, e₂] = ∅ := by simp [outGens, he₁.2, he₂.2]
  rw [hbelow]
  refine (congrArg (fun o => coeff (ofOption o) _) ((congrArg₂ (PureElement.ofData _ _) hW hG).trans
    (PureElement.ofData_self (PureElement.idem (belowMinimum x.1 x.2))))).trans ?_
  exact Finsupp.single_eq_same

namespace MinimumStack

variable {p : ℕ} {S₂ : Finset ℕ}
variable {f : {z : IdemState m k // IsPreferred m p z.1} →
  List (PureElement m k (innerPoints p S)) →
    {z : IdemState m k // IsPreferred m p z.1} → SliceAlgebra (m - 2) (k - 1) S₂}

/-- One input without exterior generators, read away from the southern corner. -/
theorem op_moves_out {i : ℕ} {X Y : CrossingState m k i} (hX : X.corner ≠ .south)
    (a : PureElement m k S) (hc : a.left = X.upper ∧ a.right = Y.upper) (ha : a.gens = ∅)
    (hmv : crossingMoves (a.weight i) (a.weight (i + 1)) X.corner Y.corner)
    (E : PureElement m k (S.image (Equiv.swap i (i + 1)))) (hl : E.left = X.lower)
    (hr : E.right = Y.lower) (hE : E.gens = ∅)
    (hw : ∀ t, (a.weight (Equiv.swap i (i + 1) t) : ℤ) +
      crossingShift i X.corner Y.corner t = E.weight t) :
    (positiveCrossing m k S i).op X [a] Y = basisElem E := by
  simp only [positiveCrossing]
  rw [if_pos (show Composable X.upper [a] Y.upper from hc)]
  unfold crossingOne
  simp only [hX, if_false, hmv, if_true, ha]
  exact crossingOutput_eq E hl hr hE fun t => by simpa [PureElement.totalWeight, ha] using hw t

/-- The lower crossing reads the two moves as a variable and two moves. -/
theorem lower_steps (hp : 1 ≤ p) (hm : p + 1 + 1 ≤ m) {X Y : CrossingState m k p}
    (hX : X.corner = .north) (hY : Y.corner = .south)
    (h0 : p ∈ X.upper.1) (h1 : p + 1 ∉ X.upper.1) (h2 : p - 1 ∉ X.upper.1)
    {e₁ e₂ : PureElement m k S} (he₁ : IsMove (p + 1) e₁) (he₂ : IsMove (p + 1 + 1) e₂)
    (hl : e₁.left = X.upper) (hmid : e₁.right.1 = insert (p + 1) (X.upper.1.erase p))
    (hc : e₁.right = e₂.left) (hr : e₂.right = Y.upper)
    (hy : Y.upper.1 = insert (p + 1 + 1) (e₁.right.1.erase (p + 1))) :
    ∃ (u v w : PureElement m k (S.image (Equiv.swap p (p + 1)))) (s : List _),
      (u.gens = ∅ ∧ ∀ t, u.weight t = if t = p then 2 else 0) ∧ IsMove (p + 1) v ∧
        IsMove (p + 1 + 1) w ∧ u.left = X.upper ∧ u.right = X.upper ∧ v.left = X.upper ∧
        v.right = e₁.right ∧ w.left = e₁.right ∧ w.right = Y.upper ∧
        (s.map fun z => z.1).flatten = [e₁, e₂] ∧
        (positiveCrossing m k S p).pathCoeff X s Y = 1 ∧
        (positiveCrossing m k S p).outputsOf s = [u, v, w] ∧
        ∀ steps, (steps.map fun z => z.1).flatten = [e₁, e₂] →
          (positiveCrossing m k S p).pathCoeff X steps Y ≠ 0 → steps = s := by
  have hXl : X.lower = X.upper := Subtype.ext (by
    show Corner.lowerState p X.upper.1 X.corner = _
    rw [hX]; rfl)
  have hYl : Y.lower = Y.upper := Subtype.ext (by
    show Corner.lowerState p Y.upper.1 Y.corner = _
    rw [hY]; rfl)
  let E : CrossingState m k p := ⟨(.east, e₁.right), ⟨hp, by omega⟩, by
    simp [Corner.Fits, hmid]⟩
  let Z : CrossingState m k p := ⟨(.south, e₁.right), ⟨hp, by omega⟩, by
    simp [Corner.Fits, hmid]⟩
  have hEl : E.lower = X.upper := Subtype.ext (by
    show insert p (e₁.right.1.erase (p + 1)) = _
    rw [hmid]; ext t; simp; grind)
  obtain ⟨u, ul, ur, ug, uw⟩ := exists_variable (S := S.image (Equiv.swap p (p + 1))) X.upper
    (t := p) (Finset.mem_Icc.2 ⟨hp, by omega⟩) (Or.inr h0)
  obtain ⟨v, vl, vr, hv⟩ := exists_move (S := S.image (Equiv.swap p (p + 1))) (x := X.upper)
    (y := e₁.right) (a := p + 1) (b := p) (t := p + 1) h0 h1 hmid (Or.inl ⟨rfl, rfl⟩)
    (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  obtain ⟨w, wl, wr, hw⟩ := exists_move (S := S.image (Equiv.swap p (p + 1))) (x := e₁.right)
    (y := Y.upper) (a := p + 1 + 1) (b := p + 1) (t := p + 1 + 1)
    (by rw [hmid]; simp) (fun h => by
      have hf : (Finset.card Y.upper.1 : ℕ) < e₁.right.1.card := by
        rw [hy, Finset.insert_eq_of_mem (Finset.mem_erase.2 ⟨by omega, h⟩),
          Finset.card_erase_of_mem (by rw [hmid]; simp)]
        have := Finset.card_pos.2 ⟨_, h⟩
        omega
      rw [Y.upper.card, e₁.right.card] at hf
      omega) hy (Or.inl ⟨rfl, rfl⟩) (Finset.mem_Icc.2 ⟨by omega, hm⟩)
  have hne : X.corner ≠ .south := hX.trans_ne (by decide)
  have hB₁ : (positiveCrossing m k S p).op X [e₁] E = basisElem u := by
    refine op_moves_out hne e₁ ⟨hl, rfl⟩ he₁.2 ?_ u (ul.trans hXl.symm) (ur.trans hEl.symm) ug
      fun t => ?_
    · rw [hX, show E.corner = .east from rfl, he₁.1, he₁.1]
      simp [crossingMoves]
    · rw [hX, show E.corner = .east from rfl, he₁.1, uw, Equiv.swap_apply_def]
      simp [crossingShift, Corner.grading]
      split_ifs <;> omega
  have hB₂ : (positiveCrossing m k S p).op E [] Z = basisElem v :=
    positiveCrossing_op_nil (X := E) (Y := Z) (Or.inr rfl) rfl rfl v (vl.trans hEl.symm) vr
      (by rw [show E.corner = .east from rfl, if_neg (by decide)]; exact hv)
  have hB₃ : (positiveCrossing m k S p).op Z [e₂] Y = basisElem w := by
    refine positiveCrossing_op_south (X := Z) rfl hY e₂ ⟨hc.symm, hr⟩ he₂.2
      (by rw [he₂.1, he₂.1, if_neg (by omega), if_neg (by omega)]) w wl (wr.trans hYl.symm) hw.2
      fun t => ?_
    rw [he₂.1, hw.1, Equiv.swap_apply_def]
    split_ifs <;> omega
  refine ⟨u, v, w, [([e₁], u, E), ([], v, Z), ([e₂], w, Y)], ⟨ug, uw⟩, hv, hw, ul, ur, vl, vr,
    wl, wr, rfl, ?_, rfl, fun steps hfl hp' => ?_⟩
  · simp [pathCoeff, hB₁, hB₂, hB₃, coeff_eq, toFinsupp_basisElem]
    rfl
  rcases steps with _ | ⟨⟨a, b, Z₁⟩, r⟩
  · simp at hfl
  simp only [pathCoeff] at hp'
  obtain ⟨hb, hrest⟩ := mul_ne_zero_iff.1 hp'
  simp only [List.map_cons, List.flatten_cons] at hfl
  obtain ⟨hcomp, -, -, -, d, -, ⟨-, -, hh, -⟩ | ⟨hlen, -, hside⟩ | ⟨-, -, hs, -⟩ | ⟨-, -, hs, -⟩⟩ :=
    positiveCrossing_coeff_cases hb
  · rcases hh with e | e <;> rw [hX] at e <;> cases e
  swap
  · exact absurd hs hne
  swap
  · exact absurd hs hne
  obtain ⟨a', rfl⟩ := List.length_eq_one_iff.1 hlen
  obtain ⟨rfl, hfr⟩ : a' = e₁ ∧ (r.map fun z => z.1).flatten = [e₂] := by simpa using hfl
  obtain rfl : Z₁ = E := by
    have hu : Z₁.upper = a'.right := hcomp.2.symm
    refine crossingState_ext ?_ hu
    have hf := Z₁.2.2
    have hns : CrossingState.corner Z₁ ≠ .south := fun e => hne (hside.2 e)
    change (CrossingState.corner Z₁).Fits p (CrossingState.upper Z₁).1 at hf
    rw [hu, hmid] at hf
    revert hf hns
    cases CrossingState.corner Z₁ <;> simp [Corner.Fits, E, CrossingState.corner]
    · grind
  rw [eq_of_coeff_basisElem hB₁ hb]
  congr 1
  rcases r with _ | ⟨⟨a₂, b₂, Z₂⟩, r⟩
  · simp at hfr
  simp only [pathCoeff] at hrest
  obtain ⟨hb₂, hr₂⟩ := mul_ne_zero_iff.1 hrest
  simp only [List.map_cons, List.flatten_cons] at hfr
  obtain ⟨hcomp, -, -, -, d, -,
      ⟨rfl, -, -, hZ₂⟩ | ⟨hlen, -, hside⟩ | ⟨-, -, hs, -⟩ | ⟨-, -, hs, -⟩⟩ :=
    positiveCrossing_coeff_cases hb₂
  · obtain rfl : Z₂ = Z := crossingState_ext hZ₂ (show Z₂.upper = _ from hcomp.symm)
    rw [List.nil_append] at hfr
    obtain ⟨-, hlen⟩ := south_stays r Z Y rfl hr₂ (by simp [hfr, he₂.2]) (by simp [hfr])
    rw [hfr, List.length_singleton] at hlen
    obtain ⟨⟨a₃, b₃, Z₃⟩, rfl⟩ := List.length_eq_one_iff.1 hlen
    obtain rfl : a₃ = [e₂] := by simpa using hfr
    simp only [pathCoeff] at hr₂
    split_ifs at hr₂ with hZ₃
    · subst hZ₃
      rw [mul_one] at hr₂
      rw [eq_of_coeff_basisElem hB₂ hb₂, eq_of_coeff_basisElem hB₃ hr₂]
    · exact absurd (mul_zero _) hr₂
  · exfalso
    obtain ⟨a₂', rfl⟩ := List.length_eq_one_iff.1 hlen
    obtain rfl : a₂' = e₂ := (List.cons.inj hfr).1
    have hns : CrossingState.corner Z₂ ≠ .south := fun e =>
      absurd (hside.2 e) (show (Corner.east : Corner) ≠ .south by decide)
    have hu : Z₂.upper = Y.upper := hcomp.2.symm.trans hr
    have hf := Z₂.2.2
    change (CrossingState.corner Z₂).Fits p (CrossingState.upper Z₂).1 at hf
    rw [hu, hy, hmid] at hf
    revert hf hns
    cases CrossingState.corner Z₂ <;> simp [Corner.Fits] <;> grind
  all_goals exact absurd hs (show (Corner.east : Corner) ≠ .south by decide)

/-- The upper crossing reads a variable and two moves as a move back, the variable and a move
forward. -/
theorem upper_steps {T : Finset ℕ} (hp : 1 ≤ p) (hm : p + 1 + 1 ≤ m)
    {X Y : CrossingState m k (p + 1)} (hX : X.corner = .west) (hY : Y.corner = .east)
    (h0 : p ∈ X.upper.1) (h1 : p + 1 ∉ X.upper.1) (h2 : p + 1 + 1 ∉ X.upper.1)
    (h3 : p - 1 ∉ X.upper.1) {u v w : PureElement m k T}
    (hu : u.gens = ∅ ∧ ∀ t, u.weight t = if t = p then 2 else 0) (hv : IsMove (p + 1) v)
    (hw : IsMove (p + 1 + 1) w) (hul : u.left = X.upper) (hur : u.right = X.upper)
    (hvl : v.left = X.upper) (hvw : v.right = w.left)
    (hwl : w.left.1 = insert (p + 1) (X.upper.1.erase p)) (hwr : w.right = Y.upper)
    (hy : Y.upper.1 = insert (p + 1 + 1) (w.left.1.erase (p + 1))) :
    ∃ (a u' b : PureElement m k (T.image (Equiv.swap (p + 1) (p + 1 + 1)))) (s : List _),
      (u'.gens = ∅ ∧ ∀ t, u'.weight t = if t = p then 2 else 0) ∧ IsMove (p + 1) a ∧
        IsMove (p + 1) b ∧ a.left = X.lower ∧ a.right = X.upper ∧ u'.left = X.upper ∧
        u'.right = X.upper ∧ b.left = X.upper ∧ b.right = X.lower ∧ Y.lower = X.lower ∧
        (s.map fun z => z.1).flatten = [u, v, w] ∧
        (positiveCrossing m k T (p + 1)).pathCoeff X s Y = 1 ∧
        (positiveCrossing m k T (p + 1)).outputsOf s = [a, u', b] ∧
        ∀ steps, (steps.map fun z => z.1).flatten = [u, v, w] →
          (positiveCrossing m k T (p + 1)).pathCoeff X steps Y ≠ 0 → steps = s := by
  have hXl : X.lower.1 = insert (p + 1) (X.upper.1.erase p) := by
    show Corner.lowerState (p + 1) X.upper.1 X.corner = _
    rw [hX]; simp [Corner.lowerState]
  have hYl : Y.lower = X.lower := Subtype.ext (by
    show Corner.lowerState (p + 1) Y.upper.1 Y.corner = _
    rw [hY, hXl, hy, hwl]
    ext t; simp [Corner.lowerState]; grind)
  let Z : CrossingState m k (p + 1) := ⟨(.south, X.upper), ⟨by omega, hm⟩, by
    simp [Corner.Fits, h1]⟩
  have hZl : Z.lower = X.upper := rfl
  obtain ⟨a, al, ar, ha⟩ := exists_move (S := T.image (Equiv.swap (p + 1) (p + 1 + 1)))
    (x := X.lower) (y := X.upper) (a := p) (b := p + 1) (t := p + 1) (by rw [hXl]; simp)
    (by rw [hXl]; simp) (by rw [hXl]; ext t; simp; grind) (Or.inr ⟨rfl, rfl⟩)
    (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  obtain ⟨b, bl, br, hb⟩ := exists_move (S := T.image (Equiv.swap (p + 1) (p + 1 + 1)))
    (x := X.upper) (y := X.lower) (a := p + 1) (b := p) (t := p + 1) h0 h1 hXl
    (Or.inl ⟨rfl, rfl⟩) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  obtain ⟨u', u'l, u'r, u'g, u'w⟩ := exists_variable
    (S := T.image (Equiv.swap (p + 1) (p + 1 + 1))) X.upper (t := p)
    (Finset.mem_Icc.2 ⟨hp, by omega⟩) (Or.inr h0)
  have hA₁ : (positiveCrossing m k T (p + 1)).op X [] Z = basisElem a :=
    positiveCrossing_op_nil (X := X) (Y := Z) (Or.inl hX) rfl rfl a al (ar.trans hZl.symm)
      (by rw [if_pos hX]; exact ha)
  have hA₂ : (positiveCrossing m k T (p + 1)).op Z [u] Z = basisElem u' := by
    refine positiveCrossing_op_south (X := Z) (Y := Z) rfl rfl u ⟨hul, hur⟩ hu.1
      (by rw [hu.2, hu.2, if_neg (by omega), if_neg (by omega)]) u' u'l u'r u'g fun t => ?_
    rw [hu.2, u'w, Equiv.swap_apply_def]
    split_ifs <;> omega
  have hA₃ : (positiveCrossing m k T (p + 1)).op Z [v, w] Y = basisElem b := by
    simp only [positiveCrossing]
    rw [if_pos (show Composable Z.upper [v, w] Y.upper from ⟨hvl, hvw.symm, hwr⟩)]
    have e1 : compare 1 0 = Ordering.gt := rfl
    have e2 : compare 1 1 = Ordering.eq := rfl
    unfold crossingTwo
    rw [if_pos (by
      simp [show Z.corner = .south from rfl, hY, hv.2, hv.1, hw.1, e1])]
    rw [hv.2, hw.2, Finset.empty_union]
    refine crossingOutput_eq (X := Z) (Y := Y) b bl (br.trans hYl.symm) hb.2 fun t => ?_
    rw [show Z.corner = .south from rfl, hY, hv.totalWeight, hw.totalWeight, hb.1,
      Equiv.swap_apply_def]
    simp [crossingShift, Corner.grading]
    split_ifs <;> omega
  refine ⟨a, u', b, [([], a, Z), ([u], u', Z), ([v, w], b, Y)], ⟨u'g, u'w⟩, ha, hb, al, ar, u'l,
    u'r, bl, br, hYl, rfl, ?_, rfl, fun steps hfl hp' => ?_⟩
  · simp [pathCoeff, hA₁, hA₂, hA₃, coeff_eq, toFinsupp_basisElem]
    rfl
  rcases steps with _ | ⟨⟨c, d, Z₁⟩, r⟩
  · simp at hfl
  simp only [pathCoeff] at hp'
  obtain ⟨hd, hr₁⟩ := mul_ne_zero_iff.1 hp'
  simp only [List.map_cons, List.flatten_cons] at hfl
  obtain ⟨hcomp, hdl, hdr, hdw, e, he,
      ⟨rfl, -, -, hZ₁⟩ | ⟨hlen, he0, hside⟩ | ⟨-, -, hs, -⟩ | ⟨-, -, hs, -⟩⟩ :=
    positiveCrossing_coeff_cases hd
  swap
  · -- from west the variable would stay and vanish
    exfalso
    obtain ⟨c', rfl⟩ := List.length_eq_one_iff.1 hlen
    obtain rfl : c' = u := (List.cons.inj hfl).1
    have hns : CrossingState.corner Z₁ ≠ .south := fun h => by
      have := hside.2 h
      rw [hX] at this
      cases this
    have hup : Z₁.upper = X.upper := hcomp.2.symm.trans hur
    have hZ₁ : Z₁ = X := by
      refine crossingState_ext (Eq.trans ?_ hX.symm) hup
      have hf := Z₁.2.2
      change (CrossingState.corner Z₁).Fits (p + 1) (CrossingState.upper Z₁).1 at hf
      rw [hup] at hf
      revert hf hns
      cases CrossingState.corner Z₁ <;> simp [Corner.Fits] <;> grind
    subst hZ₁
    have hg : d.gens = ∅ := by simpa [he0, hu.1] using he
    have hWt : d.weight p = 2 := by
      have := hdw p
      simp only [inputWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        hX, crossingShift, sub_self, Int.zero_ediv, ite_self] at this
      rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)] at this
      simp [PureElement.totalWeight, hu.1, hu.2, hg] at this
      omega
    refine d.not_vanishes (Or.inr ⟨p - 1, p, by omega, by omega, ?_, ?_, fun t h h' => ?_⟩)
    · rw [hdl, hdr, hXl]; simp [h3]
    · rw [hdl, hdr, hXl]; simp
    · obtain rfl : t = p := by omega
      rw [hdl, hdr, hWt]
      exact ⟨rfl, le_rfl⟩
  swap
  · exact absurd hs (hX.trans_ne (by decide))
  swap
  · exact absurd hs (hX.trans_ne (by decide))
  rw [List.nil_append] at hfl
  obtain rfl : Z₁ = Z := crossingState_ext hZ₁ (show Z₁.upper = _ from hcomp.symm)
  rw [eq_of_coeff_basisElem hA₁ hd]
  congr 1
  rcases r with _ | ⟨⟨c₂, d₂, Z₂⟩, r⟩
  · simp at hfl
  simp only [pathCoeff] at hr₁
  obtain ⟨hd₂, hr₂⟩ := mul_ne_zero_iff.1 hr₁
  simp only [List.map_cons, List.flatten_cons] at hfl
  have hgens : ∀ z ∈ c₂, z.gens = ∅ := fun z hz => by
    have := List.mem_append_left (r.map fun z => z.1).flatten hz
    rw [hfl] at this
    simp at this
    rcases this with rfl | rfl | rfl
    exacts [hu.1, hv.2, hw.2]
  rcases south_step (X := Z) rfl hd₂ hgens with ⟨hlen, hZ₂, -⟩ | ⟨z, z', rfl, hne⟩
  swap
  · obtain ⟨rfl, -⟩ := List.cons.inj hfl
    exact absurd (show z.weight (p + 1) = z.weight (p + 1 + 1) by
      rw [hu.2, hu.2, if_neg (by omega), if_neg (by omega)]) hne
  obtain ⟨c', rfl⟩ := List.length_eq_one_iff.1 hlen
  obtain ⟨rfl, hfr⟩ : c' = u ∧ (r.map fun z => z.1).flatten = [v, w] := by simpa using hfl
  obtain rfl : Z₂ = Z :=
    crossingState_ext hZ₂ ((positiveCrossing_coeff_cases hd₂).1.2.symm.trans hur)
  rw [eq_of_coeff_basisElem hA₂ hd₂]
  congr 1
  rcases r with _ | ⟨⟨c₃, d₃, Z₃⟩, r⟩
  · simp at hfr
  simp only [pathCoeff] at hr₂
  obtain ⟨hd₃, hr₃⟩ := mul_ne_zero_iff.1 hr₂
  simp only [List.map_cons, List.flatten_cons] at hfr
  have hgens₃ : ∀ z ∈ c₃, z.gens = ∅ := fun z hz => by
    have := List.mem_append_left (r.map fun z => z.1).flatten hz
    rw [hfr] at this
    simp at this
    rcases this with rfl | rfl
    exacts [hv.2, hw.2]
  rcases south_step (X := Z) rfl hd₃ hgens₃ with ⟨hlen, -, heq⟩ | ⟨z, z', rfl, -⟩
  · obtain ⟨c', rfl⟩ := List.length_eq_one_iff.1 hlen
    obtain rfl : c' = v := (List.cons.inj hfr).1
    have := heq c' List.mem_cons_self
    rw [hv.1, hv.1] at this
    simp at this
  obtain ⟨rfl, rfl, hr0⟩ : z = v ∧ z' = w ∧ (r.map fun z => z.1).flatten = [] := by
    simpa using hfr
  obtain ⟨hcomp₃, -, -, -, d', -,
      ⟨hl, -⟩ | ⟨hl, -⟩ | ⟨hl, -⟩ | ⟨-, -, -, hns⟩⟩ := positiveCrossing_coeff_cases hd₃
  iterate 3 simp at hl
  have hup : Z₃.upper = Y.upper := hcomp₃.2.2.symm.trans hwr
  obtain rfl : Z₃ = Y := by
    refine crossingState_ext (Eq.trans ?_ hY.symm) hup
    have hf := Z₃.2.2
    change (CrossingState.corner Z₃).Fits (p + 1) (CrossingState.upper Z₃).1 at hf
    rw [hup, hy, hwl] at hf
    revert hf hns
    cases CrossingState.corner Z₃ <;> simp [Corner.Fits]; grind
  rcases r with _ | ⟨⟨c₄, d₄, Z₄⟩, r⟩
  · rw [eq_of_coeff_basisElem hA₃ hd₃]
  · exfalso
    simp only [pathCoeff] at hr₃
    obtain ⟨hd₄, hr₄⟩ := mul_ne_zero_iff.1 hr₃
    simp only [List.map_cons, List.flatten_cons, List.append_eq_nil_iff] at hr0
    obtain ⟨rfl, hr0⟩ := hr0
    obtain ⟨-, -, -, -, d', -, ⟨-, -, -, hZ₄⟩ | ⟨hl, -⟩ | ⟨hl, -⟩ | ⟨hl, -⟩⟩ :=
      positiveCrossing_coeff_cases hd₄
    · have := (south_stays r Z₄ Z₃ hZ₄ hr₄ (by simp [hr0]) (by simp [hr0])).1
      rw [hY] at this
      cases this
    all_goals simp at hl

/-- The product takes the two moves to the idempotent. -/
theorem op_reverse_direct (hp : 1 ≤ p) (hm : p + 1 + 1 ≤ m) (hone : p + 1 ∈ S ↔ p + 1 + 1 ∉ S)
    (hM : (inner S f).IsDABimodule) (hflat : IsFlatMinimum p (inner S f))
    (hswap : HasSwap p (inner S f)) (hrev : HasReverseSwap p (inner S f))
    {g h : (stack (inner S f)).Gen} (hg : kind g = (.west, .north)) (hh : kind h = (.east, .south))
    (h0 : p ∈ (top g).1) (h1 : p + 1 ∉ (top g).1) (h2 : p + 1 + 1 ∉ (top g).1)
    (hlow : ∀ t, t < p → t ∉ (top g).1) {e₁ e₂ : PureElement m k S} (he₁ : IsMove (p + 1) e₁)
    (he₂ : IsMove (p + 1 + 1) e₂) (hl : e₁.left = top g)
    (hmid : e₁.right.1 = insert (p + 1) ((top g).1.erase p)) (hc : e₁.right = e₂.left)
    (hr : e₂.right = top h) (hy : (top h).1 = insert (p + 1 + 1) (e₁.right.1.erase (p + 1))) :
    (stack (inner S f)).op g [e₁, e₂] h =
      basisElem (PureElement.idem ((stack (inner S f)).left g)) := by
  obtain ⟨hgA, hgB⟩ := Prod.ext_iff.1 hg
  obtain ⟨hhA, hhB⟩ := Prod.ext_iff.1 hh
  obtain ⟨u, v, w, s, hu, hv, hw, ul, ur, vl, vr, wl, wr, hs, hs1, hso, huniq⟩ :=
    lower_steps hp hm (X := lowerCrossing g) (Y := lowerCrossing h) hgB hhB h0 h1
      (hlow _ (by omega)) he₁ he₂ hl hmid hc hr hy
  have hgu : (upperCrossing g).upper.1 = (top g).1 :=
    (congrArg Subtype.val (meet g)).symm.trans
      (congrArg (fun q => Corner.lowerState p (top g).1 q) hgB :)
  have hgu' : (upperCrossing g).upper = (lowerCrossing g).upper := Subtype.ext hgu
  have hhu : (upperCrossing h).upper.1 = (top h).1 :=
    (congrArg Subtype.val (meet h)).symm.trans
      (congrArg (fun q => Corner.lowerState p (top h).1 q) hhB :)
  obtain ⟨a, u', b, s', hu', ha, hb, al, ar, u'l, u'r, bl, br, -, hs', hs'1, hs'o, huniq'⟩ :=
    upper_steps hp hm (X := upperCrossing g) (Y := upperCrossing h) hgA hhA (hgu ▸ h0)
      (hgu ▸ h1) (hgu ▸ h2) (hgu ▸ hlow _ (by omega)) hu hv hw (ul.trans hgu'.symm)
      (ur.trans hgu'.symm) (vl.trans hgu'.symm) (vr.trans wl.symm)
      (by rw [wl, hgu]; exact hmid) (wr.trans (Subtype.ext hhu.symm))
      (by rw [hhu, hy, wl])
  rw [show (stack (inner S f)).op g [e₁, e₂] h = _ from box_op_eq_of_unique s hs hs1 huniq, hso]
  rw [show ((inner S f).box (positiveCrossing m k (betweenPoints p S) (p + 1))).op g.1.1 [u, v, w]
    h.1.1 = _ from box_op_eq_of_unique s' hs' hs'1 huniq', hs'o]
  have hbg : (bottom g).1 = insert (p + 1) ((top g).1.erase p) := by
    rw [bottom_eq, hg]
    simp [Corner.lowerState]
  have hzz : g.1.1.1.1 = h.1.1.1.1 := Subtype.ext <| Subtype.ext <| by
    show (bottom g).1 = (bottom h).1
    rw [hbg, bottom_eq, hh, hy, hmid]
    ext t
    simp [Corner.lowerState]
    grind
  rw [← hzz]
  have hbl : (upperCrossing g).lower = bottom g := bottom_lower g
  exact op_back_turn_forward hp hM hflat hswap hrev (fun _ => rfl) (innerPoints_legs hone)
    (by omega) (fun s hs => ⟨⟨s, hs⟩, rfl⟩) (fun _ _ e => Subtype.ext e) g.1.1.1.1
    (show p + 1 ∈ (bottom g).1 by rw [hbg]; simp)
    (show p ∉ (bottom g).1 by rw [hbg]; simp)
    (fun t ht => show t ∉ (bottom g).1 by
      rw [hbg]; simp [hlow t ht, show t ≠ p + 1 by omega])
    ha hb (al.trans hbl) (by
      rw [ar, hgu]
      show (top g).1 = insert p ((bottom g).1.erase (p + 1))
      rw [hbg]
      ext t
      simp
      grind)
    (u'l.trans ar.symm) (u'r.trans ar.symm) hu'.1 hu'.2 (bl.trans ar.symm) (br.trans hbl)

/-- No zigzag from west over north through a pair puts out no weight on the two moves. -/
theorem reverse_no_step (hp : 1 ≤ p) (hm : p + 1 + 1 ≤ m) (hflat : IsFlatMinimum p (inner S f))
    {g t s : (stack (inner S f)).Gen} (hg : kind g = (.west, .north)) (hst : Pairs s t)
    {e₁ e₂ : PureElement m k S} (he₁ : IsMove (p + 1) e₁) (he₂ : IsMove (p + 1 + 1) e₂)
    {u : List (PureElement m k S)} (hu : u = [] ∨ u = [e₁] ∨ u = [e₁, e₂])
    {b : PureElement (m - 2) (k - 1) S₂} (hb : coeff ((stack (inner S f)).op g u t) b ≠ 0)
    (hz : ∀ v, b.totalWeight v = 0) : False := by
  obtain ⟨hcap, hT, -⟩ := balance hp hm hflat hb
  rw [hg, hz p] at hT
  rw [hg] at hcap
  rcases hu with rfl | rfl | rfl <;>
    simp [inputWeight, he₁.totalWeight, he₂.totalWeight, capGrade, throughGrade, Corner.grading,
      show p ≠ p + 1 + 1 by omega] at hcap hT <;>
    rcases grades_pair hst with ⟨-, k, -⟩ | ⟨-, k, -⟩ <;> rw [k] at hcap hT <;>
    simp at hcap hT

/-- What remains after cancellation takes the two moves to the idempotent. -/
theorem cancel_reverseSwap (hp : 1 ≤ p) (hm : p + 1 + 1 ≤ m)
    (hone : p + 1 ∈ S ↔ p + 1 + 1 ∉ S) (hM : (inner S f).IsDABimodule)
    (hX : (stack (inner S f)).IsDABimodule) (hflat : IsFlatMinimum p (inner S f))
    (hswap : HasSwap p (inner S f)) (hrev : HasReverseSwap p (inner S f)) :
    HasReverseSwap (p + 1) ((stack (inner S f)).cancel Pairs) := by
  intro g h h0 h1 h2 hlow hnext e₁ e₂ he₁ he₂ hl hmid hc hr
  have hP := isCancellable hp hm hM hX hflat hswap
  rw [Nat.add_sub_cancel] at h0 hnext hmid
  have h0' : p ∈ (top g.1).1 := h0
  have h1' : p + 1 ∉ (top g.1).1 := h1
  have hnext' : (top h.1).1 = insert (p + 1 + 1) ((top g.1).1.erase p) := hnext
  have hmid' : e₁.right.1 = insert (p + 1) ((top g.1).1.erase p) := hmid
  have hg : kind g.1 = (.west, .north) := by
    refine ((isUnpaired_iff hp hm g.1).1 g.2).resolve_right fun e => ?_
    have := kind_spec g.1
    rw [e] at this
    exact this.1 h0'
  have hh : kind h.1 = (.east, .south) := by
    refine ((isUnpaired_iff hp hm h.1).1 h.2).resolve_left fun e => ?_
    have := kind_spec h.1
    rw [e] at this
    have h3 : p ∈ (top h.1).1 := this.1
    rw [hnext'] at h3
    simp at h3
    omega
  have hy : (top h.1).1 = insert (p + 1 + 1) (e₁.right.1.erase (p + 1)) := by
    rw [hmid', hnext']
    ext t
    simp
    grind
  have hdir := op_reverse_direct hp hm hone hM hflat hswap hrev hg hh h0' h1 h2
    (fun t ht => hlow t (by omega)) he₁ he₂ hl hmid hc hr hy
  obtain ⟨ρ, -, hop⟩ := hP.cancel_op
  rw [hop g h [e₁, e₂] (stepBound Pairs ρ g.1 2 + 1) (Nat.le_succ _), zigzagSum, coeff_eq,
    map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single ([], [e₁, e₂])]
  · rw [← coeff_eq, zigzag, reduced, if_neg (by simp), add_zero, hdir]
    exact Finsupp.single_eq_same
  · rintro ⟨r, last⟩ hr' hne
    obtain ⟨-, hfl⟩ := (mem_zigzagsOf _ _ _).1 hr'
    by_contra hc'
    rw [← coeff_eq] at hc'
    rcases r with _ | ⟨⟨u, t, s⟩, r⟩
    · exact hne (by simpa using hfl)
    simp only [zigzag] at hc'
    split_ifs at hc' with hst
    swap
    · exact hc' rfl
    obtain ⟨b₁, b₂, hb₁, -, hmul⟩ := exists_mul_of_coeff_ne_zero hc'
    simp only [List.map_cons, List.flatten_cons, List.append_assoc] at hfl
    refine reverse_no_step hp hm hflat hg hst he₁ he₂ (prefix_pair hfl)
      (hP.coeff_op_of_reduced hb₁) fun v => ?_
    have := PureElement.totalWeight_mul hmul v
    rw [(PureElement.idem_gradings _).2.2 v] at this
    omega
  · intro hn
    refine absurd ?_ hn
    rw [mem_zigzagsOf]
    exact ⟨by simp, by simp⟩

/-- The step of the induction. -/
theorem nextMinimum_reverseSwap (hp : 1 ≤ p) (hm : p + 1 + 1 ≤ m)
    (hone : p + 1 ∈ S ↔ p + 1 + 1 ∉ S)
    (hA : (positiveCrossing m k (betweenPoints p S) (p + 1)).IsDABimodule)
    (hB : (positiveCrossing m k S p).IsDABimodule) (hM : (inner S f).IsDABimodule)
    (hflat : IsFlatMinimum p (inner S f)) (hswap : HasSwap p (inner S f))
    (hrev : HasReverseSwap p (inner S f)) :
    HasReverseSwap (p + 1) (nextMinimum (inner S f)) := by
  intro x y h1 h2 h3 h4 h5 e₁ e₂ he₁ he₂ h6 h7 h8 h9
  obtain ⟨g, rfl⟩ := (nextGen_bijective (f := f) (S := S) hp hm).2 x
  obtain ⟨h, rfl⟩ := (nextGen_bijective (f := f) (S := S) hp hm).2 y
  rw [nextMinimum_op hp hm g h,
    show (nextMinimum (inner S f)).left (nextGen hp hm g) =
        ((stack (inner S f)).cancel Pairs).left g from
      (left_unpaired hp hm ((isUnpaired_iff hp hm g.1).1 g.2)).symm]
  exact cancel_reverseSwap hp hm hone hM (stack_isDABimodule hp hm hA hB hM) hflat hswap hrev
    g h h1 h2 h3 h4 h5 e₁ e₂ he₁ he₂ h6 h7 h8 h9

end MinimumStack

open MinimumStack in
/-- A minimum takes the leftmost occupied interval across its cup. -/
theorem minimum_reverseSwap
    (hcross : ∀ (T : Finset ℕ) (i : ℕ), 1 ≤ i → i + 1 ≤ m →
      (positiveCrossing m k T i).IsDABimodule) :
    ∀ c, 1 ≤ c → c + 1 ≤ m → ∀ S, S ⊆ Finset.Icc 1 m → (c ∈ S ↔ c + 1 ∉ S) →
      HasReverseSwap c (reducedMinimumOver m k (minimumPoints c S) c S) := by
  intro c
  induction c with
  | zero => intro h; omega
  | succ p ih =>
    intro _ hm S hS hone
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · exact minimum_one_reverseSwap
    · obtain ⟨h1, h2, h3⟩ := minimum_laws hcross p hp (by omega) (innerPoints p S)
        (innerPoints_subset hS hp hm) (innerPoints_legs hone)
      have h4 := ih hp (by omega) (innerPoints p S) (innerPoints_subset hS hp hm)
        (innerPoints_legs hone)
      rw [minimumPoints_innerPoints] at h1 h2 h3 h4
      rw [minimum_succ p hp]
      obtain ⟨f, hf⟩ := exists_eq_minimumOf m k (minimumPoints (p + 1) S) p (innerPoints p S)
      rw [hf] at h1 h2 h3 h4 ⊢
      exact nextMinimum_reverseSwap hp hm hone (hcross _ _ (by omega) hm)
        (hcross _ _ hp (by omega)) h1 h2 h3 h4

end BorderedKnot
