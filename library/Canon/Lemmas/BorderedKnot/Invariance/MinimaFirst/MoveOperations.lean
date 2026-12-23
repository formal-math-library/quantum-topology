/-
What a minimum puts out from a move away from its legs.
-/
import Canon.Lemmas.BorderedKnot.Invariance.MinimaFirst.ReverseSwap

/-!
# A minimum reads a move away from its legs

A minimum at `c` puts out something from a move at a point other than `c` and `c + 1` that starts
with the interval of that point free, when the point is to the left of the cup, and with the
interval `c + 1` occupied, when it is next to the cup.  For the leftmost minimum this is a loop.
Behind a minimum at `p` a move away from `p` passes both crossings between generators of one
kind, and a move at `p` goes through one cancelled pair.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.HasMoves`: the operations on moves.

## Main results

* `BorderedKnot.MinimaFirst.move_cases`: the states of a move.
* `BorderedKnot.minimum_hasMoves`: a minimum has them.
-/

namespace BorderedKnot

open SliceState SliceAlgebra DAOperations

attribute [local instance] Classical.propDecidable

variable {m k : ℕ} {S : Finset ℕ}

namespace MinimaFirst

/-- A move carries an interval across its point. -/
theorem move_cases {t : ℕ} {e : PureElement m k S} (he : IsMove t e) (ht : 1 ≤ t) :
    (t - 1 ∈ e.left.1 ∧ t ∉ e.left.1 ∧ e.right.1 = insert t (e.left.1.erase (t - 1))) ∨
      (t ∈ e.left.1 ∧ t - 1 ∉ e.left.1 ∧ e.right.1 = insert (t - 1) (e.left.1.erase t)) := by
  have hd : ∀ s, s ≠ t → countFrom e.left.1 s = countFrom e.right.1 s := fun s hs => by
    have h := e.min_le s
    rw [he.1, if_neg hs, Nat.cast_zero, abs_nonpos_iff] at h
    omega
  have h1 := e.min_le t
  have h2 := e.parity t
  rw [he.1, if_pos rfl, abs_le] at h1
  rw [he.1, if_pos rfl, Int.even_iff] at h2
  have c1 := hd (t - 1) (by omega)
  have c2 := hd (t + 1) (by omega)
  have l1 := countFrom_eq_succ_add_ind e.left.1 (t - 1)
  have r1 := countFrom_eq_succ_add_ind e.right.1 (t - 1)
  rw [Nat.sub_add_cancel ht] at l1 r1
  have l2 := countFrom_eq_succ_add_ind e.left.1 t
  have r2 := countFrom_eq_succ_add_ind e.right.1 t
  have hsame : ∀ a, a ≠ t → a + 1 ≠ t → (a ∈ e.left.1 ↔ a ∈ e.right.1) := fun a p q => by
    have e1 := hd a p
    have e2 := hd (a + 1) q
    have a1 := countFrom_eq_succ_add_ind e.left.1 a
    have b1 := countFrom_eq_succ_add_ind e.right.1 a
    have : ind e.left.1 a = ind e.right.1 a := by omega
    by_cases hs : a ∈ e.left.1 <;> by_cases hr : a ∈ e.right.1 <;>
      simp [ind, hs, hr] at this ⊢
  by_cases p : t - 1 ∈ e.left.1 <;> by_cases q : t ∈ e.left.1 <;>
    by_cases p' : t - 1 ∈ e.right.1 <;> by_cases q' : t ∈ e.right.1 <;>
    simp only [ind, p, q, p', q', if_true, if_false] at l1 r1 l2 r2 <;>
    first
    | omega
    | (left; refine ⟨p, q, Finset.ext fun a => ?_⟩
       simp only [Finset.mem_insert, Finset.mem_erase]
       rcases (show a = t ∨ a = t - 1 ∨ (a ≠ t ∧ a + 1 ≠ t) by omega) with rfl | rfl | ⟨u, v⟩
       · simp [q']
       · simp [p']; omega
       · rw [hsame a u v]; simp [u, show a ≠ t - 1 by omega])
    | (right; refine ⟨q, p, Finset.ext fun a => ?_⟩
       simp only [Finset.mem_insert, Finset.mem_erase]
       rcases (show a = t ∨ a = t - 1 ∨ (a ≠ t ∧ a + 1 ≠ t) by omega) with rfl | rfl | ⟨u, v⟩
       · simp [q']; omega
       · simp [p']
       · rw [hsame a u v]; simp [u, show a ≠ t - 1 by omega])

end MinimaFirst

/-- The operation of a minimum on a move away from its legs. -/
def HasMoves {S₂ : Finset ℕ} (c : ℕ) (M : DAOperations (m - 2) (k - 1) S₂ m k S) : Prop :=
  ∀ x y t f, IsMove t f → t ≠ c → t ≠ c + 1 → f.left = M.right x → f.right = M.right y →
    (t < c → t ∉ (M.right x).1) → (t + 1 = c → c + 1 ∈ (M.right x).1) → M.op x [f] y ≠ 0

/-- The point of a move is on the line. -/
theorem IsMove.mem_Icc {t : ℕ} {f : PureElement m k S} (hf : IsMove t f) : t ∈ Finset.Icc 1 m := by
  rw [Finset.mem_Icc]
  by_contra h
  have := f.support t (by omega)
  rw [hf.1, if_pos rfl] at this
  omega

open MinimumQuotient MinimumVertex in
/-- A leftmost minimum reads a move away from its legs as a loop. -/
theorem minimum_one_hasMoves : HasMoves 1 (reducedMinimumOver m k (minimumPoints 1 S) 1 S) := by
  show HasMoves 1 (firstMinimum m k (minimumPoints 1 S) S)
  intro x y t f hf h1 h2 hl hr _ _
  change f.left = x.1 at hl
  change f.right = y.1 at hr
  have ht := Finset.mem_Icc.1 hf.mem_Icc
  have hcount : ∀ s, s ≠ t → countFrom x.1.1 s = countFrom y.1.1 s := fun s hs => by
    have h := f.min_le s
    rw [hf.1, if_neg hs, Nat.cast_zero, abs_nonpos_iff, hl, hr] at h
    omega
  have h0 : (0 ∈ x.1.1 ↔ 0 ∈ y.1.1) := by
    have a : countFrom x.1.1 0 = countFrom x.1.1 1 + ind x.1.1 0 := countFrom_eq_succ_add_ind _ 0
    have b : countFrom y.1.1 0 = countFrom y.1.1 1 + ind y.1.1 0 := countFrom_eq_succ_add_ind _ 0
    have := hcount 0 (by omega)
    have := hcount 1 (by omega)
    have e : ind x.1.1 0 = ind y.1.1 0 := by omega
    by_cases p : 0 ∈ x.1.1 <;> by_cases q : 0 ∈ y.1.1 <;> simp [ind, p, q] at e ⊢
  have hspell : Spells (decide (2 ∈ S)) (ofState (decide (2 ∈ S)) x.1.1) [f] :=
    ⟨ofState (decide (2 ∈ S)) y.1.1, Or.inl ⟨⟨f, rfl, by simp [ofState, h0], by
      rw [hf.1, if_neg (by omega)], by rw [hf.1, if_neg (by omega)], by simp [hf.2]⟩,
      by unfold ofState; split_ifs <;> trivial⟩⟩
  have hc : Composable x.1 [f] y.1 := ⟨hl, hr⟩
  obtain ⟨o1, o2, o3, o4⟩ := out_data (S₂ := minimumPoints 1 S) hc rfl
  have hW : ∀ s, outWeight [f] s = if s + 2 = t then 1 else 0 := fun s => by
    rcases s with _ | s
    · simp [outWeight]
      omega
    · simp [outWeight, hf.1]
  suffices hnv : ¬ Vanishes (m - 2) (belowMinimum x.1 x.2).1 (belowMinimum y.1 y.2).1
      (outWeight [f]) by
    rw [firstMinimum_op_cons, if_pos ⟨⟨⟨hl, rfl⟩, by simp, by simp⟩, hr.symm, hspell⟩,
      PureElement.ofData, dif_pos ⟨o1, o2, o3, o4, hnv⟩]
    exact Finsupp.single_ne_zero.2 one_ne_zero
  rintro (hclose | ⟨i, j, hij, -, -, -, hrun⟩)
  · refine hclose fun a => ?_
    set u := (belowMinimum x.1 x.2).1
    set v := (belowMinimum y.1 y.2).1
    have b1 := o1 a
    have b2 := o1 (a + 1)
    rw [hW, abs_le] at b1 b2
    have e1 := countFrom_eq_succ_add_ind u a
    have e2 := countFrom_eq_succ_add_ind v a
    have : 0 ≤ ind u a ∧ 0 ≤ ind v a := ⟨by unfold ind; split <;> omega,
      by unfold ind; split <;> omega⟩
    split_ifs at b1 b2 <;> push_cast at b1 b2 <;> constructor <;> omega
  · have := (hrun j hij le_rfl).2
    rw [hW] at this
    split_ifs at this <;> omega

namespace MinimumStack

variable {p : ℕ} {S₂ : Finset ℕ}
variable {f : {z : IdemState m k // IsPreferred m p z.1} →
  List (PureElement m k (innerPoints p S)) →
    {z : IdemState m k // IsPreferred m p z.1} → SliceAlgebra (m - 2) (k - 1) S₂}

/-- The only steps on one input without exterior generators between southern corners. -/
theorem south_steps_unique {i : ℕ} {X Y : CrossingState m k i} (hX : X.corner = .south)
    {a : PureElement m k S} (ha : a.gens = ∅)
    {E : PureElement m k (S.image (Equiv.swap i (i + 1)))}
    (hop : (positiveCrossing m k S i).op X [a] Y = basisElem E)
    (steps : List (positiveCrossing m k S i).Step) (hfl : (steps.map fun s => s.1).flatten = [a])
    (hc : (positiveCrossing m k S i).pathCoeff X steps Y ≠ 0) : steps = [([a], E, Y)] := by
  obtain ⟨-, hlen⟩ := south_stays steps X Y hX hc (by simp [hfl, ha]) (by simp [hfl])
  rw [hfl, List.length_singleton] at hlen
  obtain ⟨⟨u, b, Z⟩, rfl⟩ := List.length_eq_one_iff.1 hlen
  obtain rfl : u = [a] := by simpa using hfl
  simp only [pathCoeff] at hc
  split_ifs at hc with hZ
  · subst hZ
    rw [mul_one] at hc
    rw [eq_of_coeff_basisElem hop hc]
    rfl
  · exact absurd (mul_zero _) hc

/-- The minimum state of a remaining generator. -/
theorem bottom_unpaired (g : (stack (inner S f)).Gen) :
    (kind g = (.west, .north) → (bottom g).1 = insert (p + 1) ((top g).1.erase p)) ∧
      (kind g = (.east, .south) → (bottom g).1 = insert (p + 1) ((top g).1.erase (p + 1 + 1))) :=
  ⟨fun e => by rw [bottom_eq, e]; simp [Corner.lowerState],
    fun e => by rw [bottom_eq, e]; simp [Corner.lowerState]⟩

/-- A move away from `p` and the two legs goes through the stack. -/
theorem op_move_far (hM : HasMoves p (inner S f))
    {g h : (stack (inner S f)).Gen} (hg : kind g = (.west, .north) ∨ kind g = (.east, .south))
    (hh : kind h = (.west, .north) ∨ kind h = (.east, .south)) {t : ℕ} {a : PureElement m k S}
    (ha : IsMove t a) (t0 : t ≠ p) (t1 : t ≠ p + 1) (t2 : t ≠ p + 1 + 1) (hl : a.left = top g)
    (hr : a.right = top h) (hfree : t < p + 1 → t ∉ (top g).1) :
    kind h = kind g ∧ (stack (inner S f)).op g [a] h ≠ 0 := by
  have ht := ha.mem_Icc
  obtain ⟨ht1, htm⟩ := Finset.mem_Icc.1 ht
  obtain ⟨x, y, hx, hy, hxy, hnew⟩ : ∃ x y, x ∈ (top g).1 ∧ y ∉ (top g).1 ∧
      ((y = t ∧ x + 1 = t) ∨ (x = t ∧ y + 1 = t)) ∧
        (top h).1 = insert y ((top g).1.erase x) := by
    rcases MinimaFirst.move_cases ha ht1 with ⟨u, v, e⟩ | ⟨u, v, e⟩ <;> rw [hl] at u v e <;>
      rw [hr] at e
    · exact ⟨t - 1, t, u, v, Or.inl ⟨rfl, by omega⟩, e⟩
    · exact ⟨t, t - 1, u, v, Or.inr ⟨rfl, by omega⟩, e⟩
  have sg := kind_spec g
  have sh := kind_spec h
  have hsame : kind h = kind g := by
    have hmem : p ∈ (top h).1 ↔ p ∈ (top g).1 := by
      have : p ≠ x ∧ p ≠ y := by omega
      rw [hnew]
      simp [this.1, this.2]
    rcases hg with e | e <;> rcases hh with e' | e' <;> rw [e] at sg ⊢ <;> rw [e'] at sh ⊢
    · exact absurd (hmem.2 sg.1) sh.1
    · exact absurd (hmem.1 sh.1) sg.1
  obtain ⟨hgA, hgB⟩ := Prod.ext_iff.1 (Eq.refl (kind g))
  -- the lower crossing
  have hgu : (lowerCrossing g).lower = top g ∧ (lowerCrossing h).lower = top h := by
    constructor <;> refine Subtype.ext ?_
    · show (kind g).2.lowerState p (top g).1 = _
      rcases hg with e | e <;> rw [e] <;> rfl
    · show (kind h).2.lowerState p (top h).1 = _
      rcases hh with e | e <;> rw [e] <;> rfl
  obtain ⟨b, bl, br, hb⟩ := exists_move (S := S.image (Equiv.swap p (p + 1))) hx hy hnew hxy ht
  have hsw : ∀ i, t ≠ i → t ≠ i + 1 → ∀ s, (Equiv.swap i (i + 1) s = t ↔ s = t) :=
    fun i u v s => by
      rw [Equiv.swap_apply_def]
      split_ifs <;> omega
  have hB : (positiveCrossing m k S p).op (lowerCrossing g) [a] (lowerCrossing h) = basisElem b ∧
      ∀ steps, (steps.map fun s => s.1).flatten = [a] →
        (positiveCrossing m k S p).pathCoeff (lowerCrossing g) steps (lowerCrossing h) ≠ 0 →
          steps = [([a], b, lowerCrossing h)] := by
    have hkh : (lowerCrossing h).corner = (lowerCrossing g).corner := congrArg Prod.snd hsame
    rcases hg with e | e
    · have hn : (lowerCrossing g).corner = .north := congrArg Prod.snd e
      have hop : (positiveCrossing m k S p).op (lowerCrossing g) [a] (lowerCrossing h) =
          basisElem b := by
        refine op_moves_out (hn.trans_ne (by decide)) a ⟨hl, hr⟩ ha.2 ?_ b
          (bl.trans hgu.1.symm) (br.trans hgu.2.symm) hb.2 fun s => ?_
        · rw [hkh, hn]
          simp [crossingMoves]
        · rw [hkh, ha.1, hb.1]
          simp [crossingShift, hsw p t0 t1]
      exact ⟨hop, fun st => side_steps_unique (hn.trans_ne (by decide))
        ((hkh.trans hn).trans_ne (by decide)) ha.2 hop st⟩
    · have hn : (lowerCrossing g).corner = .south := congrArg Prod.snd e
      have hop : (positiveCrossing m k S p).op (lowerCrossing g) [a] (lowerCrossing h) =
          basisElem b :=
        positiveCrossing_op_south hn (hkh.trans hn) a ⟨hl, hr⟩ ha.2
          (by rw [ha.1, ha.1, if_neg (Ne.symm t0), if_neg (Ne.symm t1)]) b (bl.trans hgu.1.symm)
          (br.trans hgu.2.symm) hb.2 fun s => by rw [ha.1, hb.1]; simp [hsw p t0 t1]
      exact ⟨hop, fun st => south_steps_unique hn ha.2 hop st⟩
  -- the upper crossing
  have hz := bottom_unpaired g
  have hz' := bottom_unpaired h
  obtain ⟨c, cl, cr, hc⟩ : ∃ c : PureElement m k (innerPoints p S),
      c.left = bottom g ∧ c.right = bottom h ∧ IsMove t c := by
    rcases hg with e | e <;> rw [e] at sg
    · refine exists_move (a := y) (b := x) ?_ ?_ ?_ hxy ht <;>
        simp only [hz.1 e, hz'.1 (hsame.trans e), hnew]
      · have : x ≠ p := by omega
        simp [this, hx]
      · have : y ≠ p + 1 := by omega
        simp [this, hy]
      · ext v
        simp only [Finset.mem_insert, Finset.mem_erase]
        grind
    · rw [hsame.trans e] at sh
      have hx2 : x ≠ p + 1 + 1 ∧ y ≠ p + 1 + 1 := by
        refine ⟨fun hx2 => ?_, fun hy2 => hy (hy2 ▸ sg.2.2)⟩
        have := sh.2.2
        rw [hnew] at this
        simp [hx2] at this
        omega
      refine exists_move (a := y) (b := x) ?_ ?_ ?_ hxy ht <;>
        simp only [hz.2 e, hz'.2 (hsame.trans e), hnew]
      · simp [hx2.1, hx]
      · have : y ≠ p + 1 := by omega
        simp [this, hy]
      · ext v
        simp only [Finset.mem_insert, Finset.mem_erase]
        grind
  have hA : (positiveCrossing m k (betweenPoints p S) (p + 1)).op (upperCrossing g) [b]
        (upperCrossing h) = basisElem c ∧
      (upperCrossing g).corner ≠ .south ∧ (upperCrossing h).corner ≠ .south := by
    have hkh : (upperCrossing h).corner = (upperCrossing g).corner :=
      (congrArg Prod.fst hsame : (kind h).1 = (kind g).1)
    have hne : (upperCrossing g).corner ≠ .south := by
      rcases hg with e | e <;> exact (congrArg Prod.fst e :).trans_ne (by decide)
    refine ⟨?_, hne, hkh.trans_ne hne⟩
    refine op_moves_out hne b ⟨bl.trans (hgu.1.symm.trans (meet g)),
      br.trans (hgu.2.symm.trans (meet h))⟩ hb.2 ?_ c (cl.trans (bottom_lower g).symm)
      (cr.trans (bottom_lower h).symm) hc.2 fun s => ?_
    · rw [hkh, hb.1, hb.1, if_neg (Ne.symm t1), if_neg (Ne.symm t2)]
      rcases hg with e | e <;>
        rw [show (upperCrossing g).corner = _ from (congrArg Prod.fst e : (kind g).1 = _)] <;>
        simp [crossingMoves]
    · rw [hkh, hb.1, hc.1]
      simp [crossingShift, hsw (p + 1) t1 t2]
  refine ⟨hsame, ?_⟩
  rw [show (stack (inner S f)).op g [a] h = _ from
    box_op_eq_of_unique [([a], b, lowerCrossing h)] rfl (pathCoeff_single hB.1) hB.2]
  rw [show ((inner S f).box (positiveCrossing m k (betweenPoints p S) (p + 1))).op g.1.1
      ((positiveCrossing m k S p).outputsOf [([a], b, lowerCrossing h)]) h.1.1 = _ from
    box_op_eq_of_unique [([b], c, upperCrossing h)] rfl (pathCoeff_single hA.1)
      fun st h1 h2 => side_steps_unique hA.2.1 hA.2.2 hb.2 hA.1 st h1 h2]
  refine hM _ _ t c hc t0 t1 cl cr (fun htp => ?_) fun htp => ?_
  · show t ∉ (bottom g).1
    have := hfree (by omega)
    rcases hg with e | e <;> simp only [hz.1, hz.2, e] <;> simp [this] <;> omega
  · show p + 1 ∈ (bottom g).1
    rcases hg with e | e <;> simp only [hz.1, hz.2, e] <;> simp

/-- The steps without input into a pair and the move back to a remaining generator. -/
theorem op_move_near (hp : 1 ≤ p) (hm : p + 1 + 1 ≤ m) (hI : (inner S f).IsDABimodule)
    (hM : HasMoves p (inner S f)) {g h q s : (stack (inner S f)).Gen}
    (hg : kind g = (.east, .south)) (hh : kind h = (.west, .north))
    (hq : kind q = (.south, .south)) (hs : kind s = (.west, .west)) (hqt : top q = top g)
    (hst : top s = top g) {a : PureElement m k S} (ha : IsMove p a) (hl : a.left = top g)
    (hr : a.right = top h) :
    (stack (inner S f)).op g [a] h = 0 ∧ (stack (inner S f)).op g [] q ≠ 0 ∧
      (stack (inner S f)).op s [a] h =
        basisElem (PureElement.idem ((stack (inner S f)).left s)) := by
  have sg := kind_spec g
  rw [hg] at sg
  obtain ⟨g1, g2, g3⟩ := sg
  have ss := kind_spec s
  rw [hs, hst] at ss
  have hnew : (top h).1 = insert p ((top g).1.erase (p - 1)) := by
    rcases MinimaFirst.move_cases ha hp with ⟨-, -, e⟩ | ⟨u, -, -⟩
    · rw [← hr, e, hl]
    · exact absurd (hl ▸ u) g1
  refine ⟨?_, ?_, ?_⟩
  · refine box_op_eq_zero fun st hfl => ?_
    by_contra hc
    have := (south_stays st (lowerCrossing g) (lowerCrossing h) (congrArg Prod.snd hg) hc
      (by simp [hfl, ha.2]) (by simp [hfl])).1
    rw [show (lowerCrossing h).corner = .north from congrArg Prod.snd hh] at this
    cases this
  · have hB : lowerCrossing q = lowerCrossing g :=
      Subtype.ext (Prod.ext ((congrArg Prod.snd hq).trans (congrArg Prod.snd hg).symm) hqt)
    rw [show (stack (inner S f)).op g [] q = _ from box_op_eq_of_unique [] rfl
      (by simp [pathCoeff, hB]) fun st h1 h2 => List.length_eq_zero_iff.1 (by
        rw [(south_stays st (lowerCrossing g) (lowerCrossing q) (congrArg Prod.snd hg) h2
          (by simp [h1]) (by simp [h1])).2, h1]
        rfl)]
    have hgA : (upperCrossing g).corner = .east :=
      (congrArg Prod.fst hg : (kind g).1 = Corner.east)
    have hqA : (upperCrossing q).corner = .south :=
      (congrArg Prod.fst hq : (kind q).1 = Corner.south)
    have hgb := (bottom_unpaired g).2 hg
    have hqb : (bottom q).1 = (top g).1 := by
      rw [bottom_eq, hq, hqt]
      rfl
    obtain ⟨c, cl, cr, hc⟩ := exists_move (S := innerPoints p S) (x := bottom g) (y := bottom q)
      (a := p + 1 + 1) (b := p + 1) (t := p + 1 + 1)
      (by rw [hgb]; simp) (by rw [hgb]; simp)
      (by
        rw [hgb, hqb]
        ext v
        simp only [Finset.mem_insert, Finset.mem_erase]
        grind)
      (Or.inl ⟨rfl, rfl⟩) (Finset.mem_Icc.2 ⟨by omega, hm⟩)
    have hup : (upperCrossing g).upper = (upperCrossing q).upper := by
      rw [← meet g, ← meet q, hB]
    have hA : (positiveCrossing m k (betweenPoints p S) (p + 1)).op (upperCrossing g) []
        (upperCrossing q) = basisElem c :=
      positiveCrossing_op_nil (Or.inr hgA) hqA hup c (cl.trans (bottom_lower g).symm)
        (cr.trans (bottom_lower q).symm) (by rw [hgA, if_neg (by decide)]; exact hc)
    rw [show ((inner S f).box (positiveCrossing m k (betweenPoints p S) (p + 1))).op g.1.1
        ((positiveCrossing m k S p).outputsOf []) q.1.1 = _ from
      box_op_eq_of_unique [([], c, upperCrossing q)] rfl (pathCoeff_single hA)
        fun st h1 h2 => steps_nil_unique (hgA.trans_ne (by decide)) hqA hA st h1 h2]
    exact hM _ _ (p + 1 + 1) c hc (by omega) (by omega) cl cr (fun h => by omega)
      fun h => by omega
  · have hsB : (lowerCrossing s).corner = .west := congrArg Prod.snd hs
    have hhB : (lowerCrossing h).corner = .north := congrArg Prod.snd hh
    have hlow : (lowerCrossing s).lower = (lowerCrossing h).lower := Subtype.ext (by
      show (kind s).2.lowerState p (top s).1 = (kind h).2.lowerState p (top h).1
      rw [hs, hh, hst, hnew]
      rfl)
    have hB : (positiveCrossing m k S p).op (lowerCrossing s) [a] (lowerCrossing h) =
        basisElem (PureElement.idem (lowerCrossing s).lower) := by
      refine positiveCrossing_op_moves (hsB.trans_ne (by decide)) a ⟨hl.trans hst.symm, hr⟩ ha.2
        ?_ hlow fun v => ?_
      · rw [hsB, hhB, ha.1, ha.1]
        simp [crossingMoves]
      · rw [hsB, hhB, ha.1, Equiv.swap_apply_def]
        simp [crossingShift, Corner.grading]
        split_ifs <;> omega
    have hsA : (upperCrossing s).corner = .west :=
      (congrArg Prod.fst hs : (kind s).1 = Corner.west)
    have hhA : (upperCrossing h).corner = .west :=
      (congrArg Prod.fst hh : (kind h).1 = Corner.west)
    have hup : (upperCrossing s).upper = (upperCrossing h).upper := by
      rw [← meet s, ← meet h, hlow]
    have hlow' : (upperCrossing s).lower = (upperCrossing h).lower :=
      congrArg CrossingState.lower (crossingState_ext (hsA.trans hhA.symm) hup)
    have hA : (positiveCrossing m k (betweenPoints p S) (p + 1)).op (upperCrossing s)
        [PureElement.idem (lowerCrossing s).lower] (upperCrossing h) =
          basisElem (PureElement.idem (upperCrossing s).lower) := by
      refine positiveCrossing_op_moves (hsA.trans_ne (by decide)) _
        ⟨meet s, (meet s).trans hup⟩ rfl ?_ hlow' fun v => ?_
      · rw [hsA, hhA]
        simp [crossingMoves, PureElement.idem]
      · rw [hsA, hhA]
        simp [crossingShift, PureElement.idem]
    rw [show (stack (inner S f)).op s [a] h = _ from box_op_eq_of_unique
      [([a], PureElement.idem (lowerCrossing s).lower, lowerCrossing h)] rfl (pathCoeff_single hB)
      fun st h1 h2 => side_steps_unique (hsB.trans_ne (by decide)) (hhB.trans_ne (by decide))
        ha.2 hB st h1 h2]
    rw [show ((inner S f).box (positiveCrossing m k (betweenPoints p S) (p + 1))).op s.1.1
        ((positiveCrossing m k S p).outputsOf
          [([a], PureElement.idem (lowerCrossing s).lower, lowerCrossing h)]) h.1.1 = _ from
      box_op_eq_of_unique
        [([PureElement.idem (lowerCrossing s).lower], PureElement.idem (upperCrossing s).lower,
          upperCrossing h)] rfl (pathCoeff_single hA)
        fun st h1 h2 => side_steps_unique (hsA.trans_ne (by decide)) (hhA.trans_ne (by decide))
          rfl hA st h1 h2]
    exact inner_unit hI (by rw [← bottom_lower, ← bottom_lower, hlow'])

/-- What remains after cancellation reads moves. -/
theorem cancel_hasMoves (hp : 1 ≤ p) (hm : p + 1 + 1 ≤ m) (hI : (inner S f).IsDABimodule)
    (hX : (stack (inner S f)).IsDABimodule) (hflat : IsFlatMinimum p (inner S f))
    (hswap : HasSwap p (inner S f)) (hM : HasMoves p (inner S f)) :
    HasMoves (p + 1) ((stack (inner S f)).cancel Pairs) := by
  intro g h t a ha t1 t2 hl hr hfree hnext
  change a.left = top g.1 at hl
  change a.right = top h.1 at hr
  change t < p + 1 → t ∉ (top g.1).1 at hfree
  have hP := isCancellable hp hm hI hX hflat hswap
  have hg := (isUnpaired_iff hp hm g.1).1 g.2
  have hh := (isUnpaired_iff hp hm h.1).1 h.2
  have sg := kind_spec g.1
  obtain ⟨ρ, -, hop⟩ := hP.cancel_op
  rw [hop g h [a] (stepBound Pairs ρ g.1 1 + 1) (Nat.le_succ _)]
  have hnp : ∀ q, ¬ Pairs g.1 q := fun q => (g.2 q).1
  -- where a first step may lead
  have hfirst : ∀ {u : List (PureElement m k S)} {q s : (stack (inner S f)).Gen}, Pairs s q →
      (u = [] ∨ u = [a]) → (stack (inner S f)).op g.1 u q ≠ 0 → p ∉ (top q).1 ∧
        (u = [] → top q = top g.1) ∧ (u = [a] → top q = top h.1) :=
    fun {u q s} hsq hu hne => by
    refine ⟨?_, fun e => ?_, fun e => ?_⟩
    · have sq := kind_spec q
      rcases grades_pair hsq with ⟨-, e, -⟩ | ⟨-, e, -⟩ <;> rw [e] at sq <;> exact sq.1
    · subst e
      exact (hX.incoming g.1 [] q hne :).symm
    · subst e
      exact (hX.incoming g.1 [a] q hne).2.symm.trans hr
  by_cases hp' : t = p
  swap
  · obtain ⟨hk, hdir⟩ := op_move_far hM hg hh ha hp' t1 t2 hl hr hfree
    obtain ⟨r, hr0⟩ := exists_coeff_ne_zero hdir
    obtain ⟨hcap, hT, -⟩ := balance hp hm hflat hr0
    intro hzero
    refine hr0 ?_
    have hz := congrArg (fun v => coeff v r) hzero
    simp only [zigzagSum, coeff_eq, map_sum, Finsupp.finsetSum_apply] at hz
    rw [Finset.sum_eq_single ([], [a])] at hz
    · rw [← coeff_eq, zigzag, reduced, if_neg (by simp), add_zero] at hz
      exact hz.trans (by simp)
    · rintro ⟨l, last⟩ hl' hne
      obtain ⟨-, hfl⟩ := (mem_zigzagsOf _ _ _).1 hl'
      by_contra hc
      rw [← coeff_eq] at hc
      rcases l with _ | ⟨⟨u, q, s⟩, l⟩
      · exact hne (by simpa using hfl)
      simp only [zigzag] at hc
      split_ifs at hc with hsq
      swap
      · exact hc rfl
      obtain ⟨b₁, b₂, hb₁, -, hmul⟩ := exists_mul_of_coeff_ne_zero hc
      simp only [List.map_cons, List.flatten_cons, List.append_assoc] at hfl
      have hu : u = [] ∨ u = [a] := by
        rcases u with _ | ⟨u0, u⟩
        · exact Or.inl rfl
        · simp only [List.cons_append, List.cons.injEq, List.append_eq_nil_iff] at hfl
          exact Or.inr (by rw [hfl.1, hfl.2.1])
      have hop1 := hP.coeff_op_of_reduced hb₁
      obtain ⟨hpq, hq0, hq1⟩ := hfirst hsq hu fun e => hop1 (by simp [e, coeff_eq])
      have hmem : p ∈ (top h.1).1 ↔ p ∈ (top g.1).1 := by
        have sh := kind_spec h.1
        rcases hg with e | e <;> rw [hk, e] at sh <;> rw [e] at sg
        exacts [iff_of_true sh.1 sg.1, iff_of_false sh.1 sg.1]
      have hES : kind g.1 = (.east, .south) := hg.resolve_left fun e => by
        rw [e] at sg
        rcases hu with e' | e'
        · exact hpq ((hq0 e').symm ▸ sg.1)
        · exact hpq ((hq1 e').symm ▸ hmem.2 sg.1)
      obtain ⟨c1, c2, -⟩ := balance hp hm hflat hop1
      have hm' := PureElement.totalWeight_mul hmul p
      rw [hk, hES] at hT
      rw [hES] at c1 c2
      rcases hu with rfl | rfl <;>
        simp [inputWeight, ha.totalWeight, capGrade, throughGrade, Corner.grading, Ne.symm t1,
          Ne.symm t2, Ne.symm hp'] at c1 c2 hT <;>
        rcases grades_pair hsq with ⟨-, e, -⟩ | ⟨-, e, -⟩ <;> rw [e] at c1 c2 <;>
        simp at c1 c2 <;> omega
    · intro hn
      refine absurd ?_ hn
      rw [mem_zigzagsOf]
      exact ⟨by simp, by simp⟩
  subst hp'
  have hgk : kind g.1 = (.east, .south) := hg.resolve_left fun e => by
    rw [e] at sg
    exact hfree (by omega) sg.1
  rw [hgk] at sg
  have hnew : t ∈ (top h.1).1 ∧ t - 1 ∈ (top g.1).1 := by
    rcases MinimaFirst.move_cases ha hp with ⟨u, -, e⟩ | ⟨u, -, -⟩
    · refine ⟨?_, hl ▸ u⟩
      rw [← hr, e]
      exact Finset.mem_insert_self _ _
    · exact absurd (hl ▸ u) sg.1
  have hhk : kind h.1 = (.west, .north) := hh.resolve_right fun e => by
    have sh := kind_spec h.1
    rw [e] at sh
    exact sh.1 hnew.1
  obtain ⟨q, hq, hqt⟩ := exists_of_kind (f := f) hp hm (top g.1) (q := (.south, .south))
    ⟨sg.1, sg.2.1, hnew.2⟩
  obtain ⟨s, hs, hst⟩ := exists_of_kind (f := f) hp hm (top g.1) (q := (.west, .west))
    ⟨sg.1, sg.2.1, hnew.2⟩
  have hsq : Pairs s q := (minimumPair_iff s q).2 ⟨Or.inr ⟨hs, hq⟩, hst.trans hqt.symm⟩
  obtain ⟨hdir, hin, hout⟩ := op_move_near hp hm hI hM hgk hhk hq hs hqt hst ha hl hr
  have hzero : (stack (inner S f)).zigzag Pairs g.1 [] [a] h.1 = 0 := by
    rw [zigzag, reduced, if_neg (by simp), add_zero, hdir]
  have hval : (stack (inner S f)).zigzag Pairs g.1 [([], q, s)] [a] h.1 =
      (stack (inner S f)).op g.1 [] q := by
    rw [zigzag, if_pos hsq, zigzag, reduced, if_neg fun e => hnp q e.2, add_zero, reduced,
      if_neg (by simp), add_zero, hout]
    obtain ⟨b, hb⟩ := exists_coeff_ne_zero
      (show (stack (inner S f)).op s [] q ≠ 0 from fun e => by
        have := coeff_arrow hp hm hI hswap hsq
        rw [e, coeff_eq, map_zero] at this
        exact zero_ne_one this)
    have e := hX.outgoing s [] q b hb
    have e' : (stack (inner S f)).left q = (stack (inner S f)).left s := by
      obtain rfl : b = PureElement.idem ((stack (inner S f)).left s) := by
        rw [← e.1]
        refine eq_idem_of_weight fun v hv => ?_
        obtain ⟨-, w1, w2⟩ := balance hp hm hflat hb
        rw [hs, hq] at w1
        by_cases hv' : v = t
        · subst hv'
          simpa [inputWeight, throughGrade, Corner.grading] using w1
        · rw [w2 v hv hv']
          rfl
      exact e.2.symm
    rw [← e']
    exact (hX.idem_mul_op g.1 [] q).2
  rw [zigzagSum, Finset.sum_eq_single ([([], q, s)], [a]), hval]
  · exact hin
  · rintro ⟨l, last⟩ hl' hne
    obtain ⟨-, hfl⟩ := (mem_zigzagsOf _ _ _).1 hl'
    by_contra hc
    rcases l with _ | ⟨⟨u, q', s'⟩, l⟩
    · obtain rfl : last = [a] := by simpa using hfl
      exact hc hzero
    simp only [zigzag] at hc
    split_ifs at hc with hsq'
    swap
    · exact hc rfl
    have h1 := left_ne_zero_of_mul hc
    have h2 := right_ne_zero_of_mul hc
    rw [reduced, if_neg fun e => hnp q' e.2, add_zero] at h1
    simp only [List.map_cons, List.flatten_cons, List.append_assoc] at hfl
    have hu : u = [] := by
      rcases u with _ | ⟨u0, u⟩
      · rfl
      · exfalso
        simp only [List.cons_append, List.cons.injEq, List.append_eq_nil_iff] at hfl
        obtain ⟨rfl, rfl, -, -⟩ := hfl
        obtain ⟨hpq, -, hq1⟩ := hfirst hsq' (Or.inr rfl) h1
        rw [hq1 rfl] at hpq
        exact hpq hnew.1
    subst hu
    obtain ⟨b, hb⟩ := exists_coeff_ne_zero h1
    obtain ⟨c1, -, -⟩ := balance hp hm hflat hb
    obtain rfl : q' = q := by
      refine gen_ext ?_ ((hfirst hsq' (Or.inl rfl) h1).2.1 rfl |>.trans hqt.symm)
      rw [hgk] at c1
      rcases grades_pair hsq' with ⟨-, e, -⟩ | ⟨-, e, -⟩ <;>
        rw [e] at c1 ⊢ <;> simp [inputWeight, capGrade, Corner.grading, hq] at c1 ⊢
    obtain rfl : s' = s := hP.source_unique hsq' hsq
    rw [List.nil_append] at hfl
    rcases l with _ | ⟨⟨u, q', s''⟩, l⟩
    · obtain rfl : last = [a] := by simpa using hfl
      exact hne rfl
    simp only [zigzag] at h2
    split_ifs at h2 with hsq''
    swap
    · exact h2 rfl
    have h3 := left_ne_zero_of_mul h2
    rcases u with _ | ⟨u0, u⟩
    · exact h3 (reduced_eq_zero hp hm hflat hX (coeff_arrow hp hm hI hswap) hsq hsq'')
    · simp only [List.map_cons, List.flatten_cons, List.append_assoc, List.cons_append,
        List.cons.injEq, List.append_eq_nil_iff] at hfl
      obtain ⟨rfl, rfl, -, -⟩ := hfl
      rw [reduced, if_neg (by simp), add_zero] at h3
      have sq := kind_spec q'
      rcases grades_pair hsq'' with ⟨-, e, -⟩ | ⟨-, e, -⟩ <;> rw [e] at sq <;>
        exact sq.1 (by
          have e2 : top q' = top h.1 := (hX.incoming _ [_] _ h3).2.symm.trans hr
          rw [e2]
          exact hnew.1)
  · intro hn
    refine absurd ?_ hn
    rw [mem_zigzagsOf]
    exact ⟨by simp, by simp⟩

/-- The step of the induction. -/
theorem nextMinimum_hasMoves (hp : 1 ≤ p) (hm : p + 1 + 1 ≤ m)
    (hA : (positiveCrossing m k (betweenPoints p S) (p + 1)).IsDABimodule)
    (hB : (positiveCrossing m k S p).IsDABimodule) (hI : (inner S f).IsDABimodule)
    (hflat : IsFlatMinimum p (inner S f)) (hswap : HasSwap p (inner S f))
    (hM : HasMoves p (inner S f)) :
    HasMoves (p + 1) (nextMinimum (inner S f)) := by
  intro x y t a ha h1 h2 h3 h4 h5 h6
  obtain ⟨g, rfl⟩ := (nextGen_bijective (f := f) (S := S) hp hm).2 x
  obtain ⟨h, rfl⟩ := (nextGen_bijective (f := f) (S := S) hp hm).2 y
  rw [nextMinimum_op hp hm g h]
  exact cancel_hasMoves hp hm hI (stack_isDABimodule hp hm hA hB hI) hflat hswap hM g h t a ha h1
    h2 h3 h4 h5 h6

end MinimumStack

open MinimumStack in
/-- A minimum reads moves away from its legs. -/
theorem minimum_hasMoves
    (hcross : ∀ (T : Finset ℕ) (i : ℕ), 1 ≤ i → i + 1 ≤ m →
      (positiveCrossing m k T i).IsDABimodule) :
    ∀ c, 1 ≤ c → c + 1 ≤ m → ∀ S, S ⊆ Finset.Icc 1 m → (c ∈ S ↔ c + 1 ∉ S) →
      HasMoves c (reducedMinimumOver m k (minimumPoints c S) c S) := by
  intro c
  induction c with
  | zero => intro h; omega
  | succ p ih =>
    intro _ hm S hS hone
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · exact minimum_one_hasMoves
    · obtain ⟨h1, h2, h3⟩ := minimum_laws hcross p hp (by omega) (innerPoints p S)
        (innerPoints_subset hS hp hm) (innerPoints_legs hone)
      have h4 := ih hp (by omega) (innerPoints p S) (innerPoints_subset hS hp hm)
        (innerPoints_legs hone)
      rw [minimumPoints_innerPoints] at h1 h2 h3 h4
      rw [minimum_succ p hp]
      obtain ⟨f, hf⟩ := exists_eq_minimumOf m k (minimumPoints (p + 1) S) p (innerPoints p S)
      rw [hf] at h1 h2 h3 h4 ⊢
      exact nextMinimum_hasMoves hp hm (hcross _ _ (by omega) hm) (hcross _ _ hp (by omega)) h1
        h2 h3 h4

end BorderedKnot
