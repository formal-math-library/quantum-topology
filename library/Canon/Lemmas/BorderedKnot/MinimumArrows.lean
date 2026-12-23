/-
The arrows behind a minimum.
-/
import Canon.Lemmas.BorderedKnot.MinimumBalance
import Canon.Lemmas.BorderedKnot.MinimumMoves

/-!
# Arrows behind a minimum

The two kinds of pairs behind a minimum at `p` are joined by arrows with coefficient one: one
uses only units, the other the operation of the minimum on the two moves that swap its occupied
neighbour.  A move into a pair and a move out of it give that operation for `p + 1`.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.MinimumStack.op_westEast`, `BorderedKnot.MinimumStack.coeff_westWest`: the arrows.
* `BorderedKnot.MinimumStack.op_into_pair`, `BorderedKnot.MinimumStack.op_out_of_pair`,
  `BorderedKnot.MinimumStack.op_swap_direct`: the three operations along the swap.
-/

namespace BorderedKnot

open SliceAlgebra DAOperations

attribute [local instance] Classical.propDecidable

variable {m k i : ℕ} {S : Finset ℕ}

/-- The only steps without input from a side corner to a southern one. -/
theorem steps_nil_unique {X Y : CrossingState m k i} (hX : X.corner ≠ .south)
    (hY : Y.corner = .south) {E : PureElement m k (S.image (Equiv.swap i (i + 1)))}
    (hop : (positiveCrossing m k S i).op X [] Y = basisElem E)
    (steps : List (positiveCrossing m k S i).Step) (hfl : (steps.map fun s => s.1).flatten = [])
    (hc : (positiveCrossing m k S i).pathCoeff X steps Y ≠ 0) : steps = [([], E, Y)] := by
  rcases steps with _ | ⟨⟨u, b, Z⟩, r⟩
  · simp only [pathCoeff] at hc
    split_ifs at hc with e
    · exact absurd (e ▸ hY) hX
    · exact absurd rfl hc
  · simp only [pathCoeff] at hc
    obtain ⟨hb, hr⟩ := mul_ne_zero_iff.1 hc
    simp only [List.map_cons, List.flatten_cons, List.append_eq_nil_iff] at hfl
    obtain ⟨rfl, hfr⟩ := hfl
    obtain ⟨-, -, -, -, d, -, ⟨-, -, -, hZ⟩ | ⟨hl, -⟩ | ⟨hl, -⟩ | ⟨hl, -⟩⟩ :=
      positiveCrossing_coeff_cases hb
    · obtain ⟨-, hlen⟩ := south_stays r Z Y hZ hr (by simp [hfr]) (by simp [hfr])
      obtain rfl : r = [] := List.length_eq_zero_iff.1 (by rw [hlen, hfr]; rfl)
      obtain rfl : Z = Y := by
        simp only [pathCoeff] at hr
        split_ifs at hr with e
        · exact e
        · exact absurd rfl hr
      rw [eq_of_coeff_basisElem hop hb]
      rfl
    all_goals simp at hl

/-- The only steps on one input without exterior generators between corners other than south. -/
theorem side_steps_unique {X Y : CrossingState m k i} (hX : X.corner ≠ .south)
    (hY : Y.corner ≠ .south) {a : PureElement m k S} (ha : a.gens = ∅)
    {E : PureElement m k (S.image (Equiv.swap i (i + 1)))}
    (hop : (positiveCrossing m k S i).op X [a] Y = basisElem E)
    (steps : List (positiveCrossing m k S i).Step) (hfl : (steps.map fun s => s.1).flatten = [a])
    (hc : (positiveCrossing m k S i).pathCoeff X steps Y ≠ 0) : steps = [([a], E, Y)] := by
  rcases steps with _ | ⟨⟨u, b, Z⟩, r⟩
  · simp at hfl
  · simp only [pathCoeff] at hc
    obtain ⟨hb, hr⟩ := mul_ne_zero_iff.1 hc
    simp only [List.map_cons, List.flatten_cons] at hfl
    obtain ⟨-, -, -, -, d, -, ⟨rfl, -, -, hZ⟩ | ⟨hl, -, hh⟩ | ⟨-, -, hs, -⟩ | ⟨hl, -, hs, -⟩⟩ :=
      positiveCrossing_coeff_cases hb
    · rw [List.nil_append] at hfl
      exact absurd (south_stays r Z Y hZ hr (by simp [hfl, ha]) (by simp [hfl])).1 hY
    · obtain ⟨a', rfl⟩ := List.length_eq_one_iff.1 hl
      obtain ⟨rfl, hfr⟩ : a' = a ∧ (r.map fun s => s.1).flatten = [] := by simpa using hfl
      have hZ : Z.corner ≠ .south := fun e => hX (hh.2 e)
      rcases r with _ | ⟨⟨u', b', Z'⟩, r⟩
      · obtain rfl : Z = Y := by
          simp only [pathCoeff] at hr
          split_ifs at hr with e
          · exact e
          · exact absurd rfl hr
        rw [eq_of_coeff_basisElem hop hb]
        rfl
      · simp only [pathCoeff] at hr
        obtain ⟨hb', hr'⟩ := mul_ne_zero_iff.1 hr
        simp only [List.map_cons, List.flatten_cons, List.append_eq_nil_iff] at hfr
        obtain ⟨rfl, hfr⟩ := hfr
        obtain ⟨-, -, -, -, d, -, ⟨-, -, -, hZ'⟩ | ⟨hl', -⟩ | ⟨hl', -⟩ | ⟨hl', -⟩⟩ :=
          positiveCrossing_coeff_cases hb'
        · exact absurd (south_stays r Z' Y hZ' hr' (by simp [hfr]) (by simp [hfr])).1 hY
        all_goals simp at hl'
    · exact absurd hs hX
    · exact absurd hs hX

/-- The operation of a minimum on the two moves that swap its occupied neighbour. -/
def HasSwap {S₂ : Finset ℕ} (c : ℕ) (M : DAOperations (m - 2) (k - 1) S₂ m k S) : Prop :=
  ∀ x y, c + 1 ∈ (M.right x).1 → c - 1 ∉ (M.right x).1 →
    (M.right y).1 = insert (c - 1) ((M.right x).1.erase (c + 1)) →
    ∀ e₁ e₂ : PureElement m k S, IsMove (c + 1) e₁ → IsMove c e₂ →
      e₁.left = M.right x → e₁.right.1 = insert c ((M.right x).1.erase (c + 1)) →
      e₁.right = e₂.left → e₂.right = M.right y →
        coeff (M.op x [e₁, e₂] y) (PureElement.idem (M.left x)) = 1

namespace MinimumStack

variable {p : ℕ} {S₂ : Finset ℕ}
variable {f : {z : IdemState m k // IsPreferred m p z.1} →
  List (PureElement m k (innerPoints p S)) →
    {z : IdemState m k // IsPreferred m p z.1} → SliceAlgebra (m - 2) (k - 1) S₂}

/-- The crossing at `p + 1` of a generator. -/
abbrev upperCrossing (g : (stack (inner S f)).Gen) : CrossingState m k (p + 1) :=
  g.1.1.1.2

/-- The crossing at `p` of a generator. -/
abbrev lowerCrossing (g : (stack (inner S f)).Gen) : CrossingState m k p :=
  g.1.2

/-- The two crossings meet. -/
theorem meet (g : (stack (inner S f)).Gen) :
    (lowerCrossing g).lower = (upperCrossing g).upper :=
  g.2.symm

/-- A minimum state seen from its crossing. -/
theorem bottom_lower (g : (stack (inner S f)).Gen) : (upperCrossing g).lower = bottom g :=
  g.1.1.2.symm

/-- An idempotent passes through the minimum. -/
theorem inner_unit (hM : (inner S f).IsDABimodule) {g h : (stack (inner S f)).Gen}
    (hz : bottom g = bottom h) :
    (inner S f).op g.1.1.1.1 [PureElement.idem (upperCrossing g).lower] h.1.1.1.1 =
      basisElem (PureElement.idem ((stack (inner S f)).left g)) := by
  rw [show g.1.1.1.1 = h.1.1.1.1 from Subtype.ext hz, bottom_lower g, hz]
  refine (hM.unit_self h.1.1.1.1).trans ?_
  show _ = basisElem (PureElement.idem ((inner S f).left g.1.1.1.1))
  rw [show g.1.1.1.1 = h.1.1.1.1 from Subtype.ext hz]

/-- The arrow from west over east to north over south. -/
theorem op_westEast (hp : 1 ≤ p) (hm : p + 1 + 1 ≤ m) (hM : (inner S f).IsDABimodule)
    {g h : (stack (inner S f)).Gen} (hg : kind g = (.west, .east))
    (hh : kind h = (.north, .south)) (ht : top g = top h) :
    (stack (inner S f)).op g [] h = basisElem (PureElement.idem ((stack (inner S f)).left g)) := by
  have s := kind_spec g
  rw [hg] at s
  obtain ⟨s1, s2⟩ := s
  obtain ⟨hgA, hgB⟩ := Prod.ext_iff.1 hg
  obtain ⟨hhA, hhB⟩ := Prod.ext_iff.1 hh
  have hu : (lowerCrossing g).lower.1 = insert p ((top g).1.erase (p + 1)) :=
    (congrArg (fun q => Corner.lowerState p (top g).1 q) hgB :)
  have hv : (lowerCrossing h).lower.1 = (top g).1 := by
    rw [ht]; exact (congrArg (fun q => Corner.lowerState p (top h).1 q) hhB :)
  obtain ⟨e, el, er, he⟩ := exists_move (S := S.image (Equiv.swap p (p + 1)))
    (x := (lowerCrossing g).lower) (y := (lowerCrossing h).lower) (a := p + 1) (b := p) (t := p + 1)
    (by rw [hu]; simp) (by rw [hu]; simp) (by rw [hu, hv]; ext t; simp; grind)
    (Or.inl ⟨rfl, rfl⟩) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  have hB : (positiveCrossing m k S p).op (lowerCrossing g) [] (lowerCrossing h) = basisElem e :=
    positiveCrossing_op_nil (Or.inr hgB) hhB ht e el er
      (by rw [if_neg (show (lowerCrossing g).corner ≠ .west from hgB.trans_ne (by decide))]
          exact he)
  have hlow : (upperCrossing g).lower = (upperCrossing h).lower := by
    rw [bottom_lower, bottom_lower]
    refine Subtype.ext ?_
    rw [bottom_eq, bottom_eq, hg, hh, ← ht]
    ext t; simp [Corner.lowerState]; grind
  have hA : (positiveCrossing m k (betweenPoints p S) (p + 1)).op (upperCrossing g) [e]
      (upperCrossing h) = basisElem (PureElement.idem (upperCrossing g).lower) := by
    refine positiveCrossing_op_moves (hgA.trans_ne (by decide))
      e ⟨el.trans (meet g), er.trans (meet h)⟩ he.2 ?_ hlow fun t => ?_
    · rw [show (upperCrossing g).corner = .west from hgA,
        show (upperCrossing h).corner = .north from hhA, he.1, he.1]
      simp [crossingMoves]
    · rw [show (upperCrossing g).corner = .west from hgA,
        show (upperCrossing h).corner = .north from hhA, he.1, Equiv.swap_apply_def]
      simp [crossingShift, Corner.grading]
      split_ifs <;> omega
  refine (box_op_eq_of_unique [([], e, lowerCrossing h)] rfl (pathCoeff_single hB)
    fun st h1 h2 => steps_nil_unique (hgB.trans_ne (by decide))
      hhB hB st h1 h2).trans ?_
  refine (box_op_eq_of_unique [([e], PureElement.idem (upperCrossing g).lower, upperCrossing h)]
    rfl (pathCoeff_single hA) fun st h1 h2 => side_steps_unique
      (hgA.trans_ne (by decide))
      (hhA.trans_ne (by decide)) he.2 hA st h1 h2).trans ?_
  exact inner_unit hM (by rw [← bottom_lower, ← bottom_lower, hlow])

/-- The arrow from west over west to south over south. -/
theorem coeff_westWest (hp : 1 ≤ p) (hm : p + 1 + 1 ≤ m) (hswap : HasSwap p (inner S f))
    {g h : (stack (inner S f)).Gen} (hg : kind g = (.west, .west))
    (hh : kind h = (.south, .south)) (ht : top g = top h) :
    coeff ((stack (inner S f)).op g [] h) (PureElement.idem ((stack (inner S f)).left g)) = 1 := by
  have s := kind_spec g
  rw [hg] at s
  obtain ⟨s1, s2, s3⟩ := s
  obtain ⟨hgA, hgB⟩ := Prod.ext_iff.1 hg
  obtain ⟨hhA, hhB⟩ := Prod.ext_iff.1 hh
  have hu : (lowerCrossing g).lower.1 = insert p ((top g).1.erase (p - 1)) :=
    (congrArg (fun q => Corner.lowerState p (top g).1 q) hgB :)
  have hv : (lowerCrossing h).lower.1 = (top g).1 := by
    rw [ht]; exact (congrArg (fun q => Corner.lowerState p (top h).1 q) hhB :)
  have hu' : (upperCrossing g).upper.1 = insert p ((top g).1.erase (p - 1)) :=
    (congrArg Subtype.val (meet g)).symm.trans hu
  obtain ⟨e, el, er, he⟩ := exists_move (S := S.image (Equiv.swap p (p + 1)))
    (x := (lowerCrossing g).lower) (y := (lowerCrossing h).lower) (a := p - 1) (b := p) (t := p)
    (by rw [hu]; simp) (by rw [hu]; simp; omega) (by rw [hu, hv]; ext t; simp; grind)
    (Or.inr ⟨rfl, by omega⟩) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  have hB : (positiveCrossing m k S p).op (lowerCrossing g) [] (lowerCrossing h) = basisElem e :=
    positiveCrossing_op_nil (Or.inl hgB) hhB ht e el er
      (by rw [if_pos (show (lowerCrossing g).corner = .west from hgB)]; exact he)
  -- the middle of the two steps at the upper crossing
  have hfit : Corner.south.Fits (p + 1) (upperCrossing g).upper.1 := by
    rw [hu']; simp [Corner.Fits]; grind
  let Z : CrossingState m k (p + 1) :=
    ⟨(.south, (upperCrossing g).upper), ⟨by omega, hm⟩, hfit⟩
  have hzW : (upperCrossing g).lower.1 =
      insert (p + 1) ((upperCrossing g).upper.1.erase p) := by
    have := congrArg (fun q => Corner.lowerState (p + 1) (upperCrossing g).upper.1 q) hgA
    exact (this :).trans (by simp [Corner.lowerState])
  have hzS : (upperCrossing h).lower.1 = (upperCrossing h).upper.1 :=
    (congrArg (fun q => Corner.lowerState (p + 1) (upperCrossing h).upper.1 q) hhA :)
  have hhu : (upperCrossing h).upper.1 = (top g).1 :=
    (congrArg Subtype.val (meet h)).symm.trans hv
  obtain ⟨e₁, e1l, e1r, he₁⟩ := exists_move (S := innerPoints p S)
    (x := (upperCrossing g).lower) (y := Z.lower) (a := p) (b := p + 1) (t := p + 1)
    (by rw [hzW]; simp) (by rw [hzW, hu']; simp)
    (by rw [hzW]; show (upperCrossing g).upper.1 = _; rw [hu']; ext t; simp; grind)
    (Or.inr ⟨rfl, rfl⟩) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  obtain ⟨e₂, e2l, e2r, he₂⟩ := exists_move (S := innerPoints p S)
    (x := Z.lower) (y := (upperCrossing h).lower) (a := p - 1) (b := p) (t := p)
    (by show p ∈ (upperCrossing g).upper.1; rw [hu']; simp)
    (by show p - 1 ∉ (upperCrossing g).upper.1; rw [hu']; simp; omega)
    (by rw [hzS, hhu]; show _ = insert (p - 1) ((upperCrossing g).upper.1.erase p)
        rw [hu']; ext t; simp; grind)
    (Or.inr ⟨rfl, by omega⟩) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  have hA₁ : (positiveCrossing m k (betweenPoints p S) (p + 1)).op (upperCrossing g) [] Z =
      basisElem e₁ :=
    positiveCrossing_op_nil (Y := Z) (Or.inl hgA) rfl rfl e₁ e1l e1r
      (by rw [if_pos (show (upperCrossing g).corner = .west from hgA)]; exact he₁)
  have hA₂ : (positiveCrossing m k (betweenPoints p S) (p + 1)).op Z [e] (upperCrossing h) =
      basisElem e₂ := by
    refine positiveCrossing_op_south (X := Z) rfl hhA e ⟨el.trans (meet g), er.trans (meet h)⟩ he.2
      (by rw [he.1, he.1, if_neg (by omega), if_neg (by omega)]) e₂ e2l e2r he₂.2 fun t => ?_
    rw [he.1, he₂.1, Equiv.swap_apply_def]
    split_ifs <;> omega
  rw [show (stack (inner S f)).op g [] h = _ from box_op_eq_of_unique [([], e, lowerCrossing h)]
    rfl (pathCoeff_single hB) fun st h1 h2 => steps_nil_unique
      (hgB.trans_ne (by decide)) hhB hB st h1 h2]
  rw [show ((inner S f).box (positiveCrossing m k (betweenPoints p S) (p + 1))).op g.1.1
      ((positiveCrossing m k S p).outputsOf [([], e, lowerCrossing h)]) h.1.1 = _ from
    box_op_eq_of_unique [([], e₁, Z), ([e], e₂, upperCrossing h)] rfl ?_ ?_]
  · exact hswap g.1.1.1.1 h.1.1.1.1
      (by show p + 1 ∈ (bottom g).1; rw [← bottom_lower, hzW]; simp)
      (by show p - 1 ∉ (bottom g).1; rw [← bottom_lower, hzW, hu']; simp)
      (by show (bottom h).1 = insert (p - 1) ((bottom g).1.erase (p + 1))
          rw [← bottom_lower, ← bottom_lower, hzS, hhu, hzW, hu']; ext t; simp; grind)
      e₁ e₂ he₁ he₂ (e1l.trans (bottom_lower g))
      (by rw [e1r]; show (upperCrossing g).upper.1 = insert p ((bottom g).1.erase (p + 1))
          rw [← bottom_lower, hzW, hu']; ext t; simp; grind)
      (e1r.trans e2l.symm) (e2r.trans (bottom_lower h))
  · simp only [pathCoeff, if_true, hA₁, hA₂, mul_one]
    show Finsupp.single e₁ (1 : ZMod 2) e₁ * Finsupp.single e₂ (1 : ZMod 2) e₂ = 1
    rw [Finsupp.single_eq_same, Finsupp.single_eq_same, one_mul]
  · intro steps hfl hc
    simp only [outputsOf, List.map_cons, List.map_nil] at hfl
    rcases steps with _ | ⟨⟨u, b, Z₁⟩, r⟩
    · simp at hfl
    simp only [pathCoeff] at hc
    obtain ⟨hb, hr⟩ := mul_ne_zero_iff.1 hc
    simp only [List.map_cons, List.flatten_cons] at hfl
    obtain ⟨hcomp, -, -, -, d, -,
        ⟨rfl, -, -, hZ₁⟩ | ⟨hl, -, hside⟩ | ⟨-, -, hs, -⟩ | ⟨-, -, hs, -⟩⟩ :=
      positiveCrossing_coeff_cases hb
    · rw [List.nil_append] at hfl
      obtain rfl : Z₁ = Z := crossingState_ext hZ₁ (show Z₁.upper = _ from hcomp.symm)
      obtain ⟨-, hlen⟩ := south_stays r Z (upperCrossing h) rfl hr (by simp [hfl, he.2])
        (by simp [hfl])
      rw [hfl, List.length_singleton] at hlen
      obtain ⟨⟨u', b', Z₂⟩, rfl⟩ := List.length_eq_one_iff.1 hlen
      obtain rfl : u' = [e] := by simpa using hfl
      simp only [pathCoeff] at hr
      split_ifs at hr with hZ₂
      · subst hZ₂
        rw [mul_one] at hr
        rw [eq_of_coeff_basisElem hA₁ hb, eq_of_coeff_basisElem hA₂ hr]
      · exact absurd (mul_zero _) hr
    · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hl
      obtain ⟨rfl, -⟩ : a = e ∧ (r.map fun s => s.1).flatten = [] := by simpa using hfl
      exfalso
      have hW : (upperCrossing g).corner = .west := hgA
      have hZne : CrossingState.corner Z₁ ≠ .south := fun hs => by
        have := hside.2 hs
        rw [hW] at this; cases this
      apply hb
      simp only [positiveCrossing]
      rw [if_pos hcomp]
      unfold crossingOne
      rw [if_neg (by rw [hW]; decide), if_neg]
      · rfl
      · have hf := Z₁.2.2
        have hup : (CrossingState.upper Z₁).1 = (top g).1 :=
          (congrArg Subtype.val (hcomp.2.symm.trans er)).trans hv
        change (CrossingState.corner Z₁).Fits (p + 1) (CrossingState.upper Z₁).1 at hf
        rw [hup] at hf
        rw [hW, he.1, he.1]
        revert hf hZne
        cases CrossingState.corner Z₁ <;> simp [crossingMoves, Corner.Fits]
        grind
    · exact absurd (hgA.symm.trans hs) (by decide)
    · exact absurd (hgA.symm.trans hs) (by decide)

/-- The operation of a move into a pair. -/
theorem op_into_pair (hp : 1 ≤ p) (hm : p + 1 + 1 ≤ m) (hM : (inner S f).IsDABimodule)
    {g h : (stack (inner S f)).Gen} (hg : kind g = (.east, .south))
    (hh : kind h = (.north, .south)) (a : PureElement m k S) (ha : IsMove (p + 1 + 1) a)
    (hl : a.left = top g) (hr : a.right = top h)
    (hth : (top h).1 = insert (p + 1) ((top g).1.erase (p + 1 + 1))) :
    (stack (inner S f)).op g [a] h = basisElem (PureElement.idem ((stack (inner S f)).left g)) := by
  have s := kind_spec g
  rw [hg] at s
  obtain ⟨s1, s2, s3⟩ := s
  obtain ⟨hgA, hgB⟩ := Prod.ext_iff.1 hg
  obtain ⟨hhA, hhB⟩ := Prod.ext_iff.1 hh
  have hu : (lowerCrossing g).lower.1 = (top g).1 :=
    (congrArg (fun q => Corner.lowerState p (top g).1 q) hgB :)
  have hv : (lowerCrossing h).lower.1 = (top h).1 :=
    (congrArg (fun q => Corner.lowerState p (top h).1 q) hhB :)
  obtain ⟨o, ol, or', ho⟩ := exists_move (S := S.image (Equiv.swap p (p + 1)))
    (x := (lowerCrossing g).lower) (y := (lowerCrossing h).lower)
    (a := p + 1) (b := p + 1 + 1) (t := p + 1 + 1)
    (by rw [hu]; exact s3) (by rw [hu]; exact s2) (by rw [hu, hv, hth])
    (Or.inr ⟨rfl, rfl⟩) (Finset.mem_Icc.2 ⟨by omega, hm⟩)
  have hB : (positiveCrossing m k S p).op (lowerCrossing g) [a] (lowerCrossing h) =
      basisElem o := by
    refine positiveCrossing_op_south hgB hhB a ⟨hl, hr⟩ ha.2
      (by rw [ha.1, ha.1, if_neg (by omega), if_neg (by omega)]) o ol or' ho.2 fun t => ?_
    rw [ha.1, ho.1, Equiv.swap_apply_def]
    split_ifs <;> omega
  have hlow : (upperCrossing g).lower = (upperCrossing h).lower := by
    rw [bottom_lower, bottom_lower]
    refine Subtype.ext ?_
    rw [bottom_eq, bottom_eq, hg, hh, hth]
    rfl
  have hA : (positiveCrossing m k (betweenPoints p S) (p + 1)).op (upperCrossing g) [o]
      (upperCrossing h) = basisElem (PureElement.idem (upperCrossing g).lower) := by
    refine positiveCrossing_op_moves (hgA.trans_ne (by decide))
      o ⟨ol.trans (meet g), or'.trans (meet h)⟩ ho.2 ?_ hlow fun t => ?_
    · rw [show (upperCrossing g).corner = .east from hgA,
        show (upperCrossing h).corner = .north from hhA, ho.1, ho.1]
      simp [crossingMoves]
    · rw [show (upperCrossing g).corner = .east from hgA,
        show (upperCrossing h).corner = .north from hhA, ho.1, Equiv.swap_apply_def]
      simp [crossingShift, Corner.grading]
      split_ifs <;> omega
  refine (box_op_eq_of_unique [([a], o, lowerCrossing h)] rfl (pathCoeff_single hB) ?_).trans ?_
  · intro st h1 h2
    obtain ⟨-, hlen⟩ := south_stays st _ _ hgB h2 (by simp [h1, ha.2]) (by simp [h1])
    rw [h1] at hlen
    simp at hlen
    obtain ⟨⟨u, b, Z⟩, rfl⟩ := List.length_eq_one_iff.1 hlen
    obtain rfl : u = [a] := by simpa using h1
    simp only [pathCoeff] at h2
    split_ifs at h2 with hZ
    · subst hZ
      rw [mul_one] at h2
      rw [eq_of_coeff_basisElem hB h2]
    · exact absurd (mul_zero _) h2
  refine (box_op_eq_of_unique [([o], PureElement.idem (upperCrossing g).lower, upperCrossing h)]
    rfl (pathCoeff_single hA) fun st h1 h2 => side_steps_unique
      (hgA.trans_ne (by decide))
      (hhA.trans_ne (by decide)) ho.2 hA st h1 h2).trans ?_
  exact inner_unit hM (by rw [← bottom_lower, ← bottom_lower, hlow])

/-- The operation of a move out of a pair. -/
theorem op_out_of_pair (hM : (inner S f).IsDABimodule) {g h : (stack (inner S f)).Gen}
    (hg : kind g = (.west, .east)) (hh : kind h = (.west, .north)) (a : PureElement m k S)
    (ha : IsMove (p + 1) a) (hl : a.left = top g) (hr : a.right = top h)
    (hth : (top h).1 = insert p ((top g).1.erase (p + 1))) :
    (stack (inner S f)).op g [a] h = basisElem (PureElement.idem ((stack (inner S f)).left g)) := by
  obtain ⟨hgA, hgB⟩ := Prod.ext_iff.1 hg
  obtain ⟨hhA, hhB⟩ := Prod.ext_iff.1 hh
  have hlow : (lowerCrossing g).lower = (lowerCrossing h).lower := Subtype.ext
    (((congrArg (fun q => Corner.lowerState p (top g).1 q) hgB :).trans hth.symm).trans
      (congrArg (fun q => Corner.lowerState p (top h).1 q) hhB).symm)
  have hAB : g.1.1.1.2 = h.1.1.1.2 :=
    crossingState_ext (hgA.trans hhA.symm) ((meet g).symm.trans (hlow.trans (meet h)))
  have hB : (positiveCrossing m k S p).op (lowerCrossing g) [a] (lowerCrossing h) =
      basisElem (PureElement.idem (lowerCrossing g).lower) := by
    refine positiveCrossing_op_moves (hgB.trans_ne (by decide))
      a ⟨hl, hr⟩ ha.2 ?_ hlow fun t => ?_
    · rw [show (lowerCrossing g).corner = .east from hgB,
        show (lowerCrossing h).corner = .north from hhB, ha.1, ha.1]
      simp [crossingMoves]
    · rw [show (lowerCrossing g).corner = .east from hgB,
        show (lowerCrossing h).corner = .north from hhB, ha.1, Equiv.swap_apply_def]
      simp [crossingShift, Corner.grading]
      split_ifs <;> omega
  have hA : (positiveCrossing m k (betweenPoints p S) (p + 1)).op (upperCrossing g)
      [PureElement.idem (lowerCrossing g).lower] (upperCrossing h) =
        basisElem (PureElement.idem (upperCrossing g).lower) := by
    rw [show upperCrossing h = upperCrossing g from hAB.symm, meet g]
    exact positiveCrossing_unit_self _
  refine (box_op_eq_of_unique [([a], PureElement.idem (lowerCrossing g).lower, lowerCrossing h)]
    rfl (pathCoeff_single hB) fun st h1 h2 => side_steps_unique
      (hgB.trans_ne (by decide))
      (hhB.trans_ne (by decide)) ha.2 hB st h1 h2).trans ?_
  refine (box_op_eq_of_unique
    [([PureElement.idem (lowerCrossing g).lower], PureElement.idem (upperCrossing g).lower,
      upperCrossing h)] rfl (pathCoeff_single hA) fun st h1 h2 => side_steps_unique
      (hgA.trans_ne (by decide))
      (hhA.trans_ne (by decide)) rfl hA st h1 h2).trans ?_
  exact inner_unit hM (by rw [← bottom_lower, ← bottom_lower]; exact congrArg _ hAB)

/-- The two moves do not act directly. -/
theorem op_swap_direct {g h : (stack (inner S f)).Gen} (hg : kind g = (.east, .south))
    (hh : kind h = (.west, .north)) (a a' : PureElement m k S) (ha : IsMove (p + 1 + 1) a)
    (ha' : IsMove (p + 1) a') : (stack (inner S f)).op g [a, a'] h = 0 := by
  obtain ⟨-, hgB⟩ := Prod.ext_iff.1 hg
  obtain ⟨-, hhB⟩ := Prod.ext_iff.1 hh
  refine box_op_eq_zero fun st h1 => by_contra fun h2 => ?_
  rcases st with _ | ⟨⟨u, b, Z⟩, r⟩
  · simp at h1
  simp only [pathCoeff] at h2
  obtain ⟨hb, hr⟩ := mul_ne_zero_iff.1 h2
  simp only [List.map_cons, List.flatten_cons] at h1
  have hmem : ∀ c ∈ u, c.gens = ∅ := fun c hc => by
    have hm : c ∈ [a, a'] := h1 ▸ List.mem_append_left _ hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact ha.2
    · exact ha'.2
  rcases south_step hgB hb hmem with ⟨hu, hZ, -⟩ | ⟨c, c', rfl, hne⟩
  · obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 hu
    obtain ⟨rfl, hfr⟩ : c = a ∧ (r.map fun s => s.1).flatten = [a'] := by simpa using h1
    have hY := (south_stays r Z _ hZ hr (by simp [hfr, ha'.2]) (by simp [hfr])).1
    exact absurd (hY.symm.trans hhB) (by decide)
  · obtain ⟨rfl, rfl, -⟩ : c = a ∧ c' = a' ∧ (r.map fun s => s.1).flatten = [] := by
      simpa using h1
    exact hne (by rw [ha.1, ha.1, if_neg (by omega), if_neg (by omega)])

end MinimumStack

end BorderedKnot
