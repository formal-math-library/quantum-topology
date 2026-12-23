/-
Tests for double twist knots and twist knots.
-/
import Canon.Knot.DoubleTwist
import Canon.Braid.ClosureDiagram
import Canon.Diagram.Alternating
import Canon.Diagram.Linking.Sanity
import Canon.Diagram.Presents.Sanity
import Canon.Diagram.Rational.Sanity
import Canon.Diagram.Witnesses.Standard
import Canon.Knot.FigureEight
import Canon.Knot.SmallTwistKnots
import Canon.Knot.SphereMirror.Sanity
import Canon.Knot.Standard
import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.ClosedBraid.FigureEight
import Canon.Lemmas.Braid.ClosedBraid.Stabilisation
import Canon.Lemmas.Braid.ClosedBraid.WellDefined
import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.Braid.Stabilisation
import Canon.Lemmas.Diagram.Descending
import Canon.Lemmas.Diagram.HopfProjection
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.PresentsIso
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.Diagram.RationalShift
import Canon.Lemmas.Knot.DescendingTrefoil
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.TwistKnotJones
import Canon.Lemmas.Knot.TwistKnotPlats

/-!
# Tests for `Canon.Knot.DoubleTwist`

The diagram of `J(k, l)` has `|k| + |l|` crossings.  With both bands right-handed the diagram of
`J(2, 2)` is not alternating, and the diagram of `J(2, -2)` is the standard diagram of the
figure-eight knot.  The diagrams of `J(1, -2)` and `J(-2, 1)` are the standard diagram of the
left-handed trefoil, those of `J(2, -1)` and `J(-1, 2)` that of the right-handed trefoil; hence
the trefoil knots of the 3-sphere are double twist knots, and the figure-eight knot is the double
twist knot `J(2, -2)`.  The diagram of `J(2, 1)` is the standard diagram of the trefoil with one
crossing changed, and the unknot is `J(2, 1)`.

A double twist link `J(k, l)` has as many components as its diagram: it is a knot exactly when
`k` or `l` is even and a link of two components when `k` and `l` are both odd, a 2-bridge diagram
having at most two components; no knot is `J(k, l)` with `k` and `l` both odd, and no link of two
components is `J(2, l)`.  The Hopf link is the double twist link `J(1, -1)`, and also `J(-1, 1)`,
as is every closed braid of `σ₀²` on two strands; it is not `J(1, 1)`, in whose diagram one
component passes over the other at both crossings, nor the knot `J(2, -2)`.

The sign of the second number matters.  The diagram of `J(2, 2)`, with both bands right-handed,
is the closure diagram of the braid `σ₀⁻¹ σ₁⁻¹ σ₀⁻¹ σ₁⁻¹` on three strands, whose four crossings are
negative: the knot `J(2, 2)` is the left-handed trefoil, with Jones polynomial
`-t ^ (-4) + t ^ (-3) + t ^ (-1)`, and it is neither the figure-eight knot nor the right-handed
trefoil.  The mirror image of `J(k, l)` is `J(-k, -l)`: that of the left-handed trefoil is the
right-handed trefoil `J(-2, -2)`, and the figure-eight knot `J(2, -2)` is also `J(-2, 2)`.  The
knots with the 2-bridge diagram of the list `[k, l]`, which is alternating when `k` and `l` have
the same sign, are the knots `J(k, -l)`; in the notation of the sources that write `J(k, l)` for
that diagram the values proved here read: `J(2, 2)` is the figure-eight knot, `J(2, 3)` and
`J(2, 4)` are the knots `5_2` and `6_1`, `J(2, 1)` and `J(2, -2)` are trefoils, and `J(2, -1)` is
the unknot.  A double twist knot whose diagram has at most two crossings is trivial.

The diagram of the twist knot `K_p`, with `p` full twists, has `2 |p| + 2` crossings and, for
`p = 2, 1, -1, -2`, writhe `-2 - 2 p`: the clasp is negative.  It is alternating for `p = -1` and
`p = -2`, and not for `p = 1` and `p = 2`.  The twist knot `K_{-1}` is the figure-eight knot, a
twist knot `K_0` is trivial, `K_1` is the left-handed trefoil, and `K_{-2}` is an explicit knot
`6_1`.  The Jones polynomial tells them apart: the unknot and the left-handed trefoil are not
`K_{-1}`, the figure-eight knot and the right-handed trefoil are not `K_1`, and `K_2` is neither
the knot `6_1` nor its mirror image.  On every diagram of `K_{-2}`, `K_{-1}`, `K_1` and `K_2` the
Jones polynomial is that of a knot `6_1`, of the figure-eight knot, of the left-handed trefoil
and of a knot `5_2`: the twist knots with `p > 0` full twists, whose diagrams are not
alternating, are the twist knots with `2 p + 1` crossings of the table, and no knot is both
`K_2` and `K_{-2}`.  The mirror image of the figure-eight knot is again `K_{-1}`, while that of
the knot `6_1` is not `K_{-2}`.
-/

namespace Knot.DoubleTwistSanity

open scoped Manifold

open Diagram Diagram.Example Braid

/-! ### The diagrams -/

/-- A band of `n` crossings added on the right of a tangle diagram adds `n` crossings. -/
theorem numCrossings_iterate_hTwist (b : Bool) (n : ℕ) (T : TangleB.PD 2 2) :
    ((hTwist b)^[n] T).numCrossings = T.numCrossings + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change ((hTwist b)^[n] T).numCrossings + 1 = _
    rw [ih, add_assoc]

/-- A band of `n` crossings added on top of a tangle diagram adds `n` crossings. -/
theorem numCrossings_iterate_vTwist (b : Bool) (n : ℕ) (T : TangleB.PD 2 2) :
    ((vTwist b)^[n] T).numCrossings = T.numCrossings + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change ((vTwist b)^[n] T).numCrossings + 1 = _
    rw [ih, add_assoc]

/-- The diagram of `J(k, l)` has `|k| + |l|` crossings. -/
theorem numCrossings_doubleTwistDiagram (k l : ℤ) :
    (doubleTwistDiagram k l).numCrossings = k.natAbs + l.natAbs := by
  change ((vTwist (decide (0 < k)))^[k.natAbs]
    ((hTwist (decide (0 < -l)))^[(-l).natAbs] zeroTangle)).numCrossings = _
  rw [numCrossings_iterate_vTwist, numCrossings_iterate_hTwist, Int.natAbs_neg]
  change 0 + l.natAbs + k.natAbs = _
  omega

/-- The diagram of the twist knot `K_p` has `2 |p| + 2` crossings: `2 |p|` in the full twists
and two in the clasp. -/
theorem numCrossings_twistKnotDiagram (p : ℤ) :
    (twistKnotDiagram p).numCrossings = 2 * p.natAbs + 2 := by
  rw [twistKnotDiagram, numCrossings_doubleTwistDiagram, Int.natAbs_mul]
  change 2 + 2 * p.natAbs = _
  omega

set_option maxRecDepth 100000 in
/-- The diagram of `J(2, -2)` is the standard diagram of the figure-eight knot. -/
theorem doubleTwistDiagram_two_neg_two : (doubleTwistDiagram 2 (-2)).Iso Example.figureEight := by
  decide

/-- The diagram of `J(2, -2)`, whose bands have opposite handedness, is alternating. -/
theorem isAlternating_doubleTwistDiagram_two_neg_two :
    (doubleTwistDiagram 2 (-2)).IsAlternating := by
  decide

/-- The diagram of `J(2, 2)`, whose bands are both right-handed, is not alternating. -/
theorem not_isAlternating_doubleTwistDiagram_two_two :
    ¬ (doubleTwistDiagram 2 2).IsAlternating := by
  decide

/-- The diagram of `J(1, -2)` is the standard diagram of the left-handed trefoil. -/
theorem doubleTwistDiagram_one_neg_two : (doubleTwistDiagram 1 (-2)).Iso trefoilLeft := by
  decide

/-- The diagram of `J(-2, 1)` is the standard diagram of the left-handed trefoil. -/
theorem doubleTwistDiagram_neg_two_one : (doubleTwistDiagram (-2) 1).Iso trefoilLeft := by
  decide

/-- The diagram of `J(2, -1)` is the standard diagram of the right-handed trefoil. -/
theorem doubleTwistDiagram_two_neg_one : (doubleTwistDiagram 2 (-1)).Iso trefoilRight := by
  decide

/-- The diagram of `J(-1, 2)` is the standard diagram of the right-handed trefoil. -/
theorem doubleTwistDiagram_neg_one_two : (doubleTwistDiagram (-1) 2).Iso trefoilRight := by
  decide

set_option maxRecDepth 100000 in
/-- The diagram of the twist knot `K_{-1}` is the standard diagram of the figure-eight knot. -/
theorem twistKnotDiagram_neg_one : (twistKnotDiagram (-1)).Iso Example.figureEight := by
  decide

set_option maxRecDepth 100000 in
/-- The diagrams of the twist knots `K_{-1}` and `K_{-2}`, whose full twists are twisted against
the clasp, are alternating; those of `K_1` and `K_2`, whose full twists are twisted the same way
as the clasp, are not. -/
theorem isAlternating_twistKnotDiagram :
    (twistKnotDiagram (-1)).IsAlternating ∧ (twistKnotDiagram (-2)).IsAlternating ∧
      ¬ (twistKnotDiagram 1).IsAlternating ∧ ¬ (twistKnotDiagram 2).IsAlternating := by
  decide

set_option maxRecDepth 100000 in
/-- The diagrams of `J(2, 2)`, `J(2, -2)` and `J(4, 4)` have one component, those of `J(1, 1)`,
`J(3, 1)` and `J(3, -1)` have two. -/
theorem numComponents_doubleTwistDiagram :
    (doubleTwistDiagram 2 2).numComponentsB = 1 ∧ (doubleTwistDiagram 2 (-2)).numComponentsB = 1 ∧
      (doubleTwistDiagram 4 4).numComponentsB = 1 ∧ (doubleTwistDiagram 1 1).numComponentsB = 2 ∧
      (doubleTwistDiagram 3 1).numComponentsB = 2 ∧
      (doubleTwistDiagram 3 (-1)).numComponentsB = 2 := by
  decide

/-- The parity rule: the diagram of `J(k, l)` has one component exactly when `k` or `l` is
even. -/
theorem numComponents_doubleTwistDiagram_eq_one_iff (k l : ℤ) :
    (doubleTwistDiagram k l).numComponentsB = 1 ↔ Even k ∨ Even l := by
  rw [doubleTwistDiagram, numComponents_twoBridge_eq_one_iff]
  change Odd (k * (-l * 1 + 0) + 1) ↔ _
  rw [mul_one, add_zero, mul_neg, odd_add_one, even_neg, Int.even_mul]

/-- When `k` and `l` are both odd the diagram of `J(k, l)` has more than one component. -/
theorem one_lt_numComponents_doubleTwistDiagram {k l : ℤ} (hk : Odd k) (hl : Odd l) :
    1 < (doubleTwistDiagram k l).numComponentsB := by
  refine one_lt_numComponents_twoBridge [k, -l] ?_
  change Even (k * (-l * 1 + 0) + 1)
  rw [mul_one, add_zero, mul_neg]
  exact (hk.mul hl).neg.add_one

set_option maxRecDepth 100000 in
/-- The diagram of `J(2, 1)`, whose bands are both right-handed, is the standard diagram of the
trefoil with one crossing changed. -/
theorem descendingCode_iso_doubleTwistDiagram_two_one :
    descendingCode.Iso (doubleTwistDiagram 2 1) := by
  decide

/-- The diagram of `J(2, 2)`, whose bands are both right-handed, is the closure diagram of the
braid `σ₀⁻¹ σ₁⁻¹ σ₀⁻¹ σ₁⁻¹` on three strands, with four negative crossings. -/
theorem closureDiagram_iso_doubleTwistDiagram_two_two :
    (closureDiagram (n := 3) [(0, false), (1, false), (0, false), (1, false)]).Iso
      (doubleTwistDiagram 2 2) := by
  decide +kernel

/-- The diagram of `J(-2, -2)`, whose bands are both left-handed, is the closure diagram of the
braid `σ₀ σ₁ σ₀ σ₁` on three strands, with four positive crossings. -/
theorem closureDiagram_iso_doubleTwistDiagram_neg_two_neg_two :
    (closureDiagram (n := 3) [(0, true), (1, true), (0, true), (1, true)]).Iso
      (doubleTwistDiagram (-2) (-2)) := by
  decide +kernel

/-- The diagram of `J(-2, 2)` is the closure diagram of the braid `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` on three
strands. -/
theorem closureDiagram_iso_doubleTwistDiagram_neg_two_two :
    (closureDiagram (n := 3) [(0, true), (1, false), (0, true), (1, false)]).Iso
      (doubleTwistDiagram (-2) 2) := by
  decide +kernel

/-- The writhe of a code with one component does not depend on the orientation, and is the sum of
the signs read from a table of the arcs and a table of the directions of the darts for one
orientation.  All hypotheses can be decided by computation. -/
theorem writhe_eq_of_tables (D : PD) (E : List (ℕ × ℕ)) (O : List Bool) (v : ℤ)
    (h : (∀ d, D.edge d = D.edgeOfTable E d) ∧
      (∀ d : D.Dart, PD.outOfTable O (D.edgeOfTable E d) = !PD.outOfTable O d) ∧
      (∀ d : D.Dart, PD.outOfTable O (D.opp d) = !PD.outOfTable O d) ∧
      D.componentsOf (D.edgeOfTable E) = 1 ∧
      (∑ c : D.Crossing, if ((PD.outOfTable O (c, 0) == PD.outOfTable O (c, 1)) !=
        D.oddOver c) = true then (1 : ℤ) else -1) = v)
    (o : D.Orientation) : D.writhe o = v := by
  obtain ⟨he, h_edge, h_opp, h1, hv⟩ := h
  have hcomp : D.numComponentsB = 1 := (D.numComponents_eq_componentsOf he).trans h1
  let o₀ : D.Orientation :=
    ⟨PD.outOfTable O, fun d => by rw [he d]; exact h_edge d, h_opp, o.loopDir⟩
  rw [← hv]
  unfold PD.writhe
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [D.sign_eq_of_numComponents_eq_one hcomp o o₀ c]
  rfl

/-- The diagram of the twist knot `K_p` has writhe `-2 - 2 p` for `p = 2, 1, -1, -2`, whatever
its orientation: the two crossings of the clasp are negative, and the `2 |p|` crossings of the
full twists are negative for `p > 0` and positive for `p < 0`. -/
theorem writhe_twistKnotDiagram :
    (∀ o, (twistKnotDiagram 2).writhe o = -2 - 2 * 2) ∧
      (∀ o, (twistKnotDiagram 1).writhe o = -2 - 2 * 1) ∧
      (∀ o, (twistKnotDiagram (-1)).writhe o = -2 - 2 * -1) ∧
      (∀ o, (twistKnotDiagram (-2)).writhe o = -2 - 2 * -2) :=
  ⟨writhe_eq_of_tables _ TwistKnotJones.arcsSix TwistKnotJones.outSix _ (by decide +kernel),
    writhe_eq_of_tables _ TwistKnotJones.arcsFour TwistKnotJones.outFour _ (by decide +kernel),
    writhe_eq_of_tables _ TwistKnotJones.arcsFour TwistKnotJones.outFour _ (by decide +kernel),
    writhe_eq_of_tables _ TwistKnotJones.arcsSix TwistKnotJones.outSix _ (by decide +kernel)⟩

/-! ### Exactly two components -/

/-- An arc of a tangle diagram that joins two end points meets no crossing: the only points
joined to one of its ends are its two ends. -/
theorem eq_or_eq_of_joined_end (T : TangleB.PD 2 2) {e e' : Fin 2 ⊕ Fin 2}
    (he : T.edge (Sum.inr e) = Sum.inr e')
    {x : (Fin T.numCrossings × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)}
    (hx : Joined T.edge (Sum.inr e) x) : x = Sum.inr e ∨ x = Sum.inr e' := by
  have he' : T.edge (Sum.inr e') = Sum.inr e := by rw [← he, T.edge_edge]
  have key : ∀ x y, Joined T.edge x y →
      ((x = Sum.inr e ∨ x = Sum.inr e') ↔ (y = Sum.inr e ∨ y = Sum.inr e')) := by
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
      rcases hxy with rfl | ⟨c, i, rfl, rfl⟩
      · constructor
        · rintro (rfl | rfl)
          · exact Or.inr he
          · exact Or.inl he'
        · rintro (hh | hh)
          · right
            rw [← T.edge_edge x, hh, he]
          · left
            rw [← T.edge_edge x, hh, he']
      · simp
    | refl x => exact Iff.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  exact (key _ _ hx).1 (Or.inl rfl)

/-- If, after the ends `e₁` and `e₁'` of a tangle diagram are joined, the ends `e₂` and `e₂'` are
the two ends of one arc, then the arc of the tangle diagram at `e₂` ends at an end point. -/
theorem exists_edge_end_of_detach (T : TangleB.PD 2 2) {e₁ e₁' e₂ e₂' : Fin 2 ⊕ Fin 2}
    (h : [e₁, e₁', e₂, e₂'].Nodup)
    (hB : detach T.edge (Sum.inr e₁) (Sum.inr e₁') (Sum.inr e₂) = Sum.inr e₂') :
    ∃ e, T.edge (Sum.inr e₂) = Sum.inr e := by
  have hn := h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hn
  rcases hx : T.edge (Sum.inr e₂) with d | e
  · exfalso
    have h1 : Equiv.swap (Sum.inr e₁) (T.edge (Sum.inr e₁')) (Sum.inr e₂) = Sum.inr e₂ :=
      Equiv.swap_apply_of_ne_of_ne (by simp [Ne.symm hn.1.2.1]) fun hh => by
        have h3 := congrArg T.edge hh
        rw [T.edge_edge, hx] at h3
        simp at h3
    have h2 : Equiv.swap (Sum.inr e₁) (T.edge (Sum.inr e₁')) (Sum.inl d) = Sum.inl d :=
      Equiv.swap_apply_of_ne_of_ne (by simp) fun hh => by
        have h3 := congrArg T.edge (hx.trans hh)
        rw [T.edge_edge, T.edge_edge] at h3
        exact hn.2.1.1 (Sum.inr_injective h3).symm
    have h4 : detach T.edge (Sum.inr e₁) (Sum.inr e₁') (Sum.inr e₂) = Sum.inl d := by
      show Equiv.swap (Sum.inr e₁) (T.edge (Sum.inr e₁'))
        (T.edge (Equiv.swap (Sum.inr e₁) (T.edge (Sum.inr e₁')) (Sum.inr e₂))) = Sum.inl d
      rw [h1, hx, h2]
    rw [h4] at hB
    simp at hB
  · exact ⟨e, by first | exact hx | rfl⟩

/-- **A closure with at most two components.**  Let a tangle diagram with four ends have no closed
components and a colouring by two colours in which points of the same colour are joined.  Then
every closure of it has at most two components. -/
theorem numComponents_closeUp_le_two (T : TangleB.PD 2 2)
    {e₁ e₁' e₂ e₂' : Fin 2 ⊕ Fin 2} (h : [e₁, e₁', e₂, e₂'].Nodup)
    (hadj : TangleB.PD.boundaryEquiv 2 2 e₁' ≠ TangleB.PD.boundaryEquiv 2 2 e₁ + 2)
    (hl : T.loops = 0)
    {χ : (Fin T.numCrossings × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → ZMod 2}
    (hc : ∀ x y, χ x = χ y → Joined T.edge x y) :
    (closeUp T e₁ e₁' e₂ e₂' h hadj).numComponentsB ≤ 2 := by
  have hn := h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hn
  -- darts of one colour lie on one component
  have hDD : ∀ d d' : Fin T.numCrossings × ZMod 4, χ (Sum.inl d) = χ (Sum.inl d') →
      (closeUp T e₁ e₁' e₂ e₂' h hadj).componentOf d =
        (closeUp T e₁ e₁' e₂ e₂' h hadj).componentOf d' :=
    fun d d' hd => by
      have hJ : ∀ x y, Joined T.edge x y → Relation.EqvGen (fun x y => y = T.edge x ∨
          ((∃ c i, x = Sum.inl (c, i) ∧ y = Sum.inl (c, i + 2)) ∨
            (x = Sum.inr e₂ ∧ y = Sum.inr e₂')) ∨ (x = Sum.inr e₁ ∧ y = Sum.inr e₁')) x y :=
        fun x y hxy => by
          induction hxy with
          | rel x y hh =>
            rcases hh with hh | hh
            · exact Relation.EqvGen.rel _ _ (Or.inl hh)
            · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl (Or.inl hh)))
          | refl x => exact Relation.EqvGen.refl _
          | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
          | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
      exact componentOf_closeUp_eq T h hadj (hJ _ _ (hc _ _ hd))
  -- the number of curves without crossings
  have hloops : (closeUp T e₁ e₁' e₂ e₂' h hadj).loops =
      (if T.edge (Sum.inr e₁) = Sum.inr e₁' then 1 else 0) +
        if detach T.edge (Sum.inr e₁) (Sum.inr e₁') (Sum.inr e₂) = Sum.inr e₂' then 1 else 0 := by
    show T.loops + (if T.edge (Sum.inr e₁) = Sum.inr e₁' then 1 else 0) +
      (if detach T.edge (Sum.inr e₁) (Sum.inr e₁') (Sum.inr e₂) = Sum.inr e₂' then 1 else 0) = _
    rw [hl, zero_add]
  have two : ∀ a b c : ZMod 2, a ≠ b → c = a ∨ c = b := by decide
  have two' : ∀ a b c : ZMod 2, a ≠ c → b ≠ c → a = b := by decide
  have three : ∀ a b c : ZMod 2, a = b ∨ a = c ∨ b = c := by decide
  -- if there is a curve without crossings, all darts lie on one component
  have hLD : ∀ (_ : Fin (closeUp T e₁ e₁' e₂ e₂' h hadj).loops)
      (d d' : Fin T.numCrossings × ZMod 4),
      (closeUp T e₁ e₁' e₂ e₂' h hadj).componentOf d =
        (closeUp T e₁ e₁' e₂ e₂' h hadj).componentOf d' := by
    intro k d d'
    obtain ⟨e, e', he⟩ : ∃ e e', T.edge (Sum.inr e) = Sum.inr e' := by
      by_cases hA : T.edge (Sum.inr e₁) = Sum.inr e₁'
      · exact ⟨_, _, hA⟩
      · by_cases hB : detach T.edge (Sum.inr e₁) (Sum.inr e₁') (Sum.inr e₂) = Sum.inr e₂'
        · obtain ⟨e, he⟩ := exists_edge_end_of_detach T h hB
          exact ⟨_, _, he⟩
        · have := lt_of_lt_of_eq k.isLt hloops
          rw [if_neg hA, if_neg hB] at this
          omega
    have hfree : ∀ x : Fin T.numCrossings × ZMod 4, χ (Sum.inl x) ≠ χ (Sum.inr e) :=
      fun x hx => by
        have := eq_or_eq_of_joined_end T he (hc _ _ hx.symm)
        simp at this
    exact hDD d d' (two' _ _ _ (hfree d) (hfree d'))
  -- if there are two curves without crossings, there is no dart
  have hLL : ∀ k k' : Fin (closeUp T e₁ e₁' e₂ e₂' h hadj).loops, k ≠ k' →
      Fin T.numCrossings × ZMod 4 → False := by
    intro k k' hkk d
    have hkv : k.val ≠ k'.val := fun hv => hkk (Fin.ext hv)
    have h1 := lt_of_lt_of_eq k.isLt hloops
    have h2 := lt_of_lt_of_eq k'.isLt hloops
    have hA : T.edge (Sum.inr e₁) = Sum.inr e₁' := by
      by_contra hcon
      rw [if_neg hcon] at h1 h2
      split_ifs at h1 h2 <;> omega
    have hB : detach T.edge (Sum.inr e₁) (Sum.inr e₁') (Sum.inr e₂) = Sum.inr e₂' := by
      by_contra hcon
      rw [if_neg hcon, if_pos hA] at h1 h2
      omega
    obtain ⟨e, he⟩ := exists_edge_end_of_detach T h hB
    have hne : χ (Sum.inr e₁) ≠ χ (Sum.inr e₂) := fun hh => by
      have := eq_or_eq_of_joined_end T hA (hc _ _ hh)
      simp [Ne.symm hn.1.2.1, Ne.symm hn.2.1.1] at this
    rcases two _ _ (χ (Sum.inl d)) hne with hd | hd
    · have := eq_or_eq_of_joined_end T hA (hc _ _ hd.symm)
      simp at this
    · have := eq_or_eq_of_joined_end T he (hc _ _ hd.symm)
      simp at this
  have hle : (closeUp T e₁ e₁' e₂ e₂' h hadj).loops ≤ 2 := by
    rw [hloops]
    split_ifs <;> omega
  rw [← PD.card_component]
  by_contra hcon
  rw [not_le, Fintype.two_lt_card_iff] at hcon
  obtain ⟨a, b, c, hab, hac, hbc⟩ := hcon
  rcases PD.exists_eq_componentOf_or_loopComponent _ a with ⟨da, rfl⟩ | ⟨ka, rfl⟩ <;>
    rcases PD.exists_eq_componentOf_or_loopComponent _ b with ⟨db, rfl⟩ | ⟨kb, rfl⟩ <;>
    rcases PD.exists_eq_componentOf_or_loopComponent _ c with ⟨dc, rfl⟩ | ⟨kc, rfl⟩
  · rcases three (χ (Sum.inl da)) (χ (Sum.inl db)) (χ (Sum.inl dc)) with hh | hh | hh
    · exact hab (hDD _ _ hh)
    · exact hac (hDD _ _ hh)
    · exact hbc (hDD _ _ hh)
  · exact hab (hLD kc da db)
  · exact hac (hLD kb da dc)
  · exact hLL kb kc (fun hh => hbc (by rw [hh])) da
  · exact hbc (hLD ka db dc)
  · exact hLL ka kc (fun hh => hac (by rw [hh])) db
  · exact hLL ka kb (fun hh => hab (by rw [hh])) dc
  · have h1 : ka.val ≠ kb.val := fun hv => hab (by rw [Fin.ext hv])
    have h2 : ka.val ≠ kc.val := fun hv => hac (by rw [Fin.ext hv])
    have h3 : kb.val ≠ kc.val := fun hv => hbc (by rw [Fin.ext hv])
    have := ka.isLt
    have := kb.isLt
    have := kc.isLt
    omega

/-- A 2-bridge diagram has at most two components. -/
theorem numComponents_twoBridge_le_two (a : List ℤ) : (twoBridge a).numComponentsB ≤ 2 := by
  obtain ⟨χ, -, -, -, -, -, -, hc⟩ := hasColouring_rationalTangle (0 :: a)
  show (denominator (rationalTangle (0 :: a))).numComponentsB ≤ 2
  exact numComponents_closeUp_le_two _ _ _ (loops_rationalTangle (0 :: a)) hc

/-- **A 2-bridge diagram `K[aₙ₋₁, …, a₁]` whose continued fraction has an even numerator is a
diagram of a link of two components.** -/
theorem numComponents_twoBridge_of_even (a : List ℤ) (h : Even (fraction a).1) :
    (twoBridge a).numComponentsB = 2 :=
  le_antisymm (numComponents_twoBridge_le_two a) (one_lt_numComponents_twoBridge a h)

/-- When `k` and `l` are both odd the diagram of `J(k, l)` has exactly two components. -/
theorem numComponents_doubleTwistDiagram_of_odd {k l : ℤ} (hk : Odd k) (hl : Odd l) :
    (doubleTwistDiagram k l).numComponentsB = 2 :=
  le_antisymm (numComponents_twoBridge_le_two [k, -l])
    (one_lt_numComponents_doubleTwistDiagram hk hl)

/-- The number of components of the diagram of `J(k, l)`: one when `k` or `l` is even, two when
both are odd. -/
theorem numComponents_doubleTwistDiagram_eq (k l : ℤ) :
    (doubleTwistDiagram k l).numComponentsB = if Even k ∨ Even l then 1 else 2 := by
  split_ifs with h
  · exact (numComponents_doubleTwistDiagram_eq_one_iff k l).2 h
  · rw [not_or, Int.not_even_iff_odd, Int.not_even_iff_odd] at h
    exact numComponents_doubleTwistDiagram_of_odd h.1 h.2

/-- A link that is `J(k, l)` with `k` and `l` both odd has exactly two components. -/
theorem eq_two_of_isDoubleTwist_of_odd {k l : ℤ} (hk : Odd k) (hl : Odd l) {n : ℕ}
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (h : IsDoubleTwist k l K) : n = 2 := by
  obtain ⟨o, ho⟩ := h
  rw [← ho.numComponents_eq]
  exact numComponents_doubleTwistDiagram_of_odd hk hl

/-! ### The knots -/

/-- The twist knot `K_p` with `p` full twists is the double twist knot `J(2, 2 p)`. -/
theorem isTwistKnot_iff_isDoubleTwist (p : ℤ)
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    IsTwistKnot p K ↔ IsDoubleTwist 2 (2 * p) K :=
  Iff.rfl

/-- A knot or link isotopic to the double twist knot or link `J(k, l)` is the double twist knot
or link `J(k, l)`. -/
theorem isDoubleTwist_of_isotopic (k l : ℤ) {n : ℕ}
    (K K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (h : IsDoubleTwist k l K) (hK : K.IsotopicB K') : IsDoubleTwist k l K' := by
  obtain ⟨o, ho⟩ := h
  exact ⟨o, ho.of_isotopic hK⟩

/-- A knot isotopic to the twist knot `K_p` is the twist knot `K_p`. -/
theorem isTwistKnot_of_isotopic (p : ℤ)
    (K K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (h : IsTwistKnot p K) (hK : K.IsotopicB K') : IsTwistKnot p K' :=
  isDoubleTwist_of_isotopic 2 (2 * p) K K' h hK

/-- A double twist knot or link has as many components as its diagram. -/
theorem numComponents_eq_of_isDoubleTwist (k l : ℤ) {n : ℕ}
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (h : IsDoubleTwist k l K) : (doubleTwistDiagram k l).numComponentsB = n := by
  obtain ⟨o, ho⟩ := h
  exact ho.numComponents_eq

/-- A double twist link `J(k, l)` has one component, that is, it is a knot, exactly when `k` or
`l` is even. -/
theorem isDoubleTwist_one_component_iff (k l : ℤ) {n : ℕ}
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (h : IsDoubleTwist k l K) : n = 1 ↔ Even k ∨ Even l := by
  rw [← numComponents_eq_of_isDoubleTwist k l K h, numComponents_doubleTwistDiagram_eq_one_iff]

/-- No link of two components is a double twist link `J(2, l)`: these are knots. -/
theorem not_isDoubleTwist_two_of_two_components (l : ℤ)
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) :
    ¬ IsDoubleTwist 2 l K := fun h =>
  absurd ((isDoubleTwist_one_component_iff 2 l K h).2 (Or.inl (by decide))) (by decide)

/-- The diagram of a double twist knot has one component. -/
theorem numComponents_eq_one_of_isDoubleTwist (k l : ℤ)
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (h : IsDoubleTwist k l K) : (doubleTwistDiagram k l).numComponentsB = 1 :=
  numComponents_eq_of_isDoubleTwist k l K h

/-- No knot is `J(1, 1)`: the diagram is that of a link of two components. -/
theorem not_isDoubleTwist_one_one
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ¬ IsDoubleTwist 1 1 K := fun h => by
  have h1 := numComponents_eq_one_of_isDoubleTwist 1 1 K h
  rw [numComponents_doubleTwistDiagram.2.2.2.1] at h1
  omega

/-- No knot is `J(3, -1)`: the diagram is that of a link of two components. -/
theorem not_isDoubleTwist_three_neg_one
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ¬ IsDoubleTwist 3 (-1) K := fun h => by
  have h1 := numComponents_eq_one_of_isDoubleTwist 3 (-1) K h
  rw [numComponents_doubleTwistDiagram.2.2.2.2.2] at h1
  omega

/-- One of the two numbers of half twists of a double twist knot is even: no knot is `J(k, l)`
with `k` and `l` both odd. -/
theorem even_or_even_of_isDoubleTwist (k l : ℤ)
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (h : IsDoubleTwist k l K) : Even k ∨ Even l :=
  (numComponents_doubleTwistDiagram_eq_one_iff k l).mp
    (numComponents_eq_one_of_isDoubleTwist k l K h)

/-- A code that differs by a relabelling from a diagram of a link in the 3-sphere is, with some
direction, a diagram of that link. -/
theorem exists_isDiagramOfSphere_of_iso {k : ℕ} {P P' : PD} {o : P.Orientation}
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (h : P.IsDiagramOfSphere o K) (hi : P.Iso P') :
    ∃ o' : P'.Orientation, P'.IsDiagramOfSphere o' K := by
  obtain ⟨L, hL, D, hD, hDL⟩ := h
  obtain ⟨o', ho'⟩ := hD.of_iso hi
  exact ⟨o', L, hL, D, ho', hDL⟩

/-- The standard code of the right-handed trefoil is, with some direction, a diagram of the
right-handed trefoil knot of the 3-sphere, the mirror image of the left-handed one. -/
theorem exists_isDiagramOfSphere_rightTrefoil :
    ∃ o : trefoilRight.Orientation, trefoilRight.IsDiagramOfSphere o rightTrefoil.toSphere := by
  have h1 := (PD.PresentsSanity.isDiagramOf_leftTrefoil.mirror).toSphere
  exact exists_isDiagramOfSphere_of_iso h1 (by decide)

/-- The left-handed trefoil knot of the 3-sphere is the double twist knot `J(1, -2)`. -/
theorem isDoubleTwist_one_neg_two_leftTrefoil : IsDoubleTwist 1 (-2) leftTrefoil.toSphere :=
  exists_isDiagramOfSphere_of_iso PD.PresentsSanity.isDiagramOfSphere_leftTrefoil
    (PD.Iso.symm doubleTwistDiagram_one_neg_two)

/-- The left-handed trefoil knot of the 3-sphere is also the double twist knot `J(-2, 1)`, with
the two bands exchanged. -/
theorem isDoubleTwist_neg_two_one_leftTrefoil : IsDoubleTwist (-2) 1 leftTrefoil.toSphere :=
  exists_isDiagramOfSphere_of_iso PD.PresentsSanity.isDiagramOfSphere_leftTrefoil
    (PD.Iso.symm doubleTwistDiagram_neg_two_one)

/-- The right-handed trefoil knot of the 3-sphere is the double twist knot `J(2, -1)`. -/
theorem isDoubleTwist_two_neg_one_rightTrefoil : IsDoubleTwist 2 (-1) rightTrefoil.toSphere := by
  obtain ⟨o, ho⟩ := exists_isDiagramOfSphere_rightTrefoil
  exact exists_isDiagramOfSphere_of_iso ho (PD.Iso.symm doubleTwistDiagram_two_neg_one)

/-- The figure-eight knot of the 3-sphere is the double twist knot `J(2, -2)`. -/
theorem isDoubleTwist_two_neg_two_figureEight : IsDoubleTwist 2 (-2) figureEight.toSphere :=
  ⟨figureEightPlatOrientation,
    isDiagramOfSphere_twoBridge_figureEightCurve figureEight fun _ => rfl⟩

/-- The unknot of the 3-sphere is the double twist knot `J(2, 1)`: the standard diagram of the
trefoil with one crossing changed is a diagram of an unknotted curve. -/
theorem isDoubleTwist_two_one_unknot : IsDoubleTwist 2 1 unknot.toSphere :=
  exists_isDiagramOfSphere_of_iso isDiagramOfSphere_descendingCode_unknot
    descendingCode_iso_doubleTwistDiagram_two_one

/-- The closure diagram of a word whose strands form one cycle is a diagram of every knot that
is a closure of the braid of the word. -/
theorem isDiagramOfSphere_closureDiagram_of_isClosure {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (hc : ClosedBraid.numCycles (strandPerm w) = 1)
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsClosure (BraidGroup.mk n (FreeGroup.mk w)) K) :
    (closureDiagram w).IsDiagramOfSphere (closureOrientation w) K.toSphere := by
  obtain ⟨L, hL⟩ : ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      IsClosedBraid w L := by
    have := ClosedBraid.exists_isClosedBraid w
    rwa [hc] at this
  have he : L.IsotopicB K := Link.equivalent_iff_isotopic.1
    ((ClosedBraid.isClosure_of_isClosedBraid hL).equivalent h)
  exact (hL.isDiagramOf.of_isotopic he).toSphere

/-- The diagrams of `J(-1, 1)` and of `J(1, -1)`, whose two crossings alternate, are the closure
diagram of the braid `σ₀²` on two strands, the diagram of a Hopf link. -/
theorem closureDiagram_iso_doubleTwistDiagram_neg_one_one :
    (closureDiagram (n := 2) [(0, true), (0, true)]).Iso (doubleTwistDiagram (-1) 1) ∧
      (closureDiagram (n := 2) [(0, true), (0, true)]).Iso (doubleTwistDiagram 1 (-1)) := by
  decide

/-- A link of two components: every link that is the closed braid of `σ₀²` on two strands is the
double twist link `J(-1, 1)`, and also `J(1, -1)`. -/
theorem isDoubleTwist_neg_one_one_of_isClosedBraid
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2}
    (h : IsClosedBraid ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) L) :
    IsDoubleTwist (-1) 1 L.toSphere ∧ IsDoubleTwist 1 (-1) L.toSphere :=
  ⟨exists_isDiagramOfSphere_of_iso h.isDiagramOf.toSphere
      closureDiagram_iso_doubleTwistDiagram_neg_one_one.1,
    exists_isDiagramOfSphere_of_iso h.isDiagramOf.toSphere
      closureDiagram_iso_doubleTwistDiagram_neg_one_one.2⟩

/-- There is a link of two components in the 3-sphere that is the double twist link `J(-1, 1)`:
the closed braid of `σ₀²` on two strands. -/
theorem exists_isDoubleTwist_neg_one_one :
    ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2,
      IsClosedBraid ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) L ∧
        IsDoubleTwist (-1) 1 L.toSphere := by
  have hc : ClosedBraid.numCycles
      (strandPerm ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool))) = 2 := by decide
  obtain ⟨L, hL⟩ : ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2,
      IsClosedBraid ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) L := by
    have := ClosedBraid.exists_isClosedBraid ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool))
    rwa [hc] at this
  exact ⟨L, hL, (isDoubleTwist_neg_one_one_of_isClosedBraid hL).1⟩

set_option maxRecDepth 100000 in
/-- The diagrams of `J(1, -1)` and `J(-1, 1)`, whose two crossings form an alternating diagram,
are the standard diagram of the Hopf link; those of `J(1, 1)` and `J(-1, -1)` are not. -/
theorem hopfCode_iso_doubleTwistDiagram :
    hopfCode.Iso (doubleTwistDiagram 1 (-1)) ∧ hopfCode.Iso (doubleTwistDiagram (-1) 1) ∧
      ¬ hopfCode.Iso (doubleTwistDiagram 1 1) ∧ ¬ hopfCode.Iso (doubleTwistDiagram (-1) (-1)) := by
  decide

/-- The Hopf link of the 3-sphere is the double twist link `J(1, -1)`, a link of two
components. -/
theorem isDoubleTwist_one_neg_one_hopfLink : IsDoubleTwist 1 (-1) hopfLink.toSphere :=
  exists_isDiagramOfSphere_of_iso PD.isDiagramOf_hopfCode_hopfLink.toSphere
    hopfCode_iso_doubleTwistDiagram.1

/-- The Hopf link of the 3-sphere is also the double twist link `J(-1, 1)`. -/
theorem isDoubleTwist_neg_one_one_hopfLink : IsDoubleTwist (-1) 1 hopfLink.toSphere :=
  exists_isDiagramOfSphere_of_iso PD.isDiagramOf_hopfCode_hopfLink.toSphere
    hopfCode_iso_doubleTwistDiagram.2.1

/-- A link that is `J(k, l)` with `k` and `l` both odd has at least two components. -/
theorem one_lt_of_isDoubleTwist {k l : ℤ} (hk : Odd k) (hl : Odd l) {n : ℕ}
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (h : IsDoubleTwist k l K) : 1 < n := by
  rw [← numComponents_eq_of_isDoubleTwist k l K h]
  exact one_lt_numComponents_doubleTwistDiagram hk hl

/-- The Hopf link is not the double twist knot `J(2, -2)`, the figure-eight knot: it has two
components. -/
theorem not_isDoubleTwist_two_neg_two_hopfLink : ¬ IsDoubleTwist 2 (-2) hopfLink.toSphere :=
  not_isDoubleTwist_two_of_two_components (-2) _

set_option maxRecDepth 100000 in
/-- In the diagram of `J(1, 1)` one of the two components passes over the other at both
crossings. -/
theorem exists_component_doubleTwistDiagram_one_one :
    ∃ a b : (doubleTwistDiagram 1 1).Component, a ≠ b ∧ ∀ c : (doubleTwistDiagram 1 1).Crossing,
      ¬ ((doubleTwistDiagram 1 1).overComponent c = a ∧
        (doubleTwistDiagram 1 1).underComponent c = b) := by
  decide

/-- The Hopf link is not the double twist link `J(1, 1)`, whose two bands are both right-handed:
in the diagram of `J(1, 1)` one component passes over the other at both crossings, so that the
linking number of the two components is `0`, while that of the Hopf link is not. -/
theorem not_isDoubleTwist_one_one_hopfLink : ¬ IsDoubleTwist 1 1 hopfLink.toSphere := by
  rintro ⟨o, ho⟩
  have h := ho.isDiagramOf (Link.IsotopicB.refl _)
  obtain ⟨a, b, hab, hc⟩ := exists_component_doubleTwistDiagram_one_one
  have h1 := PD.LinkingSanity.linking_of_isDiagramOf_hopfLink h hab
  have h0 : (doubleTwistDiagram 1 1).linking o a b = 0 :=
    Finset.sum_eq_zero fun c hcm => absurd (Finset.mem_filter.1 hcm).2 (hc c)
  omega

/-- In a group, `a b a = b a b` gives `a b a b = a⁻¹ (a³ b) a`: the square of `a b` is a conjugate
of `a³ b`. -/
theorem mul_mul_mul_eq_conj {G : Type*} [Group G] {a b : G} (h : a * b * a = b * a * b) :
    a * b * a * b = a⁻¹ * (a ^ 3 * b) * a⁻¹⁻¹ := by
  calc a * b * a * b = a * (b * a * b) := by simp only [mul_assoc]
    _ = a * (a * b * a) := by rw [h]
    _ = a⁻¹ * (a ^ 3 * b) * a⁻¹⁻¹ := by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_inv, inv_mul_cancel_left]

/-- The braid `σ₀⁻¹ σ₁⁻¹ σ₀⁻¹ σ₁⁻¹` on three strands is a conjugate of the stabilisation
`σ₀⁻³ σ₁⁻¹` of the braid `σ₀⁻³` on two strands, and `σ₀ σ₁ σ₀ σ₁` of the stabilisation `σ₀³ σ₁` of
`σ₀³`. -/
theorem mk_trefoilWord (b : Bool) :
    BraidGroup.mk 3 (FreeGroup.mk [(0, b), (1, b), (0, b), (1, b)]) =
      (if b then BraidGroup.σ 0 else (BraidGroup.σ 0)⁻¹)⁻¹ *
        (BraidGroup.inclSucc 2 ((if b then BraidGroup.σ 0 else (BraidGroup.σ 0)⁻¹) ^ 3) *
          (if b then BraidGroup.σ (1 : Fin (2 + 1 - 1)) else (BraidGroup.σ 1)⁻¹)) *
        (if b then BraidGroup.σ 0 else (BraidGroup.σ 0)⁻¹)⁻¹⁻¹ := by
  have h : (BraidGroup.σ 0 : BraidGroup 3) * BraidGroup.σ 1 * BraidGroup.σ 0 =
      BraidGroup.σ 1 * BraidGroup.σ 0 * BraidGroup.σ 1 :=
    BraidGroup.σ_braid (i := (0 : Fin (3 - 1))) (j := (1 : Fin (3 - 1))) rfl
  have h2 : BraidGroup.inclSucc 2 (BraidGroup.σ 0) = (BraidGroup.σ 0 : BraidGroup 3) :=
    BraidGroup.inclSucc_σ 2 0
  cases b
  · have h1 : (FreeGroup.mk [((0 : Fin (3 - 1)), false), (1, false), (0, false), (1, false)] :
        FreeGroup (Fin (3 - 1))) =
        (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ := rfl
    rw [h1, map_mul, map_mul, map_mul, map_inv, map_inv, BraidGroup.mk_of, BraidGroup.mk_of]
    simp only [Bool.false_eq_true, if_false]
    rw [map_pow, map_inv, h2]
    refine mul_mul_mul_eq_conj ?_
    have := congrArg (·⁻¹) h
    simpa only [mul_inv_rev, mul_assoc] using this
  · have h1 : (FreeGroup.mk [((0 : Fin (3 - 1)), true), (1, true), (0, true), (1, true)] :
        FreeGroup (Fin (3 - 1))) =
        FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1 := rfl
    rw [h1, map_mul, map_mul, map_mul, BraidGroup.mk_of, BraidGroup.mk_of]
    simp only [if_true]
    rw [map_pow, h2]
    exact mul_mul_mul_eq_conj h

/-- The left-handed trefoil knot of the 3-sphere is the double twist knot `J(2, 2)`, with two
right-handed bands of two half twists: it is the closure of the braid `σ₀⁻¹ σ₁⁻¹ σ₀⁻¹ σ₁⁻¹`, a
conjugate of a stabilisation of `σ₀⁻³`. -/
theorem isDoubleTwist_two_two_leftTrefoil : IsDoubleTwist 2 2 leftTrefoil.toSphere := by
  refine exists_isDiagramOfSphere_of_iso (isDiagramOfSphere_closureDiagram_of_isClosure
    (n := 3) [(0, false), (1, false), (0, false), (1, false)] (by decide) ?_)
    closureDiagram_iso_doubleTwistDiagram_two_two
  rw [mk_trefoilWord false]
  exact (isClosure_conj_iff _).2
    (ClosedBraid.isClosure_leftTrefoil.stabilise (1 : Fin (2 + 1 - 1)) rfl false)

/-- The right-handed trefoil knot of the 3-sphere is the double twist knot `J(-2, -2)`, the
mirror image of `J(2, 2)`. -/
theorem isDoubleTwist_neg_two_neg_two_rightTrefoil :
    IsDoubleTwist (-2) (-2) rightTrefoil.toSphere := by
  refine exists_isDiagramOfSphere_of_iso (isDiagramOfSphere_closureDiagram_of_isClosure
    (n := 3) [(0, true), (1, true), (0, true), (1, true)] (by decide) ?_)
    closureDiagram_iso_doubleTwistDiagram_neg_two_neg_two
  rw [mk_trefoilWord true]
  exact (isClosure_conj_iff _).2
    (ClosedBraid.isClosure_rightTrefoil.stabilise (1 : Fin (2 + 1 - 1)) rfl true)

/-- The figure-eight knot of the 3-sphere, which is `J(2, -2)`, is also the double twist knot
`J(-2, 2)`, its mirror image. -/
theorem isDoubleTwist_neg_two_two_figureEight : IsDoubleTwist (-2) 2 figureEight.toSphere := by
  refine exists_isDiagramOfSphere_of_iso (isDiagramOfSphere_closureDiagram_of_isClosure
    (n := 3) [(0, true), (1, false), (0, true), (1, false)] (by decide) ?_)
    closureDiagram_iso_doubleTwistDiagram_neg_two_two
  rw [ClosedBraid.mk_figureEightWord]
  exact ClosedBraid.isClosure_figureEight

/-- The knot `J(2, 2)`, with both bands right-handed, is not the figure-eight knot `J(2, -2)`:
the sign of the second number matters. -/
theorem not_isDoubleTwist_two_two_figureEight : ¬ IsDoubleTwist 2 2 figureEight.toSphere := by
  rintro ⟨o, ho⟩
  have h1 := TwistKnotJones.jonesAt_of_isDiagramOfSphere_figureEightCurve figureEight
    (fun _ => rfl) ho
  have h2 := TwistKnotJones.jonesAt_twoBridge_two_neg_two o
  exact absurd (h1.symm.trans h2) (by decide)

/-- The knot `J(2, 2)` is not the right-handed trefoil, and the knot `J(-2, -2)` is not the
left-handed one: the Jones polynomial tells the two trefoils apart. -/
theorem not_isDoubleTwist_two_two_rightTrefoil :
    ¬ IsDoubleTwist 2 2 rightTrefoil.toSphere ∧ ¬ IsDoubleTwist (-2) (-2) leftTrefoil.toSphere := by
  constructor
  · rintro ⟨o, ho⟩
    obtain ⟨o', ho'⟩ := isDoubleTwist_neg_two_neg_two_rightTrefoil
    have h := LinkPoly.jonesAt_eq_of_isDiagramOfSphere TwistKnotJones.two ho ho'
    have h1 := TwistKnotJones.jonesAt_twoBridge_two_neg_two o
    have h2 := TwistKnotJones.jonesAt_twoBridge_neg_two_two o'
    exact absurd (h1.symm.trans (h.trans h2)) (by decide)
  · rintro ⟨o, ho⟩
    obtain ⟨o', ho'⟩ := isDoubleTwist_two_two_leftTrefoil
    have h := LinkPoly.jonesAt_eq_of_isDiagramOfSphere TwistKnotJones.two ho ho'
    have h1 := TwistKnotJones.jonesAt_twoBridge_neg_two_two o
    have h2 := TwistKnotJones.jonesAt_twoBridge_two_neg_two o'
    exact absurd (h1.symm.trans (h.trans h2)) (by decide)

/-- Every diagram of the knot `J(2, 2)` has the Jones polynomial `-t ^ (-4) + t ^ (-3) + t ^ (-1)`
of the left-handed trefoil, in the variable `T = t ^ (1 / 2)`. -/
theorem jones_of_isDoubleTwist_two_two
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {P : PD}
    {o : P.Orientation} (hK : IsDoubleTwist 2 2 K) (h : P.IsDiagramOfSphere o K) :
    LinkPoly.jones P o = -LaurentPolynomial.T (-8) + LaurentPolynomial.T (-6) +
      LaurentPolynomial.T (-2) := by
  obtain ⟨o₀, h₀⟩ := hK
  exact TwistKnotJones.jones_of_twoBridge_two_neg_two h₀ h

/-- The knots with the 2-bridge diagram of the list `[k, l]`, alternating when `k` and `l` have
the same sign, are the double twist knots `J(k, -l)`. -/
theorem isDoubleTwist_neg_iff (k l : ℤ)
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    IsDoubleTwist k (-l) K ↔
      ∃ o : (twoBridge [k, l]).Orientation, (twoBridge [k, l]).IsDiagramOfSphere o K := by
  unfold IsDoubleTwist doubleTwistDiagram
  rw [neg_neg]

/-- With the signs of all its entries changed, a 2-bridge diagram becomes its mirror image. -/
theorem twoBridge_map_neg (a : List ℤ) : twoBridge (a.map Neg.neg) = (twoBridge a).mirror := by
  have h : (denominator (switchCrossings (rationalTangle (0 :: a)))).isOver =
      fun d => !(twoBridge a).isOver d := by
    funext d
    change PD.overOfOdd (fun c => !(rationalTangle (0 :: a)).oddOver c) d =
      !PD.overOfOdd (rationalTangle (0 :: a)).oddOver d
    simp only [PD.overOfOdd]
    cases (rationalTangle (0 :: a)).oddOver d.1 <;> simp
  change denominator (rationalAux true ((0 :: a).map Neg.neg)) = _
  rw [rationalAux_map_neg]
  unfold twoBridge PD.mirror denominator closeUp switchCrossings
  congr 1

/-- The mirror image of the double twist knot or link `J(k, l)` is `J(-k, -l)`. -/
theorem isDoubleTwist_neg_neg_sphereMirror {k l : ℤ} {n : ℕ}
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsDoubleTwist k l K) : IsDoubleTwist (-k) (-l) K.sphereMirror := by
  obtain ⟨o, L, hL, hP⟩ := h
  have e : doubleTwistDiagram (-k) (-l) = (doubleTwistDiagram k l).mirror :=
    twoBridge_map_neg [k, -l]
  unfold IsDoubleTwist
  rw [e]
  refine ⟨⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩, L.mirror, ?_, hP.mirror⟩
  rw [SphereMirrorSanity.toSphere_mirror]
  exact SphereMirrorSanity.sphereMirror_isotopic hL

/-- A double twist knot whose diagram has at most two crossings is trivial. -/
theorem isotopic_unknot_of_isDoubleTwist {k l : ℤ} (hkl : k.natAbs + l.natAbs ≤ 2)
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsDoubleTwist k l K) : K.IsotopicB unknot.toSphere := by
  obtain ⟨o, L, hKL, D, hP, hD⟩ := h
  have hc : D.crossingNumber ≤ 2 := by
    rw [← hP.numCrossings_eq, numCrossings_doubleTwistDiagram]
    exact hkl
  exact hKL.trans (hD.isotopic_unknot_of_crossingNumber_le_two hc).toSphere

/-- The figure-eight knot of the 3-sphere is the twist knot `K_{-1}`. -/
theorem isTwistKnot_neg_one_figureEight : IsTwistKnot (-1) figureEight.toSphere :=
  isDoubleTwist_two_neg_two_figureEight

/-- The mirror image of the figure-eight knot is a twist knot `K_{-1}`, too. -/
theorem isTwistKnot_neg_one_sphereMirror_figureEight :
    IsTwistKnot (-1) figureEight.toSphere.sphereMirror :=
  isDoubleTwist_neg_neg_sphereMirror isDoubleTwist_neg_two_two_figureEight

/-- The left-handed trefoil knot of the 3-sphere is the twist knot `K_1`. -/
theorem isTwistKnot_one_leftTrefoil : IsTwistKnot 1 leftTrefoil.toSphere :=
  isDoubleTwist_two_two_leftTrefoil

/-- The right-handed trefoil knot is not the twist knot `K_1`, and neither is the figure-eight
knot. -/
theorem not_isTwistKnot_one_rightTrefoil :
    ¬ IsTwistKnot 1 rightTrefoil.toSphere ∧ ¬ IsTwistKnot 1 figureEight.toSphere :=
  ⟨not_isDoubleTwist_two_two_rightTrefoil.1, not_isDoubleTwist_two_two_figureEight⟩

/-- A twist knot `K_0`, without full twists, is trivial. -/
theorem isotopic_unknot_of_isTwistKnot_zero
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsTwistKnot 0 K) : K.IsotopicB unknot.toSphere :=
  isotopic_unknot_of_isDoubleTwist (k := 2) (l := 2 * 0) (by decide) h

/-- The explicit knot `Knot.sixOnePlat`, whose vertical projection is the alternating diagram
with six crossings of the knot `6_1`, is the twist knot `K_{-2}`. -/
theorem isTwistKnot_neg_two_sixOnePlat : IsTwistKnot (-2) sixOnePlat.toSphere :=
  ⟨sixOneOrientation, isDiagramOfSphere_sixOnePlat⟩

/-- The explicit knots `Knot.fiveTwoPlat` and `Knot.sixOnePlat`, the knots `5_2` and `6_1`, are
the double twist knots `J(2, -3)` and `J(2, -4)`. -/
theorem isDoubleTwist_two_neg_three_fiveTwoPlat :
    IsDoubleTwist 2 (-3) fiveTwoPlat.toSphere ∧ IsDoubleTwist 2 (-4) sixOnePlat.toSphere :=
  ⟨⟨fiveTwoOrientation, isDiagramOfSphere_fiveTwoPlat⟩, isTwistKnot_neg_two_sixOnePlat⟩

/-- The double twist knot `J(2, -3)` is the knot `5_2` of the knot table, and the twist knot
`K_{-2}` is the knot `6_1`. -/
theorem isFiveTwo_isSixOne_of_isTwistKnot
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (IsDoubleTwist 2 (-3) K → IsFiveTwo K) ∧ (IsTwistKnot (-2) K → IsSixOne K) :=
  ⟨Or.inl, Or.inl⟩

/-- The unknot is not the twist knot `K_{-1}`: the Jones polynomial, at a value where it is `1`
on the unknot, is `57` on the diagram of that twist knot. -/
theorem not_isTwistKnot_neg_one_unknot : ¬ IsTwistKnot (-1) unknot.toSphere := by
  rintro ⟨o, ho⟩
  have h1 := TwistKnotJones.jonesAt_of_isDiagramOfSphere_unknot ho
  have h2 := TwistKnotJones.jonesAt_twoBridge_two_two o
  exact absurd (h1.symm.trans h2) (by decide)

/-- The left-handed trefoil, the twist knot `K_1`, is not the twist knot `K_{-1}`: the sign of
the number of full twists matters. -/
theorem not_isTwistKnot_neg_one_leftTrefoil : ¬ IsTwistKnot (-1) leftTrefoil.toSphere := by
  rintro ⟨o, ho⟩
  obtain ⟨o', ho'⟩ := isDoubleTwist_two_two_leftTrefoil
  have h := LinkPoly.jonesAt_eq_of_isDiagramOfSphere TwistKnotJones.two ho ho'
  have h1 := TwistKnotJones.jonesAt_twoBridge_two_two o
  have h2 := TwistKnotJones.jonesAt_twoBridge_two_neg_two o'
  exact absurd (h1.symm.trans (h.trans h2)) (by decide)

/-- The figure-eight knot is not the double twist knot `J(2, -3)`. -/
theorem not_isDoubleTwist_two_neg_three_figureEight :
    ¬ IsDoubleTwist 2 (-3) figureEight.toSphere := by
  rintro ⟨o, ho⟩
  have h1 := TwistKnotJones.jonesAt_of_isDiagramOfSphere_figureEightCurve figureEight
    (fun _ => rfl) ho
  have h2 := TwistKnotJones.jonesAt_twoBridge_two_three o
  exact absurd (h1.symm.trans h2) (by decide)

/-- The mirror image of the knot `Knot.fiveTwoPlat`, which is `J(2, -3)`, is not the double twist
knot `J(2, -3)`: the numbers of half twists are counted with their signs. -/
theorem not_isDoubleTwist_two_neg_three_mirror_fiveTwoPlat :
    ¬ IsDoubleTwist 2 (-3) fiveTwoPlat.mirror.toSphere := by
  rintro ⟨o, ho⟩
  have h1 := TwistKnotJones.jonesAt_of_isDiagramOfSphere_mirror_fiveTwoPlat ho
  have h2 := TwistKnotJones.jonesAt_twoBridge_two_three o
  exact absurd (h1.symm.trans h2) (by decide)

/-- The twist knot `K_2`, with two full twists twisted the same way as the clasp, is neither the
knot `Knot.sixOnePlat`, the twist knot `K_{-2}`, nor its mirror image. -/
theorem not_isTwistKnot_two_sixOnePlat :
    ¬ IsTwistKnot 2 sixOnePlat.toSphere ∧ ¬ IsTwistKnot 2 sixOnePlat.mirror.toSphere := by
  constructor
  · rintro ⟨o, ho⟩
    have h1 := TwistKnotJones.jonesAt_of_isDiagramOfSphere_sixOnePlat ho
    have h2 := TwistKnotJones.jonesAt_twoBridge_two_neg_four o
    exact absurd (h1.symm.trans h2) (by decide)
  · rintro ⟨o, ho⟩
    have h1 := TwistKnotJones.jonesAt_of_isDiagramOfSphere_mirror_sixOnePlat ho
    have h2 := TwistKnotJones.jonesAt_twoBridge_two_neg_four o
    exact absurd (h1.symm.trans h2) (by decide)

/-- The stevedore knot is a twist knot `K_{-2}`, but its mirror image is not. -/
theorem not_isTwistKnot_neg_two_mirror_sixOnePlat :
    ¬ IsTwistKnot (-2) sixOnePlat.mirror.toSphere := by
  rintro ⟨o, ho⟩
  have h1 := TwistKnotJones.jonesAt_of_isDiagramOfSphere_mirror_sixOnePlat ho
  have h2 := TwistKnotJones.jonesAt_twoBridge_two_four o
  exact absurd (h1.symm.trans h2) (by decide)

open LaurentPolynomial in
set_option maxRecDepth 100000 in
/-- The diagram of the twist knot `K_2`, whose six crossings are negative, has the Jones
polynomial `-t ^ (-6) + t ^ (-5) - t ^ (-4) + 2 t ^ (-3) - t ^ (-2) + t ^ (-1)` of a knot `5_2`,
in the variable `T = t ^ (1 / 2)` and for every orientation of the diagram. -/
theorem jones_twistKnotDiagram_two (o : (twistKnotDiagram 2).Orientation) :
    LinkPoly.jones (twistKnotDiagram 2) o =
      -T (-12) + T (-10) - T (-8) + 2 * T (-6) - T (-4) + T (-2) := by
  obtain ⟨L, hL⟩ : ∃ L : List (ℕ × ℕ), L =
      [(0, 1), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (2, 1), (2, 1), (2, 1), (2, 1),
        (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 3), (2, 3), (2, 3), (2, 3), (2, 3), (2, 3),
        (3, 2), (3, 2), (3, 2), (3, 2), (3, 2), (3, 2), (3, 2), (3, 2), (3, 2), (3, 2), (3, 2),
        (3, 2), (3, 2), (3, 2), (3, 2), (3, 2), (3, 4), (3, 4), (3, 4), (3, 4), (4, 3), (4, 3),
        (4, 3), (4, 3), (4, 3), (4, 3), (4, 3), (4, 3), (4, 3), (4, 3), (4, 3), (4, 3), (4, 3),
        (4, 3), (4, 5), (5, 4), (5, 4), (5, 4), (5, 4), (5, 4), (5, 4), (6, 5)] := ⟨_, rfl⟩
  have h := LinkPoly.pow_mul_jones_of_tables (twistKnotDiagram 2) TwistKnotJones.arcsSix
    TwistKnotJones.outSix (n := 6) (p := 0) (m := 6) (C := 4) (L := L)
    (by subst hL; decide +kernel) (by subst hL; decide) o
  have hQ : ∀ x : ℤ[T;T⁻¹], (-1) ^ 6 * x ^ 0 * (L.map
      fun q : ℕ × ℕ => x ^ (q.1 + (4 - (q.2 - 1))) * (-x ^ 2 - 1) ^ (q.2 - 1)).sum =
      -x ^ 4 + x ^ 6 - x ^ 8 + 2 * x ^ 10 - x ^ 12 + x ^ 14 := by
    intro x
    subst hL
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring
  refine (IsUnit.pow (2 * 6 + 4) (isUnit_T (R := ℤ) 1)).mul_left_cancel (h.trans ?_)
  rw [hQ]
  simp only [T_pow, mul_add, mul_sub, mul_neg, mul_left_comm _ (2 : ℤ[T;T⁻¹]), ← T_add]
  norm_num

open LaurentPolynomial in
/-- The Jones polynomials of the twist knots with at most two full twists, in the variable
`T = t ^ (1 / 2)`, on every diagram of the knot.  The knot `K_{-2}` has the polynomial
`t ^ (-2) - t ^ (-1) + 2 - 2 t + t ^ 2 - t ^ 3 + t ^ 4` of a knot `6_1`, the knot `K_{-1}` the
polynomial `t ^ (-2) - t ^ (-1) + 1 - t + t ^ 2` of the figure-eight knot, the knot `K_1` the
polynomial `-t ^ (-4) + t ^ (-3) + t ^ (-1)` of the left-handed trefoil, and the knot `K_2` the
polynomial `-t ^ (-6) + t ^ (-5) - t ^ (-4) + 2 t ^ (-3) - t ^ (-2) + t ^ (-1)` of a knot `5_2`:
the twist knots with `p > 0`, whose diagrams are not alternating, are the twist knots of the
table with `2 p + 1` crossings. -/
theorem jones_of_isTwistKnot
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {P : PD}
    {o : P.Orientation} (h : P.IsDiagramOfSphere o K) :
    (IsTwistKnot (-2) K →
      LinkPoly.jones P o = T (-4) - T (-2) + 2 - 2 * T 2 + T 4 - T 6 + T 8) ∧
    (IsTwistKnot (-1) K → LinkPoly.jones P o = T (-4) - T (-2) + 1 - T 2 + T 4) ∧
    (IsTwistKnot 1 K → LinkPoly.jones P o = -T (-8) + T (-6) + T (-2)) ∧
    (IsTwistKnot 2 K →
      LinkPoly.jones P o = -T (-12) + T (-10) - T (-8) + 2 * T (-6) - T (-4) + T (-2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨o₀, h₀⟩
    exact TwistKnotJones.jones_of_twoBridge_two_four h₀ h
  · rintro ⟨o₀, h₀⟩
    exact TwistKnotJones.jones_of_twoBridge_two_two h₀ h
  · rintro ⟨o₀, h₀⟩
    exact TwistKnotJones.jones_of_twoBridge_two_neg_two h₀ h
  · rintro ⟨o₀, h₀⟩
    exact (LinkPoly.jonesAt_eq_of_isDiagramOfSphere _ h h₀).trans (jones_twistKnotDiagram_two o₀)

/-- No knot is both a twist knot `K_2` and a twist knot `K_{-2}`, a knot `6_1`: the Jones
polynomial tells them apart. -/
theorem not_isTwistKnot_two_of_isTwistKnot_neg_two
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsTwistKnot (-2) K) : ¬ IsTwistKnot 2 K := by
  obtain ⟨o', ho'⟩ := h
  rintro ⟨o, ho⟩
  have h := LinkPoly.jonesAt_eq_of_isDiagramOfSphere TwistKnotJones.two ho ho'
  have h1 := TwistKnotJones.jonesAt_twoBridge_two_neg_four o
  have h2 := TwistKnotJones.jonesAt_twoBridge_two_four o'
  exact absurd (h1.symm.trans (h.trans h2)) (by decide)

end Knot.DoubleTwistSanity
