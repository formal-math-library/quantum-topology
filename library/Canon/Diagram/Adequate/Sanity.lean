/-
Tests for adequate diagrams.
-/
import Canon.Diagram.Adequate
import Canon.Diagram.Witnesses.Standard
import Canon.Diagram.Montesinos
import Canon.Diagram.Cable
import Canon.Braid.ClosureDiagram
import Canon.Lemmas.Diagram.SwitchCount
import Canon.Lemmas.Diagram.CircleParity
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Diagram.AlternatingFaces
import Canon.Lemmas.Diagram.CableCircles
import Canon.Lemmas.LinkPoly.CableMirror
import Mathlib.Tactic

namespace Diagram

namespace PD

namespace AdequateSanity

open Example

/-! ### Examples -/

/-- The standard diagram of the left-handed trefoil is adequate. -/
theorem isAdequate_trefoilLeft : trefoilLeft.IsAdequate := by decide

/-- The standard diagram of the right-handed trefoil is adequate. -/
theorem isAdequate_trefoilRight : trefoilRight.IsAdequate := by decide

/-- The standard diagram of the figure-eight knot is adequate. -/
theorem isAdequate_figureEight : figureEight.IsAdequate := by decide

/-- The standard diagram of the Hopf link is adequate. -/
theorem isAdequate_hopf : hopf.IsAdequate := by decide

/-- A diagram without crossings is adequate: its state graphs have no edges. -/
theorem isAdequate_unlink (k : ℕ) : (unlink k).IsAdequate :=
  ⟨⟨fun c => c.elim0⟩, ⟨fun c => c.elim0⟩⟩

/-- The diagram of the unknot with one positive crossing is `A`-adequate: its all-`A` state has
two circles, joined by the crossing. -/
theorem isAAdequate_kink : kink.IsAAdequate := by decide

/-- The diagram of the unknot with one positive crossing is not `B`-adequate: its all-`B` state
is a single circle, which the crossing joins to itself. -/
theorem not_isBAdequate_kink : ¬ kink.IsBAdequate := by decide

/-- The diagram of the unknot with one negative crossing is `B`-adequate. -/
theorem isBAdequate_kinkNeg : kinkNeg.IsBAdequate := by decide

/-- The diagram of the unknot with one negative crossing is not `A`-adequate. -/
theorem not_isAAdequate_kinkNeg : ¬ kinkNeg.IsAAdequate := by decide

/-- A diagram with one crossing is not adequate. -/
theorem not_isAdequate_kink : ¬ kink.IsAdequate ∧ ¬ kinkNeg.IsAdequate := by decide

/-- The diagram of the unknot with two crossings in which one strand lies above the other is
neither `A`-adequate nor `B`-adequate. -/
theorem not_isAAdequate_twoCrossingUnknot :
    ¬ twoCrossingUnknot.IsAAdequate ∧ ¬ twoCrossingUnknot.IsBAdequate := by decide

/-- The standard diagram of the knot `8_19`, all of whose crossings are positive, is
`A`-adequate. -/
theorem isAAdequate_knot819 : knot819.IsAAdequate := by decide +kernel

/-- The standard diagram of the knot `8_19` is not `B`-adequate. -/
theorem not_isBAdequate_knot819 : ¬ knot819.IsBAdequate := by decide +kernel

/-- The standard diagram of the knot `8_19`, being `A`-adequate only, is not adequate. -/
theorem not_isAdequate_knot819 : ¬ knot819.IsAdequate := by decide +kernel

/-! ### The two arcs at a crossing -/

/-- A diagram is `A`-adequate exactly when at every crossing the darts `0` and `2`, which lie on
the two arcs of the `A`-smoothing, lie on different circles of the all-`A` state. -/
theorem isAAdequate_iff_dartCircle (D : PD) :
    D.IsAAdequate ↔ ∀ c : D.Crossing,
      D.dartCircle (fun _ => false) (c, 0) ≠ D.dartCircle (fun _ => false) (c, 2) :=
  D.stateGraph_loopless_iff _

/-- A diagram is `B`-adequate exactly when at every crossing the darts `0` and `2`, which lie on
the two arcs of the `B`-smoothing, lie on different circles of the all-`B` state. -/
theorem isBAdequate_iff_dartCircle (D : PD) :
    D.IsBAdequate ↔ ∀ c : D.Crossing,
      D.dartCircle (fun _ => true) (c, 0) ≠ D.dartCircle (fun _ => true) (c, 2) :=
  D.stateGraph_loopless_iff _

/-- The two darts joined by a smoothing arc lie on one circle of the state. -/
theorem dartCircle_smooth (D : PD) (s : D.State) (d : D.Dart) :
    D.dartCircle s (D.smooth s d) = D.dartCircle s d := by
  have h : InvolutionPair.CircleRel D.edgePerm (D.smoothPerm s) d (D.smoothPerm s d) :=
    InvolutionPair.circleRel_apply_right (e := D.edgePerm) (a := D.smoothPerm s) D.edge_edge
      (D.smooth_involutive s) d
  exact ((D.dartCircle_eq_iff s _ _).2 h).symm

/-- The darts `1` and `3` at a crossing lie on the same two circles of a state as the darts `0`
and `2`: the two arcs of the smoothing can be marked by either pair. -/
theorem dartCircle_one_three (D : PD) (s : D.State) (c : D.Crossing) :
    s(D.dartCircle s (c, 1), D.dartCircle s (c, 3)) =
      s(D.dartCircle s (c, 0), D.dartCircle s (c, 2)) := by
  have h02 : D.isOver (c, 2) = D.isOver (c, 0) := by
    have h1 := D.isOver_rot c 0
    have h2 := D.isOver_rot c (0 + 1)
    have e : ((0 : ZMod 4) + 1 + 1) = 2 := by decide
    rw [e, h1, Bool.not_not] at h2
    exact h2
  have e1 : ((0 : ZMod 4) + 1) = 1 := by decide
  have e2 : ((2 : ZMod 4) + 1) = 3 := by decide
  have e3 : ((0 : ZMod 4) - 1) = 3 := by decide
  have e4 : ((2 : ZMod 4) - 1) = 1 := by decide
  by_cases h : D.isOver (c, 0) = s c
  · have s0 : D.smooth s (c, 0) = (c, 1) := (if_pos h).trans (by rw [e1])
    have s2 : D.smooth s (c, 2) = (c, 3) := (if_pos (h02.trans h)).trans (by rw [e2])
    rw [← s0, ← s2, dartCircle_smooth, dartCircle_smooth]
  · have s0 : D.smooth s (c, 0) = (c, 3) := (if_neg h).trans (by rw [e3])
    have s2 : D.smooth s (c, 2) = (c, 1) := (if_neg (fun h' => h (h02.symm.trans h'))).trans
      (by rw [e4])
    rw [← s0, ← s2, dartCircle_smooth, dartCircle_smooth, Sym2.eq_swap]

/-- `A`-adequacy can be tested on the darts `1` and `3` instead of the darts `0` and `2`. -/
theorem isAAdequate_iff_dartCircle_one_three (D : PD) :
    D.IsAAdequate ↔ ∀ c : D.Crossing,
      D.dartCircle (fun _ => false) (c, 1) ≠ D.dartCircle (fun _ => false) (c, 3) := by
  rw [isAAdequate_iff_dartCircle]
  refine forall_congr' fun c => not_congr ?_
  have h := dartCircle_one_three D (fun _ => false) c
  constructor
  · intro h0
    rw [h0] at h
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h1.trans h2.symm
    · exact h1.trans h2.symm
  · intro h1
    rw [h1] at h
    rcases Sym2.eq_iff.1 h.symm with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact h2.trans h3.symm
    · exact h2.trans h3.symm

/-! ### Adequacy through the number of circles -/

/-- A diagram is `A`-adequate exactly when changing the smoothing at any single crossing of the
all-`A` state lowers the number of circles by one. -/
theorem isAAdequate_iff_numCircles (D : PD) :
    D.IsAAdequate ↔ ∀ c : D.Crossing,
      D.numCircles (Function.update (fun _ => false) c true) + 1 = D.numCircles fun _ => false := by
  rw [isAAdequate_iff_dartCircle]
  exact forall_congr' fun c => D.dartCircle_ne_iff_numCircles (fun _ => false) c

/-- A diagram is `B`-adequate exactly when changing the smoothing at any single crossing of the
all-`B` state lowers the number of circles by one. -/
theorem isBAdequate_iff_numCircles (D : PD) :
    D.IsBAdequate ↔ ∀ c : D.Crossing,
      D.numCircles (Function.update (fun _ => true) c false) + 1 = D.numCircles fun _ => true := by
  rw [isBAdequate_iff_dartCircle]
  exact forall_congr' fun c => D.dartCircle_ne_iff_numCircles (fun _ => true) c

/-- A diagram fails to be `A`-adequate exactly when changing the smoothing at some crossing of the
all-`A` state does not lower the number of circles. -/
theorem not_isAAdequate_iff_numCircles (D : PD) :
    ¬ D.IsAAdequate ↔ ∃ c : D.Crossing,
      D.numCircles (fun _ => false) ≤ D.numCircles (Function.update (fun _ => false) c true) := by
  rw [isAAdequate_iff_dartCircle, not_forall]
  refine exists_congr fun c => ?_
  rw [not_not]
  exact D.dartCircle_eq_iff_numCircles_le (fun _ => false) c

/-- In the standard diagram of the left-handed trefoil, the all-`A` state has three circles and
every state with a single `B`-smoothing has two. -/
theorem numCircles_trefoilLeft :
    trefoilLeft.numCircles (fun _ => false) = 3 ∧
      ∀ c, trefoilLeft.numCircles (Function.update (fun _ => false) c true) = 2 := by
  decide

/-! ### Mirror images and relabellings -/

/-- The smoothings of the mirror image are those of the diagram with `A` and `B` exchanged. -/
theorem mirror_smooth (D : PD) (s : D.State) (d : D.Dart) :
    D.mirror.smooth s d = D.smooth (fun c => !s c) d := by
  have h : D.mirror.isOver d = !D.isOver d := rfl
  cases h1 : D.isOver d <;> cases h2 : s d.1 <;> simp [smooth, h, h1, h2] <;> rfl

/-- A state of the mirror image has as many circles as the opposite state of the diagram. -/
theorem mirror_numCircles (D : PD) (s : D.State) :
    D.mirror.numCircles s = D.numCircles fun c => !s c := by
  have h : D.mirror.smoothPerm s = D.smoothPerm fun c => !s c :=
    Equiv.ext fun d => mirror_smooth D s d
  unfold numCircles
  rw [h]
  rfl

/-- The opposite of a constant state switched at one crossing. -/
theorem not_update_const (D : PD) (b : Bool) (c : D.Crossing) :
    (fun c' => !(Function.update (fun _ => b : D.State) c (!b)) c') =
      Function.update (fun _ => !b) c b := by
  funext c'
  by_cases hc : c' = c
  · subst hc; simp
  · simp [Function.update_of_ne hc]

/-- Switching one crossing of a constant state of the mirror image gives as many circles as
switching it in the opposite constant state of the diagram. -/
theorem mirror_numCircles_update (D : PD) (b : Bool) (c : D.Crossing) :
    D.mirror.numCircles (Function.update (fun _ => b : D.State) c (!b)) =
      D.numCircles (Function.update (fun _ => !b) c b) :=
  (mirror_numCircles D _).trans (congrArg D.numCircles (not_update_const D b c))

/-- The mirror image of a diagram is `A`-adequate exactly when the diagram is `B`-adequate. -/
theorem isAAdequate_mirror (D : PD) : D.mirror.IsAAdequate ↔ D.IsBAdequate := by
  rw [isAAdequate_iff_numCircles, isBAdequate_iff_numCircles]
  show (∀ c : D.Crossing,
    D.mirror.numCircles (Function.update (fun _ => false : D.State) c true) + 1 =
      D.mirror.numCircles (fun _ => false : D.State)) ↔ _
  refine forall_congr' fun c => ?_
  have h1 : D.mirror.numCircles (Function.update (fun _ => false : D.State) c true) =
      D.numCircles (Function.update (fun _ => true) c false) := mirror_numCircles_update D false c
  have h2 : D.mirror.numCircles (fun _ => false : D.State) = D.numCircles fun _ => true :=
    mirror_numCircles D _
  rw [h1, h2]

/-- The mirror image of a diagram is `B`-adequate exactly when the diagram is `A`-adequate. -/
theorem isBAdequate_mirror (D : PD) : D.mirror.IsBAdequate ↔ D.IsAAdequate := by
  rw [isAAdequate_iff_numCircles, isBAdequate_iff_numCircles]
  show (∀ c : D.Crossing,
    D.mirror.numCircles (Function.update (fun _ => true : D.State) c false) + 1 =
      D.mirror.numCircles (fun _ => true : D.State)) ↔ _
  refine forall_congr' fun c => ?_
  have h1 : D.mirror.numCircles (Function.update (fun _ => true : D.State) c false) =
      D.numCircles (Function.update (fun _ => false) c true) := mirror_numCircles_update D true c
  have h2 : D.mirror.numCircles (fun _ => true : D.State) = D.numCircles fun _ => false :=
    mirror_numCircles D _
  rw [h1, h2]

/-- The mirror image of an adequate diagram is adequate, and conversely. -/
theorem isAdequate_mirror (D : PD) : D.mirror.IsAdequate ↔ D.IsAdequate := by
  unfold IsAdequate
  rw [isAAdequate_mirror, isBAdequate_mirror]
  exact and_comm

/-- Switching one crossing of a constant state lowers the number of circles by one in a code
exactly when it does so in a relabelled code. -/
theorem numCircles_update_of_isIsoVia {D D' : PD} {e : D.Crossing ≃ D'.Crossing}
    {r : D.Crossing → ZMod 4} (h : D.IsIsoVia D' e r) (b : Bool) (c : D.Crossing) :
    D'.numCircles (Function.update (fun _ => b) (e c) (!b)) + 1 = D'.numCircles (fun _ => b) ↔
      D.numCircles (Function.update (fun _ => b) c (!b)) + 1 = D.numCircles fun _ => b := by
  have h1 := h.numCircles_eq (Function.update (fun _ => b) (e c) (!b))
  have h2 := h.numCircles_eq (fun _ => b)
  have h3 : (fun x => Function.update (fun _ => b : D'.State) (e c) (!b) (e x)) =
      Function.update (fun _ => b) c (!b) := by
    funext x
    by_cases hx : x = c
    · subst hx; simp
    · rw [Function.update_of_ne hx, Function.update_of_ne fun h' => hx (e.injective h')]
  rw [h3] at h1
  rw [← h1, ← h2]

/-- `A`-adequacy does not depend on the labelling of the crossings and darts. -/
theorem isAAdequate_of_iso {D D' : PD} (h : D.Iso D') (hD : D.IsAAdequate) : D'.IsAAdequate := by
  obtain ⟨e, r, hv⟩ := (D.iso_iff D').1 h
  rw [isAAdequate_iff_numCircles] at hD ⊢
  intro c'
  obtain ⟨c, rfl⟩ := e.surjective c'
  exact (numCircles_update_of_isIsoVia hv false c).2 (hD c)

/-- `B`-adequacy does not depend on the labelling of the crossings and darts. -/
theorem isBAdequate_of_iso {D D' : PD} (h : D.Iso D') (hD : D.IsBAdequate) : D'.IsBAdequate := by
  obtain ⟨e, r, hv⟩ := (D.iso_iff D').1 h
  rw [isBAdequate_iff_numCircles] at hD ⊢
  intro c'
  obtain ⟨c, rfl⟩ := e.surjective c'
  exact (numCircles_update_of_isIsoVia hv true c).2 (hD c)

/-- Adequacy does not depend on the labelling of the crossings and darts. -/
theorem isAdequate_of_iso {D D' : PD} (h : D.Iso D') (hD : D.IsAdequate) : D'.IsAdequate :=
  ⟨isAAdequate_of_iso h hD.1, isBAdequate_of_iso h hD.2⟩

/-! ### Families of adequate diagrams -/

/-- All reduced alternating diagrams are adequate. -/
theorem isAdequate_of_isAlternating_of_isReduced {D : PD} (ha : D.IsAlternating)
    (hr : D.IsReduced) : D.IsAdequate := by
  constructor
  · rw [isAAdequate_iff_numCircles]
    intro c
    have h := ha.numCircles_singleton_lt (hr c)
    have e1 : LinkPoly.stateOf D {c} = Function.update (fun _ => false) c true := by
      funext x
      by_cases hx : x = c
      · subst hx; simp [LinkPoly.stateOf]
      · simp [LinkPoly.stateOf, hx]
    have e2 : LinkPoly.stateOf D ∅ = fun _ => false := by
      funext x; simp [LinkPoly.stateOf]
    rw [e1, e2] at h
    have t := D.numCircles_update_not (fun _ => false) c
    simp only [Bool.not_false] at t
    rcases t with ⟨-, h2⟩ | ⟨-, h2 | h2⟩
    · exact h2
    · omega
    · omega
  · rw [isBAdequate_iff_numCircles]
    intro c
    have h := ha.numCircles_erase_lt (hr c)
    have e1 : LinkPoly.stateOf D (Finset.univ.erase c) = Function.update (fun _ => true) c false := by
      funext x
      by_cases hx : x = c
      · subst hx; simp [LinkPoly.stateOf]
      · simp [LinkPoly.stateOf, hx]
    have e2 : LinkPoly.stateOf D Finset.univ = fun _ => true := by
      funext x; simp [LinkPoly.stateOf]
    rw [e1, e2] at h
    have t := D.numCircles_update_not (fun _ => true) c
    simp only [Bool.not_true] at t
    rcases t with ⟨-, h2⟩ | ⟨-, h2 | h2⟩
    · exact h2
    · omega
    · omega

/-- A reduced diagram that is not alternating need not be adequate: the standard diagram of the
knot `8_19` has no nugatory crossing. -/
theorem isReduced_knot819 : knot819.IsReduced := by decide

set_option maxRecDepth 1000000 in
/-- The standard diagrams of the pretzel knots `(-2, 3, p)` with `p = 1, 3, 7` are `A`-adequate
and not `B`-adequate. -/
theorem isAAdequate_pretzel :
    ((pretzel [-2, 3, 1]).IsAAdequate ∧ ¬ (pretzel [-2, 3, 1]).IsBAdequate) ∧
      ((pretzel [-2, 3, 3]).IsAAdequate ∧ ¬ (pretzel [-2, 3, 3]).IsBAdequate) ∧
        ((pretzel [-2, 3, 7]).IsAAdequate ∧ ¬ (pretzel [-2, 3, 7]).IsBAdequate) := by
  decide

set_option maxRecDepth 1000000 in
/-- The standard diagrams of the pretzel knots `(-2, 3, p)` with `p = -1, -3` are `B`-adequate
and not `A`-adequate. -/
theorem isBAdequate_pretzel :
    ((pretzel [-2, 3, -1]).IsBAdequate ∧ ¬ (pretzel [-2, 3, -1]).IsAAdequate) ∧
      ((pretzel [-2, 3, -3]).IsBAdequate ∧ ¬ (pretzel [-2, 3, -3]).IsAAdequate) := by
  decide

/-- The closure of the positive braid word `σ₁ σ₂` on three strands is `A`-adequate and not
`B`-adequate. -/
theorem isAAdequate_closureDiagram :
    (Braid.closureDiagram (n := 3) [(0, true), (1, true)]).IsAAdequate ∧
      ¬ (Braid.closureDiagram (n := 3) [(0, true), (1, true)]).IsBAdequate := by
  decide

/-- The closure of the positive braid word `σ₁³ σ₂³` on three strands, in which every generator
occurs three times, is adequate. -/
theorem isAdequate_closureDiagram :
    (Braid.closureDiagram (n := 3)
      [(0, true), (0, true), (0, true), (1, true), (1, true), (1, true)]).IsAdequate := by
  decide

/-- The closure of the negative braid word `σ₁⁻¹ σ₂⁻¹` on three strands is `B`-adequate and not
`A`-adequate. -/
theorem isBAdequate_closureDiagram :
    (Braid.closureDiagram (n := 3) [(0, false), (1, false)]).IsBAdequate ∧
      ¬ (Braid.closureDiagram (n := 3) [(0, false), (1, false)]).IsAAdequate := by
  decide

/-! ### Planar diagrams -/

/-- On a planar diagram, `A`-adequacy fails exactly when changing the smoothing at some crossing
of the all-`A` state splits a circle in two: the two arcs of the smoothing at that crossing lie on
one circle. -/
theorem not_isAAdequate_iff_of_isPlanar {D : PD} (hD : D.IsPlanar) :
    ¬ D.IsAAdequate ↔ ∃ c : D.Crossing,
      D.numCircles (Function.update (fun _ => false) c true) =
        D.numCircles (fun _ => false) + 1 := by
  rw [not_isAAdequate_iff_numCircles]
  refine exists_congr fun c => ?_
  have h := hD.numCircles_update (fun _ => false) c
  have e : Function.update (fun _ : D.Crossing => false) c (!false) =
      Function.update (fun _ => false) c true := rfl
  rw [e] at h
  omega

/-- **Seifert circles.**  On a planar diagram, let a state respect an orientation: each of its
smoothing arcs joins an end at which a strand arrives to an end at which a strand leaves.  Then
its state graph has no loop: every crossing joins two different circles of the state. -/
theorem stateGraph_loopless_of_out_smooth {D : PD} (hD : D.IsPlanar) (o : D.Orientation)
    (s : D.State) (hs : ∀ d : D.Dart, o.out (D.smooth s d) = !o.out d) :
    (D.stateGraph s).Loopless := by
  rw [D.stateGraph_loopless_iff]
  intro c hc
  rw [D.dartCircle_eq_iff] at hc
  have hstep : ∀ x : D.Dart, o.out ((D.smoothPerm s * D.edgePerm) x) = o.out x := by
    intro x
    show o.out (D.smooth s (D.edge x)) = o.out x
    rw [hs, o.out_edge, Bool.not_not]
  have hpow : ∀ (k : ℕ) (x : D.Dart), o.out (((D.smoothPerm s * D.edgePerm) ^ k) x) = o.out x := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih]
  have hcyc : ∀ x y : D.Dart, (D.smoothPerm s * D.edgePerm).SameCycle x y → o.out x = o.out y := by
    intro x y h
    obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
    exact (hpow k x).symm
  rcases hc with hc | hc
  · have h1 := hcyc _ _ hc
    have h2 : o.out ((c, 2) : D.Dart) = !o.out (c, 0) := o.out_opp (c, 0)
    rw [h2] at h1
    cases h : o.out (c, 0) <;> simp [h] at h1
  · obtain ⟨-, -, h3⟩ := InvolutionPair.card_cycles_repair_mul (e := D.edgePerm)
      (a := D.smoothPerm s) D.edge_edge D.edge_ne (D.smooth_involutive s) (D.smooth_ne s)
      (D.dart_zero_ne_two c)
    have h4 := h3 hc
    rw [← D.smoothPerm_update_not s c, ← numCycles_eq_natCard, ← numCycles_eq_natCard] at h4
    have n1 := D.numCycles_smoothPerm_mul s
    have n2 := D.numCycles_smoothPerm_mul (Function.update s c (!s c))
    have h5 := hD.numCircles_update s c
    omega

/-- A planar diagram with an orientation for which all crossings are positive is `A`-adequate:
its all-`A` state consists of its Seifert circles. -/
theorem isAAdequate_of_sign_eq_one {D : PD} (hD : D.IsPlanar) (o : D.Orientation)
    (h : ∀ c, D.sign o c = 1) : D.IsAAdequate :=
  stateGraph_loopless_of_out_smooth hD o _ fun d => (D.sign_eq_one_iff o d.1).1 (h d.1) d.2

/-- A planar diagram with an orientation for which all crossings are negative is
`B`-adequate. -/
theorem isBAdequate_of_sign_eq_neg_one {D : PD} (hD : D.IsPlanar) (o : D.Orientation)
    (h : ∀ c, D.sign o c = -1) : D.IsBAdequate :=
  stateGraph_loopless_of_out_smooth hD o _ fun d => (D.sign_eq_neg_one_iff o d.1).1 (h d.1) d.2

/-! ### Cables -/

/-- Every blackboard cable of an `A`-adequate diagram is `A`-adequate, whatever the number of
parallel copies of the components. -/
theorem isAAdequate_cable_of_isAAdequate {D : PD} (h : D.IsAAdequate) (k : ℕ) :
    (D.cable fun _ => k).IsAAdequate :=
  (isAAdequate_iff_dartCircle _).2
    (D.dartCircle_cable_ne k ((isAAdequate_iff_dartCircle D).1 h))

/-- Every blackboard cable of a `B`-adequate diagram is `B`-adequate: the cable of the mirror
image is the mirror image of the cable. -/
theorem isBAdequate_cable_of_isBAdequate {D : PD} (h : D.IsBAdequate) (k : ℕ) :
    (D.cable fun _ => k).IsBAdequate := by
  have h1 := isAAdequate_cable_of_isAAdequate ((isAAdequate_mirror D).2 h) k
  have h2 : (D.mirror.cable fun _ => k) = (D.cable fun _ => k).mirror := D.cable_mirror _
  rw [h2] at h1
  exact (isAAdequate_mirror _).1 h1

/-- Every blackboard cable of an adequate diagram is adequate. -/
theorem isAdequate_cable_of_isAdequate {D : PD} (h : D.IsAdequate) (k : ℕ) :
    (D.cable fun _ => k).IsAdequate :=
  ⟨isAAdequate_cable_of_isAAdequate h.1 k, isBAdequate_cable_of_isBAdequate h.2 k⟩

set_option maxRecDepth 1000000 in
/-- The blackboard cables with two parallel copies of the standard diagrams of the Hopf link and
of the left-handed trefoil, which are adequate, are adequate. -/
theorem isAdequate_cable :
    (hopf.cable fun _ => 2).IsAdequate ∧ (trefoilLeft.cable fun _ => 2).IsAdequate := by
  decide +kernel

set_option maxRecDepth 1000000 in
/-- The blackboard cable with two parallel copies of the diagram of the unknot with one positive
crossing is, like that diagram, `A`-adequate and not `B`-adequate. -/
theorem isAAdequate_cable_kink :
    (kink.cable fun _ => 2).IsAAdequate ∧ ¬ (kink.cable fun _ => 2).IsBAdequate := by
  decide +kernel

end AdequateSanity

end PD

end Diagram
