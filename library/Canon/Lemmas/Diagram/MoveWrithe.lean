/-
Local writhes of an oriented diagram under the Reidemeister moves.
-/
import Canon.Lemmas.Diagram.MoveForms
import Canon.Lemmas.Diagram.FlipTriangle
import Canon.Lemmas.Diagram.Erase
import Canon.Lemmas.Diagram.TriangleWrithe
import Mathlib.Data.Fintype.BigOperators

/-!
# The writhe under oriented Reidemeister moves

The oriented Reidemeister moves of `Canon.Diagram.Reidemeister`, compared with the moves of
diagrams without orientation, and the effect of the first and second moves on the writhe.  The
third move is treated in `Canon.Lemmas.Diagram.TriangleWrithe`.

## Local writhes

* `Diagram.PD.sign_eq_ite`: the local writhe can be read at any pair of consecutive darts of a
  crossing;
* `Diagram.PD.sign_eq_of_dart_eq`: it is preserved by a relabelling of the darts which respects
  over strands and directions;
* `Diagram.PD.sign_of_edge_eq_rot`: the crossing of a curl has the local writhe prescribed by its
  over strand, whatever the orientation;
* `Diagram.PD.sign_add_sign_of_bigon`: the two crossings of a bigon between an over strand and an
  under strand have opposite local writhes;
* `Diagram.PD.sign_eq_of_out_eq_not`: reversing all strands keeps the local writhes.

## Moves

* `Diagram.PD.ErasesCarrying.writhe_eq`: the writhe of a diagram with crossings erased;
* `Diagram.PD.IsOrientedMove.addsCurl`, `Diagram.PD.IsOrientedMove.addsBigon`,
  `Diagram.PD.IsOrientedMove.flipsTriangle`, `Diagram.PD.IsOrientedMove.isReidemeisterMove`: an
  oriented move is a move of the underlying diagrams; the curl of the form `(ccw, firstOver)` is
  positive exactly when the two booleans differ;
* `Diagram.PD.IsOrientedMove.writhe_curl`, `Diagram.PD.IsOrientedMove.writhe_bigon`: the first
  move changes the writhe by the sign of the curl, the second keeps it;
* `Diagram.PD.ErasesVia.pos`, `Diagram.PD.IsOrientedMove.pos`: a move never produces or destroys
  the empty diagram.
-/

namespace Diagram

namespace PD

/-- The local writhe of a crossing can be read at any two consecutive darts `(c, i)` and
`(c, i + 1)`: it is `+1` exactly when the two darts have the same direction (both leave the
crossing or both arrive) and the first of them lies on the over strand, or they have different
directions and the second one lies on the over strand. -/
theorem sign_eq_ite (D : PD) (o : D.Orientation) (c : D.Crossing) (i : ZMod 4) :
    D.sign o c =
      if (o.out (c, i) == o.out (c, i + 1)) != D.isOver (c, i + 1) then 1 else -1 := by
  have h4 : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  have h2 : o.out (c, 2) = !o.out (c, 0) := o.out_opp (c, 0)
  have h3 : o.out (c, 3) = !o.out (c, 1) := o.out_opp (c, 1)
  have g2 : D.isOver (c, 2) = !D.isOver (c, 1) := D.isOver_rot c 1
  have g3 : D.isOver (c, 3) = !D.isOver (c, 2) := D.isOver_rot c 2
  have g0 : D.isOver (c, 0) = !D.isOver (c, 3) := D.isOver_rot c 3
  have key : ∀ x0 x1 v : Bool,
      (((x1 == !x0) != !v) = ((x0 == x1) != v)) ∧
      ((((!x0) == (!x1)) != !!v) = ((x0 == x1) != v)) ∧
      ((((!x1) == x0) != !!!v) = ((x0 == x1) != v)) := by decide
  obtain ⟨k1, k2, k3⟩ := key (o.out (c, 0)) (o.out (c, 1)) (D.isOver (c, 1))
  unfold sign oddOver
  rcases h4 i with rfl | rfl | rfl | rfl
  · rfl
  · have e : o.out (c, 1 + 1) = !o.out (c, 0) := h2
    have e' : D.isOver (c, 1 + 1) = !D.isOver (c, 1) := g2
    rw [e, e', k1]
  · have e : o.out (c, 2 + 1) = !o.out (c, 1) := h3
    have e' : D.isOver (c, 2 + 1) = !!D.isOver (c, 1) := by rw [← g2]; exact g3
    rw [e, e', h2, k2]
  · have e : o.out (c, 3 + 1) = o.out (c, 0) := rfl
    have e' : D.isOver (c, 3 + 1) = !!!D.isOver (c, 1) := by rw [← g2, ← g3]; exact g0
    rw [e, e', h3, k3]

/-- The local writhe of a crossing is preserved by a relabelling of its darts: if the darts of a
crossing `y` of `D'`, rotated by `ρ`, carry the same over labels and the same directions as the
darts of a crossing `x` of `D`, the two crossings have the same local writhe. -/
theorem sign_eq_of_dart_eq {D D' : PD} (o : D.Orientation) (o' : D'.Orientation)
    (x : D.Crossing) (y : D'.Crossing) (ρ : ZMod 4)
    (hover : ∀ i, D'.isOver (y, i + ρ) = D.isOver (x, i))
    (hout : ∀ i, o'.out (y, i + ρ) = o.out (x, i)) :
    D'.sign o' y = D.sign o x := by
  rw [D'.sign_eq_ite o' y ρ, D.sign_eq_ite o x 0]
  have h0 := hout 0
  have h1 := hout 1
  have h1' := hover 1
  rw [zero_add] at h0
  rw [add_comm] at h1 h1'
  rw [h0, h1, h1', zero_add]

/-- The writhe of a diagram from which crossings have been erased: if the crossings of `D` are
matched by an injective map `f`, with rotations `r` of the dart labels, with the crossings of `D'`
outside the list `cs`, so that over labels and directions correspond, then the writhe of `D'` is
the writhe of `D` plus the local writhes of the crossings of the list. -/
theorem writhe_eq_add_sum_of_erased {D D' : PD} (o : D.Orientation) (o' : D'.Orientation)
    (cs : List D'.Crossing) (f : D.Crossing → D'.Crossing) (r : D.Crossing → ZMod 4)
    (hf : Function.Injective f) (hcs : ∀ b, b ∈ cs ↔ ∀ x, f x ≠ b)
    (hover : ∀ x i, D'.isOver (f x, i + r x) = D.isOver (x, i))
    (hout : ∀ x i, o'.out (f x, i + r x) = o.out (x, i)) :
    D'.writhe o' = D.writhe o + ∑ c ∈ cs.toFinset, D'.sign o' c := by
  unfold writhe
  have hcompl : cs.toFinset = (Finset.univ.image f)ᶜ := by
    ext b
    rw [List.mem_toFinset, hcs b, Finset.mem_compl, Finset.mem_image]
    constructor
    · rintro h ⟨x, -, hx⟩
      exact h x hx
    · intro h x hx
      exact h ⟨x, Finset.mem_univ x, hx⟩
  rw [hcompl, ← Finset.sum_add_sum_compl (Finset.univ.image f) fun c => D'.sign o' c,
    Finset.sum_image fun a _ b _ h => hf h]
  congr 1
  exact Finset.sum_congr rfl fun x _ =>
    sign_eq_of_dart_eq o o' x (f x) (r x) (hover x) (hout x)

/-- The crossing of a curl: if an arc joins a dart `d` to the next dart counterclockwise at the
same crossing, that crossing has local writhe `+1` when `d` lies on the under strand and `-1`
when `d` lies on the over strand, for every orientation of the diagram. -/
theorem sign_of_edge_eq_rot (D : PD) (o : D.Orientation) (d : D.Dart)
    (hd : D.edge d = D.rot d) : D.sign o d.1 = if D.isOver d then -1 else 1 := by
  have h1 : o.out (d.1, d.2 + 1) = !o.out (d.1, d.2) := by
    have := o.out_edge d
    rw [hd] at this
    exact this
  rw [D.sign_eq_ite o d.1 d.2, h1, D.isOver_rot d.1 d.2]
  cases o.out (d.1, d.2) <;> cases D.isOver (d.1, d.2) <;> rfl

/-- The two crossings of a bigon: if the arc leaving at the dart after `a` ends at `b`, the arc
leaving at the dart after `b` ends at `a`, and exactly one of `a`, `b` lies on an over strand,
the crossings of `a` and `b` have opposite local writhes, for every orientation. -/
theorem sign_add_sign_of_bigon (D : PD) (o : D.Orientation) (a b : D.Dart)
    (hab : D.edge (D.rot a) = b) (hba : D.edge (D.rot b) = a)
    (hover : D.isOver a ≠ D.isOver b) : D.sign o a.1 + D.sign o b.1 = 0 := by
  have h1 : o.out (b.1, b.2) = !o.out (a.1, a.2 + 1) := by
    have := o.out_edge (D.rot a)
    rw [hab] at this
    exact this
  have h2 : o.out (a.1, a.2) = !o.out (b.1, b.2 + 1) := by
    have := o.out_edge (D.rot b)
    rw [hba] at this
    exact this
  have hover' : D.isOver (a.1, a.2) ≠ D.isOver (b.1, b.2) := hover
  rw [D.sign_eq_ite o a.1 a.2, D.sign_eq_ite o b.1 b.2, D.isOver_rot a.1 a.2,
    D.isOver_rot b.1 b.2, h1, h2]
  revert hover'
  cases o.out (a.1, a.2 + 1) <;> cases o.out (b.1, b.2 + 1) <;>
    cases D.isOver (a.1, a.2) <;> cases D.isOver (b.1, b.2) <;> simp

/-- Reversing the direction of every dart keeps the local writhes: the local writhe of a crossing
does not change when both strands through it are reversed. -/
theorem sign_eq_of_out_eq_not (D : PD) {o o' : D.Orientation} (h : ∀ d, o'.out d = !o.out d)
    (c : D.Crossing) : D.sign o' c = D.sign o c := by
  unfold sign
  rw [h, h]
  cases o.out (c, 0) <;> cases o.out (c, 1) <;> rfl

/-- Reversing the direction of every dart keeps the writhe. -/
theorem writhe_eq_of_out_eq_not (D : PD) {o o' : D.Orientation} (h : ∀ d, o'.out d = !o.out d) :
    D.writhe o' = D.writhe o :=
  Finset.sum_congr rfl fun c _ => D.sign_eq_of_out_eq_not h c

/-- Erasing crossings so that directions are carried along is erasing crossings. -/
theorem ErasesCarrying.erases {D' D : PD} {cs : List D'.Crossing} {dir' : D'.Dart → Bool}
    {dir : D.Dart → Bool} (h : D'.ErasesCarrying cs D dir' dir) : D'.Erases cs D := by
  obtain ⟨f, r, h, -⟩ := h
  exact ⟨f, r, h⟩

/-- The writhe of an oriented diagram with crossings erased: the writhe of the larger diagram is
the writhe of the smaller one plus the local writhes of the erased crossings. -/
theorem ErasesCarrying.writhe_eq {D' D : PD} {cs : List D'.Crossing} {o' : D'.Orientation}
    {o : D.Orientation} (h : D'.ErasesCarrying cs D o'.out o.out) :
    D'.writhe o' = D.writhe o + ∑ c ∈ cs.toFinset, D'.sign o' c := by
  obtain ⟨f, r, ⟨-, hf, hcs, -, hover⟩, hout⟩ := h
  exact writhe_eq_add_sum_of_erased o o' cs f r hf hcs hover hout

/-- A diagram without crossings has as many circles as components without crossings, in its only
state. -/
theorem numCircles_eq_loops_of_crossingless (D : PD) (h0 : D.numCrossings = 0) (s : D.State) :
    D.numCircles s = D.loops := by
  have hE : IsEmpty D.Dart := ⟨fun d => by have := d.1.2; omega⟩
  have hQ : IsEmpty (Quotient (StateCircles.circleSetoid D.edge (D.smooth s))) :=
    ⟨fun q => Quotient.inductionOn q fun d => hE.false d⟩
  rw [D.numCircles_eq]
  unfold StateCircles.numCircles
  rw [Nat.card_of_isEmpty, zero_add]

/-- Erasing crossings of a diagram that has a crossing or a loop never gives the empty diagram:
the diagram with the crossings erased has a crossing or a loop. -/
theorem ErasesVia.pos {D' D : PD} {cs : List D'.Crossing} {f : D.Crossing → D'.Crossing}
    {r : D.Crossing → ZMod 4} (h : D'.ErasesVia cs D f r) (hcs : cs.Nodup)
    (hD' : 0 < D'.numCrossings ∨ 0 < D'.loops) : 0 < D.numCrossings ∨ 0 < D.loops := by
  by_contra hcon
  have h0 : D.numCrossings = 0 := by omega
  have h1 : D.loops = 0 := by omega
  have key := h.numCircles_eq hcs fun _ => false
  rw [D.numCircles_eq_loops_of_crossingless h0, h1] at key
  rcases hD' with hc | hl
  · have : Nonempty (Quotient (StateCircles.circleSetoid D'.edge
        (D'.passThrough cs (D'.smooth fun _ => false)))) := ⟨Quotient.mk _ (⟨0, hc⟩, 0)⟩
    have hpos := Nat.card_pos (α := Quotient (StateCircles.circleSetoid D'.edge
        (D'.passThrough cs (D'.smooth fun _ => false))))
    unfold StateCircles.numCircles at key
    omega
  · omega

variable {X Y : Σ D : PD, D.Orientation}

/-- The dart of the curl of an oriented first move of the form `(ccw, firstOver)` lies on the
over strand exactly when the two booleans agree. -/
theorem isOver_of_curl_form (D : PD) (o : D.Orientation) (d : D.Dart) {ccw firstOver : Bool}
    (hout : o.out d = ccw) (hover : D.isOver (if o.out d then d else D.rot d) = firstOver) :
    D.isOver d = !(ccw != firstOver) := by
  rw [hout] at hover
  have hrot : D.isOver (D.rot d) = !D.isOver d := D.isOver_rot d.1 d.2
  revert hover
  cases ccw <;> cases firstOver <;> simp [hrot]

/-- An oriented first move adds a curl to the underlying diagram; the curl is positive exactly
when the loop is passed counterclockwise with the first passage under, or clockwise with the first
passage over. -/
theorem IsOrientedMove.addsCurl {ccw firstOver : Bool}
    (h : IsOrientedMove (.inl (ccw, firstOver)) X Y) : AddsCurl (ccw != firstOver) X.1 Y.1 := by
  obtain ⟨d, hd, hout, hover, he⟩ := h
  exact ⟨d, hd, Y.1.isOver_of_curl_form Y.2 d hout hover, he.erases⟩

/-- An oriented first move changes the writhe by the sign of the curl. -/
theorem IsOrientedMove.writhe_curl {ccw firstOver : Bool}
    (h : IsOrientedMove (.inl (ccw, firstOver)) X Y) :
    Y.1.writhe Y.2 = X.1.writhe X.2 + if (ccw != firstOver) = true then 1 else -1 := by
  obtain ⟨d, hd, hout, hover, he⟩ := h
  rw [he.writhe_eq, List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.sum_singleton,
    Y.1.sign_of_edge_eq_rot Y.2 d hd, Y.1.isOver_of_curl_form Y.2 d hout hover]
  cases ccw <;> cases firstOver <;> rfl

/-- An oriented second move pushes one strand over another in the underlying diagram. -/
theorem IsOrientedMove.addsBigon {parallel firstPositive : Bool}
    (h : IsOrientedMove (.inr (.inl (parallel, firstPositive))) X Y) : AddsBigon X.1 Y.1 := by
  obtain ⟨a, b, hab, e1, e2, oa, ob, -, -, he⟩ := h.addsOrientedBigon
  refine ⟨a, b, hab, e1, e2, ?_, he.erases⟩
  rw [oa, ob]
  exact Bool.noConfusion

/-- An oriented second move keeps the writhe: the two new crossings have opposite signs. -/
theorem IsOrientedMove.writhe_bigon {parallel firstPositive : Bool}
    (h : IsOrientedMove (.inr (.inl (parallel, firstPositive))) X Y) :
    Y.1.writhe Y.2 = X.1.writhe X.2 := by
  obtain ⟨a, b, hab, e1, e2, oa, ob, -, -, he⟩ := h.addsOrientedBigon
  have hover : Y.1.isOver a ≠ Y.1.isOver b := by
    rw [oa, ob]
    exact Bool.noConfusion
  rw [he.writhe_eq, List.toFinset_cons, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
    Finset.sum_insert (by simpa using hab), Finset.sum_singleton,
    Y.1.sign_add_sign_of_bigon Y.2 a b e1 e2 hover, add_zero]

/-- An oriented third move moves a strand across a crossing in the underlying diagram. -/
theorem IsOrientedMove.flipsTriangle {tm tb mb : Bool}
    (h : IsOrientedMove (.inr (.inr (tm, tb, mb))) X Y) : FlipsTriangle X.1 Y.1 := by
  obtain ⟨a, b, c, hab, hbc, hac, e1, e2, e3, oa, oc, -, -, -, hiso⟩ :=
    flipsOrientedTriangle_iff.1 h
  refine flipsTriangle_iff.2 ⟨a, b, c, hab, hbc, hac, e1, e2, e3, ?_, hiso.iso⟩
  rw [oa, oc]
  rintro ⟨h1, h2⟩
  rw [← h1] at h2
  exact Bool.noConfusion h2

/-- An oriented Reidemeister move is a Reidemeister move of the underlying diagrams. -/
theorem IsOrientedMove.isReidemeisterMove
    {τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool} (h : IsOrientedMove τ X Y) :
    X.1.IsReidemeisterMove Y.1 := by
  rcases τ with ⟨ccw, firstOver⟩ | ⟨parallel, firstPositive⟩ | ⟨tm, tb, mb⟩
  · exact Or.inl (Or.inl ⟨_, h.addsCurl⟩)
  · exact Or.inr (Or.inl (h.isOmega2_of_addsBigon h.addsBigon))
  · exact Or.inr (Or.inr (Or.inl h.flipsTriangle))

/-- Neither of two oriented diagrams that differ by a Reidemeister move is empty: each has a
crossing or a loop. -/
theorem IsOrientedMove.pos {τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool}
    (h : IsOrientedMove τ X Y) :
    (0 < X.1.numCrossings ∨ 0 < X.1.loops) ∧ (0 < Y.1.numCrossings ∨ 0 < Y.1.loops) := by
  rcases τ with ⟨ccw, firstOver⟩ | ⟨parallel, firstPositive⟩ | ⟨tm, tb, mb⟩
  · obtain ⟨d, -, -, -, f, r, he, -⟩ := h
    have hY : 0 < Y.1.numCrossings ∨ 0 < Y.1.loops := Or.inl (Fin.pos d.1)
    exact ⟨he.pos (List.nodup_singleton _) hY, hY⟩
  · obtain ⟨a, b, hab, -, -, -, -, -, -, f, r, he, -⟩ := h.addsOrientedBigon
    have hY : 0 < Y.1.numCrossings ∨ 0 < Y.1.loops := Or.inl (Fin.pos a.1)
    exact ⟨he.pos (by simpa using hab) hY, hY⟩
  · obtain ⟨a, b, c, -, -, -, -, -, -, -, -, -, -, -, hiso⟩ := flipsOrientedTriangle_iff.1 h
    obtain ⟨-, e, -⟩ := hiso
    exact ⟨Or.inl (Fin.pos a.1), Or.inl (Fin.pos (e a.1))⟩

end PD

end Diagram
