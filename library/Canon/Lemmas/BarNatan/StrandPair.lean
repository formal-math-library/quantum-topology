/-
The strands of a tangle diagram: the ends that they join and the number of closed ones.
-/
import Canon.Lemmas.BarNatan.ModelMove
import Canon.Lemmas.BarNatan.SubstAssoc
import Canon.Lemmas.BarNatan.TangleAct
import Canon.Lemmas.BarNatan.TangleComposite
import Canon.Lemmas.BarNatan.WireAct

/-!
# The strands of a tangle diagram

A strand of a tangle diagram that starts at an end runs straight through the crossings that it
meets and stops at another end; the other strands are closed.  The pairing of the ends obtained
in this way and the number of closed strands do not change under relabellings and Reidemeister
moves, so that they tell tangles apart.

Both are computed by placing into the hole around every crossing the two arcs that join opposite
darts (`BarNatan.crossStrands`); that they are compatible with placing tangle diagrams into the
holes of an arc diagram follows from the associativity of substitution.

## Main results

* `BarNatan.TangleDiagram.strandPair`, `BarNatan.TangleDiagram.numClosed`: the end at which the
  strand from a given end stops, and the number of closed strands.
* `BarNatan.ArcDiagram.strandPair_act`, `BarNatan.ArcDiagram.numClosed_act`: the strands of a
  composite diagram are determined by the arc diagram and the strands of the pieces.
* `BarNatan.OrientedTangleDiagram.RMove.strandPair_eq`: a Reidemeister move changes neither the
  ends that the strands join nor the number of closed strands.
* `BarNatan.OrientedTangle.strandPair`, `BarNatan.OrientedTangle.numClosed`: the same for oriented
  tangles.
-/

namespace BarNatan

/-- The two strands through a crossing, as an arc diagram without holes on the four darts: the
darts `0` and `2` are joined, and so are the darts `1` and `3`. -/
def crossStrands : ArcDiagram (Fin 0) (fun i => i.elim0) 4 where
  pair := Sum.map (fun p => p + 2) id
  pair_pair := by
    rintro (p | ⟨i, _⟩)
    · exact congrArg Sum.inl (by revert p; decide)
    · exact i.elim0
  pair_ne := by
    rintro (p | ⟨i, _⟩) h
    · exact absurd (Sum.inl_injective h) (by revert p; decide)
    · exact i.elim0
  loops := 0

namespace ArcDiagram

variable {ι : Type*} {ks : ι → ℕ} {k : ℕ}

/-- The marked point of the outer circle at which the arc from the marked point `q` of the outer
circle ends; `q` itself if that arc ends on a hole. -/
def outerEnd (D : ArcDiagram ι ks k) (q : Fin k) : Fin k :=
  Sum.elim id (fun _ => q) (D.pair (Sum.inl q))

/-- In a diagram without holes every arc from the outer circle ends on the outer circle. -/
theorem pair_inl_of_isEmpty [IsEmpty ι] (D : ArcDiagram ι ks k) (q : Fin k) :
    D.pair (Sum.inl q) = Sum.inl (D.outerEnd q) := by
  unfold outerEnd
  rcases D.pair (Sum.inl q) with q' | y
  · rfl
  · exact isEmptyElim y.1

/-- Renaming the holes does not change the ends of the arcs on the outer circle. -/
theorem outerEnd_reindex {ι' : Type*} (e : ι ≃ ι') (D : ArcDiagram ι ks k) (q : Fin k) :
    (D.reindex e).outerEnd q = D.outerEnd q := by
  change Sum.elim id (fun _ => q) (reindexEnd e (D.pair (Sum.inl q))) = _
  unfold outerEnd
  rcases D.pair (Sum.inl q) with q' | y <;> rfl

section Closed

variable {κ κ' : ι → Type*} {ls : ∀ i, κ i → ℕ} {ls' : ∀ i, κ' i → ℕ}

/-- The marked points of a diagram and of diagrams without holes placed into its holes do not
depend on the types that label the holes of the latter. -/
def closedMap [∀ i, IsEmpty (κ' i)] : SubstEnd ι ks k κ' ls' → SubstEnd ι ks k κ ls
  | Sum.inl x => Sum.inl x
  | Sum.inr ⟨i, Sum.inl p⟩ => Sum.inr ⟨i, Sum.inl p⟩
  | Sum.inr ⟨_, Sum.inr y⟩ => isEmptyElim y.1

/-- Different marked points stay different when the labels of the holes of the pieces change. -/
theorem closedMap_injective [∀ i, IsEmpty (κ' i)] :
    Function.Injective (closedMap (ι := ι) (ks := ks) (k := k) (κ := κ) (κ' := κ') (ls := ls)
      (ls' := ls')) := by
  rintro (x | ⟨i, (p | y)⟩) (x' | ⟨i', (p' | y')⟩) h
  · exact congrArg Sum.inl (Sum.inl_injective h)
  · exact absurd h Sum.inl_ne_inr
  · exact (IsEmpty.false y'.1).elim
  · exact absurd h Sum.inr_ne_inl
  · have h1 := Sum.inr_injective h
    obtain rfl : i = i' := congrArg Sigma.fst h1
    obtain rfl : p = p' := Sum.inl_injective (eq_of_heq (Sigma.mk.inj h1).2)
    rfl
  · exact (IsEmpty.false y'.1).elim
  · exact (IsEmpty.false y.1).elim
  · exact (IsEmpty.false y.1).elim
  · exact (IsEmpty.false y.1).elim

/-- Every marked point is a marked point for the other labels of the holes of the pieces. -/
theorem closedMap_surjective [∀ i, IsEmpty (κ i)] [∀ i, IsEmpty (κ' i)] :
    Function.Surjective (closedMap (ι := ι) (ks := ks) (k := k) (κ := κ) (κ' := κ') (ls := ls)
      (ls' := ls')) := by
  rintro (x | ⟨i, (p | y)⟩)
  · exact ⟨Sum.inl x, rfl⟩
  · exact ⟨Sum.inr ⟨i, Sum.inl p⟩, rfl⟩
  · exact (IsEmpty.false y.1).elim

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  [∀ i, Fintype (κ' i)] [∀ i, DecidableEq (κ' i)] [∀ i, IsEmpty (κ i)] [∀ i, IsEmpty (κ' i)]

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  [∀ i, Fintype (κ' i)] [∀ i, DecidableEq (κ' i)] in
/-- If the pieces have the same arcs on their outer circles, then changing the labels of their
holes carries arcs to arcs. -/
theorem closedMap_substArc (D : ArcDiagram ι ks k) (S : ∀ i, ArcDiagram (κ i) (ls i) (ks i))
    (S' : ∀ i, ArcDiagram (κ' i) (ls' i) (ks i)) (h : ∀ i p, (S' i).outerEnd p = (S i).outerEnd p)
    (z : SubstEnd ι ks k κ' ls') :
    closedMap (substArc D S' z) = substArc D S (closedMap z) := by
  rcases z with x | ⟨i, (p | y)⟩
  · rfl
  · change closedMap (Sum.inr ⟨i, (S' i).pair (Sum.inl p)⟩) = Sum.inr ⟨i, (S i).pair (Sum.inl p)⟩
    rw [pair_inl_of_isEmpty, pair_inl_of_isEmpty, h]
    rfl
  · exact (IsEmpty.false y.1).elim

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  [∀ i, Fintype (κ' i)] [∀ i, DecidableEq (κ' i)] [∀ i, IsEmpty (κ i)] in
/-- Changing the labels of the holes of the pieces carries the seam to the seam. -/
theorem closedMap_substSeam (z : SubstEnd ι ks k κ' ls') :
    (closedMap (substSeam z) : SubstEnd ι ks k κ ls) = substSeam (closedMap z) := by
  rcases z with (q | ⟨i, p⟩) | ⟨i, (p | y)⟩
  · rfl
  · rfl
  · rfl
  · exact (IsEmpty.false y.1).elim

/-- The arcs on the outer circle of a diagram into whose holes diagrams without holes have been
placed depend only on the arcs of these. -/
theorem outerEnd_subst_congr (D : ArcDiagram ι ks k) (S : ∀ i, ArcDiagram (κ i) (ls i) (ks i))
    (S' : ∀ i, ArcDiagram (κ' i) (ls' i) (ks i)) (h : ∀ i p, (S' i).outerEnd p = (S i).outerEnd p)
    (q : Fin k) : (D.subst S').outerEnd q = (D.subst S).outerEnd q := by
  have key := map_substIncl_subst_pair (D := D) (E := S) (D' := D) (E' := S')
    closedMap_injective (closedMap_substArc D S S' h) closedMap_substSeam (Sum.inl q)
  have h2 := substIncl_subst_pair D S (Sum.inl q)
  have h3 : (closedMap (substIncl (ks := ks) (κ := κ') (ls := ls') (Sum.inl q)) :
      SubstEnd ι ks k κ ls) = substIncl (Sum.inl q) := rfl
  rw [h3, ← h2] at key
  unfold outerEnd
  rcases hy' : (D.subst S').pair (Sum.inl q) with a | ⟨⟨i, j⟩, p⟩
  · rcases hy : (D.subst S).pair (Sum.inl q) with b | ⟨⟨i, j⟩, p⟩
    · rw [hy', hy] at key
      exact Sum.inl_injective (Sum.inl_injective key)
    · exact (IsEmpty.false j).elim
  · exact (IsEmpty.false j).elim

/-- The number of closed arcs of a diagram into whose holes diagrams without holes have been
placed depends only on the arcs of these and on the numbers of their closed arcs. -/
theorem loops_subst_congr (D : ArcDiagram ι ks k) (S : ∀ i, ArcDiagram (κ i) (ls i) (ks i))
    (S' : ∀ i, ArcDiagram (κ' i) (ls' i) (ks i)) (h : ∀ i p, (S' i).outerEnd p = (S i).outerEnd p)
    (hl : ∀ i, (S' i).loops = (S i).loops) : (D.subst S').loops = (D.subst S).loops := by
  change D.loops + ∑ i, (S' i).loops + Fintype.card (SubstLoop D S') =
    D.loops + ∑ i, (S i).loops + Fintype.card (SubstLoop D S)
  rw [card_substLoop_eq_of_map closedMap_injective closedMap_surjective
    (closedMap_substArc D S S' h) closedMap_substSeam, Finset.sum_congr rfl fun i _ => hl i]

end Closed

end ArcDiagram

namespace TangleDiagram

variable {k : ℕ}

/-- The end at which the strand that enters a tangle diagram at the end `q` leaves it: the strand
runs along the arcs of the diagram and straight through the crossings. -/
def strandPair (T : TangleDiagram k) (q : Fin k) : Fin k :=
  (T.arcs.subst fun _ => crossStrands).outerEnd q

/-- The number of closed strands of a tangle diagram: the closed curves without crossings and
the closed curves that run along arcs and straight through crossings. -/
def numClosed (T : TangleDiagram k) : ℕ := (T.arcs.subst fun _ => crossStrands).loops

end TangleDiagram

namespace ArcDiagram

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ}

/-- The strands of a composite diagram are the curves made of the arcs of the arc diagram and of
the strands of the pieces. -/
theorem strandPair_act (D : ArcDiagram (Fin d) ks k) (hD : D.IsDrawable)
    (T : ∀ i, TangleDiagram (ks i)) (q : Fin k) :
    (D.wireAct hD T).strandPair q =
      (D.subst fun i => (T i).arcs.subst fun _ => crossStrands).outerEnd q := by
  have h1 := reindex_subst finSigmaFinEquiv (D.subst fun i => (T i).arcs)
    (fun _ => crossStrands)
  have h2 := subst_assoc D (fun i => (T i).arcs) (fun _ _ => crossStrands)
  exact ((congrArg (fun X => outerEnd X q) h1).trans (outerEnd_reindex _ _ q)).trans
    ((outerEnd_reindex _ _ q).symm.trans (congrArg (fun X => outerEnd X q) h2))

/-- The strands of a composite diagram depend only on the strands of the pieces. -/
theorem strandPair_act_congr (D : ArcDiagram (Fin d) ks k) (hD : D.IsDrawable)
    (T T' : ∀ i, TangleDiagram (ks i))
    (h : ∀ i p, (T i).strandPair p = (T' i).strandPair p) (q : Fin k) :
    (D.wireAct hD T).strandPair q = (D.wireAct hD T').strandPair q := by
  have : ∀ i, IsEmpty (Σ _ : Fin (T i).numCrossings, Fin 0) := fun _ =>
    isEmpty_sigma.2 fun _ => inferInstance
  have : ∀ i, IsEmpty (Σ _ : Fin (T' i).numCrossings, Fin 0) := fun _ =>
    isEmpty_sigma.2 fun _ => inferInstance
  rw [strandPair_act, strandPair_act]
  exact outerEnd_subst_congr D (fun i => (T' i).arcs.subst fun _ => crossStrands)
    (fun i => (T i).arcs.subst fun _ => crossStrands) h q

/-- The closed strands of a composite diagram are the closed arcs of the arc diagram, the closed
strands of the pieces, and the closed curves made of the arcs of the arc diagram and of the
strands of the pieces. -/
theorem numClosed_act (D : ArcDiagram (Fin d) ks k) (hD : D.IsDrawable)
    (T : ∀ i, TangleDiagram (ks i)) :
    (D.wireAct hD T).numClosed =
      (D.subst fun i => (T i).arcs.subst fun _ => crossStrands).loops := by
  have h1 := reindex_subst finSigmaFinEquiv (D.subst fun i => (T i).arcs)
    (fun _ => crossStrands)
  have h2 := subst_assoc D (fun i => (T i).arcs) (fun _ _ => crossStrands)
  exact (congrArg loops h1).trans (congrArg loops h2)

/-- The number of closed strands of a composite diagram depends only on the strands of the
pieces. -/
theorem numClosed_act_congr (D : ArcDiagram (Fin d) ks k) (hD : D.IsDrawable)
    (T T' : ∀ i, TangleDiagram (ks i))
    (h : ∀ i p, (T i).strandPair p = (T' i).strandPair p)
    (hl : ∀ i, (T i).numClosed = (T' i).numClosed) :
    (D.wireAct hD T).numClosed = (D.wireAct hD T').numClosed := by
  have : ∀ i, IsEmpty (Σ _ : Fin (T i).numCrossings, Fin 0) := fun _ =>
    isEmpty_sigma.2 fun _ => inferInstance
  have : ∀ i, IsEmpty (Σ _ : Fin (T' i).numCrossings, Fin 0) := fun _ =>
    isEmpty_sigma.2 fun _ => inferInstance
  rw [numClosed_act, numClosed_act]
  exact loops_subst_congr D (fun i => (T' i).arcs.subst fun _ => crossStrands)
    (fun i => (T i).arcs.subst fun _ => crossStrands) h hl

end ArcDiagram

namespace TangleDiagram

variable {k : ℕ}

/-- A relabelling of the marked points of a tangle diagram, extended to the darts as end points
of the strands through the crossings. -/
def relabelStrandEnd {n n' : ℕ} (e : Fin n ≃ Fin n') (r : Fin n → Fin 4) :
    ArcDiagram.SubstEnd (Fin n) (fun _ => 4) k (fun _ => Fin 0) (fun _ i => i.elim0) →
      ArcDiagram.SubstEnd (Fin n') (fun _ => 4) k (fun _ => Fin 0) (fun _ i => i.elim0)
  | Sum.inl x => Sum.inl (relabel e r x)
  | Sum.inr ⟨c, Sum.inl p⟩ => Sum.inr ⟨e c, Sum.inl (p + r c)⟩
  | Sum.inr ⟨_, Sum.inr y⟩ => y.1.elim0

/-- A relabelling moves different points to different points. -/
theorem relabelStrandEnd_injective {n n' : ℕ} (e : Fin n ≃ Fin n') (r : Fin n → Fin 4) :
    Function.Injective (relabelStrandEnd (k := k) e r) := by
  rintro (x | ⟨c, (p | y)⟩) (x' | ⟨c', (p' | y')⟩) h
  · exact congrArg Sum.inl ((relabelEquiv e r).injective (Sum.inl_injective h))
  · exact absurd h Sum.inl_ne_inr
  · exact y'.1.elim0
  · exact absurd h Sum.inr_ne_inl
  · have h1 := Sum.inr_injective h
    obtain rfl : c = c' := e.injective (congrArg Sigma.fst h1)
    obtain rfl : p = p' := add_right_cancel (Sum.inl_injective (eq_of_heq (Sigma.mk.inj h1).2))
    rfl
  · exact y'.1.elim0
  · exact y.1.elim0
  · exact y.1.elim0
  · exact y.1.elim0

/-- Every point is reached by a relabelling. -/
theorem relabelStrandEnd_surjective {n n' : ℕ} (e : Fin n ≃ Fin n') (r : Fin n → Fin 4) :
    Function.Surjective (relabelStrandEnd (k := k) e r) := by
  rintro (x | ⟨c, (p | y)⟩)
  · exact ⟨Sum.inl ((relabelEquiv e r).symm x),
      congrArg Sum.inl ((relabelEquiv e r).apply_symm_apply x)⟩
  · refine ⟨Sum.inr ⟨e.symm c, Sum.inl (p - r (e.symm c))⟩, ?_⟩
    change (Sum.inr ⟨e (e.symm c), Sum.inl (p - r (e.symm c) + r (e.symm c))⟩ :
      ArcDiagram.SubstEnd (Fin n') (fun _ => 4) k (fun _ => Fin 0) (fun _ i => i.elim0)) = _
    rw [sub_add_cancel, e.apply_symm_apply]
  · exact y.1.elim0

/-- A relabelling that carries the arcs of one tangle diagram to the arcs of another carries the
arcs and the strands through the crossings of the one to those of the other. -/
theorem relabelStrandEnd_substArc {T T' : TangleDiagram k} (e : T.Crossing ≃ T'.Crossing)
    (r : T.Crossing → Fin 4)
    (h : ∀ x, T'.arcs.pair (relabel e r x) = relabel e r (T.arcs.pair x))
    (z : ArcDiagram.SubstEnd (Fin T.numCrossings) (fun _ => 4) k (fun _ => Fin 0)
      (fun _ i => i.elim0)) :
    relabelStrandEnd e r (ArcDiagram.substArc T.arcs (fun _ => crossStrands) z) =
      ArcDiagram.substArc T'.arcs (fun _ => crossStrands) (relabelStrandEnd e r z) := by
  rcases z with x | ⟨c, (p | y)⟩
  · exact congrArg Sum.inl (h x).symm
  · change (Sum.inr ⟨e c, Sum.inl (p + 2 + r c)⟩ : ArcDiagram.SubstEnd (Fin T'.numCrossings)
      (fun _ => 4) k (fun _ => Fin 0) (fun _ i => i.elim0)) = Sum.inr ⟨e c, Sum.inl (p + r c + 2)⟩
    rw [add_right_comm]
  · exact y.1.elim0

/-- A relabelling carries the seam around the crossings to the seam. -/
theorem relabelStrandEnd_substSeam {n n' : ℕ} (e : Fin n ≃ Fin n') (r : Fin n → Fin 4)
    (z : ArcDiagram.SubstEnd (Fin n) (fun _ => 4) k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    relabelStrandEnd e r (ArcDiagram.substSeam z) =
      ArcDiagram.substSeam (relabelStrandEnd e r z) := by
  rcases z with (q | ⟨c, p⟩) | ⟨c, (p | y)⟩
  · rfl
  · rfl
  · rfl
  · exact y.1.elim0

/-- A relabelling does not change the ends that the strands join. -/
theorem CodeIso.strandPair_eq {T T' : TangleDiagram k} (h : T.CodeIso T') (q : Fin k) :
    T.strandPair q = T'.strandPair q := by
  obtain ⟨-, e, r, h1, -⟩ := h
  have key := ArcDiagram.map_substIncl_subst_pair (D := T'.arcs) (E := fun _ => crossStrands)
    (D' := T.arcs) (E' := fun _ => crossStrands) (relabelStrandEnd_injective e r)
    (relabelStrandEnd_substArc e r h1) (relabelStrandEnd_substSeam e r) (Sum.inl q)
  have h2 := ArcDiagram.substIncl_subst_pair T'.arcs (fun _ => crossStrands) (Sum.inl q)
  have h3 : relabelStrandEnd e r (ArcDiagram.substIncl (ks := fun _ => 4) (κ := fun _ => Fin 0)
      (ls := fun _ i => i.elim0) (Sum.inl q)) = ArcDiagram.substIncl (Sum.inl q) := rfl
  rw [h3, ← h2] at key
  unfold strandPair ArcDiagram.outerEnd
  rcases hy : (T.arcs.subst fun _ => crossStrands).pair (Sum.inl q) with a | ⟨⟨c, j⟩, p⟩
  · rcases hy' : (T'.arcs.subst fun _ => crossStrands).pair (Sum.inl q) with b | ⟨⟨c, j⟩, p⟩
    · rw [hy, hy'] at key
      exact Sum.inl_injective (Sum.inl_injective key)
    · exact j.elim0
  · exact j.elim0

/-- A relabelling does not change the number of closed strands. -/
theorem CodeIso.numClosed_eq {T T' : TangleDiagram k} (h : T.CodeIso T') :
    T.numClosed = T'.numClosed := by
  obtain ⟨hl, e, r, h1, -⟩ := h
  change T.arcs.loops + ∑ _ : Fin T.numCrossings, 0 +
      Fintype.card (ArcDiagram.SubstLoop T.arcs fun _ => crossStrands) =
    T'.arcs.loops + ∑ _ : Fin T'.numCrossings, 0 +
      Fintype.card (ArcDiagram.SubstLoop T'.arcs fun _ => crossStrands)
  rw [ArcDiagram.card_substLoop_eq_of_map (relabelStrandEnd_injective e r)
    (relabelStrandEnd_surjective e r) (relabelStrandEnd_substArc e r h1)
    (relabelStrandEnd_substSeam e r), hl, Finset.sum_const_zero, Finset.sum_const_zero]

set_option maxRecDepth 10000 in
/-- A local move does not change the ends that the strands join. -/
theorem ModelMove.strandPair_eq {L L' : TangleDiagram k} (h : ModelMove L L') :
    L.strandPair = L'.strandPair := by
  cases h with
  | r1 b => revert b; decide
  | r2 => decide
  | r3 h => revert h; decide

set_option maxRecDepth 100000 in
/-- A local move does not change the number of closed strands: there is none before and after
it. -/
theorem ModelMove.numClosed_eq {L L' : TangleDiagram k} (h : ModelMove L L') :
    L.numClosed = L'.numClosed := by
  cases h with
  | r1 b =>
    have key : ∀ b, (kink b).numClosed = strand.numClosed := by decide +kernel
    exact key b
  | r2 => decide +kernel
  | r3 h =>
    have key : (triangle 1).numClosed = (triangle' 1).numClosed := by decide +kernel
    exact key

end TangleDiagram

/-- A Reidemeister move between oriented tangle diagrams changes neither the ends that the
strands join nor the number of closed strands. -/
theorem OrientedTangleDiagram.RMove.strandPair_eq {s : List Bool} {T T' : OrientedTangleDiagram s}
    (h : T.RMove T') : T.toTangleDiagram.strandPair = T'.toTangleDiagram.strandPair ∧
      T.toTangleDiagram.numClosed = T'.toTangleDiagram.numClosed := by
  induction h with
  | r1 b a =>
    exact ⟨(TangleDiagram.ModelMove.r1 b).strandPair_eq, (TangleDiagram.ModelMove.r1 b).numClosed_eq⟩
  | r2 a c =>
    exact ⟨TangleDiagram.ModelMove.r2.strandPair_eq, TangleDiagram.ModelMove.r2.numClosed_eq⟩
  | r3 h a b c =>
    exact ⟨(TangleDiagram.ModelMove.r3 h).strandPair_eq, (TangleDiagram.ModelMove.r3 h).numClosed_eq⟩
  | symm _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | relabel _ hiso ih =>
    obtain ⟨hl, e, r, h1, h2, -⟩ := hiso.codeIso
    have hiso' : TangleDiagram.CodeIso _ _ := ⟨hl, e, r, h1, h2⟩
    exact ⟨ih.1.trans (funext hiso'.strandPair_eq), ih.2.trans hiso'.numClosed_eq⟩
  | @act d ss s D T T' i m m' J ν hJ J' ν' hJ' _ hj ih =>
    have h1 : ∀ j p, (T j).toTangleDiagram.strandPair p = (T' j).toTangleDiagram.strandPair p :=
      fun j p => by
        by_cases hji : j = i
        · subst hji
          rw [ih.1]
        · rw [hj j hji]
    have h2 : ∀ j, (T j).toTangleDiagram.numClosed = (T' j).toTangleDiagram.numClosed :=
      fun j => by
        by_cases hji : j = i
        · subst hji
          exact ih.2
        · rw [hj j hji]
    obtain ⟨hl, e, r, g1, g2, -⟩ := (OrientedPlanarArcCode.isActOriented_composite hJ ν).codeIso
    have hc : TangleDiagram.CodeIso _ _ := ⟨hl, e, r, g1, g2⟩
    obtain ⟨hl', e', r', g1', g2', -⟩ :=
      (OrientedPlanarArcCode.isActOriented_composite hJ' ν').codeIso
    have hc' : TangleDiagram.CodeIso _ _ := ⟨hl', e', r', g1', g2'⟩
    exact ⟨(funext hc.strandPair_eq).trans ((funext (D.toPlanarArcCode.toArcDiagram.strandPair_act_congr
        D.toPlanarArcCode.isRegions.1 (fun j => (T j).toTangleDiagram)
        (fun j => (T' j).toTangleDiagram) h1)).trans (funext hc'.strandPair_eq).symm),
      hc.numClosed_eq.trans ((D.toPlanarArcCode.toArcDiagram.numClosed_act_congr
        D.toPlanarArcCode.isRegions.1 (fun j => (T j).toTangleDiagram)
        (fun j => (T' j).toTangleDiagram) h1 h2).trans hc'.numClosed_eq.symm)⟩

/-- The end at which the strand of an oriented tangle that starts at a given end stops. -/
def OrientedTangle.strandPair {s : List Bool} : OrientedTangle s → Fin s.length → Fin s.length :=
  Quot.lift (fun T => T.toTangleDiagram.strandPair) fun T T' h => by
    rcases h with h | h
    · obtain ⟨hl, e, r, h1, h2, -⟩ := h.codeIso
      exact funext (TangleDiagram.CodeIso.strandPair_eq ⟨hl, e, r, h1, h2⟩)
    · exact h.strandPair_eq.1

/-- The number of closed strands of an oriented tangle. -/
def OrientedTangle.numClosed {s : List Bool} : OrientedTangle s → ℕ :=
  Quot.lift (fun T => T.toTangleDiagram.numClosed) fun T T' h => by
    rcases h with h | h
    · obtain ⟨hl, e, r, h1, h2, -⟩ := h.codeIso
      exact TangleDiagram.CodeIso.numClosed_eq ⟨hl, e, r, h1, h2⟩
    · exact h.strandPair_eq.2

end BarNatan
