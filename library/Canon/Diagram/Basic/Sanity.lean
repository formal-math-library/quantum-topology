/-
Tests of the combinatorial link diagrams of `Canon/Diagram/Basic.lean`.
-/
import Canon.Diagram.Basic
import Canon.Lemmas.CombinatorialMap.Orientation
import Canon.Lemmas.Diagram.ExampleCodes
import Canon.Lemmas.Perm.CycleCount
import Canon.Lemmas.StateCircles.TwoCycles
import Mathlib.Tactic

/-!
# Tests for combinatorial link diagrams

* Codes of standard diagrams: circles without crossings, the curl, the Hopf link, the two
  trefoils, the figure-eight knot, an unknot with two crossings, the closure of a braid on two
  strands, two curls side by side, the Whitehead link and the Borromean rings as closed braids.
* Laws of the code: two over and two under ends at each crossing, arcs with two different ends.
* Components and circles of states are the closed curves obtained by connecting the arcs across
  the crossings (`numComponents_eq`, `numCircles_eq`), with their values on the examples.
* Faces, pieces and planarity of the examples; the pieces are the classes of crossings joined by
  arcs (`numPieces_eq`).  For every pairing of the ends at `n` crossings the faces fall short of
  Euler's count for the sphere by twice the genus (`exists_genus_pairing`); the link diagrams are
  the pairings of genus zero (`exists_arcs_iff`) and obey Euler's formula (`euler`), and the
  pairings of the virtual Hopf link and of the virtual trefoil, of genus one, are the arcs of no
  link diagram.
* Orientations: two for each component on the Hopf diagram; the rule for the sign of a crossing in
  terms of the directions of the over and the under strand, whatever the names of the darts; signs
  and writhe of the examples.
* Mirror image, crossing change, and renaming of the darts.
-/

namespace Diagram

namespace BasicTest

open Diagram.Example

/-! ### Example diagrams -/

/-- The diagram without crossings made of `k` disjoint circles; the empty diagram for `k = 0`. -/
def circles (k : ℕ) : PD :=
  ⟨0, id, fun d => d.1.elim0, fun d => d.1.elim0, fun _ => true, fun c => c.elim0, k⟩

instance isPlanarPairing_kinkEdge : Fact (IsPlanarPairing kinkEdge) := ⟨by decide⟩

/-- The diagram of the unknot with one crossing; `b` tells whether the strand through the darts
`1` and `3` is the overcrossing one. -/
def curl (b : Bool) : PD :=
  ⟨1, kinkEdge, kinkEdge_edge, kinkEdge_ne, PD.overOfOdd fun _ => b, PD.overOfOdd_rot _, 0⟩

instance isPlanarPairing_hopfEdge : Fact (IsPlanarPairing hopfEdge) := ⟨by decide⟩

/-- The standard diagram of the Hopf link, with `k` further circles beside it. -/
def hopf (k : ℕ) : PD :=
  ⟨2, hopfEdge, hopfEdge_edge, hopfEdge_ne, PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, k⟩

instance isPlanarPairing_trefoilEdge : Fact (IsPlanarPairing trefoilEdge) := ⟨by decide⟩

/-- The standard diagram of the trefoil with three crossings; `b` tells whether the strand through
the darts `1` and `3` of each crossing is the overcrossing one.  With `b = true` this is the
left-handed trefoil, with `b = false` the right-handed one. -/
def trefoil (b : Bool) : PD :=
  ⟨3, trefoilEdge, trefoilEdge_edge, trefoilEdge_ne, PD.overOfOdd fun _ => b, PD.overOfOdd_rot _, 0⟩

instance isPlanarPairing_figureEightEdge : Fact (IsPlanarPairing figureEightEdge) := ⟨by decide⟩

/-- The standard diagram of the figure-eight knot with four crossings. -/
def figureEight : PD :=
  ⟨4, figureEightEdge, figureEightEdge_edge, figureEightEdge_ne, PD.overOfOdd fun _ => true,
    PD.overOfOdd_rot _, 0⟩

instance isPlanarPairing_twoCrossingUnknotEdge : Fact (IsPlanarPairing twoCrossingUnknotEdge) :=
  ⟨by decide⟩

/-- A diagram of the unknot with two crossings: one arc of a circle pushed across another. -/
def pushed : PD :=
  ⟨2, twoCrossingUnknotEdge, twoCrossingUnknotEdge_edge, twoCrossingUnknotEdge_ne,
    PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 0⟩

instance isPlanarPairing_twist : Fact (IsPlanarPairing fun d : Fin 4 × ZMod 4 =>
    if d.2 = 0 then (d.1 - 1, 3) else if d.2 = 1 then (d.1 - 1, 2)
      else if d.2 = 2 then (d.1 + 1, 1) else (d.1 + 1, 0)) :=
  ⟨by decide⟩

/-- The closure of the braid on two strands with four crossings: the darts `0`, `1` of each
crossing are joined to the darts `3`, `2` of the crossing before it, cyclically.  A diagram of the
torus link of type `(2, 4)`. -/
def twist : PD :=
  ⟨4, fun d : Fin 4 × ZMod 4 => if d.2 = 0 then (d.1 - 1, 3) else if d.2 = 1 then (d.1 - 1, 2)
      else if d.2 = 2 then (d.1 + 1, 1) else (d.1 + 1, 0),
    by decide, by decide, PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 0⟩

instance isPlanarPairing_twoCurls :
    Fact (IsPlanarPairing fun d : Fin 2 × ZMod 4 => (d.1, (kinkEdge (0, d.2)).2)) :=
  ⟨by decide⟩

/-- Two curls side by side: a diagram of the unlink of two components in two pieces. -/
def twoCurls : PD :=
  ⟨2, fun d => (d.1, (kinkEdge (0, d.2)).2), by decide, by decide, PD.overOfOdd fun _ => true,
    PD.overOfOdd_rot _, 0⟩

/-- The arcs of the closure of the braid `σ₁ σ₂⁻¹ σ₁ σ₂⁻¹ σ₂⁻¹` on three strands, as the list of
the other ends of the darts `(0, 0)`, `(0, 1)`, …, `(4, 3)`; at each crossing the darts `0`, `1`
are the lower ends and `2`, `3` the upper ends of the two strands. -/
def whiteheadEdge (d : Fin 5 × ZMod 4) : Fin 5 × ZMod 4 :=
  [(2, 3), (4, 3), (1, 0), (2, 0), (0, 2), (4, 2), (3, 1), (2, 1), (0, 3), (1, 3), (3, 0), (0, 0),
    (2, 2), (1, 2), (4, 1), (4, 0), (3, 3), (3, 2), (1, 1), (0, 1)].getD (4 * d.1.val + d.2.val) d

instance isPlanarPairing_whiteheadEdge : Fact (IsPlanarPairing whiteheadEdge) :=
  ⟨by decide +kernel⟩

/-- A diagram of the Whitehead link with five crossings: the closure of the braid
`σ₁ σ₂⁻¹ σ₁ σ₂⁻¹ σ₂⁻¹` on three strands. -/
def whitehead : PD :=
  ⟨5, whiteheadEdge, by decide, by decide,
    PD.overOfOdd fun c => c.val == 1 || c.val == 3 || c.val == 4, PD.overOfOdd_rot _, 0⟩

/-- The arcs of the closure of the braid `(σ₁ σ₂⁻¹)³` on three strands, as the list of the other
ends of the darts `(0, 0)`, `(0, 1)`, …, `(5, 3)`. -/
def borromeanEdge (d : Fin 6 × ZMod 4) : Fin 6 × ZMod 4 :=
  [(4, 3), (5, 3), (1, 0), (2, 0), (0, 2), (5, 2), (3, 1), (2, 1), (0, 3), (1, 3), (3, 0), (4, 0),
    (2, 2), (1, 2), (5, 1), (4, 1), (2, 3), (3, 3), (5, 0), (0, 0), (4, 2), (3, 2), (1, 1),
    (0, 1)].getD (4 * d.1.val + d.2.val) d

instance isPlanarPairing_borromeanEdge : Fact (IsPlanarPairing borromeanEdge) :=
  ⟨by decide +kernel⟩

/-- The standard diagram of the Borromean rings with six crossings: the closure of the braid
`(σ₁ σ₂⁻¹)³` on three strands. -/
def borromean : PD :=
  ⟨6, borromeanEdge, by decide, by decide, PD.overOfOdd fun c => c.val % 2 == 1,
    PD.overOfOdd_rot _, 0⟩

/-! ### Laws of the code -/

/-- The two ends of an arc are different darts. -/
theorem edge_ne_self (D : PD) (d : Fin D.numCrossings × ZMod 4) : D.edge d ≠ d := D.edge_ne d

/-- The arcs pair the darts: no dart is the end of two arcs. -/
theorem edge_injective (D : PD) : Function.Injective D.edge := fun a b h => by
  rw [← D.edge_edge a, h, D.edge_edge]

/-- A diagram with `n` crossings has `4 n` ends of strands. -/
theorem card_dart (D : PD) : Fintype.card (Fin D.numCrossings × ZMod 4) = 4 * D.numCrossings := by
  rw [Fintype.card_prod, Fintype.card_fin, mul_comm]
  rfl

/-- Opposite darts at a crossing lie on the same strand: both over or both under. -/
theorem isOver_add_two (D : PD) (c : Fin D.numCrossings) (i : ZMod 4) :
    D.isOver (c, i + 2) = D.isOver (c, i) := by
  have h : i + 2 = i + 1 + 1 := by ring
  rw [h, D.isOver_rot, D.isOver_rot, Bool.not_not]

/-- At every crossing exactly two of the four darts are labelled over. -/
theorem card_isOver (D : PD) (c : Fin D.numCrossings) :
    (Finset.univ.filter fun i : ZMod 4 => D.isOver (c, i) = true).card = 2 := by
  have key : ∀ b : Bool,
      (Finset.univ.filter fun i : ZMod 4 => (decide (i = 1 ∨ i = 3) == b) = true).card = 2 := by
    decide
  simp only [D.isOver_eq]
  exact key _

/-- No diagram has a crossing whose four ends are all labelled over. -/
theorem not_forall_isOver (D : PD) (c : Fin D.numCrossings) : ¬ ∀ i, D.isOver (c, i) = true := by
  intro h
  have h1 := D.isOver_rot c 0
  rw [h, h] at h1
  exact absurd h1 (by decide)

/-! ### Components -/

/-- A permutation of an empty type has no cycles. -/
theorem numCycles_of_isEmpty {α : Type*} [Fintype α] [DecidableEq α] [IsEmpty α]
    (σ : Equiv.Perm α) : numCycles σ = 0 := by
  have h : IsEmpty (Quotient (Equiv.Perm.SameCycle.setoid σ)) :=
    ⟨fun q => Quotient.inductionOn q isEmptyElim⟩
  let _ : DecidableRel (Equiv.Perm.SameCycle.setoid σ).r := fun a b =>
    inferInstanceAs (Decidable (σ.SameCycle a b))
  exact Fintype.card_eq_zero

/-- The number of cycles of a permutation is the number of classes of the relation of lying on
the same cycle. -/
theorem numCycles_eq_card {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    numCycles σ = Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) := by
  unfold numCycles
  exact Fintype.card_eq_nat_card

open Equiv.Perm in
/-- The number of cycles of a permutation is the number of parts of the partition that Mathlib
attaches to it: its non-trivial cycles, and a part `1` for each fixed point. -/
theorem numCycles_eq_card_parts {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    numCycles σ = σ.partition.parts.card := by
  -- the cycle through a point, or the point if it is fixed
  let f : α → Equiv.Perm α ⊕ α := fun x => if σ x = x then .inr x else .inl (σ.cycleOf x)
  have hf : ∀ x y, σ.SameCycle x y ↔ f x = f y := fun x y => by
    by_cases hx : σ x = x <;> by_cases hy : σ y = y
    · simp only [f, hx, hy, if_true, Sum.inr.injEq]
      exact ⟨fun h => h.eq_of_left hx, fun h => h ▸ SameCycle.refl _ _⟩
    · simp only [f, hx, hy, if_true, if_false, reduceCtorEq, iff_false]
      exact fun h => hy (h.apply_eq_self_iff.1 hx)
    · simp only [f, hx, hy, if_true, if_false, reduceCtorEq, iff_false]
      exact fun h => hx (h.apply_eq_self_iff.2 hy)
    · simp only [f, hx, hy, if_false, Sum.inl.injEq]
      exact sameCycle_iff_cycleOf_eq_of_mem_support (mem_support.2 hx) (mem_support.2 hy)
  have hrange : Set.range f =
      ↑(σ.cycleFactorsFinset.disjSum (Finset.univ \ σ.support)) := by
    ext z
    simp only [Set.mem_range, Finset.mem_coe, Finset.mem_disjSum]
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hx : σ x = x
      · exact Or.inr ⟨x, by simp [hx], (if_pos hx).symm⟩
      · exact Or.inl ⟨_, cycleOf_mem_cycleFactorsFinset_iff.2 (mem_support.2 hx), (if_neg hx).symm⟩
    · rintro (⟨c, hc, rfl⟩ | ⟨x, hx, rfl⟩)
      · obtain ⟨a, ha⟩ := (mem_cycleFactorsFinset_iff.1 hc).1.nonempty_support
        have hσ := mem_support.1 (mem_cycleFactorsFinset_support_le hc ha)
        exact ⟨a, (if_neg hσ).trans (congrArg Sum.inl (cycle_is_cycleOf ha hc).symm)⟩
      · exact ⟨x, if_pos (by simpa using hx)⟩
  rw [numCycles_eq_card, Nat.card_congr ((Quotient.congrRight hf).trans
    (Setoid.quotientKerEquivRange f)), hrange, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    Finset.card_disjSum, parts_partition, Multiset.card_add, Multiset.card_replicate,
    cycleType_def, Multiset.card_map, ← Finset.card_univ_sdiff]
  rfl

/-- The components of the link of a diagram: connect the arcs across the crossings, each dart
with the opposite one; the classes of darts so obtained, together with the loops, are the
components. -/
theorem numComponents_eq (D : PD) :
    D.numComponentsB =
      Nat.card (Quotient (Relation.EqvGen.setoid fun x y => y = D.edge x ∨ y = D.opp x)) +
        D.loops := by
  have h1 : ∀ d : D.Dart, D.opp (D.opp d) = d := by
    rintro ⟨c, i⟩
    show (c, i + 2 + 2) = (c, i)
    have : i + 2 + 2 = i := by
      revert i
      decide
    rw [this]
  have h2 : ∀ d : D.Dart, D.opp d ≠ d := by
    rintro ⟨c, i⟩ h
    have h3 : ∀ j : ZMod 4, j + 2 ≠ j := by decide
    exact h3 i (congrArg Prod.snd h)
  have h := StateCircles.card_sameCycle_quotient (α := D.edgePerm) (τ := D.oppPerm) D.edge_edge
    D.edge_ne h1 h2
  unfold PD.numComponentsB
  rw [numCycles_eq_card, h, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  rfl

/-- Each component with crossings is followed in its two directions. -/
theorem even_numCycles_opp_edge (D : PD) : Even (numCycles (D.oppPerm * D.edgePerm)) := by
  have h1 : ∀ d : D.Dart, D.opp (D.opp d) = d := by
    rintro ⟨c, i⟩
    show (c, i + 2 + 2) = (c, i)
    have : i + 2 + 2 = i := by
      revert i
      decide
    rw [this]
  have h2 : ∀ d : D.Dart, D.opp d ≠ d := by
    rintro ⟨c, i⟩ h
    have h3 : ∀ j : ZMod 4, j + 2 ≠ j := by decide
    exact h3 i (congrArg Prod.snd h)
  have h := StateCircles.card_sameCycle_quotient (α := D.edgePerm) (τ := D.oppPerm) D.edge_edge
    D.edge_ne h1 h2
  rw [numCycles_eq_card, h]
  exact even_two_mul _

theorem numComponents_circles (k : ℕ) : (circles k).numComponentsB = k := by
  have : IsEmpty (circles k).Dart := inferInstanceAs (IsEmpty (Fin 0 × ZMod 4))
  have h : numCycles ((circles k).oppPerm * (circles k).edgePerm) = 0 := numCycles_of_isEmpty _
  unfold PD.numComponentsB
  rw [h]
  exact Nat.zero_add k

theorem numComponents_curl : ∀ b, (curl b).numComponentsB = 1 := by decide

theorem numComponents_hopf : (hopf 0).numComponentsB = 2 := by decide

theorem numComponents_hopf_two : (hopf 2).numComponentsB = 4 := by decide

theorem numComponents_trefoil : ∀ b, (trefoil b).numComponentsB = 1 := by decide

theorem numComponents_figureEight : figureEight.numComponentsB = 1 := by decide

theorem numComponents_pushed : pushed.numComponentsB = 1 := by decide

theorem numComponents_twist : twist.numComponentsB = 2 := by decide

theorem numComponents_twoCurls : twoCurls.numComponentsB = 2 := by decide

/-- The Whitehead link has two components, the Borromean rings have three. -/
theorem numComponents_whitehead : whitehead.numComponentsB = 2 := by decide +kernel

theorem numComponents_borromean : borromean.numComponentsB = 3 := by decide +kernel

/-- An arc may have its two ends at one crossing: there is a knot diagram with one crossing. -/
theorem exists_numCrossings_eq_one : ∃ D : PD, D.numCrossings = 1 ∧ D.numComponentsB = 1 :=
  ⟨curl true, rfl, numComponents_curl true⟩

/-- A diagram has no link component exactly when it has no crossing and no loop. -/
theorem numComponents_eq_zero_iff (D : PD) :
    D.numComponentsB = 0 ↔ D.numCrossings = 0 ∧ D.loops = 0 := by
  rw [numComponents_eq, Nat.add_eq_zero_iff]
  refine and_congr_left fun _ => ?_
  constructor
  · intro h
    by_contra hn
    rcases Nat.card_eq_zero.mp h with h' | h'
    · exact h'.false (Quotient.mk _ (⟨0, Nat.pos_of_ne_zero hn⟩, 0))
    · exact h'.false
  · intro h
    have : IsEmpty (Fin D.numCrossings × ZMod 4) := by
      rw [h]
      infer_instance
    exact Nat.card_of_isEmpty

/-! ### Faces and planarity -/

theorem numFaces_trefoil : (trefoil true).numFaces = 5 := by decide

theorem numFaces_figureEight : figureEight.numFaces = 6 := by decide

theorem numFaces_hopf : (hopf 0).numFaces = 4 := by decide

theorem numFaces_curl : (curl true).numFaces = 3 := by decide

theorem numFaces_twist : twist.numFaces = 6 := by decide

theorem numPieces_twoCurls : twoCurls.numPieces = 2 := by decide

theorem numPieces_trefoil : (trefoil true).numPieces = 1 := by decide

theorem numPieces_twist : twist.numPieces = 1 := by decide

/-- The Hopf diagram has two link components in one connected piece. -/
theorem numPieces_hopf : (hopf 0).numPieces = 1 := by decide

theorem isPlanar_circles (k : ℕ) : (circles k).IsPlanar := by
  have : IsEmpty (circles k).Dart := inferInstanceAs (IsEmpty (Fin 0 × ZMod 4))
  have h : numCycles ((circles k).rotPerm * (circles k).edgePerm) = 0 := numCycles_of_isEmpty _
  unfold PD.IsPlanar PD.numFaces PD.numPieces
  rw [h]
  rfl

theorem isPlanar_curl : ∀ b, (curl b).IsPlanar := by decide

theorem isPlanar_hopf : (hopf 0).IsPlanar := by decide

theorem isPlanar_trefoil : ∀ b, (trefoil b).IsPlanar := by decide

theorem isPlanar_figureEight : figureEight.IsPlanar := by decide

theorem isPlanar_pushed : pushed.IsPlanar := by decide

theorem isPlanar_twist : twist.IsPlanar := by decide

theorem isPlanar_twoCurls : twoCurls.IsPlanar := by decide

theorem isPlanar_whitehead : whitehead.IsPlanar := by decide +kernel

theorem isPlanar_borromean : borromean.IsPlanar := by decide +kernel

/-- A quarter turn twice is the passage to the opposite dart. -/
theorem rot_rot_trefoil : ∀ d : (trefoil true).Dart,
    (trefoil true).rot ((trefoil true).rot d) = (trefoil true).opp d := by decide

/-! ### States, smoothings, circles -/

/-- A diagram with `n` crossings has `2 ^ n` states. -/
theorem card_state (D : PD) : Fintype.card D.State = 2 ^ D.numCrossings := by
  simp [PD.State, PD.Crossing]

/-- The darts at a crossing are the only ones moved by the smoothing of that crossing, and they
are not fixed. -/
theorem smooth_fst (D : PD) (s : D.State) (d : D.Dart) : (D.smooth s d).1 = d.1 := by
  unfold PD.smooth
  split <;> rfl

theorem smooth_ne (D : PD) (s : D.State) (d : D.Dart) : D.smooth s d ≠ d := by
  have h1 : ∀ i : ZMod 4, i + 1 ≠ i ∧ i - 1 ≠ i := by decide
  unfold PD.smooth
  split
  · exact fun h => (h1 d.2).1 (congrArg Prod.snd h)
  · exact fun h => (h1 d.2).2 (congrArg Prod.snd h)

/-- A smoothing never joins the two ends of one strand at a crossing. -/
theorem smooth_ne_opp (D : PD) (s : D.State) (d : D.Dart) : D.smooth s d ≠ D.opp d := by
  have h1 : ∀ i : ZMod 4, i + 1 ≠ i + 2 ∧ i - 1 ≠ i + 2 := by decide
  unfold PD.smooth PD.opp
  split
  · exact fun h => (h1 d.2).1 (congrArg Prod.snd h)
  · exact fun h => (h1 d.2).2 (congrArg Prod.snd h)

/-- Each arc of a smoothing joins an end of the over strand to an end of the under strand. -/
theorem isOver_smooth (D : PD) (s : D.State) (d : D.Dart) :
    D.isOver (D.smooth s d) = !D.isOver d := by
  unfold PD.smooth
  split
  · exact D.isOver_rot d.1 d.2
  · exact D.isOver_sub_one d.1 d.2

/-- The `A`-smoothing joins an over dart to the next dart clockwise. -/
theorem smooth_false_of_isOver (D : PD) (c : Fin D.numCrossings) (i : ZMod 4)
    (h : D.isOver (c, i) = true) : D.smooth (fun _ => false) (c, i) = (c, i - 1) := by
  unfold PD.smooth
  rw [h]
  rfl

/-- The `B`-smoothing joins an over dart to the next dart counterclockwise. -/
theorem smooth_true_of_isOver (D : PD) (c : Fin D.numCrossings) (i : ZMod 4)
    (h : D.isOver (c, i) = true) : D.smooth (fun _ => true) (c, i) = (c, i + 1) := by
  unfold PD.smooth
  rw [h]
  rfl

/-- The two smoothings of a crossing are different at each of its darts. -/
theorem smooth_not_ne (D : PD) (s : D.State) (d : D.Dart) :
    D.smooth (fun c => !s c) d ≠ D.smooth s d := by
  have h1 : ∀ i : ZMod 4, i + 1 ≠ i - 1 ∧ i - 1 ≠ i + 1 := by decide
  have key : ∀ (a b : Bool) (c : Fin D.numCrossings) (i : ZMod 4),
      (if a = !b then (c, i + 1) else (c, i - 1)) ≠ if a = b then (c, i + 1) else (c, i - 1) := by
    intro a b c i
    cases a <;> cases b <;> simp [(h1 i).1, (h1 i).2]
  exact key (D.isOver d) (s d.1) d.1 d.2

/-- A smoothing only depends on the state at the crossing of the dart. -/
theorem smooth_congr (D : PD) (s s' : D.State) (d : D.Dart) (h : s d.1 = s' d.1) :
    D.smooth s d = D.smooth s' d := by
  unfold PD.smooth
  rw [h]

/-- The faces are followed by turning counterclockwise at each crossing: the `B`-smoothing joins
an over dart to the next dart counterclockwise, the `A`-smoothing to the one before. -/
theorem smooth_curl_eq_rot : ∀ d : (curl true).Dart,
    (curl true).smooth (fun _ => true) d =
      if (curl true).isOver d then (curl true).rot d else (curl true).rotPerm.symm d := by decide

/-- The circles of a state: connect the arcs across the crossings as the smoothing prescribes;
the classes of darts so obtained, together with the loops, are the circles. -/
theorem numCircles_eq (D : PD) (s : D.State) :
    D.numCircles s =
      Nat.card (Quotient (Relation.EqvGen.setoid fun x y => y = D.edge x ∨ y = D.smooth s x)) +
        D.loops := by
  have h2 : ∀ d : D.Dart, D.smooth s d ≠ d := by
    intro d
    have h1 : ∀ i : ZMod 4, i + 1 ≠ i ∧ i - 1 ≠ i := by decide
    unfold PD.smooth
    split
    · exact fun h => (h1 d.2).1 (congrArg Prod.snd h)
    · exact fun h => (h1 d.2).2 (congrArg Prod.snd h)
  have h := StateCircles.card_sameCycle_quotient (α := D.edgePerm) (τ := D.smoothPerm s)
    D.edge_edge D.edge_ne (D.smooth_involutive s) h2
  unfold PD.numCircles
  rw [numCycles_eq_card, h, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  rfl

theorem numCircles_circles (k : ℕ) (s : (circles k).State) : (circles k).numCircles s = k := by
  have : IsEmpty (circles k).Dart := inferInstanceAs (IsEmpty (Fin 0 × ZMod 4))
  have h : numCycles ((circles k).smoothPerm s * (circles k).edgePerm) = 0 :=
    numCycles_of_isEmpty _
  unfold PD.numCircles
  rw [h]
  exact Nat.zero_add k

/-- The positive curl: its `A`-smoothing gives two circles, its `B`-smoothing one. -/
theorem numCircles_curl : ∀ (b : Bool) (s : (curl b).State),
    (curl b).numCircles s = if s (0 : Fin 1) = b then 1 else 2 := by decide

/-- The Hopf diagram: two circles for the all-`A` and the all-`B` state, one for the others. -/
theorem numCircles_hopf : ∀ s : (hopf 0).State,
    (hopf 0).numCircles s = if s (0 : Fin 2) = s (1 : Fin 2) then 2 else 1 := by decide

theorem numCircles_hopf_two : (hopf 2).numCircles (fun _ => false) = 4 := by decide

/-- The left-handed trefoil: three circles for the all-`A` state, two for the all-`B` state. -/
theorem numCircles_trefoil_allA : (trefoil true).numCircles (fun _ => false) = 3 := by decide

theorem numCircles_trefoil_allB : (trefoil true).numCircles (fun _ => true) = 2 := by decide

/-- The right-handed trefoil: two circles for the all-`A` state, three for the all-`B` state. -/
theorem numCircles_trefoil_right :
    (trefoil false).numCircles (fun _ => false) = 2 ∧
      (trefoil false).numCircles (fun _ => true) = 3 := by decide

/-- The circles of the eight states of the left-handed trefoil, by the number of `B`-smoothings:
`3`, `2`, `1`, `2`. -/
theorem numCircles_trefoil : ∀ s : (trefoil true).State,
    (trefoil true).numCircles s =
      if (Finset.univ.filter fun c => s c = true).card = 3 then 2
      else 3 - (Finset.univ.filter fun c => s c = true).card := by decide

theorem numCircles_figureEight :
    figureEight.numCircles (fun _ => false) = 3 ∧ figureEight.numCircles (fun _ => true) = 3 := by
  decide

theorem numCircles_pushed : ∀ s : pushed.State, pushed.numCircles s =
    if s (0 : Fin 2) = s (1 : Fin 2) then 2 else if s (0 : Fin 2) = true then 1 else 3 := by decide

theorem numCircles_twist :
    twist.numCircles (fun _ => false) = 4 ∧ twist.numCircles (fun _ => true) = 2 := by decide

/-- The diagram of the Borromean rings is alternating: its two extreme states together have as
many circles as the diagram has faces. -/
theorem numCircles_borromean :
    borromean.numCircles (fun _ => false) = 4 ∧ borromean.numCircles (fun _ => true) = 4 ∧
      borromean.numFaces = 8 := by decide +kernel

/-! ### Orientations, signs, writhe -/

/-- An arc leaves exactly one of its two ends. -/
theorem out_edge_ne (D : PD) (o : D.Orientation) (d : Fin D.numCrossings × ZMod 4) :
    o.out (D.edge d) ≠ o.out d := by
  rw [o.out_edge d]
  cases o.out d <;> simp

/-- At a crossing a strand that leaves at a dart arrives at the opposite dart. -/
theorem out_add_two (D : PD) (o : D.Orientation) (c : Fin D.numCrossings) (i : ZMod 4) :
    o.out (c, i + 2) = !o.out (c, i) := o.out_opp (c, i)

/-- At every crossing exactly two of the four darts point away from the crossing. -/
theorem card_out (D : PD) (o : D.Orientation) (c : Fin D.numCrossings) :
    (Finset.univ.filter fun i : ZMod 4 => o.out (c, i) = true).card = 2 := by
  have key : ∀ f : ZMod 4 → Bool, (∀ i, f (i + 2) = !f i) →
      (Finset.univ.filter fun i : ZMod 4 => f i = true).card = 2 := by decide
  exact key (fun i => o.out (c, i)) fun i => o.out_opp (c, i)

/-- No orientation points away from a crossing at all of its darts. -/
theorem not_forall_out (D : PD) (o : D.Orientation) (c : Fin D.numCrossings) :
    ¬ ∀ i, o.out (c, i) = true := by
  intro h
  have h1 := o.out_opp (c, 0)
  rw [h] at h1
  exact absurd ((h _).symm.trans h1) (by decide)

/-- The reverse of an orientation. -/
def reverse {D : PD} (o : D.Orientation) : D.Orientation :=
  ⟨fun d => !o.out d, fun d => congrArg (!·) (o.out_edge d), fun d => congrArg (!·) (o.out_opp d),
    fun k => !o.loopDir k⟩

/-- The orientation of a diagram without crossings that gives every circle the direction `b`. -/
def circlesOrientation (k : ℕ) (b : Bool) : (circles k).Orientation :=
  ⟨fun _ => true, fun d => d.1.elim0, fun d => d.1.elim0, fun _ => b⟩

/-- The orientation of the curl whose strand leaves the crossing at the darts `1` and `2`. -/
def curlOrientation (b : Bool) : (curl b).Orientation :=
  ⟨fun d => d.2 == 1 || d.2 == 2, by decide +revert, by decide +revert, fun i => i.elim0⟩

/-- The orientation of the Hopf diagram whose strands leave the crossings at the darts `0`
and `1`. -/
def hopfOrientation : (hopf 0).Orientation :=
  ⟨fun d => d.2 == 0 || d.2 == 1, by decide, by decide, fun i => i.elim0⟩

/-- The orientation of the Hopf diagram obtained from `hopfOrientation` by reversing one of the
two components. -/
def hopfOrientation' : (hopf 0).Orientation :=
  ⟨fun d : Fin 2 × ZMod 4 => if d.1 = 0 then d.2 == 0 || d.2 == 3 else d.2 == 1 || d.2 == 2,
    by decide, by decide, fun i => i.elim0⟩

/-- The orientation of the trefoil diagrams whose strands leave every crossing at the darts `2`
and `3`. -/
def trefoilOrientation (b : Bool) : (trefoil b).Orientation :=
  ⟨fun d => d.2 == 2 || d.2 == 3, by decide +revert, by decide +revert, fun i => i.elim0⟩

/-- An orientation of the figure-eight diagram. -/
def figureEightOrientation : figureEight.Orientation :=
  ⟨fun d => if d.1.val < 2 then d.2 == 1 || d.2 == 2 else d.2 == 2 || d.2 == 3, by decide,
    by decide, fun i => i.elim0⟩

/-- An orientation of the unknot diagram with two crossings. -/
def pushedOrientation : pushed.Orientation :=
  ⟨fun d : Fin 2 × ZMod 4 => if d.1 = 0 then d.2 == 0 || d.2 == 3 else d.2 == 0 || d.2 == 1,
    by decide, by decide, fun i => i.elim0⟩

/-- The orientation of `twist` in which both strands run the same way around. -/
def twistOrientation : twist.Orientation :=
  ⟨fun d => d.2 == 2 || d.2 == 3, by decide, by decide, fun i => i.elim0⟩

/-- An orientation of the Hopf diagram, a diagram of a link of two components, is determined by
the directions at two adjacent darts of one crossing: there are at most four orientations. -/
theorem out_hopf_ext (o o' : (hopf 0).Orientation)
    (h0 : o.out ((0 : Fin 2), 0) = o'.out ((0 : Fin 2), 0))
    (h1 : o.out ((0 : Fin 2), 1) = o'.out ((0 : Fin 2), 1)) : o.out = o'.out := by
  have key : ∀ f : Fin 2 × ZMod 4 → Bool, (∀ d, f (hopfEdge d) = !f d) →
      (∀ d : Fin 2 × ZMod 4, f (d.1, d.2 + 2) = !f d) → ∀ d : Fin 2 × ZMod 4,
      f d = ((d.2 == 2 || d.2 == 3) !=
        if (d.1 == 0) == (d.2 == 0 || d.2 == 2) then f (0, 0) else f (0, 1)) := by
    decide +kernel
  have e : ∀ d : Fin 2 × ZMod 4, o.out d = o'.out d := fun d =>
    (key o.out o.out_edge o.out_opp d).trans ((congrArg₂ (fun a b : Bool =>
      ((d.2 == 2 || d.2 == 3) != if (d.1 == 0) == (d.2 == 0 || d.2 == 2) then a else b))
        h0 h1).trans (key o'.out o'.out_edge o'.out_opp d).symm)
  exact funext e

/-- Four different orientations of the Hopf diagram: two for each component. -/
theorem out_hopf_ne : hopfOrientation.out ≠ hopfOrientation'.out ∧
    hopfOrientation.out ≠ (reverse hopfOrientation).out ∧
    hopfOrientation.out ≠ (reverse hopfOrientation').out ∧
    hopfOrientation'.out ≠ (reverse hopfOrientation).out := by decide

/-- A crossing is positive or negative. -/
theorem sign_eq_or (D : PD) (o : D.Orientation) (c : Fin D.numCrossings) :
    D.sign o c = 1 ∨ D.sign o c = -1 := by
  unfold PD.sign
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The rule for the sign, whatever the labelling of the darts: if the over strand leaves the
crossing at a dart and the under strand leaves at the next dart counterclockwise, the crossing is
positive. -/
theorem sign_eq_one (D : PD) (o : D.Orientation) (c : Fin D.numCrossings) (i : ZMod 4)
    (h1 : D.isOver (c, i) = true) (h2 : o.out (c, i) = true) (h3 : o.out (c, i + 1) = true) :
    D.sign o c = 1 := by
  have key : ∀ (f : ZMod 4 → Bool) (b : Bool) (i : ZMod 4), (∀ j, f (j + 2) = !f j) →
      (decide (i = 1 ∨ i = 3) == b) = true → f i = true → f (i + 1) = true →
      (if (f 0 == f 1) != b then (1 : ℤ) else -1) = 1 := by decide
  rw [D.isOver_eq] at h1
  exact key (fun j => o.out (c, j)) (D.oddOver c) i (fun j => o.out_opp (c, j)) h1 h2 h3

/-- If the over strand leaves the crossing at a dart and the under strand leaves at the next dart
clockwise, the crossing is negative. -/
theorem sign_eq_neg_one (D : PD) (o : D.Orientation) (c : Fin D.numCrossings) (i : ZMod 4)
    (h1 : D.isOver (c, i) = true) (h2 : o.out (c, i) = true) (h3 : o.out (c, i - 1) = true) :
    D.sign o c = -1 := by
  have key : ∀ (f : ZMod 4 → Bool) (b : Bool) (i : ZMod 4), (∀ j, f (j + 2) = !f j) →
      (decide (i = 1 ∨ i = 3) == b) = true → f i = true → f (i - 1) = true →
      (if (f 0 == f 1) != b then (1 : ℤ) else -1) = -1 := by decide
  rw [D.isOver_eq] at h1
  exact key (fun j => o.out (c, j)) (D.oddOver c) i (fun j => o.out_opp (c, j)) h1 h2 h3

/-- The local writhe of a crossing does not change when the orientation is reversed. -/
theorem sign_reverse (D : PD) (o : D.Orientation) (c : Fin D.numCrossings) :
    D.sign (reverse o) c = D.sign o c := by
  have key : ∀ a b t : Bool,
      (if ((!a) == (!b)) != t then (1 : ℤ) else -1) = if (a == b) != t then 1 else -1 := by decide
  exact key (o.out (c, 0)) (o.out (c, 1)) (D.oddOver c)

theorem writhe_reverse (D : PD) (o : D.Orientation) : D.writhe (reverse o) = D.writhe o :=
  Finset.sum_congr rfl fun c _ => sign_reverse D o c

/-- The writhe is at most the number of crossings in absolute value. -/
theorem abs_writhe_le (D : PD) (o : D.Orientation) : |D.writhe o| ≤ D.numCrossings := by
  unfold PD.writhe
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ c ∈ (Finset.univ : Finset (Fin D.numCrossings)), |D.sign o c| ≤ 1 := by
    intro c _
    rcases sign_eq_or D o c with h | h <;> rw [h] <;> simp
  refine (Finset.sum_le_sum h).trans ?_
  simp

theorem sign_curl : ∀ b, (curl b).sign (curlOrientation b) (0 : Fin 1) = if b then 1 else -1 := by
  decide

theorem sign_trefoil_left : ∀ c, (trefoil true).sign (trefoilOrientation true) c = -1 := by decide

theorem sign_trefoil_right : ∀ c, (trefoil false).sign (trefoilOrientation false) c = 1 := by
  decide

theorem writhe_trefoil_left : (trefoil true).writhe (trefoilOrientation true) = -3 := by decide

theorem writhe_trefoil_right : (trefoil false).writhe (trefoilOrientation false) = 3 := by decide

theorem writhe_hopf : (hopf 0).writhe hopfOrientation = -2 := by decide

theorem writhe_hopf' : (hopf 0).writhe hopfOrientation' = 2 := by decide

/-- The figure-eight diagram has two positive and two negative crossings. -/
theorem sign_figureEight :
    (Finset.univ.filter fun c => figureEight.sign figureEightOrientation c = 1).card = 2 := by
  decide

theorem writhe_figureEight : figureEight.writhe figureEightOrientation = 0 := by decide

theorem writhe_pushed : pushed.writhe pushedOrientation = 0 := by decide

theorem writhe_twist : twist.writhe twistOrientation = -4 := by decide

theorem writhe_circles (k : ℕ) (b : Bool) : (circles k).writhe (circlesOrientation k b) = 0 := rfl

/-- The directions of the strands of a closed braid: upwards at every crossing. -/
def whiteheadOrientation : whitehead.Orientation :=
  ⟨fun d => d.2 == 2 || d.2 == 3, by decide, by decide, fun i => i.elim0⟩

/-- The same directions on the diagram of the Borromean rings. -/
def borromeanOrientation : borromean.Orientation :=
  ⟨fun d => d.2 == 2 || d.2 == 3, by decide, by decide, fun i => i.elim0⟩

/-- The crossings of a closed braid are positive at the letters `σᵢ` and negative at `σᵢ⁻¹`. -/
theorem sign_borromean :
    ∀ c, borromean.sign borromeanOrientation c = if c.val % 2 = 0 then 1 else -1 := by
  decide

theorem writhe_borromean : borromean.writhe borromeanOrientation = 0 := by decide

theorem writhe_whitehead : whitehead.writhe whiteheadOrientation = -1 := by decide

/-- The writhe is the number of positive crossings minus the number of negative crossings. -/
theorem writhe_eq_sub (D : PD) (o : D.Orientation) :
    D.writhe o = ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) -
      (Finset.univ.filter fun c => D.sign o c = -1).card := by
  have h : ∀ c, D.sign o c =
      (if D.sign o c = 1 then (1 : ℤ) else 0) - if D.sign o c = -1 then 1 else 0 := by
    intro c
    rcases sign_eq_or D o c with h | h <;> rw [h] <;> norm_num
  unfold PD.writhe
  rw [Finset.sum_congr rfl fun c _ => h c, Finset.sum_sub_distrib, Finset.sum_boole,
    Finset.sum_boole]

/-- The smoothing that respects the directions of the strands, each of its two arcs joining an
end where a strand arrives to an end where a strand leaves, is the `A`-smoothing at a positive
crossing and the `B`-smoothing at a negative crossing. -/
theorem out_smooth_iff (D : PD) (o : D.Orientation) (s : Fin D.numCrossings → Bool)
    (c : Fin D.numCrossings) (i : ZMod 4) :
    o.out (D.smooth s (c, i)) = !o.out (c, i) ↔ D.sign o c = if s c then -1 else 1 := by
  have key : ∀ (f g : ZMod 4 → Bool) (j : ZMod 4) (b : Bool), (∀ j, f (j + 2) = !f j) →
      (∀ j, g (j + 1) = !g j) →
      (f (if g j = b then j + 1 else j - 1) = !f j ↔
        (if (f 0 == f 1) != g 1 then (1 : ℤ) else -1) = if b then -1 else 1) := by decide
  have h := key (fun j => o.out (c, j)) (fun j => D.isOver (c, j)) i (s c)
    (fun j => o.out_opp (c, j)) (D.isOver_rot c)
  have e : D.smooth s (c, i) = (c, if D.isOver (c, i) = s c then i + 1 else i - 1) := by
    unfold PD.smooth
    split <;> rfl
  rw [e]
  exact h

/-! ### Mirror image and crossing change -/

theorem isOver_mirror (D : PD) (d : D.Dart) : D.mirror.isOver d = !D.isOver d := rfl

theorem mirror_mirror (D : PD) : D.mirror.mirror = D := by
  cases D
  simp [PD.mirror]

theorem numComponents_mirror (D : PD) : D.mirror.numComponentsB = D.numComponentsB := rfl

/-- The crossings reached from a given one do not depend on the labels over and under. -/
theorem ball_eq_of_edge_eq (D : PD) (f : D.Dart → Bool) (hf : ∀ c i, f (c, i + 1) = !f (c, i))
    (c : Fin D.numCrossings) (k : ℕ) :
    PD.ball { D with isOver := f, isOver_rot := hf } c k = D.ball c k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show PD.ball { D with isOver := f, isOver_rot := hf } c k ∪
      (PD.ball { D with isOver := f, isOver_rot := hf } c k).biUnion _ = D.ball c k ∪ _
    rw [ih]

/-- Planarity does not depend on the labels over and under. -/
theorem isPlanar_iff_of_edge_eq (D : PD) (f : D.Dart → Bool)
    (hf : ∀ c i, f (c, i + 1) = !f (c, i)) :
    PD.IsPlanar { D with isOver := f, isOver_rot := hf } ↔ D.IsPlanar := by
  have h : PD.numPieces { D with isOver := f, isOver_rot := hf } = D.numPieces := by
    unfold PD.numPieces
    simp only [ball_eq_of_edge_eq]
  unfold PD.IsPlanar
  rw [h]
  exact Iff.rfl

theorem isPlanar_mirror (D : PD) : D.mirror.IsPlanar ↔ D.IsPlanar :=
  isPlanar_iff_of_edge_eq D _ _

/-- The `A`-smoothing of the mirror image is the `B`-smoothing of the diagram. -/
theorem smooth_mirror (D : PD) (s : D.State) : D.mirror.smooth s = D.smooth fun c => !s c := by
  funext d
  have key : ∀ (a b : Bool) (x y : D.Dart),
      (if (!a) = b then x else y) = if a = !b then x else y := by
    intro a b x y
    cases a <;> cases b <;> rfl
  exact key (D.isOver d) (s d.1) _ _

theorem numCircles_mirror (D : PD) (s : D.State) :
    D.mirror.numCircles s = D.numCircles fun c => !s c := by
  have h : D.mirror.smoothPerm s = D.smoothPerm fun c => !s c :=
    Equiv.ext fun d => congrFun (smooth_mirror D s) d
  unfold PD.numCircles
  rw [h]
  rfl

/-- An orientation of a diagram is an orientation of its mirror image. -/
def mirrorOrientation {D : PD} (o : D.Orientation) : D.mirror.Orientation :=
  ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩

/-- The mirror image changes the sign of every crossing. -/
theorem sign_mirror (D : PD) (o : D.Orientation) (c : Fin D.numCrossings) :
    D.mirror.sign (mirrorOrientation o) c = -D.sign o c := by
  have key : ∀ a b t : Bool,
      (if (a == b) != !t then (1 : ℤ) else -1) = -if (a == b) != t then 1 else -1 := by decide
  exact key (o.out (c, 0)) (o.out (c, 1)) (D.oddOver c)

theorem writhe_mirror (D : PD) (o : D.Orientation) :
    D.mirror.writhe (mirrorOrientation o) = -D.writhe o := by
  unfold PD.writhe
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun c _ => sign_mirror D o c

theorem mirror_trefoil : (trefoil true).mirror = trefoil false := by
  unfold PD.mirror trefoil
  congr 1
  funext d
  revert d
  decide

/-- The mirror image of the left-handed trefoil diagram has writhe `3`. -/
theorem writhe_mirror_trefoil :
    (trefoil true).mirror.writhe (mirrorOrientation (trefoilOrientation true)) = 3 := by decide

theorem numCircles_mirror_trefoil :
    (trefoil true).mirror.numCircles (fun _ => false) = 2 ∧
      (trefoil true).mirror.numCircles (fun _ => true) = 3 := by decide

theorem isOver_crossingChange_self (D : PD) (c : Fin D.numCrossings) (i : ZMod 4) :
    (D.crossingChange c).isOver (c, i) = !D.isOver (c, i) := by
  simp [PD.crossingChange]

theorem isOver_crossingChange_of_ne (D : PD) (c c' : Fin D.numCrossings) (i : ZMod 4)
    (h : c' ≠ c) : (D.crossingChange c).isOver (c', i) = D.isOver (c', i) := by
  simp [PD.crossingChange, h]

theorem crossingChange_crossingChange (D : PD) (c : Fin D.numCrossings) :
    (D.crossingChange c).crossingChange c = D := by
  cases D
  simp only [PD.crossingChange]
  congr 1
  funext d
  split <;> simp

theorem numComponents_crossingChange (D : PD) (c : Fin D.numCrossings) :
    (D.crossingChange c).numComponentsB = D.numComponentsB := rfl

theorem isPlanar_crossingChange (D : PD) (c : Fin D.numCrossings) :
    (D.crossingChange c).IsPlanar ↔ D.IsPlanar :=
  isPlanar_iff_of_edge_eq D _ _

/-- The mirror image is the result of changing every crossing. -/
theorem isOver_mirror_eq (D : PD) (d : D.Dart) :
    D.mirror.isOver d = (D.crossingChange d.1).isOver d := by
  simp [PD.crossingChange, PD.mirror]

theorem crossingChange_curl : ∀ b, (curl b).crossingChange (0 : Fin 1) = curl !b := by
  intro b
  unfold PD.crossingChange curl
  congr 1
  revert b
  decide

/-- Smoothing a changed crossing one way is smoothing the crossing the other way. -/
theorem smooth_crossingChange (D : PD) (c : Fin D.numCrossings) (s : D.State) :
    (D.crossingChange c).smooth s = D.smooth (Function.update s c (!s c)) := by
  have key : ∀ (a b : Bool) (x y : D.Dart),
      (if (!a) = b then x else y) = if a = !b then x else y := by
    intro a b x y
    cases a <;> cases b <;> rfl
  have e0 : ∀ d : D.Dart, (D.crossingChange c).isOver d =
      if d.1 = c then !D.isOver d else D.isOver d := fun _ => rfl
  have e3 : ∀ d : D.Dart, (D.crossingChange c).smooth s d =
      D.smooth (Function.update s c (!s c)) d := by
    intro d
    by_cases h : d.1 = c
    · have e2 : Function.update s c (!s c) d.1 = !s d.1 := by rw [h]; simp
      unfold PD.smooth
      rw [e0, if_pos h, e2]
      exact key _ _ _ _
    · have e2 : Function.update s c (!s c) d.1 = s d.1 := Function.update_of_ne h _ _
      unfold PD.smooth
      rw [e0, if_neg h, e2]
      rfl
  exact funext e3

theorem numCircles_crossingChange (D : PD) (c : Fin D.numCrossings) (s : D.State) :
    (D.crossingChange c).numCircles s = D.numCircles (Function.update s c (!s c)) := by
  have h : (D.crossingChange c).smoothPerm s = D.smoothPerm (Function.update s c (!s c)) :=
    Equiv.ext fun d => congrFun (smooth_crossingChange D c s) d
  unfold PD.numCircles
  rw [h]
  rfl

/-- An orientation of a diagram is an orientation of the diagram with a crossing changed. -/
def changeOrientation {D : PD} (c : Fin D.numCrossings) (o : D.Orientation) :
    (D.crossingChange c).Orientation :=
  ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩

/-- A crossing change changes the sign of that crossing. -/
theorem sign_crossingChange_self (D : PD) (o : D.Orientation) (c : Fin D.numCrossings) :
    (D.crossingChange c).sign (changeOrientation c o) c = -D.sign o c := by
  have e : (D.crossingChange c).oddOver c = !D.oddOver c := isOver_crossingChange_self D c 1
  have key : ∀ a b t : Bool,
      (if (a == b) != !t then (1 : ℤ) else -1) = -if (a == b) != t then 1 else -1 := by decide
  unfold PD.sign
  rw [e]
  exact key (o.out (c, 0)) (o.out (c, 1)) (D.oddOver c)

/-- A crossing change keeps the signs of the other crossings. -/
theorem sign_crossingChange_of_ne (D : PD) (o : D.Orientation) (c c' : Fin D.numCrossings)
    (h : c' ≠ c) : (D.crossingChange c).sign (changeOrientation c o) c' = D.sign o c' := by
  have e : (D.crossingChange c).oddOver c' = D.oddOver c' := isOver_crossingChange_of_ne D c c' 1 h
  unfold PD.sign
  rw [e]
  rfl

/-- Changing one crossing of the left-handed trefoil diagram leaves writhe `-1`. -/
theorem writhe_crossingChange_trefoil :
    ((trefoil true).crossingChange (0 : Fin 3)).writhe
      (changeOrientation (0 : Fin 3) (trefoilOrientation true)) = -1 := by decide

/-- Changing the crossings of a diagram one after another gives its mirror image. -/
theorem crossingChange_all_trefoil :
    (((trefoil true).crossingChange (0 : Fin 3)).crossingChange (1 : Fin 3)).crossingChange
      (2 : Fin 3) = (trefoil true).mirror := by
  unfold PD.crossingChange PD.mirror
  congr 1
  funext d
  revert d
  decide

/-! ### Pairings of the ends: faces, pieces, genus

The arcs of a code pair the ends at its crossings.  For every such pairing of the ends at `n`
crossings, planar or not, the connected pieces are the classes of crossings joined by chains of
arcs, and the faces fall short of the count of Euler's formula for the sphere by twice a natural
number, the genus of the closed surfaces on which the pairing is drawn.  The link diagrams are
the pairings of genus zero; the pairings of the virtual Hopf link and of the virtual trefoil have
genus one, so no link diagram has their arcs.  Faces and pieces do not depend on the names of the
crossings and of their ends. -/

/-- The crossings and the arcs of a diagram: the pairing of the ends at its crossings. -/
def arcs (D : PD) : (n : ℕ) × (Fin n × ZMod 4 → Fin n × ZMod 4) := ⟨D.numCrossings, D.edge⟩

/-- The arcs of a diagram are a planar pairing. -/
theorem isPlanarPairing_of_arcs_eq {D : PD} {n : ℕ} {e : Fin n × ZMod 4 → Fin n × ZMod 4}
    (h : arcs D = ⟨n, e⟩) : IsPlanarPairing e := by
  obtain ⟨m, f, hf, hne, o, ho, l⟩ := D
  obtain rfl : m = n := congrArg Sigma.fst h
  obtain rfl : f = e := eq_of_heq (Sigma.mk.inj h).2
  exact Fact.out

/-- A permutation that exchanges the points in pairs has half as many cycles as there are
points. -/
theorem two_mul_numCycles_of_involutive {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (h1 : ∀ x, σ (σ x) = x) (h2 : ∀ x, σ x ≠ x) :
    2 * numCycles σ = Fintype.card α := by
  classical
  have hs : ∀ x y, σ.SameCycle x y ↔ x = y ∨ σ x = y := by
    intro x y
    constructor
    · intro h
      let r : Setoid α :=
        ⟨fun x y => x = y ∨ σ x = y, ⟨fun x => Or.inl rfl, ?_, ?_⟩⟩
      · exact Equiv.Perm.sameCycle_setoid_le_of_step σ r (fun x => Or.inr rfl) h
      · rintro x y (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (h1 x)
      · rintro x y z (rfl | rfl) (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · exact Or.inl (h1 x).symm
    · rintro (rfl | rfl)
      · exact Equiv.Perm.SameCycle.refl _ _
      · exact Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)
  have hfib : ∀ q : Quotient (Equiv.Perm.SameCycle.setoid σ),
      (Finset.univ.filter fun x => Quotient.mk _ x = q).card = 2 := by
    intro q
    induction q using Quotient.inductionOn with
    | _ y =>
      have e : (Finset.univ.filter fun x =>
          Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x = Quotient.mk _ y) = {y, σ y} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        rw [Quotient.eq]
        show σ.SameCycle x y ↔ _
        rw [hs]
        constructor
        · rintro (rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (h1 x).symm
        · rintro (rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (h1 y)
      rw [e, Finset.card_pair (h2 y).symm]
  rw [numCycles_eq_card, Nat.card_eq_fintype_card, ← Finset.card_univ (α := α),
    Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
      (f := Quotient.mk (Equiv.Perm.SameCycle.setoid σ)) (fun _ _ => Finset.mem_univ _),
    Finset.sum_congr rfl fun q _ => hfib q, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_comm]

section Pairing

variable {n : ℕ} (e : Fin n × ZMod 4 → Fin n × ZMod 4)

/-- A pairing of the ends at `n` crossings has `2 n` arcs. -/
theorem numCycles_toPerm (he : ∀ d, e (e d) = d) (hne : ∀ d, e d ≠ d) :
    numCycles (Function.Involutive.toPerm e he) = 2 * n := by
  have h := two_mul_numCycles_of_involutive (Function.Involutive.toPerm e he) he hne
  have h4 : Fintype.card (Fin n × ZMod 4) = 4 * n := by
    rw [Fintype.card_prod, Fintype.card_fin, mul_comm]
    rfl
  omega

/-- The relation generated by the arcs `e` on the crossings: two crossings are related when they
are joined by a chain of arcs. -/
def reachSetoid : Setoid (Fin n) :=
  Relation.EqvGen.setoid fun c c' => ∃ i j, e (c, i) = (c', j)

theorem mem_reach_succ (c x : Fin n) (k : ℕ) :
    x ∈ reach e c (k + 1) ↔
      x ∈ reach e c k ∨ ∃ c' ∈ reach e c k, ∃ i j, e (c', i) = (x, j) := by
  simp only [reach, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
    true_and]
  refine or_congr Iff.rfl (exists_congr fun c' => and_congr Iff.rfl (exists_congr fun i => ?_))
  exact ⟨fun h => ⟨_, Prod.ext h rfl⟩, fun ⟨j, h⟩ => by rw [h]⟩

theorem self_mem_reach (c : Fin n) (k : ℕ) : c ∈ reach e c k := by
  induction k with
  | zero => simp [reach]
  | succ k ih => exact (mem_reach_succ e c c k).2 (Or.inl ih)

/-- A set of reached crossings that has stopped growing does not grow later. -/
theorem reach_stable (c : Fin n) (k : ℕ) (h : reach e c (k + 1) = reach e c k) (m : ℕ) :
    reach e c (k + m) = reach e c k := by
  induction m with
  | zero => rfl
  | succ m ih =>
    ext x
    rw [← add_assoc, mem_reach_succ, ih, ← mem_reach_succ, h]

/-- A set of reached crossings that grows at each of its first `k` steps has more than `k`
crossings. -/
theorem lt_card_reach (c : Fin n) (k : ℕ) (h : ∀ j < k, reach e c (j + 1) ≠ reach e c j) :
    k < (reach e c k).card := by
  induction k with
  | zero => simp [reach]
  | succ k ih =>
    have h1 := ih fun j hj => h j (Nat.lt_succ_of_lt hj)
    have h2 : reach e c k ⊂ reach e c (k + 1) :=
      Finset.ssubset_iff_subset_ne.2
        ⟨fun x hx => (mem_reach_succ e c x k).2 (Or.inl hx), (h k (Nat.lt_succ_self k)).symm⟩
    exact lt_of_lt_of_le (Nat.succ_lt_succ h1) (Finset.card_lt_card h2)

/-- The crossings reached along at most `n` arcs are closed under passing along an arc. -/
theorem reach_closed (c : Fin n) {x y : Fin n} (hx : x ∈ reach e c n)
    (hxy : ∃ i j, e (x, i) = (y, j)) : y ∈ reach e c n := by
  obtain ⟨j, hj, hstab⟩ : ∃ j < n, reach e c (j + 1) = reach e c j := by
    by_contra hcon
    have h1 := lt_card_reach e c n fun j hj hs => hcon ⟨j, hj, hs⟩
    have h2 := Finset.card_le_univ (reach e c n)
    rw [Fintype.card_fin] at h2
    omega
  have e1 : reach e c n = reach e c j := by
    have := reach_stable e c j hstab (n - j)
    rwa [Nat.add_sub_cancel' hj.le] at this
  have e2 : reach e c (n + 1) = reach e c j := by
    have := reach_stable e c j hstab (n + 1 - j)
    rwa [Nat.add_sub_cancel' (by omega)] at this
  rw [e1, ← e2, mem_reach_succ]
  exact Or.inr ⟨x, e1 ▸ hx, hxy⟩

/-- The crossings reached from a crossing along at most `n` arcs are its class: the crossings
joined to it by a chain of arcs. -/
theorem mem_reach_iff (he : ∀ d, e (e d) = d) (c y : Fin n) :
    y ∈ reach e c n ↔ reachSetoid e c y := by
  constructor
  · have key : ∀ k y, y ∈ reach e c k → reachSetoid e c y := by
      intro k
      induction k with
      | zero =>
        intro y hy
        simp only [reach, Finset.mem_singleton] at hy
        rw [hy]
      | succ k ih =>
        intro y hy
        rcases (mem_reach_succ e c y k).1 hy with h | ⟨c', hc', hadj⟩
        · exact ih y h
        · exact Setoid.trans' _ (ih c' hc') (Relation.EqvGen.rel _ _ hadj)
    exact key _ y
  · intro h
    have key : ∀ a b, reachSetoid e a b → (a ∈ reach e c n ↔ b ∈ reach e c n) := by
      intro a b hab
      induction hab with
      | rel a b hab =>
        refine ⟨fun ha => reach_closed e c ha hab, fun hb => reach_closed e c hb ?_⟩
        obtain ⟨i, j, hij⟩ := hab
        exact ⟨j, i, by rw [← hij, he]⟩
      | refl a => exact Iff.rfl
      | symm a b _ ih => exact ih.symm
      | trans a b d _ _ ih1 ih2 => exact ih1.trans ih2
    exact (key c y h).1 (self_mem_reach e c _)

theorem pieceCount_eq_card_reachSetoid (he : ∀ d, e (e d) = d) :
    pieceCount e = Nat.card (Quotient (reachSetoid e)) := by
  have hker : reachSetoid e = Setoid.ker fun c => reach e c n := by
    ext a b
    rw [Setoid.ker_def]
    constructor
    · intro h
      ext x
      rw [mem_reach_iff e he, mem_reach_iff e he]
      exact ⟨fun ha => Setoid.trans' _ (Setoid.symm' _ h) ha, fun hb => Setoid.trans' _ h hb⟩
    · intro h
      rw [← mem_reach_iff e he, h]
      exact self_mem_reach e b _
  have hrange : Set.range (fun c => reach e c n) =
      ↑(Finset.univ.image fun c => reach e c n) := by simp
  rw [hker, Nat.card_congr (Setoid.quotientKerEquivRange _), hrange, Nat.card_coe_set_eq,
    Set.ncard_coe_finset]
  rfl

/-- The pieces of a pairing: the classes of crossings joined by chains of arcs. -/
theorem pieceCount_eq (he : ∀ d, e (e d) = d) :
    pieceCount e = Nat.card (Quotient (Relation.EqvGen.setoid
      fun c c' : Fin n => ∃ i j, e (c, i) = (c', j))) :=
  pieceCount_eq_card_reachSetoid e he

theorem quarterTurn_pow (k : ℕ) (c : Fin n) (i : ZMod 4) :
    (quarterTurn n ^ k) (c, i) = (c, i + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    show (c, i + k + 1) = _
    rw [Nat.cast_succ, add_assoc]

/-- Two ends lie on one cycle of the quarter turn exactly when they are ends at one crossing. -/
theorem sameCycle_quarterTurn (d d' : Fin n × ZMod 4) :
    (quarterTurn n).SameCycle d d' ↔ d.1 = d'.1 := by
  constructor
  · exact fun h => Equiv.Perm.sameCycle_setoid_le_of_step (quarterTurn n) (Setoid.ker Prod.fst)
      (fun _ => rfl) h
  · obtain ⟨c, i⟩ := d
    obtain ⟨c', j⟩ := d'
    rintro rfl
    refine ⟨((j - i).val : ℕ), ?_⟩
    rw [zpow_natCast, quarterTurn_pow, ZMod.natCast_zmod_val, add_sub_cancel]

/-- The quarter turn has one cycle for each crossing. -/
theorem numCycles_quarterTurn : numCycles (quarterTurn n) = n := by
  have hker : Equiv.Perm.SameCycle.setoid (quarterTurn n) =
      Setoid.ker (Prod.fst : Fin n × ZMod 4 → Fin n) :=
    Setoid.ext fun d d' => sameCycle_quarterTurn d d'
  rw [numCycles_eq_card, hker, Nat.card_congr (Setoid.quotientKerEquivOfSurjective _
    (fun c => ⟨(c, 0), rfl⟩)), Nat.card_fin]

/-- Two ends can be joined by quarter turns about crossings and passages along arcs exactly when
their crossings lie in one piece. -/
theorem sup_quarterTurn_toPerm (he : ∀ d, e (e d) = d) :
    Equiv.Perm.SameCycle.setoid (quarterTurn n) ⊔
        Equiv.Perm.SameCycle.setoid (Function.Involutive.toPerm e he) =
      Setoid.ker fun d : Fin n × ZMod 4 => Quotient.mk (reachSetoid e) d.1 := by
  refine le_antisymm (sup_le ?_ ?_) ?_
  · exact Equiv.Perm.sameCycle_setoid_le_of_step _ _ fun _ => rfl
  · refine Equiv.Perm.sameCycle_setoid_le_of_step _ _ fun d => ?_
    exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨d.2, (e d).2, rfl⟩)
  · have hrot : ∀ (c : Fin n) (i j : ZMod 4),
        (Equiv.Perm.SameCycle.setoid (quarterTurn n) ⊔
          Equiv.Perm.SameCycle.setoid (Function.Involutive.toPerm e he)) (c, i) (c, j) :=
      fun c i j => (le_sup_left : Equiv.Perm.SameCycle.setoid (quarterTurn n) ≤ _)
        ((sameCycle_quarterTurn (c, i) (c, j)).2 rfl)
    have key : ∀ c c', reachSetoid e c c' → ∀ i j,
        (Equiv.Perm.SameCycle.setoid (quarterTurn n) ⊔
          Equiv.Perm.SameCycle.setoid (Function.Involutive.toPerm e he)) (c, i) (c', j) := by
      intro c c' h
      induction h with
      | rel a b hab =>
        intro i j
        obtain ⟨i₀, j₀, h₀⟩ := hab
        have hedge : (Equiv.Perm.SameCycle.setoid (quarterTurn n) ⊔
            Equiv.Perm.SameCycle.setoid (Function.Involutive.toPerm e he)) (a, i₀) (b, j₀) :=
          (le_sup_right : Equiv.Perm.SameCycle.setoid (Function.Involutive.toPerm e he) ≤ _)
            ⟨1, by rw [zpow_one]; exact h₀⟩
        exact Setoid.trans' _ (hrot a i i₀) (Setoid.trans' _ hedge (hrot b j₀ j))
      | refl a => exact hrot a
      | symm a b _ ih => exact fun i j => Setoid.symm' _ (ih j i)
      | trans a b d _ _ ih1 ih2 => exact fun i j => Setoid.trans' _ (ih1 i 0) (ih2 0 j)
    rintro ⟨c, i⟩ ⟨c', j⟩ h
    exact key c c' (Quotient.exact h) i j

/-- **The genus of a pairing**: for every pairing of the ends at `n` crossings the faces fall
short of Euler's count for the sphere, `v + 2` for each connected piece with `v` crossings, by an
even number: twice the total genus of the closed surfaces on which the pieces are drawn. -/
theorem exists_genus_pairing (he : ∀ d, e (e d) = d) (hne : ∀ d, e d ≠ d) :
    ∃ g : ℕ, faceCount e he + 2 * g = n + 2 * pieceCount e := by
  obtain ⟨g, hg⟩ := Equiv.Perm.exists_genus (quarterTurn n) (Function.Involutive.toPerm e he)
  refine ⟨g, ?_⟩
  have h4 : Fintype.card (Fin n × ZMod 4) = 4 * n := by
    rw [Fintype.card_prod, Fintype.card_fin, mul_comm]
    rfl
  rw [sup_quarterTurn_toPerm, Nat.card_congr (Setoid.quotientKerEquivOfSurjective _
    (fun q => Quotient.inductionOn q fun c => ⟨(c, 0), rfl⟩)),
    ← pieceCount_eq_card_reachSetoid e he, ← numCycles_eq_card, ← numCycles_eq_card,
    ← numCycles_eq_card, numCycles_quarterTurn, numCycles_toPerm e he hne,
    Nat.card_eq_fintype_card, h4] at hg
  unfold faceCount
  omega

/-- No pairing has more faces than Euler's formula for the sphere allows. -/
theorem faceCount_le (he : ∀ d, e (e d) = d) (hne : ∀ d, e d ≠ d) :
    faceCount e he ≤ n + 2 * pieceCount e := by
  obtain ⟨g, hg⟩ := exists_genus_pairing e he hne
  omega

/-- The planar pairings are the pairings of genus zero. -/
theorem isPlanarPairing_iff_genus (he : ∀ d, e (e d) = d) (hne : ∀ d, e d ≠ d) :
    IsPlanarPairing e ↔ ∀ g : ℕ, faceCount e he + 2 * g = n + 2 * pieceCount e → g = 0 := by
  rw [isPlanarPairing_iff he]
  constructor
  · intro h g hg
    omega
  · intro h
    obtain ⟨g, hg⟩ := exists_genus_pairing e he hne
    have h0 := h g hg
    omega

/-- **The link diagrams are the pairings of genus zero**: a pairing of the ends at `n` crossings
is that of the arcs of a link diagram exactly when its faces do not fall short of Euler's count
for the sphere. -/
theorem exists_arcs_iff (he : ∀ d, e (e d) = d) (hne : ∀ d, e d ≠ d) :
    (∃ D : PD, arcs D = ⟨n, e⟩) ↔
      ∀ g : ℕ, faceCount e he + 2 * g = n + 2 * pieceCount e → g = 0 := by
  rw [← isPlanarPairing_iff_genus e he hne]
  constructor
  · rintro ⟨D, h⟩
    exact isPlanarPairing_of_arcs_eq h
  · intro h
    have : Fact (IsPlanarPairing e) := ⟨h⟩
    exact ⟨⟨n, e, he, hne, PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 0⟩, rfl⟩

/-- **The genus of a pairing, and the link diagrams.**  For every pairing of the ends at `n`
crossings the faces fall short of Euler's count for the sphere by an even number `2 g`, twice the
total genus of the closed surfaces on which its pieces are drawn; and the pairing is that of the
arcs of a link diagram exactly when `g = 0`. -/
theorem exists_genus_arcs (he : ∀ d, e (e d) = d) (hne : ∀ d, e d ≠ d) :
    ∃ g : ℕ, faceCount e he + 2 * g = n + 2 * pieceCount e ∧
      ((∃ D : PD, arcs D = ⟨n, e⟩) ↔ g = 0) := by
  obtain ⟨g, hg⟩ := exists_genus_pairing e he hne
  refine ⟨g, hg, ?_⟩
  rw [exists_arcs_iff e he hne]
  constructor
  · exact fun h => h g hg
  · rintro rfl g' hg'
    omega

end Pairing

/-! Values of the counts on the arcs of the examples. -/

/-- A fixed point is a cycle: the identity of three points has three cycles, a transposition among
four points has three, and a cyclic rotation of five points has one. -/
theorem numCycles_one : numCycles (1 : Equiv.Perm (Fin 3)) = 3 := by decide

theorem numCycles_swap : numCycles (Equiv.swap (0 : Fin 4) 1) = 3 := by decide

theorem numCycles_finRotate : numCycles (finRotate 5) = 1 := by decide

/-- The quarter turn takes the fourth end at a crossing back to the first. -/
theorem quarterTurn_three : quarterTurn 1 (0, 3) = (0, 0) := by decide

/-- The faces of the standard diagrams, counted on their arcs: three for the curl, four for the
Hopf diagram, five for the trefoil, six for the figure-eight knot. -/
theorem faceCount_kinkEdge : faceCount kinkEdge kinkEdge_edge = 3 := by decide

theorem faceCount_hopfEdge : faceCount hopfEdge hopfEdge_edge = 4 := by decide

theorem faceCount_trefoilEdge : faceCount trefoilEdge trefoilEdge_edge = 5 := by decide

theorem faceCount_figureEightEdge : faceCount figureEightEdge figureEightEdge_edge = 6 := by
  decide

/-- The pairing of the virtual Hopf link has one face, that of the virtual trefoil two. -/
theorem faceCount_virtualHopfEdge : faceCount virtualHopfEdge virtualHopfEdge_edge = 1 := by
  decide

theorem faceCount_virtualTrefoilEdge :
    faceCount virtualTrefoilEdge virtualTrefoilEdge_edge = 2 := by
  decide

/-- In the standard diagram of the knot `8_19`, with eight crossings, one arc leads from the first
crossing to four of the seven others, and two arcs lead everywhere. -/
theorem reach_knot819Edge :
    reach knot819Edge 0 0 = {0} ∧ reach knot819Edge 0 1 = {0, 1, 3, 5, 7} ∧
      reach knot819Edge 0 2 = Finset.univ := by
  decide

/-- From a curl no arc leads to the curl beside it. -/
theorem reach_twoCurls :
    reach (fun d : Fin 2 × ZMod 4 => (d.1, (kinkEdge (0, d.2)).2)) 0 2 = {0} := by
  decide

/-- The standard diagrams are in one piece, and so are the two virtual pairings. -/
theorem pieceCount_kinkEdge : pieceCount kinkEdge = 1 := by decide

theorem pieceCount_hopfEdge : pieceCount hopfEdge = 1 := by decide

theorem pieceCount_trefoilEdge : pieceCount trefoilEdge = 1 := by decide

theorem pieceCount_knot819Edge : pieceCount knot819Edge = 1 := by decide

theorem pieceCount_virtual :
    pieceCount virtualHopfEdge = 1 ∧ pieceCount virtualTrefoilEdge = 1 := by
  decide

/-- Two curls side by side are in two pieces. -/
theorem pieceCount_twoCurls :
    pieceCount (fun d : Fin 2 × ZMod 4 => (d.1, (kinkEdge (0, d.2)).2)) = 2 := by
  decide

/-- A map of the ends that does not join them in pairs is no planar pairing: the quarter turn at
one crossing is not, nor is the map that sends every end to itself. -/
theorem not_isPlanarPairing_quarterTurn : ¬ IsPlanarPairing (quarterTurn 1) := by decide

theorem not_isPlanarPairing_id :
    ¬ IsPlanarPairing (id : Fin 1 × ZMod 4 → Fin 1 × ZMod 4) := by
  decide

/-- The pairing of the virtual Hopf link, one crossing whose two strands close up separately, has
genus one: it has one face, and a diagram with one crossing on the sphere has three. -/
theorem genus_virtualHopfEdge :
    faceCount virtualHopfEdge virtualHopfEdge_edge + 2 * 1 =
      1 + 2 * pieceCount virtualHopfEdge := by
  decide

/-- The pairing of the virtual trefoil, two crossings met in the order first, second, first,
second, has genus one. -/
theorem genus_virtualTrefoilEdge :
    faceCount virtualTrefoilEdge virtualTrefoilEdge_edge + 2 * 1 =
      2 + 2 * pieceCount virtualTrefoilEdge := by
  decide

/-- The pairings of the virtual Hopf link and of the virtual trefoil are not planar. -/
theorem not_isPlanarPairing_virtual :
    ¬ IsPlanarPairing virtualHopfEdge ∧ ¬ IsPlanarPairing virtualTrefoilEdge := by
  decide

/-- No link diagram has the arcs of the virtual Hopf link. -/
theorem arcs_ne_virtualHopf (D : PD) : arcs D ≠ ⟨1, virtualHopfEdge⟩ := fun h =>
  not_isPlanarPairing_virtual.1 (isPlanarPairing_of_arcs_eq h)

/-- No link diagram has the arcs of the virtual trefoil. -/
theorem arcs_ne_virtualTrefoil (D : PD) : arcs D ≠ ⟨2, virtualTrefoilEdge⟩ := fun h =>
  not_isPlanarPairing_virtual.2 (isPlanarPairing_of_arcs_eq h)

/-- No link diagram has a single crossing at which every end is joined to the opposite end: its
two strands would be two closed curves on the sphere that cross exactly once. -/
theorem arcs_ne_opposite (D : PD) : arcs D ≠ ⟨1, fun d => (d.1, d.2 + 2)⟩ := fun h =>
  absurd (isPlanarPairing_of_arcs_eq h) (by decide)

/-- The split diagram of two curls is a link diagram: Euler's formula holds on each connected
piece, not on the whole diagram. -/
theorem exists_arcs_twoCurls :
    ∃ D : PD, arcs D = ⟨2, fun d => (d.1, (kinkEdge (0, d.2)).2)⟩ :=
  ⟨twoCurls, rfl⟩

/-- The standard pairings of the curl, the Hopf link, the trefoil and the figure-eight knot are
those of link diagrams. -/
theorem exists_arcs_standard :
    (∃ D : PD, arcs D = ⟨1, kinkEdge⟩) ∧ (∃ D : PD, arcs D = ⟨2, hopfEdge⟩) ∧
      (∃ D : PD, arcs D = ⟨3, trefoilEdge⟩) ∧ ∃ D : PD, arcs D = ⟨4, figureEightEdge⟩ :=
  ⟨⟨curl true, rfl⟩, ⟨hopf 0, rfl⟩, ⟨trefoil true, rfl⟩, ⟨figureEight, rfl⟩⟩

instance isPlanarPairing_knot819Edge : Fact (IsPlanarPairing knot819Edge) := ⟨by decide +kernel⟩

/-- The arcs of the standard diagram of the knot `8_19`, in which no crossing is joined by arcs to
all the others, are those of a link diagram. -/
theorem exists_arcs_knot819 : ∃ D : PD, arcs D = ⟨8, knot819Edge⟩ :=
  ⟨⟨8, knot819Edge, knot819Edge_edge, knot819Edge_ne, PD.overOfOdd fun _ => true,
    PD.overOfOdd_rot _, 0⟩, rfl⟩

/-- Two curls side by side have six faces when each is drawn on a sphere of its own. -/
theorem numFaces_twoCurls : twoCurls.numFaces = 6 := by decide

/-- The faces and the pieces counted on the arcs of a diagram, as in its clause `planar`, are the
faces and the pieces of the diagram. -/
theorem faceCount_eq_numFaces (D : PD) :
    faceCount D.edge D.edge_edge = D.numFaces ∧ pieceCount D.edge = D.numPieces :=
  ⟨D.faceCount_edge, D.pieceCount_edge⟩

/-- The arcs of the Whitehead diagram, with five crossings in one piece, bound seven faces. -/
theorem faceCount_whitehead :
    faceCount whitehead.edge whitehead.edge_edge = 7 ∧ pieceCount whitehead.edge = 1 := by
  decide +kernel

/-- The arcs of two curls side by side, two crossings in two pieces, bound six faces: three for
each curl on a sphere of its own. -/
theorem faceCount_twoCurls :
    faceCount twoCurls.edge twoCurls.edge_edge = 6 ∧ pieceCount twoCurls.edge = 2 := by
  decide

instance isPlanarPairing_cinquefoil : Fact (IsPlanarPairing fun d : Fin 5 × ZMod 4 =>
    if d.2 = 0 then (d.1 - 1, 3) else if d.2 = 1 then (d.1 - 1, 2)
      else if d.2 = 2 then (d.1 + 1, 1) else (d.1 + 1, 0)) :=
  ⟨by decide⟩

/-- The closure of the braid on two strands with five crossings, by the rule of `twist`: the
standard diagram of the knot `5_1`. -/
def cinquefoil : PD :=
  ⟨5, fun d : Fin 5 × ZMod 4 => if d.2 = 0 then (d.1 - 1, 3) else if d.2 = 1 then (d.1 - 1, 2)
      else if d.2 = 2 then (d.1 + 1, 1) else (d.1 + 1, 0),
    by decide, by decide, PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 0⟩

/-- The directions of the strands of the closed braid: upwards at every crossing. -/
def cinquefoilOrientation : cinquefoil.Orientation :=
  ⟨fun d => d.2 == 2 || d.2 == 3, by decide, by decide, fun i => i.elim0⟩

/-- The diagram of `5_1` is a knot diagram with five crossings, all of one sign, and seven
faces. -/
theorem numComponents_cinquefoil : cinquefoil.numComponentsB = 1 := by decide

theorem numFaces_cinquefoil : cinquefoil.numFaces = 7 := by decide

theorem writhe_cinquefoil : cinquefoil.writhe cinquefoilOrientation = -5 := by decide

/-- A diagram without crossings has no face in this count, whatever the number of its loops. -/
theorem numFaces_circles (k : ℕ) : (circles k).numFaces = 0 := by
  have : IsEmpty (circles k).Dart := inferInstanceAs (IsEmpty (Fin 0 × ZMod 4))
  exact numCycles_of_isEmpty _

/-- Two permutations intertwined by a bijection have the same number of cycles. -/
theorem numCycles_eq_of_semiconj {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (f : α ≃ β) (σ : Equiv.Perm α) (τ : Equiv.Perm β)
    (h : ∀ a, τ (f a) = f (σ a)) : numCycles σ = numCycles τ := by
  have hpow : ∀ (n : ℕ) (a : α), (τ ^ n) (f a) = f ((σ ^ n) a) := by
    intro n
    induction n with
    | zero => intro a; rfl
    | succ n ih =>
      intro a
      rw [pow_succ, pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h, ih]
  have hzpow : ∀ (i : ℤ) (a : α), (τ ^ i) (f a) = f ((σ ^ i) a) := by
    intro i a
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg i
    · rw [zpow_natCast, zpow_natCast, hpow]
    · rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, Equiv.Perm.inv_eq_iff_eq, hpow]
      exact congrArg f (((σ ^ n).apply_symm_apply a).symm)
  rw [numCycles_eq_card σ, numCycles_eq_card τ]
  refine Nat.card_congr (Quotient.congr f ?_)
  intro a b
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, by rw [hzpow, hi]⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, f.injective (by rw [← hzpow, hi])⟩

/-- A bijection `e` of the crossings and a rotation `r c` of the four names at each crossing
rename the darts: `(c, i)` becomes `(e c, i + r c)`. -/
theorem exists_dartEquiv {n n' : ℕ} (e : Fin n ≃ Fin n') (r : Fin n → ZMod 4) :
    ∃ f : Fin n × ZMod 4 ≃ Fin n' × ZMod 4, ∀ d, f d = (e d.1, d.2 + r d.1) :=
  ⟨⟨fun d => (e d.1, d.2 + r d.1), fun d => (e.symm d.1, d.2 - r (e.symm d.1)),
    fun d => by simp, fun d => by simp⟩, fun _ => rfl⟩

section Relabel

variable {n n' : ℕ} {e : Fin n × ZMod 4 → Fin n × ZMod 4} {e' : Fin n' × ZMod 4 → Fin n' × ZMod 4}

/-- The number of faces does not depend on the names of the crossings and of their ends. -/
theorem faceCount_eq_of_relabel (he : ∀ d, e (e d) = d) (he' : ∀ d, e' (e' d) = d)
    (φ : Fin n ≃ Fin n') (r : Fin n → ZMod 4)
    (h : ∀ c i, e' (φ c, i + r c) = (φ (e (c, i)).1, (e (c, i)).2 + r (e (c, i)).1)) :
    faceCount e he = faceCount e' he' := by
  obtain ⟨f, hf⟩ := exists_dartEquiv φ r
  refine numCycles_eq_of_semiconj f _ _ fun d => ?_
  change quarterTurn n' (e' (f d)) = f (quarterTurn n (e d))
  rw [hf, h, hf]
  exact Prod.ext rfl (add_right_comm _ _ _)

/-- The number of connected pieces does not depend on the names of the crossings and of their
ends. -/
theorem pieceCount_eq_of_relabel (φ : Fin n ≃ Fin n') (r : Fin n → ZMod 4)
    (h : ∀ c i, e' (φ c, i + r c) = (φ (e (c, i)).1, (e (c, i)).2 + r (e (c, i)).1)) :
    pieceCount e = pieceCount e' := by
  obtain rfl : n = n' := by simpa using Fintype.card_congr φ
  have hstep : ∀ c : Fin n, (Finset.univ.image fun i => (e' (φ c, i)).1) =
      (Finset.univ.image fun i => (e (c, i)).1).image φ := by
    intro c
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨i - r c, ?_⟩
      have h1 := h c (i - r c)
      rw [sub_add_cancel] at h1
      rw [h1]
    · rintro ⟨i, rfl⟩
      exact ⟨i + r c, by rw [h c i]⟩
  have hreach : ∀ (k : ℕ) (c : Fin n), reach e' (φ c) k = (reach e c k).image φ := by
    intro k
    induction k with
    | zero => intro c; simp [reach]
    | succ k ih =>
      intro c
      simp only [reach, ih, Finset.image_union, Finset.image_biUnion, Finset.biUnion_image,
        hstep]
  unfold pieceCount
  have h1 : (Finset.univ.image fun c' => reach e' c' n) =
      (Finset.univ.image fun c => reach e c n).image (Finset.image φ) := by
    ext B
    simp only [Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and]
    constructor
    · rintro ⟨c', rfl⟩
      refine ⟨φ.symm c', ?_⟩
      rw [← hreach, Equiv.apply_symm_apply]
    · rintro ⟨c, rfl⟩
      exact ⟨φ c, by rw [hreach]⟩
  rw [h1, Finset.card_image_of_injective _ (Finset.image_injective φ.injective)]

/-- Planarity of a pairing does not depend on the names of the crossings and of their ends. -/
theorem isPlanarPairing_of_relabel (he' : ∀ d, e' (e' d) = d) (φ : Fin n ≃ Fin n')
    (r : Fin n → ZMod 4)
    (h : ∀ c i, e' (φ c, i + r c) = (φ (e (c, i)).1, (e (c, i)).2 + r (e (c, i)).1))
    (hp : IsPlanarPairing e) : IsPlanarPairing e' := by
  obtain rfl : n = n' := by simpa using Fintype.card_congr φ
  obtain ⟨he, hp⟩ := hp
  exact ⟨he', by rw [← faceCount_eq_of_relabel he he' φ r h, ← pieceCount_eq_of_relabel φ r h, hp]⟩

end Relabel

/-! ### Relabelling -/

theorem iso_refl (D : PD) : D.Iso D :=
  ⟨rfl, Equiv.refl _, fun _ => 0, fun c i => by simp, fun c i => by simp⟩

/-- Isomorphic codes have the same number of crossings. -/
theorem numCrossings_eq_of_iso {D D' : PD} (h : D.Iso D') : D.numCrossings = D'.numCrossings := by
  obtain ⟨_, e, _⟩ := h
  simpa using Fintype.card_congr e

/-- The arcs of a diagram with the darts renamed are planar. -/
instance isPlanarPairing_turn (D : PD) (r : Fin D.numCrossings → ZMod 4) :
    Fact (IsPlanarPairing fun d : Fin D.numCrossings × ZMod 4 =>
      ((D.edge (d.1, d.2 - r d.1)).1,
        (D.edge (d.1, d.2 - r d.1)).2 + r (D.edge (d.1, d.2 - r d.1)).1)) :=
  ⟨isPlanarPairing_of_relabel (fun d => by simp [D.edge_edge]) (Equiv.refl _) r
    (fun c i => by simp) D.planar.out⟩

/-- The code obtained by renaming the darts: at each crossing `c` the dart called `i` is now
called `i + r c`.  It describes the same diagram. -/
def turn (D : PD) (r : Fin D.numCrossings → ZMod 4) : PD where
  numCrossings := D.numCrossings
  edge d := ((D.edge (d.1, d.2 - r d.1)).1,
    (D.edge (d.1, d.2 - r d.1)).2 + r (D.edge (d.1, d.2 - r d.1)).1)
  edge_edge d := by simp [D.edge_edge]
  edge_ne d h := by
    apply D.edge_ne (d.1, d.2 - r d.1)
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    refine Prod.ext h1 ?_
    rw [h1] at h2
    exact eq_sub_of_add_eq h2
  isOver d := D.isOver (d.1, d.2 - r d.1)
  isOver_rot c i := by
    have h := D.isOver_rot c (i - r c)
    rwa [sub_add_eq_add_sub] at h
  loops := D.loops

theorem iso_turn (D : PD) (r : Fin D.numCrossings → ZMod 4) : D.Iso (turn D r) := by
  refine ⟨rfl, Equiv.refl _, r, fun c i => ?_, fun c i => ?_⟩
  · show ((D.edge (c, i + r c - r c)).1,
      (D.edge (c, i + r c - r c)).2 + r (D.edge (c, i + r c - r c)).1) = _
    rw [add_sub_cancel_right]
    rfl
  · show D.isOver (c, i + r c - r c) = _
    rw [add_sub_cancel_right]

/-- An orientation of a diagram, after renaming the darts. -/
def turnOrientation {D : PD} (r : Fin D.numCrossings → ZMod 4) (o : D.Orientation) :
    (turn D r).Orientation where
  out d := o.out (d.1, d.2 - r d.1)
  out_edge d := by
    have h := o.out_edge (d.1, d.2 - r d.1)
    simpa [turn] using h
  out_opp d := by
    have h := o.out_opp (d.1, d.2 - r d.1)
    have e : d.2 + 2 - r d.1 = d.2 - r d.1 + 2 := by ring
    simpa [PD.opp, e] using h
  loopDir := o.loopDir

/-- The sign of a crossing does not depend on the names of its darts. -/
theorem sign_turn (D : PD) (r : Fin D.numCrossings → ZMod 4) (o : D.Orientation)
    (c : Fin D.numCrossings) : (turn D r).sign (turnOrientation r o) c = D.sign o c := by
  have key : ∀ (f g : ZMod 4 → Bool) (t : ZMod 4), (∀ j, f (j + 2) = !f j) →
      (∀ j, g (j + 1) = !g j) →
      (if (f (0 - t) == f (1 - t)) != g (1 - t) then (1 : ℤ) else -1) =
        if (f 0 == f 1) != g 1 then 1 else -1 := by decide
  exact key (fun j => o.out (c, j)) (fun j => D.isOver (c, j)) (r c) (fun j => o.out_opp (c, j))
    (D.isOver_rot c)

/-- The trefoil diagram with the darts renamed: no turn at the first crossing, a quarter turn at
the second, a half turn at the third. -/
def trefoilTurned : PD := turn (trefoil true) fun c => c.val

/-- The circles of the states of the trefoil diagram do not depend on the names of the darts:
the renamed code has the same table as `numCircles_trefoil`. -/
theorem numCircles_trefoilTurned : ∀ s : trefoilTurned.State,
    trefoilTurned.numCircles s =
      if (Finset.univ.filter fun c => s c = true).card = 3 then 2
      else 3 - (Finset.univ.filter fun c => s c = true).card := by decide

theorem numComponents_trefoilTurned : trefoilTurned.numComponentsB = 1 := by decide

theorem isPlanar_trefoilTurned : trefoilTurned.IsPlanar := by decide

theorem writhe_trefoilTurned :
    trefoilTurned.writhe (turnOrientation _ (trefoilOrientation true)) = -3 := by decide

theorem not_iso_trefoil_mirror : ¬ (trefoil true).Iso (trefoil false) := by decide

theorem not_iso_trefoil_hopf : ¬ (trefoil true).Iso (hopf 0) := by decide

theorem not_iso_circles : ¬ (circles 1).Iso (circles 2) := by decide

theorem not_iso_hopf_crossingChange : ¬ (hopf 0).Iso ((hopf 0).crossingChange (0 : Fin 2)) := by
  decide

theorem iso_hopf_mirror : (hopf 0).Iso (hopf 0).mirror := by decide

/-- The figure-eight diagram is its own mirror image, up to the names of crossings and darts. -/
theorem iso_figureEight_mirror : figureEight.Iso figureEight.mirror := by decide +kernel

/-! ### Pieces and genus

A diagram with `n` crossings has `2 n` arcs; its connected pieces are the classes of crossings
joined by chains of arcs; and its faces number what Euler's formula for the sphere requires: the
genus by which they could fall short is zero. -/

/-- A diagram with `n` crossings has `2 n` arcs. -/
theorem numCycles_edgePerm (D : PD) : numCycles D.edgePerm = 2 * D.numCrossings := by
  have h := two_mul_numCycles_of_involutive D.edgePerm D.edge_edge D.edge_ne
  rw [card_dart] at h
  omega

/-- The relation generated by the arcs on the crossings: two crossings are related when they are
joined by a chain of arcs. -/
def pieceSetoid (D : PD) : Setoid (Fin D.numCrossings) :=
  Relation.EqvGen.setoid fun c c' => ∃ i j, D.edge (c, i) = (c', j)

theorem mem_ball_succ (D : PD) (c x : Fin D.numCrossings) (k : ℕ) :
    x ∈ D.ball c (k + 1) ↔
      x ∈ D.ball c k ∨ ∃ c' ∈ D.ball c k, ∃ i j, D.edge (c', i) = (x, j) := by
  simp only [PD.ball, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
    true_and]
  refine or_congr Iff.rfl (exists_congr fun c' => and_congr Iff.rfl (exists_congr fun i => ?_))
  exact ⟨fun h => ⟨_, Prod.ext h rfl⟩, fun ⟨j, h⟩ => by rw [h]⟩

theorem self_mem_ball (D : PD) (c : Fin D.numCrossings) (k : ℕ) : c ∈ D.ball c k := by
  induction k with
  | zero => simp [PD.ball]
  | succ k ih => exact (mem_ball_succ D c c k).2 (Or.inl ih)

/-- A ball that has stopped growing does not grow later. -/
theorem ball_stable (D : PD) (c : Fin D.numCrossings) (k : ℕ)
    (h : D.ball c (k + 1) = D.ball c k) (m : ℕ) : D.ball c (k + m) = D.ball c k := by
  induction m with
  | zero => rfl
  | succ m ih =>
    ext x
    rw [← add_assoc, mem_ball_succ, ih, ← mem_ball_succ, h]

/-- A ball that grows at each of its first `k` steps has more than `k` crossings. -/
theorem lt_card_ball (D : PD) (c : Fin D.numCrossings) (k : ℕ)
    (h : ∀ j < k, D.ball c (j + 1) ≠ D.ball c j) : k < (D.ball c k).card := by
  induction k with
  | zero => simp [PD.ball]
  | succ k ih =>
    have h1 := ih fun j hj => h j (Nat.lt_succ_of_lt hj)
    have h2 : D.ball c k ⊂ D.ball c (k + 1) :=
      Finset.ssubset_iff_subset_ne.2
        ⟨fun x hx => (mem_ball_succ D c x k).2 (Or.inl hx), (h k (Nat.lt_succ_self k)).symm⟩
    exact lt_of_lt_of_le (Nat.succ_lt_succ h1) (Finset.card_lt_card h2)

/-- The ball of radius `numCrossings` is closed under passing along an arc. -/
theorem ball_closed (D : PD) (c : Fin D.numCrossings) {x y : Fin D.numCrossings}
    (hx : x ∈ D.ball c D.numCrossings) (hxy : ∃ i j, D.edge (x, i) = (y, j)) :
    y ∈ D.ball c D.numCrossings := by
  obtain ⟨j, hj, hstab⟩ : ∃ j < D.numCrossings, D.ball c (j + 1) = D.ball c j := by
    by_contra hcon
    have h1 := lt_card_ball D c D.numCrossings fun j hj hs => hcon ⟨j, hj, hs⟩
    have h2 := Finset.card_le_univ (D.ball c D.numCrossings)
    rw [Fintype.card_fin] at h2
    omega
  have e1 : D.ball c D.numCrossings = D.ball c j := by
    have := ball_stable D c j hstab (D.numCrossings - j)
    rwa [Nat.add_sub_cancel' hj.le] at this
  have e2 : D.ball c (D.numCrossings + 1) = D.ball c j := by
    have := ball_stable D c j hstab (D.numCrossings + 1 - j)
    rwa [Nat.add_sub_cancel' (by omega)] at this
  rw [e1, ← e2, mem_ball_succ]
  exact Or.inr ⟨x, hx, hxy⟩

/-- The ball of radius `numCrossings` about a crossing is its class: the crossings joined to it by
a chain of arcs. -/
theorem mem_ball_iff (D : PD) (c y : Fin D.numCrossings) :
    y ∈ D.ball c D.numCrossings ↔ pieceSetoid D c y := by
  constructor
  · have key : ∀ k y, y ∈ D.ball c k → pieceSetoid D c y := by
      intro k
      induction k with
      | zero =>
        intro y hy
        simp only [PD.ball, Finset.mem_singleton] at hy
        rw [hy]
      | succ k ih =>
        intro y hy
        rcases (mem_ball_succ D c y k).1 hy with h | ⟨c', hc', hadj⟩
        · exact ih y h
        · exact Setoid.trans' _ (ih c' hc') (Relation.EqvGen.rel _ _ hadj)
    exact key _ y
  · intro h
    have key : ∀ a b, pieceSetoid D a b →
        (a ∈ D.ball c D.numCrossings ↔ b ∈ D.ball c D.numCrossings) := by
      intro a b hab
      induction hab with
      | rel a b hab =>
        refine ⟨fun ha => ball_closed D c ha hab, fun hb => ball_closed D c hb ?_⟩
        obtain ⟨i, j, hij⟩ := hab
        exact ⟨j, i, by rw [← hij, D.edge_edge]⟩
      | refl a => exact Iff.rfl
      | symm a b _ ih => exact ih.symm
      | trans a b d _ _ ih1 ih2 => exact ih1.trans ih2
    exact (key c y h).1 (self_mem_ball D c _)

theorem numPieces_eq_card_pieceSetoid (D : PD) :
    D.numPieces = Nat.card (Quotient (pieceSetoid D)) := by
  have hker : pieceSetoid D = Setoid.ker fun c => D.ball c D.numCrossings := by
    ext a b
    rw [Setoid.ker_def]
    constructor
    · intro h
      ext x
      rw [mem_ball_iff, mem_ball_iff]
      exact ⟨fun ha => Setoid.trans' _ (Setoid.symm' _ h) ha, fun hb => Setoid.trans' _ h hb⟩
    · intro h
      rw [← mem_ball_iff, h]
      exact self_mem_ball D b _
  have hrange : Set.range (fun c => D.ball c D.numCrossings) =
      ↑(Finset.univ.image fun c => D.ball c D.numCrossings) := by simp
  rw [hker, Nat.card_congr (Setoid.quotientKerEquivRange _), hrange, Nat.card_coe_set_eq,
    Set.ncard_coe_finset]
  rfl

/-- The pieces of a diagram: the classes of crossings joined by chains of arcs. -/
theorem numPieces_eq (D : PD) :
    D.numPieces = Nat.card (Quotient (Relation.EqvGen.setoid
      fun c c' : Fin D.numCrossings => ∃ i j, D.edge (c, i) = (c', j))) :=
  numPieces_eq_card_pieceSetoid D

theorem rotPerm_pow (D : PD) (k : ℕ) (c : Fin D.numCrossings) (i : ZMod 4) :
    (D.rotPerm ^ k) (c, i) = (c, i + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    show (c, i + k + 1) = _
    rw [Nat.cast_succ, add_assoc]

/-- Two darts lie on one cycle of the rotation exactly when they are ends at one crossing. -/
theorem sameCycle_rotPerm (D : PD) (d d' : Fin D.numCrossings × ZMod 4) :
    D.rotPerm.SameCycle d d' ↔ d.1 = d'.1 := by
  constructor
  · exact fun h => Equiv.Perm.sameCycle_setoid_le_of_step D.rotPerm (Setoid.ker Prod.fst)
      (fun _ => rfl) h
  · obtain ⟨c, i⟩ := d
    obtain ⟨c', j⟩ := d'
    rintro rfl
    refine ⟨((j - i).val : ℕ), ?_⟩
    rw [zpow_natCast, rotPerm_pow, ZMod.natCast_zmod_val, add_sub_cancel]

/-- The rotation has one cycle for each crossing. -/
theorem numCycles_rotPerm (D : PD) : numCycles D.rotPerm = D.numCrossings := by
  have hker : Equiv.Perm.SameCycle.setoid D.rotPerm =
      Setoid.ker (Prod.fst : Fin D.numCrossings × ZMod 4 → Fin D.numCrossings) :=
    Setoid.ext fun d d' => sameCycle_rotPerm D d d'
  rw [numCycles_eq_card, hker, Nat.card_congr (Setoid.quotientKerEquivOfSurjective _
    (fun c => ⟨(c, 0), rfl⟩)), Nat.card_fin]

/-- Two darts can be joined by rotations about crossings and passages along arcs exactly when
their crossings lie in one piece. -/
theorem sup_rot_edge (D : PD) :
    Equiv.Perm.SameCycle.setoid D.rotPerm ⊔ Equiv.Perm.SameCycle.setoid D.edgePerm =
      Setoid.ker fun d : Fin D.numCrossings × ZMod 4 => Quotient.mk (pieceSetoid D) d.1 := by
  refine le_antisymm (sup_le ?_ ?_) ?_
  · exact Equiv.Perm.sameCycle_setoid_le_of_step _ _ fun _ => rfl
  · refine Equiv.Perm.sameCycle_setoid_le_of_step _ _ fun d => ?_
    exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨d.2, (D.edge d).2, rfl⟩)
  · have hrot : ∀ (c : Fin D.numCrossings) (i j : ZMod 4),
        (Equiv.Perm.SameCycle.setoid D.rotPerm ⊔ Equiv.Perm.SameCycle.setoid D.edgePerm)
          (c, i) (c, j) := fun c i j =>
      (le_sup_left : Equiv.Perm.SameCycle.setoid D.rotPerm ≤ _)
        ((sameCycle_rotPerm D (c, i) (c, j)).2 rfl)
    have key : ∀ c c', pieceSetoid D c c' → ∀ i j,
        (Equiv.Perm.SameCycle.setoid D.rotPerm ⊔ Equiv.Perm.SameCycle.setoid D.edgePerm)
          (c, i) (c', j) := by
      intro c c' h
      induction h with
      | rel a b hab =>
        intro i j
        obtain ⟨i₀, j₀, h₀⟩ := hab
        have hedge : (Equiv.Perm.SameCycle.setoid D.rotPerm ⊔
            Equiv.Perm.SameCycle.setoid D.edgePerm) (a, i₀) (b, j₀) :=
          (le_sup_right : Equiv.Perm.SameCycle.setoid D.edgePerm ≤ _)
            ⟨1, by rw [zpow_one]; exact h₀⟩
        exact Setoid.trans' _ (hrot a i i₀) (Setoid.trans' _ hedge (hrot b j₀ j))
      | refl a => exact hrot a
      | symm a b _ ih => exact fun i j => Setoid.symm' _ (ih j i)
      | trans a b d _ _ ih1 ih2 => exact fun i j => Setoid.trans' _ (ih1 i 0) (ih2 0 j)
    rintro ⟨c, i⟩ ⟨c', j⟩ h
    exact key c c' (Quotient.exact h) i j

/-- The count of Euler's formula for the sphere exceeds the number of faces of a code by an even
number: a fact about the cycles of two permutations and of their product, proved here without the
planarity of the code, by which this number is zero (`genus_eq_zero`). -/
theorem exists_genus (D : PD) :
    ∃ g : ℕ, D.numFaces + 2 * g = D.numCrossings + 2 * D.numPieces := by
  obtain ⟨g, hg⟩ := Equiv.Perm.exists_genus D.rotPerm D.edgePerm
  refine ⟨g, ?_⟩
  rw [sup_rot_edge, Nat.card_congr (Setoid.quotientKerEquivOfSurjective _
    (fun q => Quotient.inductionOn q fun c => ⟨(c, 0), rfl⟩)),
    ← numPieces_eq_card_pieceSetoid, ← numCycles_eq_card, ← numCycles_eq_card,
    ← numCycles_eq_card, numCycles_rotPerm, numCycles_edgePerm, Nat.card_eq_fintype_card,
    card_dart] at hg
  unfold PD.numFaces
  omega

/-- No code has more faces than Euler's formula for the sphere allows. -/
theorem numFaces_le (D : PD) : D.numFaces ≤ D.numCrossings + 2 * D.numPieces := by
  obtain ⟨g, hg⟩ := exists_genus D
  omega

/-- Euler's formula for a code says that this even number is zero. -/
theorem isPlanar_iff_genus (D : PD) :
    D.IsPlanar ↔
      ∀ g : ℕ, D.numFaces + 2 * g = D.numCrossings + 2 * D.numPieces → g = 0 := by
  unfold PD.IsPlanar
  constructor
  · intro h g hg
    omega
  · intro h
    obtain ⟨g, hg⟩ := exists_genus D
    have := h g hg
    omega

/-- Each piece contains a crossing. -/
theorem numPieces_le (D : PD) : D.numPieces ≤ D.numCrossings := by
  unfold PD.numPieces
  exact Finset.card_image_le.trans (by simp)

/-- A diagram with a crossing has a piece. -/
theorem numPieces_pos (D : PD) (h : 0 < D.numCrossings) : 0 < D.numPieces := by
  unfold PD.numPieces
  exact Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (⟨0, h⟩ : Fin _))⟩

/-- Every connected piece of a diagram carries a component of the link. -/
theorem numPieces_add_loops_le (D : PD) : D.numPieces + D.loops ≤ D.numComponentsB := by
  rw [numComponents_eq, numPieces_eq_card_pieceSetoid]
  refine Nat.add_le_add_right ?_ _
  have hmap : ∀ x y : Fin D.numCrossings × ZMod 4,
      Relation.EqvGen (fun x y => y = D.edge x ∨ y = D.opp x) x y → pieceSetoid D x.1 y.1 := by
    intro x y h
    induction h with
    | rel x y h =>
      rcases h with rfl | rfl
      · exact Relation.EqvGen.rel _ _ ⟨x.2, (D.edge x).2, rfl⟩
      · exact Setoid.refl' _ _
    | refl x => exact Setoid.refl' _ _
    | symm x y _ ih => exact Setoid.symm' _ ih
    | trans x y z _ _ ih1 ih2 => exact Setoid.trans' _ ih1 ih2
  refine Nat.card_le_card_of_surjective
    (Quotient.map (sa := Relation.EqvGen.setoid fun x y => y = D.edge x ∨ y = D.opp x)
      (sb := pieceSetoid D) Prod.fst hmap) fun q => ?_
  induction q using Quotient.inductionOn with
  | _ c => exact ⟨Quotient.mk _ (c, 0), rfl⟩

/-- A knot diagram with a crossing is connected and has no loop; so its crossings, plus its
connected components, minus one, are its crossings. -/
theorem numPieces_of_numComponents_eq_one (D : PD) (h : D.numComponentsB = 1)
    (h0 : 0 < D.numCrossings) : D.numPieces = 1 ∧ D.loops = 0 := by
  have h1 := numPieces_add_loops_le D
  have h2 := numPieces_pos D h0
  omega

/-- **Euler's formula for a link diagram**: with `V` crossings, `E = 2 V` arcs, `F` faces and `c`
connected pieces, `V - E + F = 2 c`. -/
theorem euler (D : PD) :
    (D.numCrossings : ℤ) - numCycles D.edgePerm + D.numFaces = 2 * D.numPieces := by
  rw [numCycles_edgePerm, D.numFaces_eq]
  push_cast
  ring

/-- The genus of a link diagram is zero: its faces do not fall short of Euler's count. -/
theorem genus_eq_zero (D : PD) (g : ℕ)
    (hg : D.numFaces + 2 * g = D.numCrossings + 2 * D.numPieces) : g = 0 := by
  have := D.numFaces_eq
  omega

/-- A knot diagram with `n ≥ 1` crossings has `n + 2` faces. -/
theorem numFaces_of_numComponents_eq_one (D : PD) (h : D.numComponentsB = 1)
    (hn : 0 < D.numCrossings) : D.numFaces = D.numCrossings + 2 := by
  rw [D.numFaces_eq, (numPieces_of_numComponents_eq_one D h hn).1]

/-- The crossing measure of a diagram, its crossings plus its connected components (the pieces
with crossings and the loops) minus one, is the number of crossings on a knot diagram. -/
theorem measure_of_numComponents_eq_one (D : PD) (h : D.numComponentsB = 1) :
    D.numCrossings + (D.numPieces + D.loops) - 1 = D.numCrossings := by
  have h1 := numPieces_add_loops_le D
  have h2 := numPieces_le D
  rcases Nat.eq_zero_or_pos D.numCrossings with h0 | h0
  · have h3 : ¬ (D.numCrossings = 0 ∧ D.loops = 0) := fun h3 => by
      rw [(numComponents_eq_zero_iff D).2 h3] at h
      exact Nat.zero_ne_one h
    omega
  · have h3 := numPieces_pos D h0
    omega

/-- The diagram of one loop without crossings is the only diagram with a component whose
crossing measure is zero. -/
theorem measure_eq_zero_iff (D : PD) (h : 0 < D.numPieces + D.loops) :
    D.numCrossings + (D.numPieces + D.loops) - 1 = 0 ↔ D.numCrossings = 0 ∧ D.loops = 1 := by
  have h1 := numPieces_le D
  rcases Nat.eq_zero_or_pos D.numCrossings with h0 | h0
  · omega
  · have h2 := numPieces_pos D h0
    omega

/-! ### Orientations of a code and invariance under relabelling

A code with `k` components has `2 ^ k` orientations, and relabelled codes have the same
components, circles, planarity and signs. -/

/-- Every code has exactly two orientations for each component of its link. -/
theorem card_orientation (D : PD) : Nat.card D.Orientation = 2 ^ D.numComponentsB := by
  have h1 : ∀ d : D.Dart, D.opp (D.opp d) = d := by
    rintro ⟨c, i⟩
    have h3 : ∀ j : ZMod 4, j + 2 + 2 = j := by decide
    exact congrArg (Prod.mk c) (h3 i)
  have h2 : ∀ d : D.Dart, D.opp d ≠ d := by
    rintro ⟨c, i⟩ h
    have h3 : ∀ j : ZMod 4, j + 2 ≠ j := by decide
    exact h3 i (congrArg Prod.snd h)
  have h := CombinatorialMapB.card_orientations D.edgePerm D.oppPerm D.edge_edge D.edge_ne h1 h2
  let E : D.Orientation ≃
      {o : D.Dart → Bool // (∀ d, o (D.edge d) = !o d) ∧ ∀ d, o (D.opp d) = !o d} ×
        (Fin D.loops → Bool) :=
    ⟨fun o => (⟨o.out, o.out_edge, o.out_opp⟩, o.loopDir),
      fun p => ⟨p.1.1, p.1.2.1, p.1.2.2, p.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr E, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, PD.numComponentsB, numCycles_eq_card,
    pow_add]
  congr 1

/-- Every code can be oriented. -/
theorem nonempty_orientation (D : PD) : Nonempty D.Orientation := by
  have h : Nat.card D.Orientation ≠ 0 := by
    rw [card_orientation]
    exact pow_ne_zero _ (by norm_num)
  exact (Nat.card_ne_zero.1 h).1

/-- A knot diagram has exactly two orientations. -/
theorem card_orientation_of_numComponents_eq_one (D : PD) (h : D.numComponentsB = 1) :
    Nat.card D.Orientation = 2 := by
  rw [card_orientation, h, pow_one]

/-- The crossing of a curl has the same sign for both directions of the curve: an arc joins the
darts `0` and `1`, so the curve leaves the crossing at exactly one of them. -/
theorem sign_curl_orientation (b : Bool) (o : (curl b).Orientation) :
    (curl b).sign o (0 : Fin 1) = if b then 1 else -1 := by
  have h : o.out ((0 : Fin 1), (1 : ZMod 4)) = !o.out ((0 : Fin 1), (0 : ZMod 4)) :=
    o.out_edge ((0 : Fin 1), (0 : ZMod 4))
  have key : ∀ x b : Bool, (if (x == !x) != (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == b)
      then (1 : ℤ) else -1) = if b then 1 else -1 := by decide
  unfold PD.sign
  rw [h]
  exact key _ b

/-- Relabelling is symmetric. -/
theorem iso_symm {D D' : PD} (h : D.Iso D') : D'.Iso D := by
  obtain ⟨hl, e, r, he, ho⟩ := h
  refine ⟨hl.symm, e.symm, fun c' => -r (e.symm c'), fun c' i => ?_, fun c' i => ?_⟩
  · have h1 := he (e.symm c') (i + -r (e.symm c'))
    rw [neg_add_cancel_right, Equiv.apply_symm_apply] at h1
    beta_reduce
    rw [h1, Equiv.symm_apply_apply, add_neg_cancel_right]
  · have h1 := ho (e.symm c') (i + -r (e.symm c'))
    rw [neg_add_cancel_right, Equiv.apply_symm_apply] at h1
    exact h1.symm

/-- Relabelling is transitive. -/
theorem iso_trans {D D' D'' : PD} (h : D.Iso D') (h' : D'.Iso D'') : D.Iso D'' := by
  obtain ⟨hl, e, r, he, ho⟩ := h
  obtain ⟨hl', e', r', he', ho'⟩ := h'
  refine ⟨hl.trans hl', e.trans e', fun c => r c + r' (e c), fun c i => ?_, fun c i => ?_⟩
  · have h1 := he' (e c) (i + r c)
    rw [he c i] at h1
    rw [Equiv.trans_apply, ← add_assoc, h1, Equiv.trans_apply, add_assoc]
  · have h1 := ho' (e c) (i + r c)
    rw [ho c i] at h1
    rw [Equiv.trans_apply, ← add_assoc, h1]

/-- Relabelled codes have the same number of components. -/
theorem numComponents_eq_of_iso {D D' : PD} (h : D.Iso D') :
    D.numComponentsB = D'.numComponentsB := by
  obtain ⟨hl, e, r, he, -⟩ := h
  obtain ⟨f, hf⟩ := exists_dartEquiv e r
  unfold PD.numComponentsB
  rw [hl]
  congr 2
  refine numCycles_eq_of_semiconj f _ _ fun d => ?_
  change D'.opp (D'.edge (f d)) = f (D.opp (D.edge d))
  rw [hf, he, hf]
  exact Prod.ext rfl (add_right_comm _ _ _)

/-- Relabelled codes have the same number of faces. -/
theorem numFaces_eq_of_iso {D D' : PD} (h : D.Iso D') : D.numFaces = D'.numFaces := by
  obtain ⟨-, e, r, he, -⟩ := h
  obtain ⟨f, hf⟩ := exists_dartEquiv e r
  unfold PD.numFaces
  refine numCycles_eq_of_semiconj f _ _ fun d => ?_
  change D'.rot (D'.edge (f d)) = f (D.rot (D.edge d))
  rw [hf, he, hf]
  exact Prod.ext rfl (add_right_comm _ _ _)

/-- Relabelled codes have the same number of connected pieces. -/
theorem numPieces_eq_of_iso {D D' : PD} (h : D.Iso D') : D.numPieces = D'.numPieces := by
  have hn := numCrossings_eq_of_iso h
  obtain ⟨-, e, r, he, -⟩ := h
  have hstep : ∀ c : D.Crossing, (Finset.univ.image fun i => (D'.edge (e c, i)).1) =
      (Finset.univ.image fun i => (D.edge (c, i)).1).image e := by
    intro c
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨i - r c, ?_⟩
      have h1 := he c (i - r c)
      rw [sub_add_cancel] at h1
      rw [h1]
    · rintro ⟨i, rfl⟩
      exact ⟨i + r c, by rw [he c i]⟩
  have hball : ∀ (k : ℕ) (c : D.Crossing), D'.ball (e c) k = (D.ball c k).image e := by
    intro k
    induction k with
    | zero => intro c; simp [PD.ball]
    | succ k ih =>
      intro c
      simp only [PD.ball, ih, Finset.image_union, Finset.image_biUnion, Finset.biUnion_image,
        hstep]
  unfold PD.numPieces
  have h1 : (Finset.univ.image fun c' => D'.ball c' D'.numCrossings) =
      (Finset.univ.image fun c => D.ball c D.numCrossings).image (Finset.image e) := by
    ext B
    simp only [Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and]
    constructor
    · rintro ⟨c', rfl⟩
      refine ⟨e.symm c', ?_⟩
      rw [← hball, hn, Equiv.apply_symm_apply]
    · rintro ⟨c, rfl⟩
      refine ⟨e c, ?_⟩
      rw [hball, hn]
  rw [h1, Finset.card_image_of_injective _ (Finset.image_injective e.injective)]

/-- Planarity does not depend on the names of the crossings and of the darts. -/
theorem isPlanar_iff_of_iso {D D' : PD} (h : D.Iso D') : D.IsPlanar ↔ D'.IsPlanar := by
  unfold PD.IsPlanar
  rw [numFaces_eq_of_iso h, numCrossings_eq_of_iso h, numPieces_eq_of_iso h]

/-- A relabelling carries the smoothings of a state to the smoothings of the state with the
crossings renamed: both states have the same number of circles. -/
theorem numCircles_eq_of_iso {D D' : PD} (h : D.Iso D') :
    ∃ e : Fin D.numCrossings ≃ Fin D'.numCrossings, ∀ s : Fin D'.numCrossings → Bool,
      D.numCircles (fun c => s (e c)) = D'.numCircles s := by
  obtain ⟨hl, e, r, he, ho⟩ := h
  obtain ⟨f, hf⟩ := exists_dartEquiv e r
  refine ⟨e, fun s => ?_⟩
  have hsm : ∀ d : D.Dart, D'.smooth s (f d) = f (D.smooth (fun c => s (e c)) d) := by
    rintro ⟨c, i⟩
    have ho' : D'.isOver (f (c, i)) = D.isOver (c, i) := by rw [hf]; exact ho c i
    by_cases hc : D.isOver (c, i) = s (e c)
    · have h1 : D.smooth (fun c => s (e c)) (c, i) = (c, i + 1) := if_pos hc
      have h2 : D'.smooth s (f (c, i)) = ((f (c, i)).1, (f (c, i)).2 + 1) :=
        if_pos (by rw [ho', hc, hf])
      rw [h1, h2, hf, hf]
      exact Prod.ext rfl (add_right_comm _ _ _)
    · have h1 : D.smooth (fun c => s (e c)) (c, i) = (c, i - 1) := if_neg hc
      have h2 : D'.smooth s (f (c, i)) = ((f (c, i)).1, (f (c, i)).2 - 1) :=
        if_neg (by rw [ho', hf]; exact hc)
      rw [h1, h2, hf, hf]
      exact Prod.ext rfl (by ring)
  unfold PD.numCircles
  rw [hl]
  congr 2
  refine numCycles_eq_of_semiconj f _ _ fun d => ?_
  change D'.smooth s (D'.edge (f d)) = f (D.smooth (fun c => s (e c)) (D.edge d))
  rw [← hsm, hf, he, hf]

/-- A relabelling carries every orientation to an orientation with the same sign at each
crossing. -/
theorem sign_eq_of_iso {D D' : PD} (h : D.Iso D') :
    ∃ e : Fin D.numCrossings ≃ Fin D'.numCrossings, ∀ o : D.Orientation,
      ∃ o' : D'.Orientation, ∀ c, D'.sign o' (e c) = D.sign o c := by
  obtain ⟨hl, e, r, he, ho⟩ := h
  obtain ⟨f, hf⟩ := exists_dartEquiv e r
  refine ⟨e, fun o => ?_⟩
  have hfe : ∀ d', D'.edge d' = f (D.edge (f.symm d')) := by
    intro d'
    obtain ⟨d, rfl⟩ := f.surjective d'
    rw [Equiv.symm_apply_apply, hf, he, hf]
  have hfo : ∀ d', D'.opp d' = f (D.opp (f.symm d')) := by
    intro d'
    obtain ⟨d, rfl⟩ := f.surjective d'
    rw [Equiv.symm_apply_apply, hf, hf]
    exact Prod.ext rfl (add_right_comm _ _ _)
  refine ⟨⟨fun d' => o.out (f.symm d'), fun d' => ?_, fun d' => ?_,
    fun l => o.loopDir (Fin.cast hl.symm l)⟩, fun c => ?_⟩
  · rw [hfe, Equiv.symm_apply_apply, o.out_edge]
  · rw [hfo, Equiv.symm_apply_apply, o.out_opp]
  · have hout : ∀ j : ZMod 4, o.out (f.symm (e c, j)) = o.out (c, j - r c) := by
      intro j
      have h1 : f (c, j - r c) = (e c, j) := by rw [hf, sub_add_cancel]
      rw [← h1, Equiv.symm_apply_apply]
    have key : ∀ (g : ZMod 4 → Bool) (u u' : ZMod 4 → Bool) (t : ZMod 4),
        (∀ j, g (j + 2) = !g j) → (∀ j, u (j + 1) = !u j) → (∀ j, u' (j + t) = u j) →
        (if (g (0 - t) == g (1 - t)) != u' 1 then (1 : ℤ) else -1) =
          if (g 0 == g 1) != u 1 then 1 else -1 := by decide
    show (if (o.out (f.symm (e c, 0)) == o.out (f.symm (e c, 1))) != D'.isOver (e c, 1)
      then (1 : ℤ) else -1) = if (o.out (c, 0) == o.out (c, 1)) != D.isOver (c, 1) then 1 else -1
    rw [hout, hout]
    exact key (fun j => o.out (c, j)) (fun j => D.isOver (c, j)) (fun j => D'.isOver (e c, j))
      (r c) (fun j => o.out_opp (c, j)) (D.isOver_rot c) (ho c)

/-- Relabelled codes have the same writhes. -/
theorem writhe_eq_of_iso {D D' : PD} (h : D.Iso D') (o : D.Orientation) :
    ∃ o' : D'.Orientation, D'.writhe o' = D.writhe o := by
  obtain ⟨e, he⟩ := sign_eq_of_iso h
  obtain ⟨o', ho'⟩ := he o
  refine ⟨o', ?_⟩
  unfold PD.writhe
  rw [← Equiv.sum_comp e]
  exact Finset.sum_congr rfl fun c _ => ho' c

end BasicTest

end Diagram
