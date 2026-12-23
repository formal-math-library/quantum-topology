/-
Tests for blackboard cables of combinatorial link diagrams.
-/
import Canon.Diagram.Cable
import Canon.Diagram.Adequate
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Diagram.Component
import Canon.Lemmas.Diagram.Adequate
import Canon.Lemmas.Diagram.CableCircles
import Canon.Lemmas.Diagram.CableCirclesB
import Canon.Lemmas.LinkPoly.CableMirror
import Canon.Lemmas.LinkPoly.ChebyshevTop

/-!
# Tests for blackboard cables

Values of `Diagram.PD.cable` on the standard diagrams, on a diagram of the Hopf link with a curl,
where a component is removed from between crossings that stay, and its general properties: the
number of crossings of a cable with equal multiplicities, the cable with multiplicities one and
zero, cables of diagrams without crossings, and the arcs of the cable read on the triples that
name its crossings.  The cables with two copies of the Hopf link and of the trefoil and with
three copies of the unknot with one crossing are computed: components, planarity, the circles of
the all-`A` and all-`B` states, adequacy.
-/

namespace Diagram

namespace PD

namespace CableSanity

open Example

/-! ### Multiplicities and one more diagram -/

/-- A multiplicity of the components of a diagram that takes two values: `p` on the components
through the darts marked by `χ`, which has to be constant along the arcs and across the
crossings, `q` on the other components with crossings, and `l` on the components without
crossings. -/
def dartMult (D : PD) (χ : D.Dart → Bool) (hχ : ∀ d, χ (D.edge d) = χ d ∧ χ (D.opp d) = χ d)
    (p q l : ℕ) : D.Component → ℕ :=
  Sum.elim
    (Quotient.lift (fun d => if χ d then p else q) fun a b h => by
      induction h with
      | rel x y h =>
        rcases h with rfl | rfl
        · rw [(hχ x).1]
        · rw [(hχ x).2]
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2)
    fun _ => l

/-- The multiplicities `p` and `q` of the two components of the standard diagram of the Hopf
link. -/
def hopfMult (p q : ℕ) : hopf.Component → ℕ :=
  dartMult hopf (fun d => (d.1.val + d.2.val) % 2 == 0) (by decide) p q 0

/-- The arcs of a diagram of the Hopf link with three crossings: the standard diagram with a
curl added on one component. -/
def kinkedHopfEdge : Fin 3 × ZMod 4 → Fin 3 × ZMod 4
  | (0, 0) => (2, 2)
  | (0, 1) => (1, 2)
  | (0, 2) => (1, 1)
  | (0, 3) => (1, 0)
  | (1, 0) => (0, 3)
  | (1, 1) => (0, 2)
  | (1, 2) => (0, 1)
  | (1, 3) => (2, 3)
  | (2, 0) => (2, 1)
  | (2, 1) => (2, 0)
  | (2, 2) => (0, 0)
  | (2, 3) => (1, 3)

instance : Fact (Diagram.IsPlanarPairing kinkedHopfEdge) := ⟨by decide⟩

/-- A diagram of the Hopf link with three crossings: the crossing `2` is a curl on one
component, and the crossings `0` and `1` are the crossings of the two components. -/
def kinkedHopf : PD :=
  ⟨3, kinkedHopfEdge, by decide, by decide, overOfOdd fun _ => true, overOfOdd_rot _, 0⟩

/-- The multiplicity `p` of the component of `kinkedHopf` with the curl and `q` of the other
component. -/
def kinkedHopfMult (p q : ℕ) : kinkedHopf.Component → ℕ :=
  dartMult kinkedHopf (fun d => d.1.val == 2 || (d.1.val + d.2.val) % 2 == 0) (by decide)
    p q 0

/-- The diagram `kinkedHopf` is a planar diagram of a link with two components. -/
theorem kinkedHopf_isPlanar : kinkedHopf.IsPlanar ∧ kinkedHopf.numComponentsB = 2 := by
  decide +kernel

/-- The two multiplicities of `hopfMult` sit on the two components of the Hopf link: at each
crossing one strand has the first multiplicity and the other strand the second. -/
theorem strandMult_hopfMult (c : hopf.Crossing) :
    (hopf.strandMult (hopfMult 5 7) (c, 0) = 5 ∧ hopf.strandMult (hopfMult 5 7) (c, 1) = 7) ∨
    (hopf.strandMult (hopfMult 5 7) (c, 0) = 7 ∧ hopf.strandMult (hopfMult 5 7) (c, 1) = 5) := by
  revert c
  decide +kernel

/-- The first multiplicity of `kinkedHopfMult` sits on the component with the curl, the second
on the other component, which passes through the crossings `0` and `1` only. -/
theorem strandMult_kinkedHopfMult :
    kinkedHopf.strandMult (kinkedHopfMult 5 7) ((2 : Fin 3), 0) = 5 ∧
    kinkedHopf.strandMult (kinkedHopfMult 5 7) ((2 : Fin 3), 1) = 5 ∧
    ∀ c : Fin 3, c ≠ 2 →
      kinkedHopf.strandMult (kinkedHopfMult 5 7) (c, 0) +
        kinkedHopf.strandMult (kinkedHopfMult 5 7) (c, 1) = 12 := by
  decide +kernel

/-! ### The cables of a curl -/

/-- The cable with two copies of the diagram of the unknot with one crossing has four crossings,
the cable with three copies has nine. -/
theorem numCrossings_cable_kink :
    (kink.cable fun _ => 2).numCrossings = 4 ∧ (kink.cable fun _ => 3).numCrossings = 9 := by
  decide +kernel

/-- The cable with two copies of the diagram of the unknot with one crossing is a planar diagram
of a link with two components. -/
theorem numComponents_cable_kink :
    (kink.cable fun _ => 2).numComponentsB = 2 ∧ (kink.cable fun _ => 2).loops = 0 := by
  decide +kernel

/-- The cable with two copies of a planar diagram is planar, on the diagram with one crossing. -/
theorem isPlanar_cable_kink : (kink.cable fun _ => 2).IsPlanar := by decide +kernel

/-- The all-`A` state of the diagram of the unknot with one positive crossing has two circles and
its all-`B` state one; in the cable with two copies these numbers are doubled. -/
theorem numCircles_cable_kink :
    kink.numCircles (fun _ => false) = 2 ∧ kink.numCircles (fun _ => true) = 1 ∧
    (kink.cable fun _ => 2).numCircles (fun _ => false) = 4 ∧
    (kink.cable fun _ => 2).numCircles (fun _ => true) = 2 := by
  decide +kernel

/-- Every crossing of a cable of the diagram with one positive crossing is of the kind of that
crossing, and likewise for the diagram with one negative crossing. -/
theorem oddOver_cable_kink :
    (∀ c, (kink.cable fun _ => 2).oddOver c = true) ∧
    ∀ c, (kinkNeg.cable fun _ => 2).oddOver c = false := by
  decide +kernel

/-- The diagrams with one positive and with one negative crossing are mirror images of each
other, and so are their cables: every dart of one is over where the dart of the other is
under. -/
theorem isOver_cable_kinkNeg (d : (kinkNeg.cable fun _ => 2).Dart) :
    (kinkNeg.cable fun _ => 2).isOver d = !(kink.cable fun _ => 2).isOver d := by
  revert d
  decide +kernel

/-- The orientation of the cable with two copies of the diagram with one positive crossing in
which both copies run in the direction of the diagram. -/
def kinkCableOrientation : (kink.cable fun _ => 2).Orientation :=
  ⟨fun d => kinkOrientation.out ((kink.cableTriple (fun _ => 2) d.1).1, d.2), by decide, by decide,
    fun i => i.elim0⟩

/-- The parallel copies of the blackboard cable are linked as the writhe prescribes: the cable
with two copies of the diagram with one positive crossing has four positive crossings, one on
each copy and two between the copies, so that the two copies have linking number `1`.  The two
parallel copies of the zero framing would have linking number `0`. -/
theorem writhe_cable_kink :
    kink.writhe kinkOrientation = 1 ∧
    (kink.cable fun _ => 2).writhe kinkCableOrientation = 4 := by
  decide +kernel

/-! ### Three copies, and the cables of the Hopf link and of the trefoil -/

/-- The cable with three copies of the diagram of the unknot with one positive crossing is a
planar diagram of a link with three components; its all-`A` state has three times the two circles
of the all-`A` state of the diagram, and its all-`B` state three times the one circle. -/
theorem cable_kink_three :
    (kink.cable fun _ => 3).IsPlanar ∧ (kink.cable fun _ => 3).numComponentsB = 3 ∧
      (kink.cable fun _ => 3).numCircles (fun _ => false) = 6 ∧
      (kink.cable fun _ => 3).numCircles (fun _ => true) = 3 :=
  ⟨isPlanar _, (kink.numComponents_cable_const 3).trans (by decide),
    (kink.numCircles_cable_const 3).trans (by decide),
    (kink.numCircles_cable_const_true 3).trans (by decide)⟩

/-- The cable with two copies of both components of the standard diagram of the Hopf link is a
planar diagram with eight crossings of a link with four components, and its all-`A` and all-`B`
states have twice as many circles as those of the diagram. -/
theorem cable_hopf_two_two :
    (hopf.cable fun _ => 2).numCrossings = 8 ∧ (hopf.cable fun _ => 2).numComponentsB = 4 ∧
      (hopf.cable fun _ => 2).IsPlanar ∧
      (hopf.cable fun _ => 2).numCircles (fun _ => false) =
        2 * hopf.numCircles (fun _ => false) ∧
      (hopf.cable fun _ => 2).numCircles (fun _ => true) = 2 * hopf.numCircles (fun _ => true) :=
  ⟨(hopf.numCrossings_cable_const 2).trans (by decide),
    (hopf.numComponents_cable_const 2).trans (by decide), isPlanar _,
    hopf.numCircles_cable_const 2, hopf.numCircles_cable_const_true 2⟩

/-- The cable with two copies of the standard diagram of the trefoil has four crossings for each
of the three crossings of the diagram and two components, and its all-`A` and all-`B` states
have twice as many circles as those of the diagram. -/
theorem cable_trefoil :
    (trefoilLeft.cable fun _ => 2).numCrossings = 12 ∧
      (trefoilLeft.cable fun _ => 2).numComponentsB = 2 ∧
      (trefoilLeft.cable fun _ => 2).numCircles (fun _ => false) =
        2 * trefoilLeft.numCircles (fun _ => false) ∧
      (trefoilLeft.cable fun _ => 2).numCircles (fun _ => true) =
        2 * trefoilLeft.numCircles (fun _ => true) :=
  ⟨(trefoilLeft.numCrossings_cable_const 2).trans (by decide),
    (trefoilLeft.numComponents_cable_const 2).trans (by decide),
    trefoilLeft.numCircles_cable_const 2, trefoilLeft.numCircles_cable_const_true 2⟩

/-- Cables of adequate diagrams are adequate, on the standard diagram of the trefoil, which is
`A`-adequate and `B`-adequate, and on the diagram with one positive crossing, which is
`A`-adequate and not `B`-adequate, as is its cable. -/
theorem isAdequate_cable_trefoil :
    trefoilLeft.IsAAdequate ∧ trefoilLeft.IsBAdequate ∧
      (trefoilLeft.cable fun _ => 2).IsAAdequate ∧ (trefoilLeft.cable fun _ => 2).IsBAdequate ∧
      kink.IsAAdequate ∧ ¬ kink.IsBAdequate ∧
      (kink.cable fun _ => 2).IsAAdequate ∧ ¬ (kink.cable fun _ => 2).IsBAdequate := by
  decide +kernel

/-! ### Multiplicities that differ -/

/-- Two copies of one component of the Hopf link and none of the other: two circles without
crossings. -/
theorem cable_hopf_two_zero :
    (hopf.cable (hopfMult 2 0)).numCrossings = 0 ∧ (hopf.cable (hopfMult 2 0)).loops = 2 ∧
    (hopf.cable (hopfMult 0 3)).numCrossings = 0 ∧ (hopf.cable (hopfMult 0 3)).loops = 3 := by
  decide +kernel

/-- Two copies of one component of the Hopf link and one of the other: a planar diagram with
four crossings of a link of three components.  Its all-`A` state and its all-`B` state have
three circles: at each of the two grids one strand of the doubled component runs through, and
the other two strands are joined as at the crossing of the diagram. -/
theorem cable_hopf_two_one :
    (hopf.cable (hopfMult 2 1)).numCrossings = 4 ∧ (hopf.cable (hopfMult 2 1)).loops = 0 ∧
    (hopf.cable (hopfMult 2 1)).numComponentsB = 3 ∧ (hopf.cable (hopfMult 2 1)).IsPlanar ∧
    (hopf.cable (hopfMult 2 1)).numCircles (fun _ => false) = 3 ∧
    (hopf.cable (hopfMult 2 1)).numCircles (fun _ => true) = 3 := by
  decide +kernel

/-- One copy of the first component of the Hopf link and two of the second: again a planar
diagram with four crossings of a link of three components, with three circles in its all-`A`
state and in its all-`B` state. -/
theorem cable_hopf_one_two :
    (hopf.cable (hopfMult 1 2)).numCrossings = 4 ∧ (hopf.cable (hopfMult 1 2)).loops = 0 ∧
    (hopf.cable (hopfMult 1 2)).numComponentsB = 3 ∧ (hopf.cable (hopfMult 1 2)).IsPlanar ∧
    (hopf.cable (hopfMult 1 2)).numCircles (fun _ => false) = 3 ∧
    (hopf.cable (hopfMult 1 2)).numCircles (fun _ => true) = 3 := by
  decide +kernel

/-- Three copies of one component of the Hopf link and one of the other: a planar diagram with
six crossings of a link of four components. -/
theorem cable_hopf_three_one :
    (hopf.cable (hopfMult 3 1)).numCrossings = 6 ∧ (hopf.cable (hopfMult 3 1)).loops = 0 ∧
    (hopf.cable (hopfMult 3 1)).numComponentsB = 4 ∧ (hopf.cable (hopfMult 3 1)).IsPlanar := by
  decide +kernel

/-- One copy of each component of the Hopf link: two crossings and two components. -/
theorem cable_hopf_one_one :
    (hopf.cable (hopfMult 1 1)).numCrossings = 2 ∧ (hopf.cable (hopfMult 1 1)).loops = 0 ∧
    (hopf.cable (hopfMult 1 1)).numComponentsB = 2 := by
  decide +kernel

/-- Removing the component without the curl from `kinkedHopf` leaves the diagram of the unknot
with one crossing: the strands of the other component run across the two removed crossings. -/
theorem cable_kinkedHopf_one_zero :
    (kinkedHopf.cable (kinkedHopfMult 1 0)).numCrossings = 1 ∧
    (kinkedHopf.cable (kinkedHopfMult 1 0)).loops = 0 ∧
    (kinkedHopf.cable (kinkedHopfMult 1 0)).numComponentsB = 1 ∧
    (kinkedHopf.cable (kinkedHopfMult 1 0)).IsPlanar ∧
    (kinkedHopf.cable (kinkedHopfMult 1 0)).numCircles (fun _ => false) = 2 ∧
    (kinkedHopf.cable (kinkedHopfMult 1 0)).numCircles (fun _ => true) = 1 := by
  decide +kernel

/-- Two copies of the component of `kinkedHopf` with the curl and none of the other: as the
cable with two copies of the diagram with one crossing, a planar diagram with four crossings of
a link of two components, with four circles in its all-`A` state and two in its all-`B` state.
Here the two parallel arcs run across the two removed crossings. -/
theorem cable_kinkedHopf_two_zero :
    (kinkedHopf.cable (kinkedHopfMult 2 0)).numCrossings = 4 ∧
    (kinkedHopf.cable (kinkedHopfMult 2 0)).loops = 0 ∧
    (kinkedHopf.cable (kinkedHopfMult 2 0)).numComponentsB = 2 ∧
    (kinkedHopf.cable (kinkedHopfMult 2 0)).IsPlanar ∧
    (kinkedHopf.cable (kinkedHopfMult 2 0)).numCircles (fun _ => false) = 4 ∧
    (kinkedHopf.cable (kinkedHopfMult 2 0)).numCircles (fun _ => true) = 2 := by
  decide +kernel

/-- Removing the component with the curl from `kinkedHopf` leaves a circle without crossings,
and three copies of it are three such circles. -/
theorem cable_kinkedHopf_zero_three :
    (kinkedHopf.cable (kinkedHopfMult 0 3)).numCrossings = 0 ∧
    (kinkedHopf.cable (kinkedHopfMult 0 3)).loops = 3 := by
  decide +kernel

/-- A diagram of three circles without crossings, taken with the multiplicities `1`, `2`
and `3`, gives six circles. -/
theorem cable_unlink :
    ((unlink 3).cable (Sum.elim (fun _ => 0) fun j => j.val + 1)).numCrossings = 0 ∧
    ((unlink 3).cable (Sum.elim (fun _ => 0) fun j => j.val + 1)).loops = 6 := by
  decide +kernel

/-! ### General properties -/

/-- The cable with `k` copies of every component has `k * k` crossings for every crossing of the
diagram. -/
theorem numCrossings_cable_const (D : PD) (k : ℕ) :
    (D.cable fun _ => k).numCrossings = k * k * D.numCrossings := by
  change ∑ _c : D.Crossing, k * k = _
  simp [mul_comm]

/-- The sum over the components of a diagram splits into the sum over the components through
the darts and the sum over the components without crossings. -/
theorem sum_component (D : PD) (F : D.Component → ℕ) :
    ∑ i, F i = ∑ q : Quotient D.componentSetoid, F (Sum.inl q) +
      ∑ j : Fin D.loops, F (D.loopComponent j) :=
  Fintype.sum_sum_type (α₁ := Quotient D.componentSetoid) (α₂ := Fin D.loops) F

/-- The cable with `k ≥ 1` copies of every component has `k` components without crossings for
every such component of the diagram. -/
theorem loops_cable_const (D : PD) {k : ℕ} (hk : 0 < k) :
    (D.cable fun _ => k).loops = k * D.loops := by
  let F : D.Component → ℕ := fun i =>
    if ∀ d : D.Dart, D.componentOf d = i → ¬ D.InCable (fun _ => k) d.1 then k else 0
  have h1 : ∀ d' : D.Dart, F (D.componentOf d') = 0 :=
    fun d' => if_neg fun h => h d' rfl ⟨hk, hk⟩
  have h2 : ∀ j : Fin D.loops, F (D.loopComponent j) = k :=
    fun j => if_pos fun d h => absurd h Sum.inl_ne_inr
  refine (sum_component D F).trans ?_
  have e1 : ∑ q : Quotient D.componentSetoid, F (Sum.inl q) = 0 := by
    refine Finset.sum_eq_zero fun q _ => ?_
    obtain ⟨d', rfl⟩ := Quotient.exists_rep q
    exact h1 d'
  have e2 : ∑ j : Fin D.loops, F (D.loopComponent j) = k * D.loops :=
    (Finset.sum_congr rfl fun j _ => h2 j).trans (by simp [mul_comm])
  rw [e1, e2, zero_add]

/-- The cable with multiplicity zero of every component is the empty diagram: it has no crossing
and no component. -/
theorem cable_zero (D : PD) :
    (D.cable fun _ => 0).numCrossings = 0 ∧ (D.cable fun _ => 0).loops = 0 := by
  refine ⟨?_, ?_⟩
  · rw [numCrossings_cable_const, Nat.zero_mul]
  · change ∑ i : D.Component, (if ∀ d : D.Dart, D.componentOf d = i →
      ¬ D.InCable (fun _ => 0) d.1 then 0 else 0) = 0
    simp

/-- A cable of a diagram without crossings has no crossings, and as many circles as the
multiplicities of the circles of the diagram add up to. -/
theorem cable_unlink_eq (k : ℕ) (m : (unlink k).Component → ℕ) :
    ((unlink k).cable m).numCrossings = 0 ∧
    ((unlink k).cable m).loops = ∑ j : Fin k, m ((unlink k).loopComponent j) := by
  refine ⟨?_, ?_⟩
  · change ∑ c : Fin 0, (unlink k).strandMult m (c, 1) * (unlink k).strandMult m (c, 0) = 0
    exact Finset.sum_of_isEmpty _
  · let F : (unlink k).Component → ℕ := fun i =>
      if ∀ d : (unlink k).Dart, (unlink k).componentOf d = i → ¬ (unlink k).InCable m d.1
      then m i else 0
    refine (sum_component (unlink k) F).trans ?_
    have e1 : ∑ q : Quotient (unlink k).componentSetoid, F (Sum.inl q) = 0 := by
      refine Finset.sum_eq_zero fun q _ => ?_
      obtain ⟨d, rfl⟩ := Quotient.exists_rep q
      exact d.1.elim0
    have e2 : ∑ j : Fin k, F ((unlink k).loopComponent j) =
        ∑ j : Fin k, m ((unlink k).loopComponent j) :=
      Finset.sum_congr rfl fun j _ => if_pos fun d _ => d.1.elim0
    rw [e1, zero_add]
    exact e2

/-! ### The arcs of the cable on the triples -/

/-- A triple that names a crossing of the cable lies over a crossing of the diagram that is kept
in the cable. -/
theorem inCable_of_cableValid {D : PD} {m : D.Component → ℕ} {t : D.Crossing × ℕ × ℕ}
    (h : D.CableValid m t) : D.InCable m t.1 :=
  ⟨by have := h.2; omega, by have := h.1; omega⟩

/-- The crossing at the other end of an arc of the cable, as a triple: the arcs described on
triples always lead to a triple that names a crossing of the cable, so the number given to the
other triples plays no role. -/
theorem cableTriple_edge (D : PD) (m : D.Component → ℕ) (d : (D.cable m).Dart) :
    D.CableValid m (D.cableEdge m (D.cableTriple m d.1, d.2)).1 ∧
      D.cableTriple m ((D.cable m).edge d).1 = (D.cableEdge m (D.cableTriple m d.1, d.2)).1 ∧
      ((D.cable m).edge d).2 = (D.cableEdge m (D.cableTriple m d.1, d.2)).2 := by
  have hv := cableEdge_valid D m (D.cableTriple m d.1, d.2) (cableTriple_valid D m d.1)
  exact ⟨hv, cableTriple_cableLabel D m _ _ hv, rfl⟩

/-- The search for the next crossing kept in the cable, started at any of the four darts of a
crossing under a crossing of the cable, ends at a crossing kept in the cable before its bound is
reached, and the search from there leads back. -/
theorem nextInCable_cableTriple (D : PD) (m : D.Component → ℕ) (q : (D.cable m).Crossing)
    (i : ZMod 4) :
    D.InCable m (D.nextInCable m ((D.cableTriple m q).1, i)).1 ∧
      D.nextInCable m (D.nextInCable m ((D.cableTriple m q).1, i)) = ((D.cableTriple m q).1, i) ∧
      ∃ t, t < 4 * D.numCrossings ∧
        D.nextInCable m ((D.cableTriple m q).1, i) =
          D.edge ((strandStep D)^[t] ((D.cableTriple m q).1, i)) := by
  have hq : D.InCable m (D.cableTriple m q).1 := inCable_of_cableValid (cableTriple_valid D m q)
  obtain ⟨t, ht, -, -, e⟩ := nextInCable_spec D m ((D.cableTriple m q).1, i) hq
  exact ⟨inCable_nextInCable D m _ hq, nextInCable_nextInCable D m _ hq, t, ht, e⟩

/-- A strand that leaves a crossing towards a crossing kept in the cable arrives there. -/
theorem nextInCable_eq_edge (D : PD) (m : D.Component → ℕ) (d : D.Dart)
    (h : D.InCable m (D.edge d).1) : D.nextInCable m d = D.edge d := by
  unfold nextInCable
  rcases 4 * D.numCrossings with _ | f
  · rfl
  · exact if_pos h

/-- The cable with one copy of every component is the diagram again, up to the numbering of the
crossings. -/
theorem cable_one_iso (D : PD) : (D.cable fun _ => 1).Iso D := by
  have hone : ∀ d : D.Dart, D.strandMult (fun _ => 1) d = 1 := fun _ => rfl
  have hpos : ∀ d : D.Dart, 0 < D.strandMult (fun _ => 1) d := fun d => by
    rw [hone]
    exact Nat.one_pos
  have hall : ∀ c, D.InCable (fun _ => 1) c := fun c => ⟨hpos _, hpos _⟩
  -- the copies at a crossing of the cable have the number `0`
  have hzero : ∀ q, D.cableTriple (fun _ => 1) q = ((D.cableTriple (fun _ => 1) q).1, 0, 0) := by
    intro q
    obtain ⟨h1, h2⟩ := cableTriple_valid D (fun _ => 1) q
    rw [hone] at h1 h2
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · change (D.cableTriple (fun _ => 1) q).2.1 = 0
      omega
    · change (D.cableTriple (fun _ => 1) q).2.2 = 0
      omega
  let e : Fin (∑ c : D.Crossing, D.strandMult (fun _ => 1) (c, 1) *
      D.strandMult (fun _ => 1) (c, 0)) ≃ D.Crossing :=
    { toFun := fun q => ((D.cableCode fun _ => 1) q).1
      invFun := fun c => (D.cableCode fun _ => 1).symm ⟨c, ⟨0, hpos _⟩, ⟨0, hpos _⟩⟩
      left_inv := fun q => by
        beta_reduce
        rw [Equiv.symm_apply_eq]
        refine Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext ?_) (Fin.ext ?_)))
        · have h : (((D.cableCode fun _ => 1) q).2.1 : ℕ) < 1 :=
            ((D.cableCode fun _ => 1) q).2.1.isLt
          change 0 = (((D.cableCode fun _ => 1) q).2.1 : ℕ)
          omega
        · have h : (((D.cableCode fun _ => 1) q).2.2 : ℕ) < 1 :=
            ((D.cableCode fun _ => 1) q).2.2.isLt
          change 0 = (((D.cableCode fun _ => 1) q).2.2 : ℕ)
          omega
      right_inv := fun c => by
        beta_reduce
        rw [Equiv.apply_symm_apply] }
  refine ⟨?_, e, fun _ => 0, fun q i => ?_, fun q i => ?_⟩
  · rw [loops_cable_const D Nat.one_pos, one_mul]
  · -- every arc of the cable lies over an arc of the diagram
    have hexit : ∀ (j : ZMod 4) (p : ℕ),
        ((D.cableExit (fun _ => 1) ((D.cableTriple (fun _ => 1) q).1, j) p).1.1,
          (D.cableExit (fun _ => 1) ((D.cableTriple (fun _ => 1) q).1, j) p).2) =
        D.edge ((D.cableTriple (fun _ => 1) q).1, j) := by
      intro j p
      rw [cableExit, cableEntry_fst, cableEntry_snd, nextInCable_eq_edge D _ _ (hall _)]
    have h10 : (1 : ZMod 4) ≠ 0 := by decide
    have h20 : (2 : ZMod 4) ≠ 0 := by decide
    have h21 : (2 : ZMod 4) ≠ 1 := by decide
    have h30 : (3 : ZMod 4) ≠ 0 := by decide
    have h31 : (3 : ZMod 4) ≠ 1 := by decide
    have h32 : (3 : ZMod 4) ≠ 2 := by decide
    have hi : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
    have key : (((D.cableEdge (fun _ => 1) (D.cableTriple (fun _ => 1) q, i)).1).1,
        (D.cableEdge (fun _ => 1) (D.cableTriple (fun _ => 1) q, i)).2) =
        D.edge ((D.cableTriple (fun _ => 1) q).1, i) := by
      rw [hzero q]
      rcases hi i with rfl | rfl | rfl | rfl
      · simp only [cableEdge, if_true, lt_irrefl, if_false]
        exact hexit 0 _
      · simp only [cableEdge, h10, if_false, if_true, hone, zero_add, lt_irrefl]
        exact hexit 1 _
      · simp only [cableEdge, h20, h21, if_false, if_true, hone, zero_add, lt_irrefl]
        exact hexit 2 _
      · simp only [cableEdge, h30, h31, h32, if_false, lt_irrefl]
        exact hexit 3 _
    change D.edge ((D.cableTriple (fun _ => 1) q).1, i + 0) =
      ((D.cableTriple (fun _ => 1) ((D.cable fun _ => 1).edge (q, i)).1).1,
        ((D.cable fun _ => 1).edge (q, i)).2 + 0)
    rw [add_zero, add_zero, (cableTriple_edge D (fun _ => 1) (q, i)).2.1,
      (cableTriple_edge D (fun _ => 1) (q, i)).2.2]
    exact key.symm
  · change D.isOver ((D.cableTriple (fun _ => 1) q).1, i + 0) = _
    rw [add_zero]
    rfl

/-! ### State circles, adequacy and the bracket of cables with equal multiplicities -/

/-- The all-`A` state of the cable with `k` copies of every component has `k` circles for every
circle of the all-`A` state of the diagram, for every diagram and every `k`. -/
theorem numCircles_cable_allA (D : PD) (k : ℕ) :
    (D.cable fun _ => k).numCircles (fun _ => false) = k * D.numCircles fun _ => false :=
  D.numCircles_cable_const k

/-- Every blackboard cable of an `A`-adequate diagram is `A`-adequate and every blackboard cable
of a `B`-adequate diagram is `B`-adequate, for every diagram and every number of copies: at no
crossing of the cable do the two arcs of the smoothing lie on one circle of the state. -/
theorem isAAdequate_cable_const (D : PD) (k : ℕ) :
    (D.IsAAdequate → (D.cable fun _ => k).IsAAdequate) ∧
      (D.IsBAdequate → (D.cable fun _ => k).IsBAdequate) := by
  have hA : ∀ E : PD, E.IsAAdequate → (E.cable fun _ => k).IsAAdequate := fun E h =>
    (isAAdequate_iff_dartCircle_ne _).2
      (E.dartCircle_cable_ne k ((isAAdequate_iff_dartCircle_ne E).1 h))
  refine ⟨hA D, fun h => ?_⟩
  have h1 := hA D.mirror ((isAAdequate_mirror D).2 h)
  have h2 : (D.mirror.cable fun _ => k) = (D.cable fun _ => k).mirror := D.cable_mirror _
  rw [h2] at h1
  exact (isAAdequate_mirror _).1 h1

open LinkPoly in
/-- The highest power of `A` in the Kauffman bracket of a cable of an `A`-adequate diagram.  Let
`D` be `A`-adequate with `c` crossings and `v_A` circles in its all-`A` state.  In the bracket of
the cable with `k` copies of every component the power `A ^ (k² c + 2 k v_A)` has the coefficient
`(-1) ^ (k v_A)`, and no higher power of `A` occurs.  The bracket `LinkPoly.kauffmanBracket`
gives the value `-A² - A⁻²` to a circle without crossings, so in the normalisation in which that
circle has bracket `1` the highest power is `A ^ (k² c + 2 k v_A - 2)`. -/
theorem coeff_kauffmanBracket_cable_top (D : PD) (hD : D.IsAAdequate) (k : ℕ) :
    (kauffmanBracket (D.cable fun _ => k)).coeff
        ((k : ℤ) ^ 2 * D.numCrossings + 2 * k * (D.numCircles fun _ => false : ℕ)) =
      (-1) ^ (k * D.numCircles fun _ => false) ∧
    ∀ j : ℤ, (k : ℤ) ^ 2 * D.numCrossings + 2 * k * (D.numCircles fun _ => false : ℕ) < j →
      (kauffmanBracket (D.cable fun _ => k)).coeff j = 0 := by
  have e : (((D.cable fun _ => k).numCrossings : ℤ) +
      2 * ((D.cable fun _ => k).numCircles (fun _ => false) : ℤ)) =
      (k : ℤ) ^ 2 * D.numCrossings + 2 * k * (D.numCircles fun _ => false : ℕ) := by
    rw [D.numCrossings_cable_const, D.numCircles_cable_const]
    push_cast
    ring
  have hA := D.dartCircle_cable_ne k ((isAAdequate_iff_dartCircle_ne D).1 hD)
  refine ⟨?_, fun j hj => ?_⟩
  · rw [← e, (D.cable fun _ => k).coeff_kauffmanBracket_top hA, D.numCircles_cable_const]
  · have h := StateSum.stateSum_supportedIn (D.cable fun _ => k).lipschitz_numCircles
    rw [← kauffmanBracket_eq_stateSum, stateOf_empty, stateOf_univ, Fintype.card_fin] at h
    exact h.coeff_eq_zero_of_lt (by rw [e]; exact hj)

open LinkPoly Polynomial in
/-- `S_n(D) = D^n + (1 - n) D^(n-2) +` lower cablings of `D`, for a diagram `D` with one
component and `n = k + 2`, under the Kauffman bracket at a unit `A` of a commutative ring.  The
bracket of the combination of cables that the Chebyshev polynomial `S_{k+2}` prescribes is the
bracket of the cable with `k + 2` copies, minus `k + 1` times the bracket of the cable with `k`
copies, plus a combination of the brackets of the cables with fewer than `k` copies. -/
theorem polynomialBracketAt_chebyshevS {R : Type*} [CommRing R] (A : Rˣ) (D : PD)
    (c : D.Component) (hc : ∀ i : D.Component, i = c) (k : ℕ) :
    polynomialBracketAt A D (Chebyshev.S R ((k + 2 : ℕ) : ℤ)) =
      cableBracketAt A D (fun _ => k + 2) - ((k : R) + 1) * cableBracketAt A D (fun _ => k) +
        ∑ j ∈ Finset.range k,
          (Chebyshev.S R ((k + 2 : ℕ) : ℤ)).coeff j * cableBracketAt A D fun _ => j := by
  rw [polynomialBracketAt_eq_sum_support A D c hc,
    Finset.sum_subset (s₂ := Finset.range (k + 3))
      (fun j hj => Finset.mem_range.2 (by
        by_contra h
        refine Polynomial.mem_support_iff.1 hj ?_
        rw [coeff_chebyshevS_eq_intCast, coeff_chebyshevS_eq_zero_of_lt (k + 2) j (by omega),
          Int.cast_zero]))
      (fun j _ hj => by rw [Polynomial.notMem_support_iff.1 hj, zero_mul]),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    coeff_chebyshevS_eq_intCast R _ (k + 2), coeff_chebyshevS_self (k + 2),
    coeff_chebyshevS_eq_intCast R _ (k + 1), coeff_chebyshevS_succ (k + 1),
    coeff_chebyshevS_eq_intCast R _ k, coeff_chebyshevS_add_two k]
  push_cast
  ring

end CableSanity

end PD

end Diagram
