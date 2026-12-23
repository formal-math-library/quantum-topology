/-
Tests for the components of a link diagram.
-/
import Canon.Diagram.Basic.Sanity
import Canon.Diagram.Component
import Canon.Diagram.Resolve
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Diagram.Checkerboard
import Canon.Lemmas.Diagram.ConnectSum
import Canon.Lemmas.Diagram.PresentsComponents

namespace Diagram

namespace PD

namespace ComponentSanity

open Example

open scoped Manifold

/-- The standard diagram of the Hopf link has two components. -/
theorem card_component_hopf : Fintype.card hopf.Component = 2 := by decide

/-- The standard diagrams of the trefoils, the figure-eight knot and `8_19` have one component. -/
theorem card_component_knots :
    Fintype.card trefoilLeft.Component = 1 ∧ Fintype.card trefoilRight.Component = 1 ∧
      Fintype.card figureEight.Component = 1 ∧ Fintype.card knot819.Component = 1 := by
  decide

/-- The diagrams of the unknot with one or two crossings have one component. -/
theorem card_component_unknots :
    Fintype.card kink.Component = 1 ∧ Fintype.card kinkNeg.Component = 1 ∧
      Fintype.card twoCrossingUnknot.Component = 1 := by
  decide

/-- The empty diagram has no component. -/
theorem card_component_empty : Fintype.card empty.Component = 0 := by decide

/-- The crossingless diagram of the unlink with `k` components has `k` components. -/
theorem card_component_unlink (k : ℕ) : Fintype.card (unlink k).Component = k := by
  have h : IsEmpty (Quotient (unlink k).componentSetoid) :=
    ⟨fun q => Quotient.inductionOn q fun d => d.1.elim0⟩
  change Fintype.card (Quotient (unlink k).componentSetoid ⊕ Fin (unlink k).loops) = k
  rw [Fintype.card_sum, Fintype.card_eq_zero, zero_add, Fintype.card_fin]
  rfl

/-- The standard code of the Hopf link and that of the Borromean rings, the closure of the braid
`(σ₁ σ₂⁻¹)³`, have two and three components. -/
theorem card_component_hopf_borromean :
    Fintype.card hopf.Component = 2 ∧ Fintype.card BasicTest.borromean.Component = 3 := by
  decide

/-- The standard diagram of the Whitehead link has two components. -/
theorem card_component_whitehead : Fintype.card whitehead.Component = 2 := by decide

/-- The granny knot and the square knot, the connected sums of two trefoils of the same and of
opposite handedness, have one component. -/
theorem card_component_granny_square :
    Fintype.card
        (trefoilLeft.connectSum ((0 : Fin 3), (0 : ZMod 4)) trefoilLeft
          ((0 : Fin 3), (0 : ZMod 4))).Component = 1 ∧
      Fintype.card
        (trefoilLeft.connectSum ((0 : Fin 3), (0 : ZMod 4)) trefoilRight
          ((0 : Fin 3), (0 : ZMod 4))).Component = 1 := by
  decide

/-- The components of a diagram are the components of the link, not the connected pieces of the
picture: the standard Hopf diagram is connected and has two components. -/
theorem card_component_hopf_ne_numPieces :
    hopf.numPieces = 1 ∧ Fintype.card hopf.Component = 2 := by
  decide

/-- Smoothing one crossing of the standard diagram of the figure-eight knot along the direction
of the knot splits it into two components, whichever crossing is chosen; the other smoothing of
the crossing leaves one component. -/
theorem card_component_resolve_figureEight (c : Fin 4) :
    Fintype.card
        (figureEight.resolve c (figureEight.orientedState figureEightOrientation c)).Component =
        2 ∧
      Fintype.card
        (figureEight.resolve c (!figureEight.orientedState figureEightOrientation c)).Component =
        1 := by
  revert c; decide

/-- Smoothing one crossing of the standard Hopf diagram along the directions of its components
joins the two components into one. -/
theorem card_component_resolve_hopf (c : Fin 2) :
    Fintype.card (hopf.resolve c (hopf.orientedState hopfOrientation c)).Component = 1 := by
  revert c; decide

/-- In the standard diagram of the Hopf link the two ends of an arc lie on the same component,
while the two strands at a crossing lie on different ones. -/
theorem componentOf_hopf :
    hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)) = hopf.componentOf ((1 : Fin 2), (3 : ZMod 4)) ∧
      hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)) ≠
        hopf.componentOf ((0 : Fin 2), (1 : ZMod 4)) := by
  decide

/-- The two ends of an arc lie on one component. -/
theorem componentOf_edge (D : PD) (d : D.Dart) : D.componentOf (D.edge d) = D.componentOf d :=
  congrArg Sum.inl
    (Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl))))

/-- A dart and the opposite dart at its crossing lie on one component. -/
theorem componentOf_opp (D : PD) (d : D.Dart) : D.componentOf (D.opp d) = D.componentOf d :=
  congrArg Sum.inl
    (Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr rfl))))

/-- Components are the finest classes closed under passing along arcs and across crossings:
whatever is constant along every arc and across every crossing is constant on each component. -/
theorem eq_of_componentOf_eq (D : PD) {β : Type} (f : D.Dart → β)
    (hedge : ∀ d, f (D.edge d) = f d) (hopp : ∀ d, f (D.opp d) = f d) {d d' : D.Dart}
    (h : D.componentOf d = D.componentOf d') : f d = f d' := by
  have h' : Relation.EqvGen (fun d d' => d' = D.edge d ∨ d' = D.opp d) d d' :=
    Quotient.exact (Sum.inl_injective h)
  clear h
  induction h' with
  | rel x y hxy =>
    rcases hxy with rfl | rfl
    · exact (hedge x).symm
    · exact (hopp x).symm
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

/-- Two darts lie on one component exactly when the walk from the first dart along its arc and
across the next crossing, repeated, reaches the second dart or the other end of its arc. -/
theorem componentOf_eq_iff (D : PD) (d d' : D.Dart) :
    D.componentOf d = D.componentOf d' ↔
      (D.oppPerm * D.edgePerm).SameCycle d d' ∨
        (D.oppPerm * D.edgePerm).SameCycle d (D.edge d') := by
  rw [show D.componentOf d = D.componentOf d' ↔ D.componentSetoid.r d d' from
    ⟨fun h => Quotient.exact (Sum.inl_injective h), fun h => congrArg Sum.inl (Quotient.sound h)⟩]
  exact (InvolutionPair.circleRel_iff_eqvGen (e := D.edgePerm) (a := D.oppPerm) D.edge_edge
    D.opp_opp d d').symm

/-- Every component passes through a crossing or is one of the simple closed curves without
crossings. -/
theorem component_cases (D : PD) (a : D.Component) :
    (∃ d, a = D.componentOf d) ∨ ∃ k, a = D.loopComponent k := by
  rcases a with q | k
  · exact Quotient.inductionOn q fun d => Or.inl ⟨d, rfl⟩
  · exact Or.inr ⟨k, rfl⟩

/-- A component through a crossing is not one of the curves without crossings. -/
theorem componentOf_ne_loopComponent (D : PD) (d : D.Dart) (k : Fin D.loops) :
    D.componentOf d ≠ D.loopComponent k :=
  Sum.inl_ne_inr

/-- Different curves without crossings are different components. -/
theorem loopComponent_injective (D : PD) : Function.Injective D.loopComponent :=
  Sum.inr_injective

/-- The type of components has as many elements as the core's count of the components. -/
theorem card_component (D : PD) : Fintype.card D.Component = D.numComponentsB := by
  change Fintype.card (Quotient D.componentSetoid ⊕ Fin D.loops) = D.numComponentsB
  rw [Fintype.card_sum, Fintype.card_fin, D.numComponents_eq, ← Nat.card_eq_fintype_card]
  rfl

/-- Every connected piece of a diagram and every loop carries a component of the link: the
connected components of the diagram as a graph, which the crossing measure counts, are at most as
many as the components of the link. -/
theorem numPieces_add_loops_le_card_component (D : PD) :
    D.numPieces + D.loops ≤ Fintype.card D.Component := by
  rw [card_component]
  exact BasicTest.numPieces_add_loops_le D

/-- A knot diagram, a diagram with one component, is connected as a graph: it is a single loop, or
it has crossings, one connected piece and no loop.  So on knot diagrams the number of crossings
plus the number of connected components of the diagram minus one is the number of crossings. -/
theorem numPieces_add_loops_eq_one_of_card_component_eq_one (D : PD)
    (h : Fintype.card D.Component = 1) : D.numPieces + D.loops = 1 := by
  have hle := numPieces_add_loops_le_card_component D
  rcases Nat.eq_zero_or_pos D.numCrossings with h0 | h0
  · have hempty : IsEmpty (Quotient D.componentSetoid) :=
      ⟨fun q => Quotient.inductionOn q fun d => (h0 ▸ d.1 : Fin 0).elim0⟩
    have hcard : Fintype.card (Quotient D.componentSetoid ⊕ Fin D.loops) = 1 := h
    rw [Fintype.card_sum, Fintype.card_eq_zero, zero_add, Fintype.card_fin] at hcard
    have hp := BasicTest.numPieces_le D
    omega
  · have hp := BasicTest.numPieces_pos D h0
    omega

/-- Changing a crossing does not change the number of components. -/
theorem card_component_crossingChange (D : PD) (c : D.Crossing) :
    Fintype.card (D.crossingChange c).Component = Fintype.card D.Component := by
  rw [card_component, card_component]
  rfl

/-- The mirror image has as many components as the diagram. -/
theorem card_component_mirror (D : PD) :
    Fintype.card D.mirror.Component = Fintype.card D.Component := by
  rw [card_component, card_component]
  rfl

/-- Relabelling a diagram does not change the number of its components. -/
theorem card_component_of_iso {D D' : PD} (h : D.Iso D') :
    Fintype.card D.Component = Fintype.card D'.Component := by
  rw [card_component, card_component]
  exact h.numComponents_eq

/-- Each component can be directed in two ways, independently of the others. -/
theorem card_orientation_eq (D : PD) : Nat.card D.Orientation = 2 ^ Fintype.card D.Component := by
  rw [card_component]
  exact D.card_orientation

/-- In a code of a plane diagram two darts lie on one component of the code exactly when they sit
on one component of the plane curve. -/
theorem componentOf_eq_iff_of_isMarking {k : ℕ} {P : PD} {o : P.Orientation}
    {D : PlaneDiagram k} {comp : P.Dart → Fin k} {par : P.Dart → ℝ}
    (h : P.IsMarking o D comp par) (d d' : P.Dart) :
    P.componentOf d = P.componentOf d' ↔ comp d = comp d' :=
  ⟨fun hc => h.comp_eq_of_rel (Quotient.exact (Sum.inl_injective hc)),
    fun hc => congrArg Sum.inl (Quotient.sound (h.rel_of_comp_eq hc))⟩

/-- A code that is a diagram of a link with `k` components in space has exactly `k`
components. -/
theorem card_component_of_isDiagramOf {k : ℕ} {P : PD} {o : P.Orientation}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (h : P.IsDiagramOf o L) : Fintype.card P.Component = k := by
  rw [card_component]
  exact h.numComponents_eq

end ComponentSanity

end PD

end Diagram
