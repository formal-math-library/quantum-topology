import Canon.Knot.Movie
import Canon.Knot.CobordismCylinder
import Canon.Knot.Cobordism.Sanity
import Canon.Diagram.Presents.Sanity
import Canon.Diagram.PlaneMoves.Sanity
import Canon.Lemmas.Checks.Knot.FollowedPoint
import Canon.Lemmas.Knot.Cobordism.Isotopy
import Canon.Lemmas.Knot.Cobordism.Cap
import Canon.Lemmas.Knot.Cobordism.Examples
import Canon.Lemmas.FurtherTheory.SmallIsotopy
import Canon.Lemmas.FurtherTheory.MovieGeneric.Saddle
import Canon.Lemmas.FurtherTheory.MovieEvents
import Canon.Lemmas.Knot.Cobordism.Cup
import Canon.Lemmas.Knot.Cobordism.KinkFamily
import Canon.Lemmas.Knot.Cobordism.KinkRegular
import Canon.Lemmas.Knot.Cobordism.BigonRegular
import Canon.Lemmas.Knot.Cobordism.TriangleRegular
import Canon.Lemmas.Knot.Cobordism.SaddleStep
import Canon.Lemmas.Knot.Cobordism.HandleSteps
import Canon.Lemmas.Knot.Cobordism.SaddleConnected
import Canon.Lemmas.Knot.Cobordism.StepReverse
import Canon.Lemmas.Knot.Cobordism.TranslationTrack
import Canon.Lemmas.Knot.Cobordism.BigonFamily
import Canon.Lemmas.Knot.Cobordism.TriangleFamily
import Canon.Lemmas.Diagram.BlackboardWitness
import Canon.Lemmas.Diagram.DoublePoints
import Canon.Lemmas.Diagram.MarkedArcs
import Canon.Lemmas.Diagram.PlaneCircles
import Canon.Lemmas.Diagram.PlaneLift
import Canon.Lemmas.Diagram.PresentsCurls
import Canon.Lemmas.Diagram.PresentsTriangle
import Canon.Lemmas.Diagram.PlaneTrefoil
import Canon.Lemmas.Diagram.PlaneProjectionEq
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.PlaneReindex
import Canon.Lemmas.Diagram.TriangleCircles
import Canon.Lemmas.Knot.FamilyOnLink
import Canon.Lemmas.Knot.Cobordism.Relabel
import Canon.Lemmas.Knot.Cobordism.Shift
import Canon.Lemmas.Diagram.PlaneTurning
import Canon.Lemmas.Links3.Diagram.MoveDisc

/-!
# Tests for movies of link cobordisms

* Frames exist: every plane diagram with a code is the diagram of a frame, and there is a frame
  with a crossing.  A frame of a code is a frame of the code with any other direction bits on
  its free loops, and the empty code has one frame only.
* The placing in a frame is geometric: opposite darts leave a double point oppositely, the
  quarter turn of the code is counterclockwise, over darts lie higher on the link, and the
  double points are the crossings of the code, each once.  The left-handed trefoil is the link
  of a frame of its code and of none of the right-handed code.
* The product cobordism of the link of a frame is a planar isotopy, and so is the track of a
  vertical translation of the link, which is not a product; so is the product read as a
  cobordism to the frame with the components of its link renumbered in any way, or run from
  other starting points, so that a movie does not see the numbers of the components nor their
  parametrizations.  A planar isotopy keeps the number of components,
  and the closed curves of the free loops when it is a product; an elementary cobordism of a
  step shows the step, and so do its stacks with a planar isotopy before or after it, and every
  cobordism isotopic to one that shows the step.
* The movie with one frame and no step presents the product cobordism of its link, nothing
  between two different frames and only surfaces homeomorphic to the product; the movie with one
  isotopy step whose relations are the identity presents the product cobordism too; a movie
  presents every cobordism isotopic to one that it presents.  The
  frames listed with a movie that presents a cobordism are frames of its codes between the first
  and the last, one for each, in their order; with another number of frames it presents nothing.
* A family of links above a diagram that does not move, such as a constant family or a family
  in which the components slide along themselves, carries every dart to itself and to no other
  dart, and no family carries a dart to the opposite dart at its crossing.
* The strand along a dart runs from its crossing to the crossing at the other end of its arc, on
  the component of the dart; in one frame it meets no free loop, so a step that compares a frame
  with itself relates no free loop to a dart.
* The codes of two frames joined by a Reidemeister step differ by one Reidemeister move, which
  takes place over a disc: elsewhere the surface is a product, and a point of every component
  stands still.
* No cobordism from a frame to itself is a Reidemeister step, a birth, a death or a saddle, and
  a movie whose only step is a birth does not lead from the frame of the empty link to itself.
* A flat disc from the empty link to the round unknot is the elementary cobordism of a birth
  step, and the movie whose only step is that birth presents it; a birth adds a component, a
  death removes one and so neither is a product; the same disc turned upside
  down is the elementary cobordism of a death step; the movie of the two steps, the birth
  followed by the death, presents the sphere made of the two discs stacked.
* The first Reidemeister move is realized: a family of knots in which the round circle gets a
  kink sweeps out the elementary cobordism of a Reidemeister step, from a frame without
  crossings to a frame with one crossing, and the movie of this one step presents it.  The knots
  of the family are in general position except at the time `1/2`; so this surface is the
  elementary cobordism of no isotopy step.  A surface that passes twice through the knot that
  is not in general position is the elementary cobordism of no Reidemeister step.
* The second Reidemeister move is realized: a family of links with two components in which a
  part of one circle is pushed over the other sweeps out the elementary cobordism of a
  Reidemeister step, from a frame without crossings to a frame with two crossings, and the movie
  of this one step presents it; the links are in general position except at one time.
* The third Reidemeister move is realized: a family of links with three components in which a
  strand is moved across the crossing of two circles sweeps out the elementary cobordism of a
  Reidemeister step, and the movie of this one step presents it; the links are in general
  position except at one time.
* A saddle is realized: the surface `x₂ = 0`, `x₀² = γ x₁ t`, whose level is an ellipse at first
  and two ovals at the end, is the elementary cobordism of a saddle step between frames without
  crossings, which show the codes with one and with two free loops, and the movie of this one
  step presents it.
* The kinds of steps are five in number; a step with an elementary cobordism from a frame to
  itself is an isotopy, and so is the only step of a movie that leads from the frame of the empty
  link to itself; a movie followed by a step, or by a second movie, presents the stack of what
  the two present, with the frame between the two added to the frames; no movie of one step
  presents the sphere of the birth followed by the death.
* Clips are reversible: an elementary cobordism of a step, seen backwards in time, is an
  elementary cobordism of a step back, of the same kind except that births and deaths are
  exchanged; so there is a Reidemeister step that removes a crossing and a saddle that merges
  two circles; the reverse of a planar isotopy is a planar isotopy, and a movie read backwards
  presents the cobordism seen backwards, with its frames in the opposite order.
* The direction of a circle without crossings is that of the link of a frame, not a bit of the
  code: the round unknot and its reverse are the links of two frames of one code, and no planar
  isotopy, and no movie all of whose steps are isotopies of the plane, leads from the one to the
  other, because an isotopy of the plane keeps the number of turns of every component, counted
  with its sense.
* The kinds change the topology as they should: the elementary cobordisms of isotopies of the
  plane and of Reidemeister moves are products, circles times the interval of the times, and a
  saddle attaches a handle, exchanging two arcs that cross its region for two that do not.
* For every bound, a movie presents what finitely many isotopies within that bound carry to a
  surface cut exactly at its frames.
* The frames of a surface cut exactly at them are its levels at increasing times; such a surface
  is presented by its movie, the sphere cut at the unknot is one, and a sideways push of a
  product is presented by the single frame without being cut exactly.
* A step that compares a frame with itself, or with the same frame whose components are
  numbered differently, is determined, but for its kind: it relates every dart to itself only
  and every free loop to itself only, a loop to no dart and a dart to no loop.  The four darts
  at a crossing sit at one point and leave it in four different directions, and two free loops
  with the same closed curve are the same loop.
-/

namespace Knot

open scoped Manifold ContDiff Topology

open Diagram

section Frames

/-- Value. The closed square contains its centre and the corner `(1, 1)`, and it does not contain
the points `(2, 0)` and `(0, 2)`. -/
theorem unitSquare_spec :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ unitSquare ∧
      (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) ∈ unitSquare ∧
      (!₂[2, 0] : EuclideanSpace ℝ (Fin 2)) ∉ unitSquare ∧
      (!₂[0, 2] : EuclideanSpace ℝ (Fin 2)) ∉ unitSquare := by
  refine ⟨by simp [unitSquare], by simp [unitSquare], ?_, ?_⟩
  · intro h
    have h1 := h.1
    norm_num at h1
  · intro h
    have h1 := h.2
    norm_num at h1

/-- Example. Every plane diagram on which a code is placed is the diagram of a frame showing
that code. -/
theorem exists_frame_of_presents {n : ℕ} (X : Σ P : PD, P.Orientation) (D : PlaneDiagram n)
    (h : X.1.Presents X.2 D) : ∃ F : Frame X, F.n = n ∧ HEq F.diagram D := by
  obtain ⟨L, hL⟩ := D.exists_isProjectionOf
  obtain ⟨comp, par, hm⟩ := h
  have hcard : X.1.loops = Nat.card {i : Fin n // ∀ θ, D i θ ∉ D.crossings} := hm.2.2.2.2.2.2
  exact ⟨⟨n, L, D, hL, comp, par, hm, (finCongr hcard).trans (Finite.equivFin _).symm⟩,
    rfl, HEq.rfl⟩

/-- Example. There is a frame showing the code of the figure-eight curve, which has a
crossing. -/
theorem exists_frame_kink :
    Nonempty (Frame ⟨Example.kinkCode true, Example.kinkCodeOrientation true⟩) := by
  obtain ⟨F, -, -⟩ := exists_frame_of_presents
    ⟨Example.kinkCode true, Example.kinkCodeOrientation true⟩ Example.kinkPlane
    PD.PresentsSanity.presents_kinkCode_true
  exact ⟨F⟩

/-- Example. The round unknot is the link of a frame showing the code without crossings and with
one loop. -/
theorem exists_frame_unknot (o : (Example.unlink 1).Orientation) :
    ∃ F : Frame ⟨Example.unlink 1, o⟩, F.n = 1 ∧ HEq F.link Knot.unknot := by
  obtain ⟨comp, par, hm⟩ := PD.PresentsSanity.presents_unlink_one_roundPlane o
  have hcard : (Example.unlink 1).loops =
      Nat.card {i : Fin 1 // ∀ θ, Example.roundPlane i θ ∉ Example.roundPlane.crossings} :=
    hm.2.2.2.2.2.2
  exact ⟨⟨1, Knot.unknot, Example.roundPlane, Example.roundPlane_isProjectionOf_unknot, comp, par,
    hm, (finCongr hcard).trans (Finite.equivFin _).symm⟩, rfl, HEq.rfl⟩

/-- Property. The code that a frame shows is a diagram of the link of the frame. -/
theorem Frame.isDiagramOf {X : Σ P : PD, P.Orientation} (F : Frame X) :
    X.1.IsDiagramOf X.2 F.link :=
  ⟨F.diagram, ⟨F.comp, F.par, F.isMarking⟩, F.isProjectionOf.isDiagramOf⟩

/-- Property. The diagram of a frame is the only plane diagram that is the vertical projection of
its link. -/
theorem Frame.diagram_unique {X : Σ P : PD, P.Orientation} (F : Frame X)
    (D : PlaneDiagram F.n) (h : D.IsProjectionOf F.link) : D = F.diagram :=
  h.diagram_eq F.isProjectionOf

/-- Value. The link of a frame has as many components as the code that the frame shows. -/
theorem Frame.numComponents_eq {X : Σ P : PD, P.Orientation} (F : Frame X) :
    X.1.numComponentsB = F.n :=
  PD.Presents.numComponents_eq ⟨F.comp, F.par, F.isMarking⟩

/-- Property. The frames of a code do not depend on the direction bits of its free loops: a
frame showing an oriented code also shows the code with any other direction bits on its free
loops, with the same link, the same placement of the darts and the same numbering of the free
components. -/
theorem Frame.exists_of_out_eq {P : PD} {o o' : P.Orientation} (h : o'.out = o.out)
    (F : Frame ⟨P, o⟩) :
    ∃ G : Frame ⟨P, o'⟩, G.n = F.n ∧ HEq G.link F.link ∧ HEq G.comp F.comp ∧ G.par = F.par ∧
      HEq G.loop F.loop := by
  obtain ⟨out, h₁, h₂, l⟩ := o
  obtain ⟨out', h₁', h₂', l'⟩ := o'
  obtain rfl : out' = out := h
  exact ⟨⟨F.n, F.link, F.diagram, F.isProjectionOf, F.comp, F.par, F.isMarking, F.loop⟩,
    rfl, HEq.rfl, HEq.rfl, rfl, HEq.rfl⟩

/-- Value. The empty code, without crossings and without free loops, has one frame only, the
frame of the empty link: so the two ends of a closed surface are the same frame. -/
theorem Frame.eq_of_empty {X : Σ P : PD, P.Orientation} (hc : X.1.numCrossings = 0)
    (hl : X.1.loops = 0) (F G : Frame X) : F = G := by
  have hcr : IsEmpty X.1.Crossing := ⟨fun c => by have := c.2; omega⟩
  have key : ∀ H : Frame X, H.n = 0 := by
    intro H
    have hempty : H.diagram.crossings = ∅ := by
      ext x
      refine ⟨fun hx => ?_, fun hx => hx.elim⟩
      obtain ⟨c, -, -⟩ := H.isMarking.2.2.2.2.1.surjOn hx
      exact hcr.elim c
    have hcard := H.isMarking.2.2.2.2.2.2
    rw [hl] at hcard
    by_contra hn
    have hne : Nonempty {i : Fin H.n // ∀ t, H.diagram i t ∉ H.diagram.crossings} :=
      ⟨⟨⟨0, Nat.pos_of_ne_zero hn⟩, fun t => by rw [hempty]; exact Set.notMem_empty _⟩⟩
    have := Nat.card_pos (α := {i : Fin H.n // ∀ t, H.diagram i t ∉ H.diagram.crossings})
    omega
  obtain ⟨n, L, D, hD, comp, par, hm, loop⟩ := F
  obtain ⟨n', L', D', hD', comp', par', hm', loop'⟩ := G
  obtain rfl : n = 0 := key ⟨n, L, D, hD, comp, par, hm, loop⟩
  obtain rfl : n' = 0 := key ⟨n', L', D', hD', comp', par', hm', loop'⟩
  obtain rfl : L = L' := Link.ext fun i => i.elim0
  obtain rfl : D = D' := hD.diagram_eq hD'
  obtain rfl : comp = comp' := funext fun d => hcr.elim d.1
  obtain rfl : par = par' := funext fun d => hcr.elim d.1
  obtain rfl : loop = loop' := Equiv.ext fun j => by rw [hl] at j; exact j.elim0
  rfl

/-- Failing example. No frame shows the code with two free loops on a knot, and no frame shows
the code of the Hopf link on a knot. -/
theorem not_exists_frame_knot (o : (Example.unlink 2).Orientation)
    (o' : Example.hopf.Orientation) :
    (¬ ∃ F : Frame ⟨Example.unlink 2, o⟩, F.n = 1) ∧ ¬ ∃ F : Frame ⟨Example.hopf, o'⟩, F.n = 1 :=
  ⟨fun ⟨F, h⟩ => absurd (show (Example.unlink 2).numComponentsB = 1 from
      F.numComponents_eq.trans h) (by decide),
    fun ⟨F, h⟩ => absurd (show Example.hopf.numComponentsB = 1 from
      F.numComponents_eq.trans h) (by decide)⟩

/-- Value. A free loop of the code of a frame stands for a component of the diagram without
crossings, different loops stand for different components, and every such component is that of
a loop. -/
theorem Frame.loop_spec {X : Σ P : PD, P.Orientation} (F : Frame X) :
    (∀ j θ, F.diagram (F.loop j) θ ∉ F.diagram.crossings) ∧
      Function.Injective (fun j => (F.loop j : Fin F.n)) ∧
      ∀ i, (∀ θ, F.diagram i θ ∉ F.diagram.crossings) → ∃ j, (F.loop j : Fin F.n) = i :=
  ⟨fun j => (F.loop j).2, fun _ _ h => F.loop.injective (Subtype.ext h),
    fun i hi => ⟨F.loop.symm ⟨i, hi⟩, by simp⟩⟩

/-- Property. A dart is never placed on a component that a free loop stands for. -/
theorem Frame.comp_ne_loop {X : Σ P : PD, P.Orientation} (F : Frame X) (d : X.1.Dart)
    (j : Fin X.1.loops) : F.comp d ≠ F.loop j := fun h =>
  (F.loop j).2 (F.par d) (h ▸ F.isMarking.mem_crossings d)

/-- Value. The strand along a dart begins at the crossing of the dart and runs on the component
on which the dart is placed. -/
theorem Frame.strand_spec {X : Σ P : PD, P.Orientation} (F : Frame X) (d : X.1.Dart) :
    F.dartPoint d ∈ F.strand d ∧ F.strand d ⊆ Set.range (F.diagram (F.comp d)) := by
  refine ⟨⟨0, le_rfl, by simp [Frame.dartPoint], fun θ' h => absurd h.2 (not_lt.2 h.1.le)⟩, ?_⟩
  rintro x ⟨θ, -, rfl, -⟩
  exact ⟨_, rfl⟩

/-- Value. The strand along a dart that leaves its crossing ends at the crossing of the dart at
the other end of its arc. -/
theorem Frame.dartPoint_edge_mem_strand {X : Σ P : PD, P.Orientation} (F : Frame X)
    (d : X.1.Dart) (hd : X.2.out d = true) : F.dartPoint (X.1.edge d) ∈ F.strand d := by
  obtain ⟨δ, hδ, ⟨hc, k, hk⟩, hfree⟩ := F.isMarking.2.2.2.2.2.1 d hd
  refine ⟨δ, hδ.le, ?_, fun θ' hθ' => ?_⟩
  · rw [if_pos hd, Frame.dartPoint, hc]
    have h : F.par (X.1.edge d) = F.par d + δ + k * (2 * Real.pi) := by linarith
    rw [h]
    exact (F.diagram.periodic (F.comp d)).int_mul k _
  · rw [if_pos hd]
    exact hfree θ' hθ'

/-- Law. The strand along a dart is the strand along the dart at the other end of its arc, run
through backwards: along a dart at which the curve arrives it runs against the parametrization. -/
theorem Frame.strand_edge {X : Σ P : PD, P.Orientation} (F : Frame X) (d : X.1.Dart) :
    F.strand (X.1.edge d) = F.strand d := by
  wlog hd : X.2.out d = true generalizing d
  · have hd' : X.2.out (X.1.edge d) = true := by simp [X.2.out_edge, hd]
    simpa [X.1.edge_edge] using (this (X.1.edge d) hd').symm
  have he : X.2.out (X.1.edge d) = false := by simp [X.2.out_edge, hd]
  obtain ⟨δ, hδ, ⟨hc, k, hk⟩, hfree⟩ := F.isMarking.2.2.2.2.2.1 d hd
  have hper : ∀ θ, F.diagram (F.comp (X.1.edge d)) (F.par (X.1.edge d) - θ) =
      F.diagram (F.comp d) (F.par d + (δ - θ)) := fun θ => by
    rw [hc, show F.par (X.1.edge d) - θ = F.par d + (δ - θ) + k * (2 * Real.pi) by linarith]
    exact (F.diagram.periodic (F.comp d)).int_mul k _
  have h0 := F.isMarking.mem_crossings d
  have h1 := F.isMarking.mem_crossings (X.1.edge d)
  rw [← sub_zero (F.par (X.1.edge d)), hper, sub_zero] at h1
  ext x
  simp only [Frame.strand, hd, he, if_true, Bool.false_eq_true, if_false, Set.mem_ofPred_eq,
    ← sub_eq_add_neg, hper]
  constructor
  · rintro ⟨θ, hθ, rfl, h⟩
    have hle : θ ≤ δ := by
      by_contra hlt
      exact h δ ⟨hδ, not_le.1 hlt⟩ (by simpa using h0)
    exact ⟨δ - θ, by linarith, rfl, fun θ' h' => hfree θ' ⟨h'.1, by linarith [h'.2]⟩⟩
  · rintro ⟨θ, hθ, rfl, h⟩
    have hle : θ ≤ δ := by
      by_contra hlt
      exact h δ ⟨hδ, not_le.1 hlt⟩ h1
    exact ⟨δ - θ, by linarith, by rw [sub_sub_cancel],
      fun θ' h' => hfree (δ - θ') ⟨by linarith [h'.2], by linarith [h'.1]⟩⟩

/-- Value. A strand meets the crossings at its two ends only. -/
theorem Frame.strand_inter_crossings {X : Σ P : PD, P.Orientation} (F : Frame X) (d : X.1.Dart) :
    F.strand d ∩ F.diagram.crossings = {F.dartPoint d, F.dartPoint (X.1.edge d)} := by
  wlog hd : X.2.out d = true generalizing d
  · have hd' : X.2.out (X.1.edge d) = true := by simp [X.2.out_edge, hd]
    have h := this (X.1.edge d) hd'
    rwa [F.strand_edge, X.1.edge_edge, Set.pair_comm] at h
  have h0 := F.isMarking.mem_crossings d
  have h1 := F.isMarking.mem_crossings (X.1.edge d)
  refine Set.Subset.antisymm ?_ (Set.insert_subset ⟨(F.strand_spec d).1, h0⟩
    (Set.singleton_subset_iff.2 ⟨F.dartPoint_edge_mem_strand d hd, h1⟩))
  obtain ⟨δ, hδ, ⟨hc, k, hk⟩, hfree⟩ := F.isMarking.2.2.2.2.2.1 d hd
  have hend : F.diagram (F.comp d) (F.par d + δ) = F.dartPoint (X.1.edge d) := by
    rw [Frame.dartPoint, hc, show F.par (X.1.edge d) = F.par d + δ + k * (2 * Real.pi) by linarith]
    exact ((F.diagram.periodic (F.comp d)).int_mul k _).symm
  rintro x ⟨⟨θ, hθ, rfl, h⟩, hx⟩
  rw [if_pos hd] at hx ⊢
  simp only [hd, if_true] at h
  rcases hθ.eq_or_lt with rfl | hθ
  · exact Or.inl (by rw [add_zero]; rfl)
  rcases lt_trichotomy θ δ with hlt | rfl | hlt
  · exact absurd hx (hfree θ ⟨hθ, hlt⟩)
  · exact Or.inr hend
  · exact absurd (hend ▸ h1) (h δ ⟨hδ, hlt⟩)

/-- Failing example. In one frame no free loop meets a strand: the closed curve of a free loop
passes through no crossing, and it is another component than that of the strand. -/
theorem Frame.disjoint_strand_loop {X : Σ P : PD, P.Orientation} (F : Frame X) (d : X.1.Dart)
    (j : Fin X.1.loops) : Disjoint (F.strand d) (Set.range (F.diagram (F.loop j))) := by
  rw [Set.disjoint_left]
  rintro x hx ⟨θ₂, rfl⟩
  obtain ⟨θ₁, h₁⟩ := (F.strand_spec d).2 hx
  exact (F.loop j).2 θ₂ ⟨F.comp d, F.loop j, θ₁, θ₂, h₁, rfl, fun h => F.comp_ne_loop d j h.1⟩

/-- The standard placing of the code of the left-handed trefoil on its plane picture. -/
theorem isMarking_trefoilCode_true :
    (Example.trefoilCode true).IsMarking (Example.trefoilCodeOrientation true) Example.trefoilPlane
      (fun _ => 0) (fun d => Example.trefoilParam (Example.trefoilSlot d)) :=
  ⟨fun d => ⟨rfl, congrArg Example.trefoilParam (Example.trefoilSlot_opp d)⟩,
    fun c => Example.trefoilPlane_trefoilParam_eq 0 0 (Example.trefoilSlot_zero_one c).1,
    fun c => ⟨fun _ => Example.z_trefoilParam_of_even (Example.trefoilSlot_zero_one c).2,
      fun _ => rfl⟩,
    fun c => ⟨fun _ => lt_of_lt_of_eq (by norm_num)
      (Example.planeDet_deriv_trefoilPlane 0 0 (Example.trefoilSlot_zero_one c).2
        (Example.trefoilSlot_zero_one c).1).symm, fun _ => rfl⟩,
    Example.bijOn_trefoilPlane 0,
    fun d hd => ⟨Real.pi / 3, by positivity,
      Example.sameParam_trefoilParam (Example.trefoilSlot_edge d hd),
      Example.trefoilPlane_not_mem_crossings 0 _⟩,
    Example.card_trefoilPlane_free.symm⟩

/-- Law. The two darts of a strand through a crossing sit at one point and leave it in opposite
directions. -/
theorem Frame.dartDir_opp {X : Σ P : PD, P.Orientation} (F : Frame X) (d : X.1.Dart) :
    F.dartPoint (X.1.opp d) = F.dartPoint d ∧ F.dartDir (X.1.opp d) = -F.dartDir d := by
  refine ⟨?_, ?_⟩
  · simp [Frame.dartPoint, F.isMarking.comp_opp, F.isMarking.par_opp]
  · unfold Frame.dartDir
    rw [F.isMarking.comp_opp, F.isMarking.par_opp, X.2.out_opp]
    cases X.2.out d <;> simp

/-- Law. A quarter turn about a crossing of the code stays at that crossing of the picture and
turns counterclockwise: the direction of the next dart lies to the left of that of the dart. -/
theorem Frame.planeDet_dartDir_rot_pos {X : Σ P : PD, P.Orientation} (F : Frame X)
    (d : X.1.Dart) :
    F.dartPoint (X.1.rot d) = F.dartPoint d ∧
      0 < planeDet (F.dartDir d) (F.dartDir (X.1.rot d)) := by
  obtain ⟨c, i⟩ := d
  have hx := F.isMarking.apply_eq c
  have hdet := F.diagram.planeDet_deriv_ne_zero hx (F.isMarking.not_sameParam c)
  have h01 : 0 < planeDet (F.dartDir (c, 0)) (F.dartDir (c, 1)) := by
    have hiff := F.isMarking.out_eq_iff c
    generalize hu : deriv (F.diagram (F.comp (c, 0))) (F.par (c, 0)) = u at hiff hdet
    generalize hv : deriv (F.diagram (F.comp (c, 1))) (F.par (c, 1)) = v at hiff hdet
    simp only [Frame.dartDir, hu, hv]
    rcases hdet.lt_or_gt with hlt | hgt
    · have hne : X.2.out (c, 0) ≠ X.2.out (c, 1) := fun h => not_lt.2 hlt.le (hiff.1 h)
      cases h0 : X.2.out (c, 0) <;> cases h1 : X.2.out (c, 1) <;>
        simp_all [planeDet]
    · have heq := hiff.2 hgt
      cases h0 : X.2.out (c, 0) <;> cases h1 : X.2.out (c, 1) <;>
        simp_all [planeDet]
  have h0 := F.dartDir_opp (c, 0)
  have h1 := F.dartDir_opp (c, 1)
  have e2 : X.1.opp (c, 0) = (c, 2) := rfl
  have e3 : X.1.opp (c, 1) = (c, 3) := rfl
  rw [e2] at h0
  rw [e3] at h1
  fin_cases i
  · exact ⟨hx.symm, h01⟩
  · refine ⟨h0.1.trans hx, ?_⟩
    show 0 < planeDet (F.dartDir (c, 1)) (F.dartDir (c, 2))
    rw [h0.2]
    simp only [planeDet, PiLp.neg_apply] at h01 ⊢
    linarith
  · refine ⟨h1.1.trans (hx.symm.trans h0.1.symm), ?_⟩
    show 0 < planeDet (F.dartDir (c, 2)) (F.dartDir (c, 3))
    rw [h0.2, h1.2]
    simp only [planeDet, PiLp.neg_apply] at h01 ⊢
    linarith
  · refine ⟨hx.trans h1.1.symm, ?_⟩
    show 0 < planeDet (F.dartDir (c, 3)) (F.dartDir (c, 0))
    rw [h1.2]
    simp only [planeDet, PiLp.neg_apply] at h01 ⊢
    linarith

/-- Law. A dart on the over strand of the code lies, on the link in space, above the next dart at
its crossing. -/
theorem Frame.height_rot_lt {X : Σ P : PD, P.Orientation} (F : Frame X) (d : X.1.Dart)
    (hd : X.1.isOver d = true) :
    F.link (F.comp (X.1.rot d)) (F.par (X.1.rot d)) 2 < F.link (F.comp d) (F.par d) 2 := by
  obtain ⟨c, i⟩ := d
  have hx := F.isMarking.apply_eq c
  have hne := F.isMarking.not_sameParam c
  have hodd : X.1.oddOver c = true →
      F.link (F.comp (c, 0)) (F.par (c, 0)) 2 < F.link (F.comp (c, 1)) (F.par (c, 1)) 2 := fun h =>
    (F.isProjectionOf.2 _ _ _ _ hx.symm fun h' => hne h'.symm).1 ((F.isMarking.oddOver_iff c).1 h)
  have heven : X.1.oddOver c = false →
      F.link (F.comp (c, 1)) (F.par (c, 1)) 2 < F.link (F.comp (c, 0)) (F.par (c, 0)) 2 := fun h =>
    (F.isProjectionOf.2 _ _ _ _ hx hne).1 ((F.diagram.isOver_xor hx hne).2 fun h' => by
      simp [(F.isMarking.oddOver_iff c).2 h'] at h)
  rw [X.1.isOver_eq] at hd
  have hodd' : X.1.oddOver c = decide (i = 1 ∨ i = 3) := (beq_iff_eq.1 hd).symm
  have c2 := F.isMarking.comp_opp (c, 0)
  have p2 := F.isMarking.par_opp (c, 0)
  have c3 := F.isMarking.comp_opp (c, 1)
  have p3 := F.isMarking.par_opp (c, 1)
  change F.comp (c, 2) = _ at c2
  change F.par (c, 2) = _ at p2
  change F.comp (c, 3) = _ at c3
  change F.par (c, 3) = _ at p3
  fin_cases i
  · have ho : X.1.oddOver c = false := hodd'.trans (by decide)
    exact heven ho
  · have ho : X.1.oddOver c = true := hodd'.trans (by decide)
    show F.link (F.comp (c, 2)) (F.par (c, 2)) 2 < F.link (F.comp (c, 1)) (F.par (c, 1)) 2
    rw [c2, p2]
    exact hodd ho
  · have ho : X.1.oddOver c = false := hodd'.trans (by decide)
    show F.link (F.comp (c, 3)) (F.par (c, 3)) 2 < F.link (F.comp (c, 2)) (F.par (c, 2)) 2
    rw [c2, p2, c3, p3]
    exact heven ho
  · have ho : X.1.oddOver c = true := hodd'.trans (by decide)
    show F.link (F.comp (c, 0)) (F.par (c, 0)) 2 < F.link (F.comp (c, 3)) (F.par (c, 3)) 2
    rw [c3, p3]
    exact hodd ho

/-- Value. The double points of the picture are the points of the darts: every double point is
the place of a dart, and every dart is placed at a double point. -/
theorem Frame.crossings_eq_range_dartPoint {X : Σ P : PD, P.Orientation} (F : Frame X) :
    F.diagram.crossings = Set.range F.dartPoint := by
  ext p
  refine ⟨fun hp => ?_, ?_⟩
  · obtain ⟨c, -, hc⟩ := F.isMarking.bijOn.surjOn hp
    exact ⟨(c, 0), hc⟩
  · rintro ⟨d, rfl⟩
    exact F.isMarking.mem_crossings d

/-- Value. Two darts of a frame sit at the same double point exactly when they are darts of the
same crossing. -/
theorem Frame.dartPoint_eq_iff {X : Σ P : PD, P.Orientation} (F : Frame X) (d d' : X.1.Dart) :
    F.dartPoint d = F.dartPoint d' ↔ d.1 = d'.1 := by
  have key : ∀ e : X.1.Dart, F.dartPoint e = F.dartPoint (e.1, 0) := by
    rintro ⟨c, i⟩
    have r0 : F.dartPoint (c, 1) = F.dartPoint (c, 0) := (F.planeDet_dartDir_rot_pos (c, 0)).1
    have r1 : F.dartPoint (c, 2) = F.dartPoint (c, 1) := (F.planeDet_dartDir_rot_pos (c, 1)).1
    have r2 : F.dartPoint (c, 3) = F.dartPoint (c, 2) := (F.planeDet_dartDir_rot_pos (c, 2)).1
    fin_cases i
    exacts [rfl, r0, r1.trans r0, r2.trans (r1.trans r0)]
  rw [key d, key d']
  exact ⟨fun h => F.isMarking.bijOn.injOn (Set.mem_univ _) (Set.mem_univ _) h, fun h => by rw [h]⟩

/-- Value. The sign of a crossing of the code is the sign read on the picture: `1` exactly when
the velocity of the lower branch lies to the left of the velocity of the upper one. -/
theorem Frame.sign_eq {X : Σ P : PD, P.Orientation} (F : Frame X) (d : X.1.Dart)
    (hd : X.1.isOver d = true) :
    X.1.sign X.2 d.1 = if 0 < planeDet (deriv (F.diagram (F.comp d)) (F.par d))
      (deriv (F.diagram (F.comp (X.1.rot d))) (F.par (X.1.rot d))) then 1 else -1 := by
  have hlt := F.height_rot_lt d hd
  have heq : F.diagram (F.comp d) (F.par d) =
      F.diagram (F.comp (X.1.rot d)) (F.par (X.1.rot d)) :=
    (F.planeDet_dartDir_rot_pos d).1.symm
  have hne : ¬ SameParam (F.comp d) (F.comp (X.1.rot d)) (F.par d) (F.par (X.1.rot d)) := by
    rintro ⟨hc, k, hk⟩
    rw [← hc, show F.par (X.1.rot d) = F.par d - k * (2 * Real.pi) by linarith,
      (F.link.periodic (F.comp d)).sub_int_mul_eq k] at hlt
    exact lt_irrefl _ hlt
  have h0 : F.diagram (F.comp (d.1, 0)) (F.par (d.1, 0)) = F.diagram (F.comp d) (F.par d) :=
    (F.dartPoint_eq_iff (d.1, 0) d).2 rfl
  rw [← F.isMarking.localWrithe_eq d.1, h0, F.diagram.localWrithe_of_over heq hne
    ((F.isProjectionOf.2 _ _ _ _ heq hne).2 hlt)]

/-- Example. The left-handed trefoil knot itself is the link of a frame of its standard code, the
darts being at the parameters `π / 6 + m * (π / 3)`; a frame of the right-handed trefoil code,
with any directions, never has this knot as its link. -/
theorem exists_frame_trefoil :
    (∃ F : Frame ⟨Example.trefoilCode true, Example.trefoilCodeOrientation true⟩,
      F.n = 1 ∧ HEq F.link Knot.leftTrefoil ∧
        ∀ d, F.par d = Real.pi / 6 + (Example.trefoilSlot d : ℕ) * (Real.pi / 3)) ∧
      ∀ o : (Example.trefoilCode false).Orientation,
        ¬ ∃ F : Frame ⟨Example.trefoilCode false, o⟩, F.n = 1 ∧ HEq F.link Knot.leftTrefoil := by
  constructor
  · have hm := isMarking_trefoilCode_true
    exact ⟨⟨1, Knot.leftTrefoil, Example.trefoilPlane, Example.trefoilPlane_isProjectionOf,
      fun _ => 0, _, hm, (finCongr hm.loops_eq).trans (Finite.equivFin _).symm⟩, rfl, HEq.rfl,
      fun _ => rfl⟩
  · rintro o ⟨⟨n, L, D, hD, comp, par, hm, loop⟩, rfl, h⟩
    obtain rfl : L = Knot.leftTrefoil := eq_of_heq h
    obtain rfl : D = Example.trefoilPlane := hD.diagram_eq Example.trefoilPlane_isProjectionOf
    exact PD.PresentsSanity.not_presents_trefoilCode_false o ⟨comp, par, hm⟩

end Frames

section Kinds

/-- Value. There are five kinds of steps, and no other. -/
theorem moveKind_cases (k : MoveKind) :
    k = MoveKind.isotopy ∨ k = MoveKind.reidemeister ∨ k = MoveKind.birth ∨
      k = MoveKind.death ∨ k = MoveKind.saddle := by
  cases k <;> simp

/-- Failing example. A birth is not a death, and a saddle is neither. -/
theorem moveKind_ne : MoveKind.birth ≠ MoveKind.death ∧ MoveKind.saddle ≠ MoveKind.birth ∧
    MoveKind.saddle ≠ MoveKind.death ∧ MoveKind.isotopy ≠ MoveKind.reidemeister := by
  decide

/-- Value. An elementary cobordism of a step is of the kind of the step. -/
theorem isRealizedBy_iff {X Y : Σ P : PD, P.Orientation} (s : MovieStep X Y) (F : Frame X)
    (G : Frame Y) (E : LinkCobordism F.link G.link) :
    (s.kind = MoveKind.isotopy → (s.IsRealizedBy F G E ↔ IsIsotopyStep F G E s)) ∧
      (s.kind = MoveKind.reidemeister → (s.IsRealizedBy F G E ↔ IsReidemeisterStep F G E s)) ∧
      (s.kind = MoveKind.birth → (s.IsRealizedBy F G E ↔ IsBirthStep F G E s)) ∧
      (s.kind = MoveKind.death → (s.IsRealizedBy F G E ↔ IsDeathStep F G E s)) ∧
      (s.kind = MoveKind.saddle → (s.IsRealizedBy F G E ↔ IsSaddleStep F G E s)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    simp only [MovieStep.IsRealizedBy, h]

end Kinds

section Carries

variable {X : Σ P : PD, P.Orientation}

/-- Property. No family of links carries a dart to the opposite dart at its crossing: a dart
that is carried keeps its direction. -/
theorem not_carriesDart_opp (F G : Frame X)
    (Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n)
    (e : Fin F.n ≃ Fin G.n) (d : X.1.Dart) : ¬ CarriesDart F G Φ e d (X.1.opp d) := by
  rintro ⟨-, -, h, -⟩
  rw [X.2.out_opp] at h
  cases hd : X.2.out d <;> simp [hd] at h

/-- Value. Let the links of a family have for vertical projections the diagram of the frame `F`
with the parameters of its circles shifted, by amounts `a t i` that depend continuously on the
time `t` and vanish at the time `0`; so the picture in the plane does not move.  Then the family
carries every dart of `F` to the same dart, and to no other dart, of a frame `G` that places the
code on the same components, whatever the bijection `e` that gives the numbers of these
components in `G` is, at the parameters shifted back by the last amounts: above a diagram that
does not move, no crossing moves to another crossing. -/
theorem carriesDart_iff_of_vertProj_eq (F G : Frame X)
    (Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n)
    (e : Fin F.n ≃ Fin G.n) (a : ℝ → Fin F.n → ℝ)
    (ha : ∀ i, ContinuousOn (fun t => a t i) (Set.Icc 0 1)) (ha0 : ∀ i, a 0 i = 0)
    (hΦ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i θ, vertProj (Φ t i θ) = F.diagram i (θ + a t i))
    (hcomp : ∀ d, G.comp d = e (F.comp d)) (hpar : ∀ d, G.par d = F.par d - a 1 (F.comp d))
    (d d' : X.1.Dart) : CarriesDart F G Φ e d d' ↔ d' = d := by
  constructor
  · rintro ⟨hc, -, hout, u, v, hu, hv, hu0, hv0, hk, -, huv⟩
    rw [hpar] at hk
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hk
    have hcd : F.comp d = F.comp d' := e.injective (hc.symm.trans (hcomp d'))
    set i := F.comp d with hi
    set j := F.comp (X.1.rot d) with hj
    -- the pair of parameters on the diagram, which does not move
    have hmeet : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        F.diagram i (u t + a t i) = F.diagram j (v t + a t j) := by
      intro t ht
      rw [← hΦ t ht, ← hΦ t ht]
      exact (huv t ht).1
    have hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, ¬ SameParam i j (u t + a t i) (v t + a t j) :=
      fun t ht hs => (huv t ht).2 ((PlaneDiagram.sameParam_add_iff (a t)).1 hs)
    have hcont : ContinuousOn (fun t => (u t + a t i, v t + a t j)) (Set.Icc 0 1) :=
      (hu.add (ha i)).prodMk (hv.add (ha j))
    have hsub : Set.Icc (0 : ℝ) 1 ⊆
        {t | (u t + a t i, v t + a t j) = (u 0 + a 0 i, v 0 + a 0 j)} := by
      refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ rfl ?_
      · have := hcont.preimage_isClosed_of_isClosed isClosed_Icc
          (isClosed_singleton (x := (u 0 + a 0 i, v 0 + a 0 j)))
        rwa [Set.inter_comm] at this
      · rintro x ⟨hx, hx01⟩
        have hx' : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx01.1, hx01.2.le⟩
        have hli := F.diagram.transversal (hmeet x hx') (hne x hx')
        obtain ⟨U, hU, huniq⟩ := exists_nhds_subsingleton_of_linearIndependent
          ((F.diagram.contDiff i).contDiffAt.hasStrictDerivAt (by simp))
          ((F.diagram.contDiff j).contDiffAt.hasStrictDerivAt (by simp)) hli
        have hIcc : Set.Icc (0 : ℝ) 1 ∈ 𝓝[>] x :=
          Filter.mem_of_superset (Ioo_mem_nhdsGT hx01.2)
            fun y hy => ⟨hx01.1.trans hy.1.le, hy.2.le⟩
        have htend : Filter.Tendsto (fun t => (u t + a t i, v t + a t j)) (𝓝[>] x)
            (𝓝 (u x + a x i, v x + a x j)) :=
          (hcont x hx').mono_left (nhdsWithin_le_iff.2 hIcc)
        filter_upwards [htend hU, hIcc] with y hyU hy
        have h1 : (u y + a y i, v y + a y j) = (u x + a x i, v x + a x j) :=
          huniq _ hyU _ (mem_of_mem_nhds hU) (hmeet y hy) (hmeet x hx')
        exact h1.trans hx
    have h1 : u 1 + a 1 i = u 0 + a 0 i := congrArg Prod.fst (hsub ⟨zero_le_one, le_rfl⟩)
    have hs : SameParam (F.comp d) (F.comp d') (F.par d) (F.par d') :=
      ⟨hcd, k, by rw [← hcd] at hk; linarith [ha0 i]⟩
    rcases F.isMarking.eq_or_eq_opp hs with h | h
    · exact h
    · rw [h, X.2.out_opp] at hout
      cases hd : X.2.out d <;> simp [hd] at hout
  · rintro rfl
    refine ⟨hcomp d', hcomp _, rfl, fun t => F.par d' - a t (F.comp d'),
      fun t => F.par (X.1.rot d') - a t (F.comp (X.1.rot d')),
      continuousOn_const.sub (ha _), continuousOn_const.sub (ha _), by simp only [ha0, sub_zero],
      by simp only [ha0, sub_zero], by simp only [hpar], by simp only [hpar],
      fun t ht => ⟨?_, ?_⟩⟩
    · rw [hΦ t ht, hΦ t ht, sub_add_cancel, sub_add_cancel]
      exact F.isMarking.apply_eq_of_fst_eq rfl
    · exact fun hs => F.isMarking.not_sameParam_rot d' ((sameParam_sub_iff (a t)).1 hs)

/-- Value. The constant family of links carries every dart of a frame to itself and to no other
dart. -/
theorem carriesDart_const_iff (F : Frame X) (d d' : X.1.Dart) :
    CarriesDart F F (fun _ => F.link) (Equiv.refl _) d d' ↔ d' = d :=
  carriesDart_iff_of_vertProj_eq F F _ _ (fun _ _ => 0) (fun _ => continuousOn_const)
    (fun _ => rfl) (fun _ _ i θ => by rw [add_zero]; exact (F.isProjectionOf.1 i θ).symm)
    (fun _ => rfl) (fun _ => (sub_zero _).symm) d d'

/-- Failing example. A step that compares a frame with itself relates no free loop to a dart and
no dart to a free loop: nothing is joined and nothing is split off. -/
theorem TracksStatic.not_loopDart_self {F : Frame X} {s : MovieStep X X} (h : TracksStatic F F s)
    (j : Fin X.1.loops) (d : X.1.Dart) : ¬ s.loopDart j d ∧ ¬ s.dartLoop d j := by
  have hdisj := Set.disjoint_iff_inter_eq_empty.1 (F.disjoint_strand_loop d j)
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · have := (h.2.2.1 j d).1 hs
    rw [Set.inter_comm, hdisj] at this
    exact Set.not_nonempty_empty this
  · have := (h.2.2.2 d j).1 hs
    rw [hdisj] at this
    exact Set.not_nonempty_empty this

end Carries

section Represents

variable {X Y Z : Σ P : PD, P.Orientation}

/-- Example. The product cobordism of the link of a frame is a planar isotopy from the frame to
itself: the constant family of links is an isotopy of the plane, it carries every dart and every
free loop to itself, and no dart is placed on a free loop. -/
theorem isPlanarIsotopy_cylinder (F : Frame X) :
    IsPlanarIsotopy F F (LinkCobordism.cylinder F.link) := by
  refine ⟨fun _ => F.link, Equiv.refl _, ⟨fun i => (F.link.contDiff i).comp contDiff_snd, rfl,
    fun _ _ => rfl, fun _ _ _ => Iff.rfl⟩, fun _ _ => ⟨F.diagram, F.isProjectionOf⟩,
    fun d d' => ?_, fun j j' => ?_, fun j d' => ?_, fun d j' => ?_⟩
  · rw [carriesDart_const_iff]
    exact eq_comm
  · constructor
    · rintro rfl
      rfl
    · intro h
      exact (F.loop.injective (Subtype.ext h)).symm
  · exact ⟨False.elim, fun h => F.comp_ne_loop d' j h⟩
  · exact ⟨False.elim, fun h => F.comp_ne_loop d j' h.symm⟩

/-- Value. A family of links that stays on the link of a frame carries every component and every
dart to itself, and no dart to another one: it may slide the link along itself, but no crossing
moves. -/
theorem carriesDart_iff_of_carrier_eq (F : Frame X)
    (Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n)
    (e : Fin F.n ≃ Fin F.n) (hc : ∀ i, Continuous fun p : ℝ × ℝ => Φ p.1 i p.2)
    (h0 : Φ 0 = F.link) (h1 : ∀ i θ, Φ 1 i θ = F.link (e i) θ)
    (heq : ∀ t ∈ Set.Icc (0 : ℝ) 1, (Φ t).carrier = F.link.carrier) :
    e = Equiv.refl _ ∧ ∀ d d' : X.1.Dart, CarriesDart F F Φ e d d' ↔ d' = d := by
  have he : e = Equiv.refl _ := Equiv.ext fun i => by
    obtain ⟨θ, hθ⟩ : F.link (e i) 0 ∈ Set.range (F.link i) := by
      rw [← F.link.range_eq_of_carrier_eq Φ hc h0 heq i, ← h1]
      exact ⟨0, rfl⟩
    exact (F.link.injective hθ).1.symm
  subst he
  refine ⟨rfl, fun d d' => ⟨?_, ?_⟩⟩
  · rintro ⟨hcd, -, hout, u, v, hu, -, hu0, -, hu1, -, huv⟩
    -- the point of the dart runs through the finitely many points above the crossings
    have hmem : Set.MapsTo (fun t => Φ t (F.comp d) (u t)) (Set.Icc (0 : ℝ) 1)
        (Set.range fun z : X.1.Dart => F.link (F.comp z) (F.par z)) := fun t ht => by
      obtain ⟨i, s, his⟩ := Link.mem_carrier.1 (heq t ht ▸ Link.mem_carrier.2 ⟨F.comp d, u t, rfl⟩)
      obtain ⟨j, s', hjs⟩ := Link.mem_carrier.1
        (heq t ht ▸ Link.mem_carrier.2 ⟨F.comp (X.1.rot d), v t, rfl⟩)
      have hcr : F.diagram i s ∈ F.diagram.crossings := by
        refine ⟨i, j, s, s', rfl, ?_, fun hs => (huv t ht).2 ((Φ t).injective ?_)⟩
        · rw [F.isProjectionOf.1, F.isProjectionOf.1, his, hjs]
          exact (huv t ht).1.symm
        · exact his.symm.trans ((PlaneDiagram.link_apply_eq_of_sameParam F.link hs).trans hjs)
      obtain ⟨z, ⟨hz, -⟩, -⟩ := F.isMarking.existsUnique_dart hcr true
      exact ⟨z, (PlaneDiagram.link_apply_eq_of_sameParam F.link hz).trans his⟩
    have hcont : ContinuousOn (fun t => Φ t (F.comp d) (u t)) (Set.Icc 0 1) :=
      (hc (F.comp d)).comp_continuousOn (continuousOn_id.prodMk hu)
    have hconst := isPreconnected_Icc.constant_of_mapsTo (Set.finite_range _).isDiscrete hcont hmem
      (x := 1) (y := 0) ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
    have h4 : F.link (F.comp d) (u 1) = F.link (F.comp d) (F.par d) := by
      simpa only [h1, h0, hu0, Equiv.refl_apply] using hconst
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hu1
    obtain ⟨-, m, hm⟩ := F.link.injective h4
    refine F.isMarking.dart_ext ⟨hcd, m - k, ?_⟩ hout
    show F.par d' - F.par d = _
    push_cast
    linear_combination hm - hk
  · rintro rfl
    obtain ⟨u, hu, hu0, hut⟩ := F.link.exists_continuous_parameter Φ hc h0 heq (F.comp d') (F.par d')
    obtain ⟨v, hv, hv0, hvt⟩ := F.link.exists_continuous_parameter Φ hc h0 heq
      (F.comp (X.1.rot d')) (F.par (X.1.rot d'))
    have hend {i : Fin F.n} {w : ℝ → ℝ} {s : ℝ}
        (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, Φ t i (w t) = F.link i s) :
        ((w 1 : ℝ) : Real.Angle) = (s : ℝ) := by
      have h2 := h 1 ⟨zero_le_one, le_rfl⟩
      rw [h1] at h2
      obtain ⟨-, k, hk⟩ := F.link.injective h2
      exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨k, by rw [hk]; ring⟩
    refine ⟨rfl, rfl, rfl, u, v, hu.continuousOn, hv.continuousOn, hu0, hv0, hend hut, hend hvt,
      fun t ht => ⟨?_, fun hs => F.isMarking.not_sameParam_rot d' ?_⟩⟩
    · rw [hut t ht, hvt t ht, ← F.isProjectionOf.1, ← F.isProjectionOf.1]
      exact F.isMarking.apply_eq_of_fst_eq rfl
    · have h2 := PlaneDiagram.link_apply_eq_of_sameParam (Φ t) hs
      rw [hut t ht, hvt t ht] at h2
      exact F.link.injective h2

/-- **The product cobordism shows one isotopy step only:** the one that relates every dart and every
free loop to itself and to nothing else. -/
theorem isIsotopyStep_cylinder_iff (F : Frame X) (s : MovieStep X X) :
    IsIsotopyStep F F (LinkCobordism.cylinder F.link) s ↔
      (∀ d d', s.dart d d' ↔ d' = d) ∧ (∀ j j', s.loop j j' ↔ j' = j) ∧
        (∀ j d, ¬ s.loopDart j d) ∧ ∀ d j, ¬ s.dartLoop d j := by
  have hloop (j j' : Fin X.1.loops) : (F.loop j' : Fin F.n) = F.loop j ↔ j' = j :=
    ⟨fun h => F.loop.injective (Subtype.ext h), fun h => h ▸ rfl⟩
  constructor
  · rintro ⟨Φ, e, ⟨hsm, h0, h1, hlev⟩, -, hd, hl, hld, hdl⟩
    obtain ⟨rfl, hdart⟩ := carriesDart_iff_of_carrier_eq F Φ e (fun i => (hsm i).continuous) h0 h1
      fun t ht => Set.ext fun x => (hlev t ht x).symm
    exact ⟨fun d d' => (hd d d').trans (hdart d d'), fun j j' => (hl j j').trans (hloop j j'),
      fun j d h => F.comp_ne_loop d j ((hld j d).1 h),
      fun d j h => F.comp_ne_loop d j ((hdl d j).1 h).symm⟩
  · rintro ⟨hd, hl, hld, hdl⟩
    obtain ⟨Φ, e, hT, hp, hd', hl', hld', hdl'⟩ := isPlanarIsotopy_cylinder F
    exact ⟨Φ, e, hT, hp, fun d d' => (hd d d').trans (eq_comm.trans (hd' d d')),
      fun j j' => (hl j j').trans (eq_comm.trans (hl' j j')),
      fun j d => (iff_of_false (hld j d) not_false).trans (hld' j d),
      fun d j => (iff_of_false (hdl d j) not_false).trans (hdl' d j)⟩

/-- Property. A planar isotopy joins frames with the same number of components; and when its
surface is the product of the first link with the interval of the times, so that nothing moves,
every free loop of the code stands for the same closed curve in the two frames, whatever the
numbers of that curve in the two links are. -/
theorem IsPlanarIsotopy.range_loop_eq {F G : Frame X} {I : LinkCobordism F.link G.link}
    (h : IsPlanarIsotopy F G I) :
    F.n = G.n ∧ ((∀ x t, (x, t) ∈ I.carrier ↔ x ∈ F.link.carrier) → ∀ j,
      Set.range (G.link (G.loop j)) = Set.range (F.link (F.loop j))) := by
  obtain ⟨Φ, e, ⟨hsm, h0, h1, hlev⟩, -, -, hl, -⟩ := h
  refine ⟨Fin.equiv_iff_eq.1 ⟨e⟩, fun hI j => ?_⟩
  have hj : (G.loop j : Fin G.n) = e (F.loop j) := (hl j j).1 rfl
  have hr : Set.range (G.link (e (F.loop j))) = Set.range (Φ 1 (F.loop j)) :=
    congrArg Set.range (funext fun θ => (h1 _ θ).symm)
  rw [hj, hr]
  refine F.link.range_eq_of_carrier_eq Φ (fun i => (hsm i).continuous) h0 (fun t ht => ?_) _
  ext x
  rw [← hlev t ht x, hI]

/-- Property. An elementary cobordism of a step shows the step: the planar isotopies before and
after it may be product cobordisms. -/
theorem MovieStep.IsRealizedBy.isShownBy {s : MovieStep X Y} {F : Frame X} {G : Frame Y}
    {E : LinkCobordism F.link G.link} (h : s.IsRealizedBy F G E) : s.IsShownBy F G E :=
  ⟨F, G, LinkCobordism.cylinder F.link, E, LinkCobordism.cylinder G.link,
    isPlanarIsotopy_cylinder F, h, isPlanarIsotopy_cylinder G,
    (LinkCobordism.isotopic_cylinder_stack E).trans (LinkCobordism.isotopic_stack_cylinder _)⟩

/-- Property. A cobordism isotopic to one that shows a step shows the step too. -/
theorem MovieStep.IsShownBy.of_isotopic {s : MovieStep X Y} {F : Frame X} {G : Frame Y}
    {E E' : LinkCobordism F.link G.link} (h : s.IsShownBy F G E) (hE : E'.IsotopicB E) :
    s.IsShownBy F G E' := by
  obtain ⟨F', G', I, E₀, I', h1, h2, h3, h4⟩ := h
  exact ⟨F', G', I, E₀, I', h1, h2, h3, hE.trans h4⟩

/-- Property. A planar isotopy shows the isotopy step that relates every dart and every free
loop to itself: an isotopy step needs no event. -/
theorem IsPlanarIsotopy.isShownBy {F G : Frame X} {I : LinkCobordism F.link G.link}
    (h : IsPlanarIsotopy F G I) :
    MovieStep.IsShownBy (X := X) (Y := X)
      (MoveKind.isotopy, Eq, Eq, fun _ _ => False, fun _ _ => False) F G I :=
  MovieStep.IsRealizedBy.isShownBy (s := (MoveKind.isotopy, Eq, Eq, fun _ _ => False,
    fun _ _ => False)) h

/-- Example. The movie with one frame and no step presents the product cobordism of the link of
its frame, with no other frame listed. -/
theorem represents_nil_cylinder (F : Frame X) :
    (Movie.nil X).Represents F [] F (LinkCobordism.cylinder F.link) :=
  (Movie.represents_nil F F [] _).2 ⟨rfl, rfl, LinkCobordism.IsotopicB.refl _⟩

/-- Failing example. The movie with one frame and no step has only that frame: it presents no
cobordism between two different frames, and none with a frame listed. -/
theorem not_represents_nil_of_ne (F₀ F₁ : Frame X)
    (J : List (Σ Y : Σ P : PD, P.Orientation, Frame Y))
    (S : LinkCobordism F₀.link F₁.link) (h : F₀ ≠ F₁ ∨ J ≠ []) :
    ¬ (Movie.nil X).Represents F₀ J F₁ S := by
  rw [Movie.represents_nil]
  rintro ⟨hJ, hF, -⟩
  exact h.elim (· hF) (· hJ)

/-- Property. In a movie with one frame and no step nothing happens: the surface of a cobordism
that it presents is homeomorphic to the product of the link of that frame with the interval of
the times. -/
theorem nonempty_homeomorph_of_represents_nil {F : Frame X}
    {J : List (Σ Y : Σ P : PD, P.Orientation, Frame Y)} {S : LinkCobordism F.link F.link}
    (h : (Movie.nil X).Represents F J F S) :
    Nonempty (S.surface ≃ₜ (LinkCobordism.cylinder F.link).surface) := by
  obtain ⟨-, _, hS⟩ := (Movie.represents_nil F F J S).1 h
  exact LinkCobordism.IsotopicB.nonempty_homeomorph_surface hS

/-- The codes of a movie between its first and its last code, in their order. -/
def Movie.innerCodes : {X Z : Σ P : PD, P.Orientation} → Movie X Z →
    List (Σ P : PD, P.Orientation)
  | _, _, @Quiver.Path.nil _ movieQuiver _ => []
  | _, _, @Quiver.Path.cons _ movieQuiver _ _ _ (@Quiver.Path.nil _ movieQuiver _) _ => []
  | _, _, @Quiver.Path.cons _ movieQuiver _ Y _ (@Quiver.Path.cons _ movieQuiver _ _ _ m s') _ =>
    Movie.innerCodes (@Quiver.Path.cons _ movieQuiver _ _ _ m s') ++ [Y]

/-- Value. The frames listed with a movie that presents a cobordism are frames of the codes of
the movie between its first and its last code, one for each of them, in their order: with the
two end frames, the movie shows one frame for each of its codes. -/
theorem Movie.Represents.map_fst {m : Movie X Z} {F₀ : Frame X}
    {J : List (Σ Y : Σ P : PD, P.Orientation, Frame Y)} {F₁ : Frame Z}
    {S : LinkCobordism F₀.link F₁.link} (hm : m.Represents F₀ J F₁ S) :
    J.map Sigma.fst = m.innerCodes ∧
      J.length = @Quiver.Path.length _ movieQuiver _ _ m - 1 := by
  induction m generalizing J with
  | nil =>
    obtain ⟨rfl, -⟩ := (Movie.represents_nil F₀ F₁ J S).1 hm
    exact ⟨by rw [Movie.innerCodes]; rfl, rfl⟩
  | cons m s ih =>
    cases m with
    | nil =>
      obtain ⟨rfl, -⟩ := (Movie.represents_single s F₀ J F₁ S).1 hm
      exact ⟨by rw [Movie.innerCodes]; rfl, rfl⟩
    | cons m s' =>
      obtain ⟨J', G, S₁, E, rfl, hm', -, -⟩ := (Movie.represents_snoc_snoc m s' s F₀ J F₁ S).1 hm
      obtain ⟨h1, h2⟩ := ih hm'
      refine ⟨?_, ?_⟩
      · rw [Movie.innerCodes, List.map_append, h1]
        rfl
      · rw [List.length_append, List.length_singleton, h2]
        rfl

/-- Failing example. A movie presents nothing when the number of frames listed between its two
ends is not the number of its codes between the first and the last: a movie of one step with a
frame listed, or a movie of two steps with no frame or with two frames listed. -/
theorem not_represents_of_length_ne {m : Movie X Z} {F₀ : Frame X}
    {J : List (Σ Y : Σ P : PD, P.Orientation, Frame Y)} {F₁ : Frame Z}
    (S : LinkCobordism F₀.link F₁.link)
    (h : J.length ≠ @Quiver.Path.length _ movieQuiver _ _ m - 1) : ¬ m.Represents F₀ J F₁ S :=
  fun hm => h hm.map_fst.2

/-- Property. A movie that presents a cobordism presents every cobordism isotopic to it, with
the same frames. -/
theorem Movie.Represents.of_isotopic {m : Movie X Z} {F₀ : Frame X}
    {J : List (Σ Y : Σ P : PD, P.Orientation, Frame Y)} {F₁ : Frame Z}
    {S S' : LinkCobordism F₀.link F₁.link} (hm : m.Represents F₀ J F₁ S) (h : S'.IsotopicB S) :
    m.Represents F₀ J F₁ S' := by
  cases m with
  | nil =>
    obtain ⟨hJ, rfl, hS⟩ := (Movie.represents_nil F₀ F₁ J S).1 hm
    exact (Movie.represents_nil F₀ F₀ J S').2 ⟨hJ, rfl, h.trans hS⟩
  | cons m s =>
    cases m with
    | nil =>
      obtain ⟨hJ, hs⟩ := (Movie.represents_single s F₀ J F₁ S).1 hm
      exact (Movie.represents_single s F₀ J F₁ S').2 ⟨hJ, hs.of_isotopic h⟩
    | cons m s' =>
      obtain ⟨J', G, S₁, E, hJ, hm', hs, hS⟩ := (Movie.represents_snoc_snoc m s' s F₀ J F₁ S).1 hm
      exact (Movie.represents_snoc_snoc m s' s F₀ J F₁ S').2
        ⟨J', G, S₁, E, hJ, hm', hs, h.trans hS⟩

/-- Example. A movie of one step presents, with its two end frames and no frame between them,
every cobordism that shows the step; in particular every elementary cobordism of the step. -/
theorem Movie.represents_single_of_isShownBy {s : MovieStep X Y} {F₀ : Frame X} {F₁ : Frame Y}
    {E : LinkCobordism F₀.link F₁.link} (hs : s.IsShownBy F₀ F₁ E) :
    ((Movie.nil X).snoc s).Represents F₀ [] F₁ E :=
  (Movie.represents_single s F₀ [] F₁ E).2 ⟨rfl, hs⟩

/-- Property. A movie with at least one step followed by a step presents the stack of a cobordism that the movie
presents and of a cobordism that shows the step; the frame between the two is added to the
frames of the movie. -/
theorem Movie.Represents.snoc {m : Movie X Y} {s : MovieStep Y Z} {F₀ : Frame X}
    {J : List (Σ Y : Σ P : PD, P.Orientation, Frame Y)} {G : Frame Y}
    {F₁ : Frame Z} {S₁ : LinkCobordism F₀.link G.link} {E : LinkCobordism G.link F₁.link}
    (hm : m.Represents F₀ J G S₁) (hpos : 0 < @Quiver.Path.length _ movieQuiver _ _ m)
    (hs : s.IsShownBy G F₁ E) :
    (m.snoc s).Represents F₀ (J ++ [⟨Y, G⟩]) F₁ (S₁.stack E) := by
  cases m with
  | nil => exact absurd hpos (lt_irrefl 0)
  | cons m s' =>
    exact (Movie.represents_snoc_snoc m s' s F₀ _ F₁ _).2
      ⟨J, G, S₁, E, rfl, hm, hs, LinkCobordism.IsotopicB.refl _⟩

/-- Property. Movies compose as cobordisms do: a movie followed by a second movie, both with steps, presents the
stack of a cobordism that the first movie presents and of one that the second presents, with the
frames of the first movie, the frame at which the two are joined, and the frames of the second
movie. -/
theorem Movie.Represents.comp {m : Movie X Y} {m' : Movie Y Z} {F₀ : Frame X} {F₁ : Frame Y}
    {F₂ : Frame Z} {J J' : List (Σ Y : Σ P : PD, P.Orientation, Frame Y)}
    {S : LinkCobordism F₀.link F₁.link} {S' : LinkCobordism F₁.link F₂.link}
    (hm : m.Represents F₀ J F₁ S) (hm' : m'.Represents F₁ J' F₂ S')
    (hpos : 0 < @Quiver.Path.length _ movieQuiver _ _ m)
    (hpos' : 0 < @Quiver.Path.length _ movieQuiver _ _ m') :
    Movie.Represents (@Quiver.Path.comp _ movieQuiver _ _ _ m m') F₀ (J ++ ⟨Y, F₁⟩ :: J') F₂
      (S.stack S') := by
  induction m' generalizing J' with
  | nil => exact absurd hpos' (lt_irrefl 0)
  | cons m'' s ih =>
    cases m'' with
    | nil =>
      obtain ⟨rfl, hs⟩ := (Movie.represents_single s F₁ J' F₂ S').1 hm'
      exact hm.snoc hpos hs
    | cons m'' s' =>
      obtain ⟨J'', G, S₁, E, rfl, hm'', hs, hS'⟩ :=
        (Movie.represents_snoc_snoc m'' s' s F₁ J' F₂ S').1 hm'
      have h := ((ih hm'' (Nat.succ_pos _)).snoc (Nat.succ_pos _) hs).of_isotopic
        ((hS'.stack_right S).trans (LinkCobordism.isotopic_stack_assoc S S₁ E).symm)
      rwa [List.append_assoc, List.cons_append] at h

/-- Property. Composition of movies goes to stacking of cobordisms for every two movies, those of a
single frame too: with some frames between its ends, the composite presents the stack of what the
two present. -/
theorem Movie.Represents.exists_comp {m : Movie X Y} {m' : Movie Y Z} {F₀ : Frame X} {F₁ : Frame Y}
    {F₂ : Frame Z} {J J' : List (Σ Y : Σ P : PD, P.Orientation, Frame Y)}
    {S : LinkCobordism F₀.link F₁.link} {S' : LinkCobordism F₁.link F₂.link}
    (hm : m.Represents F₀ J F₁ S) (hm' : m'.Represents F₁ J' F₂ S') :
    ∃ J'', Movie.Represents (@Quiver.Path.comp _ movieQuiver _ _ _ m m') F₀ J'' F₂
      (S.stack S') := by
  rcases m' with _ | ⟨m', s'⟩
  · obtain ⟨-, rfl, hS'⟩ := (Movie.represents_nil _ _ _ _).1 hm'
    exact ⟨J, hm.of_isotopic
      ((hS'.stack_right S).trans (LinkCobordism.isotopic_stack_cylinder S).symm)⟩
  rcases m with _ | ⟨m, s⟩
  · obtain ⟨-, rfl, hS⟩ := (Movie.represents_nil _ _ _ _).1 hm
    refine ⟨J', ?_⟩
    rw [@Quiver.Path.nil_comp _ movieQuiver]
    exact hm'.of_isotopic
      ((hS.stack_left S').trans (LinkCobordism.isotopic_cylinder_stack S').symm)
  exact ⟨_, hm.comp hm' (Nat.succ_pos _) (Nat.succ_pos _)⟩

/-- Example. The movie with one isotopy step whose relations are the identity on the darts and
on the free loops, and empty between loops and darts, presents the product cobordism, with no
frame between its two ends.  So the product cobordism of the link of every frame is also
presented by a movie that shows that frame twice. -/
theorem represents_isotopy_cylinder (F : Frame X) :
    ((Movie.nil X).snoc
        (MoveKind.isotopy, Eq, Eq, fun _ _ => False, fun _ _ => False)).Represents F [] F
      (LinkCobordism.cylinder F.link) :=
  Movie.represents_single_of_isShownBy (isPlanarIsotopy_cylinder F).isShownBy

/-- Example. Raising a link is a planar isotopy, and it is not a product.  Let `F` be a frame
and `c` a height.  The link of `F` translated by the vertical vector of length `c` is the link
of a frame `G` with the crossings of `F` and with the darts of the code at the same points, and
there is a link cobordism `I` from `F` to `G` whose level at the time `t` is the link of `F`
raised by `β t * c`, where `β 0 = 0` and `β 1 = 1`.  This cobordism is a planar isotopy from `F`
to `G`, as the diagram does not change, and the movie whose only step is the isotopy step with
the identity relations presents it, with no frame between `F` and `G`. -/
theorem exists_isPlanarIsotopy_raise (F : Frame X) (c : ℝ) :
    ∃ (G : Frame X) (I : LinkCobordism F.link G.link) (β : ℝ → ℝ),
      (∀ x, x ∈ G.link.carrier ↔ x - c • EuclideanSpace.single 2 1 ∈ F.link.carrier) ∧
        G.diagram.crossings = F.diagram.crossings ∧ (∀ d, G.dartPoint d = F.dartPoint d) ∧
        β 0 = 0 ∧ β 1 = 1 ∧
        (∀ x t, (x, t) ∈ I.carrier ↔
          x - (β t * c) • EuclideanSpace.single 2 1 ∈ F.link.carrier) ∧
        IsPlanarIsotopy F G I ∧
        ((Movie.nil X).snoc
          (MoveKind.isotopy, Eq, Eq, fun _ _ => False, fun _ _ => False)).Represents F [] G I := by
  set e : EuclideanSpace ℝ (Fin 3) := c • EuclideanSpace.single 2 1 with he
  -- a vertical translation does not change the projection, nor the order of the heights
  have hproj : ∀ (a : ℝ) (x : EuclideanSpace ℝ (Fin 3)), vertProj (x + a • e) = vertProj x := by
    intro a x
    simp [vertProj, he]
  have hD : ∀ a : ℝ, F.diagram.IsProjectionOf (F.link.translate (a • e)) := by
    intro a
    refine ⟨fun i t => ?_, fun i j s t h hs => ?_⟩
    · rw [Link.translate_apply, hproj]
      exact F.isProjectionOf.1 i t
    · rw [F.isProjectionOf.2 i j s t h hs, Link.translate_apply, Link.translate_apply]
      simp
  have hD1 : F.diagram.IsProjectionOf (F.link.translate e) := by
    have := hD 1
    rwa [one_smul] at this
  let G : Frame X := ⟨F.n, F.link.translate e, F.diagram, hD1, F.comp, F.par, F.isMarking, F.loop⟩
  have hI : IsPlanarIsotopy F G (LinkCobordism.translationTrack F.link e) := by
    refine ⟨fun t => F.link.translate (LinkCobordism.trackProfile t • e), Equiv.refl _,
      ⟨fun i => ((F.link.contDiff i).comp contDiff_snd).add
        ((LinkCobordism.contDiff_trackProfile.comp contDiff_fst).smul contDiff_const), ?_,
        fun i θ => ?_, fun _ _ _ => Iff.rfl⟩,
      fun t _ => ⟨F.diagram, hD _⟩, fun d d' => ?_, fun j j' => ?_, fun j d' => ?_,
      fun d j' => ?_⟩
    · ext i θ : 2
      rw [Link.translate_apply, LinkCobordism.trackProfile_of_le (by norm_num), zero_smul,
        add_zero]
    · rw [Link.translate_apply, LinkCobordism.trackProfile_of_ge (by norm_num), one_smul]
      rfl
    · rw [carriesDart_iff_of_vertProj_eq F G _ _ (fun _ _ => 0) (fun _ => continuousOn_const)
        (fun _ => rfl) (fun t _ i θ => by
          rw [Link.translate_apply, hproj, add_zero]
          exact (F.isProjectionOf.1 i θ).symm)
        (fun _ => rfl) (fun _ => (sub_zero _).symm)]
      exact eq_comm
    · constructor
      · rintro rfl
        rfl
      · intro h
        exact (F.loop.injective (Subtype.ext h)).symm
    · exact ⟨False.elim, fun h => F.comp_ne_loop d' j h⟩
    · exact ⟨False.elim, fun h => F.comp_ne_loop d j' h.symm⟩
  refine ⟨G, LinkCobordism.translationTrack F.link e, LinkCobordism.trackProfile,
    fun x => Link.mem_carrier_translate F.link e x, rfl, fun _ => rfl,
    LinkCobordism.trackProfile_of_le (by norm_num),
    LinkCobordism.trackProfile_of_ge (by norm_num), fun x t => ?_, hI,
    Movie.represents_single_of_isShownBy hI.isShownBy⟩
  rw [LinkCobordism.mem_translationTrack_carrier, he, smul_smul]

/-- Example. Renumbering the components of a link is a planar isotopy.  Let `F` be a frame and
`σ` a permutation of the numbers of the components of its link.  There is a frame `G` of the
same code whose link is the link of `F` with the number `σ i` given to its component `i`, with
every dart of the code at the same place and every free loop on the same closed curve; and the
product of the link of `F` with the interval of the times is a link cobordism `I` from `F` to
`G`.  This cobordism is a planar isotopy from `F` to `G`, and the movie whose only step is the
isotopy step with the identity relations presents it, with no frame between `F` and `G`.  So a
movie does not see how the components of the links of its frames are numbered. -/
theorem exists_isPlanarIsotopy_renumber (F : Frame X) (σ : Equiv.Perm (Fin F.n)) :
    ∃ (G : Frame X) (e : Fin F.n ≃ Fin G.n) (I : LinkCobordism F.link G.link),
      (∀ i, (e i : ℕ) = σ i) ∧ (∀ i θ, G.link (e i) θ = F.link i θ) ∧
        (∀ d, G.comp d = e (F.comp d) ∧ G.par d = F.par d) ∧
        (∀ j, (G.loop j : Fin G.n) = e (F.loop j)) ∧
        (∀ x t, (x, t) ∈ I.carrier ↔ x ∈ F.link.carrier) ∧
        IsPlanarIsotopy F G I ∧
        ((Movie.nil X).snoc
          (MoveKind.isotopy, Eq, Eq, fun _ _ => False, fun _ _ => False)).Represents F [] G I := by
  have hsymm : ∀ i, σ.symm (σ i) = i := σ.symm_apply_apply
  let G : Frame X := ⟨F.n, F.link.reindex σ.symm, F.diagram.reindex σ.symm,
    F.isProjectionOf.reindex σ.symm, fun d => σ (F.comp d), F.par, F.isMarking.reindex σ.symm,
    F.loop.trans (σ.subtypeEquiv fun i => by
      rw [PlaneDiagram.crossings_reindex, PlaneDiagram.reindex_apply, hsymm])⟩
  have hlink : ∀ i θ, G.link (σ i) θ = F.link i θ := fun i θ => by
    show F.link (σ.symm (σ i)) θ = F.link i θ
    rw [hsymm]
  let I : LinkCobordism F.link G.link := LinkCobordism.cylinderTo F.link G.link
    (F.link.carrier_reindex σ.symm).symm fun x => (F.link.velocityAt_reindex σ.symm x).symm
  have hI : IsPlanarIsotopy F G I := by
    refine ⟨fun _ => F.link, σ, ⟨fun i => (F.link.contDiff i).comp contDiff_snd, rfl,
      fun i θ => (hlink i θ).symm, fun _ _ _ => Iff.rfl⟩,
      fun _ _ => ⟨F.diagram, F.isProjectionOf⟩, fun d d' => ?_, fun j j' => ?_, fun j d' => ?_,
      fun d j' => ?_⟩
    · rw [carriesDart_iff_of_vertProj_eq F G _ σ (fun _ _ => 0) (fun _ => continuousOn_const)
        (fun _ => rfl) (fun _ _ i θ => by rw [add_zero]; exact (F.isProjectionOf.1 i θ).symm)
        (fun _ => rfl) (fun _ => (sub_zero _).symm)]
      exact eq_comm
    · constructor
      · rintro rfl
        rfl
      · intro h
        exact (F.loop.injective (Subtype.ext (σ.injective h))).symm
    · exact ⟨False.elim, fun h => F.comp_ne_loop d' j (σ.injective h)⟩
    · exact ⟨False.elim, fun h => F.comp_ne_loop d j' (σ.injective h).symm⟩
  exact ⟨G, σ, I, fun _ => rfl, hlink, fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ _ => Iff.rfl, hI,
    Movie.represents_single_of_isShownBy hI.isShownBy⟩

/-- Example. Running the components of a link from other starting points is a planar isotopy.
Let `F` be a frame and `c i` a shift of the parameter of the component `i` of its link `L`.
There is a frame `G` of the same code whose link has the components `θ ↦ L i (θ + c i)`, with
the same numbers, every dart of the code on its component at the parameter shifted back, and
every free loop on its component; and the product of `L` with the interval of the times is a
link cobordism `I` from `F` to `G`.  This cobordism is a planar isotopy from `F` to `G`, in
which the components slide along themselves, and the movie whose only step is the isotopy step
with the identity relations presents it, with no frame between `F` and `G`.  So a movie does not
see from which points the components of the links of its frames are run. -/
theorem exists_isPlanarIsotopy_shift (F : Frame X) (c : Fin F.n → ℝ) :
    ∃ (G : Frame X) (e : Fin F.n ≃ Fin G.n) (I : LinkCobordism F.link G.link),
      (∀ i, (e i : ℕ) = i) ∧ (∀ i θ, G.link (e i) θ = F.link i (θ + c i)) ∧
        (∀ d, G.comp d = e (F.comp d) ∧ G.par d = F.par d - c (F.comp d)) ∧
        (∀ j, (G.loop j : Fin G.n) = e (F.loop j)) ∧
        (∀ x t, (x, t) ∈ I.carrier ↔ x ∈ F.link.carrier) ∧
        IsPlanarIsotopy F G I ∧
        ((Movie.nil X).snoc
          (MoveKind.isotopy, Eq, Eq, fun _ _ => False, fun _ _ => False)).Represents F [] G I := by
  have hfree : ∀ i, (∀ θ, F.diagram i θ ∉ F.diagram.crossings) ↔
      ∀ θ, (F.diagram.shift c) i θ ∉ (F.diagram.shift c).crossings := by
    intro i
    rw [PlaneDiagram.crossings_shift]
    constructor
    · intro hi θ
      exact hi (θ + c i)
    · intro hi θ
      have := hi (θ - c i)
      rwa [PlaneDiagram.shift_apply, sub_add_cancel] at this
  let G : Frame X := ⟨F.n, F.link.shift c, F.diagram.shift c, F.isProjectionOf.shift c, F.comp,
    fun d => F.par d - c (F.comp d), F.isMarking.shift c,
    F.loop.trans (Equiv.subtypeEquivRight hfree)⟩
  let I : LinkCobordism F.link G.link := LinkCobordism.cylinderTo F.link G.link
    (F.link.carrier_shift c).symm fun x => (F.link.velocityAt_shift c x).symm
  have h0 : LinkCobordism.trackProfile 0 = 0 := LinkCobordism.trackProfile_of_le (by norm_num)
  have h1 : LinkCobordism.trackProfile 1 = 1 := LinkCobordism.trackProfile_of_ge (by norm_num)
  have hI : IsPlanarIsotopy F G I := by
    refine ⟨fun t => F.link.shift fun i => LinkCobordism.trackProfile t * c i, Equiv.refl _,
      ⟨fun i => (F.link.contDiff i).comp (contDiff_snd.add
        ((LinkCobordism.contDiff_trackProfile.comp contDiff_fst).mul contDiff_const)), ?_,
        fun i θ => ?_, fun t _ x => ?_⟩,
      fun t _ => ⟨_, F.isProjectionOf.shift _⟩, fun d d' => ?_, fun j j' => ?_, fun j d' => ?_,
      fun d j' => ?_⟩
    · ext i θ : 2
      rw [Link.shift_apply, h0, zero_mul, add_zero]
    · show F.link i (θ + LinkCobordism.trackProfile 1 * c i) = F.link i (θ + c i)
      rw [h1, one_mul]
    · rw [Link.carrier_shift]
      exact Iff.rfl
    · rw [carriesDart_iff_of_vertProj_eq F G _ _ (fun t i => LinkCobordism.trackProfile t * c i)
        (fun _ => (LinkCobordism.contDiff_trackProfile.continuous.mul
          continuous_const).continuousOn)
        (fun _ => by rw [h0, zero_mul]) (fun t _ i θ => (F.isProjectionOf.1 i _).symm)
        (fun _ => rfl) (fun d => by
          show F.par d - c (F.comp d) = F.par d - LinkCobordism.trackProfile 1 * c (F.comp d)
          rw [h1, one_mul])]
      exact eq_comm
    · constructor
      · rintro rfl
        rfl
      · intro h
        exact (F.loop.injective (Subtype.ext h)).symm
    · exact ⟨False.elim, fun h => F.comp_ne_loop d' j h⟩
    · exact ⟨False.elim, fun h => F.comp_ne_loop d j' h.symm⟩
  exact ⟨G, Equiv.refl _, I, fun _ => rfl, fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl,
    fun _ _ => Iff.rfl, hI, Movie.represents_single_of_isShownBy hI.isShownBy⟩

/-- Property. A planar isotopy before an elementary cobordism of a step is not seen by the step:
the stack of a planar isotopy from `F` to `F'` and of an elementary cobordism of the step from
`F'` to `G` shows the step from `F` to `G`.  So a piece of a movie need not be the elementary
cobordism itself. -/
theorem IsPlanarIsotopy.stack_isShownBy {s : MovieStep X Y} {F F' : Frame X} {G : Frame Y}
    {I : LinkCobordism F.link F'.link} {E : LinkCobordism F'.link G.link}
    (hI : IsPlanarIsotopy F F' I) (hE : s.IsRealizedBy F' G E) : s.IsShownBy F G (I.stack E) :=
  ⟨F', G, I, E, LinkCobordism.cylinder G.link, hI, hE, isPlanarIsotopy_cylinder G,
    LinkCobordism.isotopic_stack_cylinder _⟩

/-- Property. A planar isotopy after an elementary cobordism of a step is not seen by the step:
the stack of an elementary cobordism of the step from `F` to `G'` and of a planar isotopy from
`G'` to `G` shows the step from `F` to `G`. -/
theorem MovieStep.IsRealizedBy.stack_isShownBy {s : MovieStep X Y} {F : Frame X}
    {G' G : Frame Y} {E : LinkCobordism F.link G'.link} {I : LinkCobordism G'.link G.link}
    (hE : s.IsRealizedBy F G' E) (hI : IsPlanarIsotopy G' G I) : s.IsShownBy F G (E.stack I) :=
  ⟨F, G', LinkCobordism.cylinder F.link, E, I, isPlanarIsotopy_cylinder F, hE, hI,
    (LinkCobordism.isotopic_cylinder_stack E).stack_left I⟩

/-- Example. An event followed by a planar isotopy is one piece of a movie.  Let `E` be an
elementary cobordism of the step `s` from the frame `F` to the frame `G`, and `c` a height.
There are a frame `G'`, whose link is the link of `G` raised by `c`, and a link cobordism `I`
from `G` to `G'` such that the movie of the one step `s` presents the stack of `E` and `I`,
with the two frames `F` and `G'` and no frame between them. -/
theorem MovieStep.IsRealizedBy.exists_represents_stack_raise {s : MovieStep X Y} {F : Frame X}
    {G : Frame Y} {E : LinkCobordism F.link G.link} (hE : s.IsRealizedBy F G E) (c : ℝ) :
    ∃ (G' : Frame Y) (I : LinkCobordism G.link G'.link),
      (∀ x, x ∈ G'.link.carrier ↔ x - c • EuclideanSpace.single 2 1 ∈ G.link.carrier) ∧
        ((Movie.nil X).snoc s).Represents F [] G' (E.stack I) := by
  obtain ⟨G', I, β, hG', -, -, -, -, -, hI, -⟩ := exists_isPlanarIsotopy_raise G c
  exact ⟨G', I, hG', Movie.represents_single_of_isShownBy (hE.stack_isShownBy hI)⟩

end Represents

section Reidemeister

variable {X Y : Σ P : PD, P.Orientation}

/-- Property. The codes that two frames joined by a Reidemeister step show differ by one
Reidemeister move of codes. -/
theorem IsReidemeisterStep.isReidemeisterMove {F : Frame X} {G : Frame Y}
    {E : LinkCobordism F.link G.link} {s : MovieStep X Y} (h : IsReidemeisterStep F G E s) :
    X.1.IsReidemeisterMove Y.1 := by
  obtain ⟨Φ, e, D, c, r, t₀, ⟨-, -, hΦ1, -⟩, hD, -, -, -, -, hmove, -⟩ := h
  obtain ⟨n, L, D₀, hD₀, comp, par, hm, loop⟩ := F
  obtain ⟨n', L', D₁, hD₁, comp', par', hm', loop'⟩ := G
  dsimp only at e hΦ1 hD hmove D Φ
  obtain rfl : n = n' := Fin.equiv_iff_eq.1 ⟨e⟩
  have hL : Φ 1 = L'.reindex e := Link.ext fun i θ => hΦ1 i θ
  rw [hL] at hD
  have hDD : D = D₁.reindex e := hD.diagram_eq (hD₁.reindex e)
  subst hDD
  have hmv : D₀.IsReidemeisterMove (D₁.reindex e) := by
    rcases hmove with ⟨i, a, b, u, v, h | h⟩ | ⟨i, j, a, b, a', b', p, q, h | h⟩ |
      ⟨i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', h⟩
    · exact Or.inl (Or.inl ⟨c, r, i, a, b, u, v, h⟩)
    · exact Or.inl (Or.inr ⟨c, r, i, a, b, u, v, h⟩)
    · exact Or.inr (Or.inl (Or.inl ⟨c, r, i, j, a, b, a', b', p, q, h⟩))
    · exact Or.inr (Or.inl (Or.inr ⟨c, r, i, j, a, b, a', b', p, q, h⟩))
    · exact Or.inr (Or.inr ⟨c, r, i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', h⟩)
  exact hmv.isReidemeisterMove_of_presents ⟨comp, par, hm⟩ ⟨_, par', hm'.reindex e⟩

/-- Property. A Reidemeister move takes place over a round disc that contains no component of the
diagram, and nothing happens elsewhere: outside the vertical cylinder over the disc the surface is
the product of the first link with the interval of the times. -/
theorem IsReidemeisterStep.exists_disc {F : Frame X} {G : Frame Y}
    {E : LinkCobordism F.link G.link} {s : MovieStep X Y} (h : IsReidemeisterStep F G E s) :
    ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ),
      (∀ i, ∃ θ, F.link i θ ∉ vertCylinder (Metric.closedBall c r)) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, x ∉ vertCylinder (Metric.closedBall c r) →
          ((x, t) ∈ E.carrier ↔ x ∈ F.link.carrier) := by
  obtain ⟨Φ, e, D, c, r, t₀, hT, -, -, -, -, hcyl, hmove, -⟩ := h
  refine ⟨c, r, fun i => ?_, fun t ht x hx => (hT.2.2.2 t ht x).trans ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨θ, hθ, -⟩ := Published3.MoveDisc.exists_notMem_closedBall hmove i
    exact ⟨θ, fun h => hθ (by rwa [F.isProjectionOf.1 i θ])⟩
  · obtain ⟨i, θ, rfl⟩ := Set.mem_iUnion.1 h
    have hout : F.link i θ ∉ vertCylinder (Metric.closedBall c r) :=
      fun hin => hx ((hcyl t ht i θ).2 hin)
    exact Set.mem_iUnion.2 ⟨i, θ, ((hcyl t ht i θ).1 hout).symm⟩
  · obtain ⟨i, θ, rfl⟩ := Set.mem_iUnion.1 h
    exact Set.mem_iUnion.2 ⟨i, θ, (hcyl t ht i θ).1 hx⟩

/-- Property. While a Reidemeister move is made, a point of every component of the link stands
still. -/
theorem IsReidemeisterStep.exists_still {F : Frame X} {G : Frame Y}
    {E : LinkCobordism F.link G.link} {s : MovieStep X Y} (h : IsReidemeisterStep F G E s)
    (i : Fin F.n) : ∃ θ, ∀ t ∈ Set.Icc (0 : ℝ) 1, (F.link i θ, t) ∈ E.carrier := by
  obtain ⟨c, r, hout, hE⟩ := h.exists_disc
  obtain ⟨θ, hθ⟩ := hout i
  exact ⟨θ, fun t ht => (hE t ht _ hθ).2 (Set.mem_iUnion.2 ⟨i, θ, rfl⟩)⟩

/-- Failing example. No cobordism from a frame to itself is a Reidemeister step: a Reidemeister
move changes the plane diagram, and not only the numbers of its components.  The first two
moves change the number of crossings; and a third move that led to the same diagram with its
components numbered otherwise would exchange two circles that lie over the disc of the move,
where only the circle of the bottom strand may lie altogether. -/
theorem not_isReidemeisterStep_self (F : Frame X) (E : LinkCobordism F.link F.link)
    (s : MovieStep X X) : ¬ IsReidemeisterStep F F E s := by
  rintro ⟨Φ, e, D, c, r, t₀, ⟨-, -, hΦ1, -⟩, hD, -, -, -, hcyl, hmove, -⟩
  have hL : Φ 1 = F.link.reindex e := Link.ext fun i θ => hΦ1 i θ
  rw [hL] at hD
  have hDD : D = F.diagram.reindex e := hD.diagram_eq (F.isProjectionOf.reindex e)
  subst hDD
  have hcr := F.diagram.crossingNumber_reindex e
  rcases hmove with ⟨i, a, b, u, v, h | h⟩ | ⟨i, j, a, b, a', b', p, q, h | h⟩ |
    ⟨i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', h⟩
  · have h1 : F.diagram.IsOmega1 (F.diagram.reindex e) := Or.inl ⟨c, r, i, a, b, u, v, h⟩
    rcases h1.crossingNumber with h' | h' <;> omega
  · have h1 : F.diagram.IsOmega1 (F.diagram.reindex e) := Or.inr ⟨c, r, i, a, b, u, v, h⟩
    rcases h1.crossingNumber with h' | h' <;> omega
  · have h2 : F.diagram.IsOmega2 (F.diagram.reindex e) :=
      Or.inl ⟨c, r, i, j, a, b, a', b', p, q, h⟩
    rcases h2.crossingNumber with h' | h' <;> omega
  · have h2 : F.diagram.IsOmega2 (F.diagram.reindex e) :=
      Or.inr ⟨c, r, i, j, a, b, a', b', p, q, h⟩
    rcases h2.crossingNumber with h' | h' <;> omega
  · -- the numbering is not changed
    have h1I : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have he : ∀ l, e l = l := by
      intro l
      by_contra hne
      have hin : ∀ θ, F.diagram l θ ∈ Metric.closedBall c r := by
        intro θ
        by_contra hout
        have h' := (hcyl 1 h1I l θ).1 (fun hmem => hout (by
          rw [F.isProjectionOf.1 l θ]
          exact hmem))
        rw [hΦ1] at h'
        exact hne (F.link.injective h').1
      have hin' : ∀ θ, F.diagram (e l) θ ∈ Metric.closedBall c r := by
        intro θ
        have h' := (hcyl 1 h1I l θ).2 (by
          show vertProj (F.link l θ) ∈ Metric.closedBall c r
          rw [← F.isProjectionOf.1 l θ]
          exact hin θ)
        rw [hΦ1] at h'
        rw [F.isProjectionOf.1 (e l) θ]
        exact h'
      obtain ⟨w, hw⟩ := h.exists_notMem_closedBall
      have hli : l ≠ i := fun hli => hw (hli ▸ hin w)
      have heli : e l ≠ i := fun heli => hw (heli ▸ hin' w)
      exact hne ((h.2.1.eq_bottom_of_forall_mem_closedBall hin' heli).trans
        (h.2.1.eq_bottom_of_forall_mem_closedBall hin hli).symm)
    have he1 : e = 1 := Equiv.ext he
    rw [he1, PlaneDiagram.reindex_one] at h
    exact h.ne rfl

end Reidemeister

section Birth

variable {X : Σ P : PD, P.Orientation}

/-- Failing example. No cobordism from a frame to itself is the birth of a circle: a birth adds
to the link a circle that was not there. -/
theorem not_isBirthStep_self (F : Frame X) (E : LinkCobordism F.link F.link)
    (s : MovieStep X X) : ¬ IsBirthStep F F E s := by
  rintro ⟨c, r, h, τ, ρ, hr, hτ0, hτ1, -, hin, hprof, -⟩
  obtain ⟨ε₀, hε₀, hbot⟩ := E.bottom'
  obtain ⟨ε₁, hε₁, htop⟩ := E.top'
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨hρ1, hρ1'⟩ := (hprof 1 h1).2 hτ1
  have hρ0 := (hprof 0 h0).1 hτ0
  set x : EuclideanSpace ℝ (Fin 3) := !₂[c 0 + Real.sqrt (ρ 1), c 1, h] with hx
  have hproj : vertProj x - c = !₂[Real.sqrt (ρ 1), 0] := by
    ext i
    fin_cases i <;> simp [vertProj, hx]
  have hnorm : ‖vertProj x - c‖ ^ 2 = ρ 1 := by
    rw [hproj, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, Real.sq_sqrt hρ1.le]
  have hxc : x ∈ vertCylinder (Metric.closedBall c r) := by
    show vertProj x ∈ Metric.closedBall c r
    rw [mem_closedBall_iff_norm]
    have : ‖vertProj x - c‖ ^ 2 ≤ r ^ 2 := by rw [hnorm]; exact hρ1'.le
    exact (abs_le_of_sq_le_sq' this hr.le).2
  have hx1 : (x, (1 : ℝ)) ∈ E.carrier := (hin 1 h1 x hxc).2 ⟨by simp [hx], hnorm⟩
  have hxL := ((htop 1 (by linarith)).1 x).1 hx1
  have hx0 : (x, (0 : ℝ)) ∈ E.carrier := ((hbot 0 hε₀).1 x).2 hxL
  have := ((hin 0 h0 x hxc).1 hx0).2
  linarith [sq_nonneg ‖vertProj x - c‖]

/-- Failing example. A movie whose only step is a birth does not lead from the frame of the
empty link to itself, whatever planar isotopies come before and after the birth: the empty code
has one frame only, and a birth adds a circle to the link. -/
theorem not_represents_birth_empty (hc : X.1.numCrossings = 0) (hl : X.1.loops = 0) (F : Frame X)
    (s : MovieStep X X) (hs : s.kind = MoveKind.birth)
    (J : List (Σ Y : Σ P : PD, P.Orientation, Frame Y)) (S : LinkCobordism F.link F.link) :
    ¬ ((Movie.nil X).snoc s).Represents F J F S := by
  intro hrep
  obtain ⟨-, F', G', I, E, I', -, hreal, -, -⟩ := (Movie.represents_single s F J F S).1 hrep
  obtain rfl : F' = G' := Frame.eq_of_empty hc hl F' G'
  simp only [MovieStep.IsRealizedBy, hs] at hreal
  exact not_isBirthStep_self F' E s hreal

/-- Failing example. No cobordism from a frame to itself is the death of a circle: a death
removes from the link a circle that was there. -/
theorem not_isDeathStep_self (F : Frame X) (E : LinkCobordism F.link F.link)
    (s : MovieStep X X) : ¬ IsDeathStep F F E s := by
  rintro ⟨c, r, h, τ, ρ, hr, hτ0, hτ1, -, hin, hprof, -⟩
  obtain ⟨ε₀, hε₀, hbot⟩ := E.bottom'
  obtain ⟨ε₁, hε₁, htop⟩ := E.top'
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨hρ0, hρ0'⟩ := (hprof 0 h0).1 hτ0
  have hρ1 := (hprof 1 h1).2 hτ1
  set x : EuclideanSpace ℝ (Fin 3) := !₂[c 0 + Real.sqrt (ρ 0), c 1, h] with hx
  have hproj : vertProj x - c = !₂[Real.sqrt (ρ 0), 0] := by
    ext i
    fin_cases i <;> simp [vertProj, hx]
  have hnorm : ‖vertProj x - c‖ ^ 2 = ρ 0 := by
    rw [hproj, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, Real.sq_sqrt hρ0.le]
  have hxc : x ∈ vertCylinder (Metric.closedBall c r) := by
    show vertProj x ∈ Metric.closedBall c r
    rw [mem_closedBall_iff_norm]
    have : ‖vertProj x - c‖ ^ 2 ≤ r ^ 2 := by rw [hnorm]; exact hρ0'.le
    exact (abs_le_of_sq_le_sq' this hr.le).2
  have hx0 : (x, (0 : ℝ)) ∈ E.carrier := (hin 0 h0 x hxc).2 ⟨by simp [hx], hnorm⟩
  have hxL := ((hbot 0 hε₀).1 x).1 hx0
  have hx1 : (x, (1 : ℝ)) ∈ E.carrier := ((htop 1 (by linarith)).1 x).2 hxL
  have := ((hin 1 h1 x hxc).1 hx1).2
  linarith [sq_nonneg ‖vertProj x - c‖]

/-- Value. A birth adds to the link one round circle at a constant height, which the link does
not meet: the link after the birth is the link before it together with that circle. -/
theorem IsBirthStep.carrier_eq {Y : Σ P : PD, P.Orientation} {F : Frame X} {G : Frame Y}
    {E : LinkCobordism F.link G.link} {s : MovieStep X Y} (hs : IsBirthStep F G E s) :
    ∃ (c : EuclideanSpace ℝ (Fin 2)) (a b : ℝ), 0 < b ∧
      G.link.carrier = F.link.carrier ∪ {x | x 2 = a ∧ ‖vertProj x - c‖ = b} ∧
      Disjoint F.link.carrier {x | x 2 = a ∧ ‖vertProj x - c‖ = b} := by
  obtain ⟨c, r, h, τ, ρ, hr, hτ0, hτ1, hout, hin, hprof, -⟩ := hs
  obtain ⟨ε₀, hε₀, hbot⟩ := E.bottom'
  obtain ⟨ε₁, hε₁, htop⟩ := E.top'
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨hρ1, hρ1'⟩ := (hprof 1 h1).2 hτ1
  have hρ0 := (hprof 0 h0).1 hτ0
  have hb : Real.sqrt (ρ 1) < r := (Real.sqrt_lt' hr).2 hρ1'
  have hcirc : ∀ x, ‖vertProj x - c‖ = Real.sqrt (ρ 1) →
      x ∈ vertCylinder (Metric.closedBall c r) := by
    intro x hx
    show vertProj x ∈ Metric.closedBall c r
    rw [mem_closedBall_iff_norm, hx]
    exact hb.le
  have hsq : ∀ x, ‖vertProj x - c‖ ^ 2 = ρ 1 ↔ ‖vertProj x - c‖ = Real.sqrt (ρ 1) := by
    intro x
    constructor
    · intro hx
      rw [← hx, Real.sqrt_sq (norm_nonneg _)]
    · intro hx
      rw [hx, Real.sq_sqrt hρ1.le]
  have hF : ∀ x ∈ F.link.carrier, x ∉ vertCylinder (Metric.closedBall c r) := by
    intro x hx hxc
    have := ((hin 0 h0 x hxc).1 (((hbot 0 hε₀).1 x).2 hx)).2
    linarith [sq_nonneg ‖vertProj x - c‖]
  refine ⟨c, h, Real.sqrt (ρ 1), Real.sqrt_pos.2 hρ1, ?_, ?_⟩
  · ext x
    rw [← (htop 1 (by linarith)).1 x]
    by_cases hxc : x ∈ vertCylinder (Metric.closedBall c r)
    · rw [hin 1 h1 x hxc, hsq]
      exact ⟨fun hx => Or.inr hx, fun hx => hx.resolve_left fun hx' => hF x hx' hxc⟩
    · rw [hout 1 h1 x hxc]
      exact ⟨fun hx => Or.inl hx, fun hx => hx.resolve_right fun hx' => hxc (hcirc x hx'.2)⟩
  · rw [Set.disjoint_left]
    intro x hx hx'
    exact hF x hx (hcirc x hx'.2)

/-- Value. A death removes from the link one round circle at a constant height: the link before
the death is the link after it together with that circle, which the link after it does not
meet. -/
theorem IsDeathStep.carrier_eq {Y : Σ P : PD, P.Orientation} {F : Frame X} {G : Frame Y}
    {E : LinkCobordism F.link G.link} {s : MovieStep X Y} (hs : IsDeathStep F G E s) :
    ∃ (c : EuclideanSpace ℝ (Fin 2)) (a b : ℝ), 0 < b ∧
      F.link.carrier = G.link.carrier ∪ {x | x 2 = a ∧ ‖vertProj x - c‖ = b} ∧
      Disjoint G.link.carrier {x | x 2 = a ∧ ‖vertProj x - c‖ = b} := by
  obtain ⟨c, r, h, τ, ρ, hr, hτ0, hτ1, hout, hin, hprof, -⟩ := hs
  obtain ⟨ε₀, hε₀, hbot⟩ := E.bottom'
  obtain ⟨ε₁, hε₁, htop⟩ := E.top'
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨hρ0, hρ0'⟩ := (hprof 0 h0).1 hτ0
  have hρ1 := (hprof 1 h1).2 hτ1
  have hb : Real.sqrt (ρ 0) < r := (Real.sqrt_lt' hr).2 hρ0'
  have hcirc : ∀ x, ‖vertProj x - c‖ = Real.sqrt (ρ 0) →
      x ∈ vertCylinder (Metric.closedBall c r) := by
    intro x hx
    show vertProj x ∈ Metric.closedBall c r
    rw [mem_closedBall_iff_norm, hx]
    exact hb.le
  have hsq : ∀ x, ‖vertProj x - c‖ ^ 2 = ρ 0 ↔ ‖vertProj x - c‖ = Real.sqrt (ρ 0) := by
    intro x
    constructor
    · intro hx
      rw [← hx, Real.sqrt_sq (norm_nonneg _)]
    · intro hx
      rw [hx, Real.sq_sqrt hρ0.le]
  have hG : ∀ x ∈ G.link.carrier, x ∉ vertCylinder (Metric.closedBall c r) := by
    intro x hx hxc
    have := ((hin 1 h1 x hxc).1 (((htop 1 (by linarith)).1 x).2 hx)).2
    linarith [sq_nonneg ‖vertProj x - c‖]
  have hGF : ∀ x, x ∉ vertCylinder (Metric.closedBall c r) →
      (x ∈ G.link.carrier ↔ x ∈ F.link.carrier) := by
    intro x hxc
    rw [← (htop 1 (by linarith)).1 x, hout 1 h1 x hxc]
  refine ⟨c, h, Real.sqrt (ρ 0), Real.sqrt_pos.2 hρ0, ?_, ?_⟩
  · ext x
    by_cases hxc : x ∈ vertCylinder (Metric.closedBall c r)
    · rw [← (hbot 0 hε₀).1 x, hin 0 h0 x hxc, hsq]
      exact ⟨fun hx => Or.inr hx, fun hx => hx.resolve_left fun hx' => hG x hx' hxc⟩
    · rw [← hGF x hxc]
      exact ⟨fun hx => Or.inl hx, fun hx => hx.resolve_right fun hx' => hxc (hcirc x hx'.2)⟩
  · rw [Set.disjoint_left]
    intro x hx hx'
    exact hG x hx (hcirc x hx'.2)

/-- Value. The kinds differ in what they do to the circles of the link: a birth adds one component
and a death takes one away. -/
theorem MovieStep.IsRealizedBy.n_eq_add_one {Y : Σ P : PD, P.Orientation} {F : Frame X}
    {G : Frame Y} {E : LinkCobordism F.link G.link} {s : MovieStep X Y}
    (h : s.IsRealizedBy F G E) :
    (s.kind = MoveKind.birth → G.n = F.n + 1) ∧ (s.kind = MoveKind.death → F.n = G.n + 1) := by
  unfold MovieStep.IsRealizedBy at h
  constructor <;> intro hk <;> rw [hk] at h
  · obtain ⟨c, a, b, hb, heq, hd⟩ := IsBirthStep.carrier_eq h
    exact Link.eq_add_one_of_carrier_eq_union_circle F.link G.link c hb heq hd
  · obtain ⟨c, a, b, hb, heq, hd⟩ := IsDeathStep.carrier_eq h
    exact Link.eq_add_one_of_carrier_eq_union_circle G.link F.link c hb heq hd

/-- Failing example. A birth and a death are no products: neither is the trace of a family of
links. -/
theorem MovieStep.IsRealizedBy.not_isTrace {Y : Σ P : PD, P.Orientation} {F : Frame X}
    {G : Frame Y} {E : LinkCobordism F.link G.link} {s : MovieStep X Y}
    (h : s.IsRealizedBy F G E) (hk : s.kind = MoveKind.birth ∨ s.kind = MoveKind.death)
    (Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n)
    (e : Fin F.n ≃ Fin G.n) : ¬ IsTrace F G E Φ e := by
  refine not_isTrace_of_ne ?_ Φ e
  rcases hk with hk | hk
  · have := h.n_eq_add_one.1 hk; omega
  · have := h.n_eq_add_one.2 hk; omega

/-- Property. A birth attaches one 0-handle: it has one exceptional time. The slices at all
earlier times are the first link, and the slice at every later time is a link with one component
more. So a birth, a death and a birth are never one step. -/
theorem IsBirthStep.exists_time {Y : Σ P : PD, P.Orientation} {F : Frame X} {G : Frame Y}
    {E : LinkCobordism F.link G.link} {s : MovieStep X Y} (hs : IsBirthStep F G E s) :
    ∃ τ ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (t < τ → {x | (x, t) ∈ E.carrier} = F.link.carrier) ∧
        (τ < t → ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (F.n + 1),
          L.carrier = {x | (x, t) ∈ E.carrier}) := by
  obtain ⟨c, r, h, τ, ρ, hr, hτ0, hτ1, hout, hin, hprof, -⟩ := hs
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hF : ∀ x ∈ F.link.carrier, x ∉ vertCylinder (Metric.closedBall c r) := by
    intro x hx hxc
    have := ((hin 0 h0 x hxc).1 ((FurtherTheory.MovieGeneric.mem_carrier_zero E x).2 hx)).2
    nlinarith [(hprof 0 h0).1 hτ0, sq_nonneg ‖vertProj x - c‖]
  refine ⟨τ, ⟨hτ0, hτ1⟩, fun t ht => ⟨fun hlt => ?_, fun hgt => ?_⟩⟩
  · ext x
    by_cases hx : x ∈ vertCylinder (Metric.closedBall c r)
    · refine iff_of_false (fun h' => ?_) fun h' => hF x h' hx
      have h2 := ((hin t ht x hx).1 h').2
      nlinarith [(hprof t ht).1 hlt, sq_nonneg ‖vertProj x - c‖]
    · exact hout t ht x hx
  · obtain ⟨hpos, hlt⟩ := (hprof t ht).2 hgt
    have hb : Real.sqrt (ρ t) ≤ r := (Real.sqrt_le_left hr.le).2 hlt.le
    have hcirc : ∀ x, ‖vertProj x - c‖ = Real.sqrt (ρ t) →
        x ∈ vertCylinder (Metric.closedBall c r) := fun x hx => by
      show vertProj x ∈ Metric.closedBall c r
      rw [mem_closedBall_iff_norm, hx]
      exact hb
    obtain ⟨N, L, D, -, hL⟩ := FurtherTheory.MovieGeneric.exists_union_circle F.isProjectionOf c h
      (Real.sqrt_pos.2 hpos) hb hF
    obtain rfl : N = F.n + 1 := Link.eq_add_one_of_carrier_eq_union_circle F.link L c
      (Real.sqrt_pos.2 hpos) hL (Set.disjoint_left.2 fun x hx hx' => hF x hx (hcirc x hx'.2))
    refine ⟨L, ?_⟩
    rw [hL]
    ext x
    have hsq : ‖vertProj x - c‖ ^ 2 = ρ t ↔ ‖vertProj x - c‖ = Real.sqrt (ρ t) := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt hpos.le]
    by_cases hx : x ∈ vertCylinder (Metric.closedBall c r)
    · simp only [Set.mem_union, Set.mem_ofPred_eq, hin t ht x hx, hsq]
      exact ⟨fun h' => h'.resolve_left fun h'' => hF x h'' hx, Or.inr⟩
    · simp only [Set.mem_union, Set.mem_ofPred_eq, hout t ht x hx]
      exact ⟨fun h' => h'.resolve_right fun h'' => hx (hcirc x h''.2), Or.inl⟩

/-- Property. A death attaches one 2-handle: it has one exceptional time. The slice at every
earlier time is a link with one component more than the last link, and the slices at all later
times are the last link. -/
theorem IsDeathStep.exists_time {Y : Σ P : PD, P.Orientation} {F : Frame X} {G : Frame Y}
    {E : LinkCobordism F.link G.link} {s : MovieStep X Y} (hs : IsDeathStep F G E s) :
    ∃ τ ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (t < τ → ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (G.n + 1),
          L.carrier = {x | (x, t) ∈ E.carrier}) ∧
        (τ < t → {x | (x, t) ∈ E.carrier} = G.link.carrier) := by
  obtain ⟨τ, hτ, h⟩ := hs.reverse.exists_time
  refine ⟨1 - τ, ⟨by linarith [hτ.2], by linarith [hτ.1]⟩, fun t ht => ?_⟩
  have hset : {x | (x, 1 - t) ∈ E.reverse.carrier} = {x | (x, t) ∈ E.carrier} := by
    ext x
    show (x, 1 - (1 - t)) ∈ E.carrier ↔ (x, t) ∈ E.carrier
    rw [sub_sub_cancel]
  obtain ⟨h₁, h₂⟩ := h (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [hset] at h₁ h₂
  exact ⟨fun hlt => h₂ (by linarith), fun hgt => h₁ (by linarith)⟩

end Birth

section BirthExample

/-- Value. The profile `Knot.capProfile` of the disc of a birth is negative before the time
`1 / 2`, positive after it, at most `2` up to the time `1`, and equal to `1` from the time
`3 / 5` on. -/
theorem capProfile_spec :
    (∀ t, t < 1 / 2 → capProfile t < 0) ∧ (∀ t, 1 / 2 < t → 0 < capProfile t) ∧
      (∀ t, t ≤ 1 → capProfile t ≤ 2) ∧ ∀ t, 3 / 5 ≤ t → capProfile t = 1 :=
  ⟨fun _ => capProfile_neg, fun _ => capProfile_pos, fun _ => capProfile_le_two,
    fun _ => capProfile_of_ge⟩

/-- Example. There are a frame of the empty link and a frame of the round unknot such that the
flat disc `x₂ = 0`, `x₀² + x₁² = ρ t`, with the profile `ρ` of `Knot.capProfile`, is the
elementary cobordism of a birth step from the first to the second, and the same disc turned
upside down, with `1 - t` for `t`, that of a death step from the second back to the first. -/
theorem exists_isRealizedBy_birth_death (o₀ : (Example.unlink 0).Orientation)
    (o₁ : (Example.unlink 1).Orientation) :
    ∃ (F₀ : Frame ⟨Example.unlink 0, o₀⟩) (F₁ : Frame ⟨Example.unlink 1, o₁⟩)
      (E : LinkCobordism F₀.link F₁.link) (E' : LinkCobordism F₁.link F₀.link)
      (b : MovieStep ⟨Example.unlink 0, o₀⟩ ⟨Example.unlink 1, o₁⟩)
      (d : MovieStep ⟨Example.unlink 1, o₁⟩ ⟨Example.unlink 0, o₀⟩),
      F₀.n = 0 ∧ HEq F₁.link Knot.unknot ∧ b.kind = MoveKind.birth ∧ d.kind = MoveKind.death ∧
        b.IsRealizedBy F₀ F₁ E ∧ d.IsRealizedBy F₁ F₀ E' ∧
        (∀ x t, (x, t) ∈ E.carrier ↔ x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = capProfile t) ∧
        ∀ x t, (x, t) ∈ E'.carrier ↔ x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = capProfile (1 - t) := by
  obtain ⟨comp₁, par₁, hm₁⟩ := PD.PresentsSanity.presents_unlink_one_roundPlane o₁
  have hcard₁ : (Example.unlink 1).loops =
      Nat.card {i : Fin 1 // ∀ θ, Example.roundPlane i θ ∉ Example.roundPlane.crossings} :=
    hm₁.2.2.2.2.2.2
  have hm₀ : (Example.unlink 0).IsMarking o₀ (PlaneExample.splitCircles 0)
      (fun d => d.1.elim0) (fun d => d.1.elim0) := by
    refine ⟨fun d => d.1.elim0, fun c => c.elim0, fun c => c.elim0, fun c => c.elim0, ?_,
      fun d => d.1.elim0, ?_⟩
    · rw [PlaneExample.crossings_splitCircles]
      exact ⟨fun c _ => c.elim0, fun c _ => c.elim0, fun p hp => hp.elim⟩
    · show 0 = Nat.card {i : Fin 0 //
        ∀ t, PlaneExample.splitCircles 0 i t ∉ (PlaneExample.splitCircles 0).crossings}
      simp
  set F₀ : Frame ⟨Example.unlink 0, o₀⟩ :=
    ⟨0, Knot.unlink 0, PlaneExample.splitCircles 0,
      PlaneDiagram.isProjectionOf_ofLinkInjective _ _ _, fun d => d.1.elim0, fun d => d.1.elim0,
      hm₀, (finCongr hm₀.2.2.2.2.2.2).trans (Finite.equivFin _).symm⟩ with hF₀
  set F₁ : Frame ⟨Example.unlink 1, o₁⟩ :=
    ⟨1, Knot.unknot, Example.roundPlane, Example.roundPlane_isProjectionOf_unknot, comp₁, par₁,
      hm₁, (finCongr hcard₁).trans (Finite.equivFin _).symm⟩ with hF₁
  set b : MovieStep ⟨Example.unlink 0, o₀⟩ ⟨Example.unlink 1, o₁⟩ :=
    (MoveKind.birth, fun d _ => d.1.elim0, fun j _ => j.elim0, fun j _ => j.elim0,
      fun d _ => d.1.elim0) with hb
  set d : MovieStep ⟨Example.unlink 1, o₁⟩ ⟨Example.unlink 0, o₀⟩ :=
    (MoveKind.death, fun d _ => d.1.elim0, fun _ j' => j'.elim0, fun _ d' => d'.1.elim0,
      fun d _ => d.1.elim0) with hd
  have hnorm : ∀ x : EuclideanSpace ℝ (Fin 3), ‖vertProj x - 0‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    intro x
    rw [sub_zero, EuclideanSpace.norm_sq_eq]
    simp [vertProj, Fin.sum_univ_two]
  have hball : ∀ x : EuclideanSpace ℝ (Fin 3), x 0 ^ 2 + x 1 ^ 2 ≤ 2 →
      x ∈ vertCylinder (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) := by
    intro x h
    show vertProj x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2
    rw [mem_closedBall_iff_norm]
    have h3 := hnorm x
    by_contra hcon
    nlinarith [norm_nonneg (vertProj x - 0), not_le.1 hcon]
  have hbirth : IsBirthStep F₀ F₁ capCobordism b := by
    refine ⟨0, 2, 0, 1 / 2, capProfile, two_pos, by norm_num, by norm_num, fun t ht x hx => ?_,
      fun t _ x _ => ?_, fun t ht => ⟨capProfile_neg, fun h => ⟨capProfile_pos h, ?_⟩⟩,
      fun d => d.1.elim0, fun j => j.elim0, fun j => j.elim0, fun d => d.1.elim0⟩
    · refine ⟨fun h => (hx (hball x ?_)).elim, fun h => (notMem_carrier_of_fin_zero _ x h).elim⟩
      have h1 : x 0 ^ 2 + x 1 ^ 2 = capProfile t := h.2
      rw [h1]
      exact capProfile_le_two ht.2
    · show (x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = capProfile t) ↔ _
      rw [hnorm]
    · have := capProfile_le_two ht.2
      linarith
  have hdeath : IsDeathStep F₁ F₀ cupCobordism d := by
    refine ⟨0, 2, 0, 1 / 2, fun t => capProfile (1 - t), two_pos, by norm_num, by norm_num,
      fun t ht x hx => ?_, fun t _ x _ => ?_,
      fun t ht => ⟨fun h => ⟨capProfile_pos (by linarith), ?_⟩,
        fun h => capProfile_neg (by linarith)⟩,
      fun d => d.1.elim0, fun _ j' => j'.elim0, fun _ d' => d'.1.elim0, fun d => d.1.elim0⟩
    · refine ⟨fun h => (hx (hball x ?_)).elim, fun h => (hx (hball x ?_)).elim⟩
      · rw [((mem_image_capFlip_iff x t).1 h).2]
        exact capProfile_le_two (by linarith [ht.1])
      · rw [(mem_carrier_unknot_iff.1 h).1]
        norm_num
    · show (x, t) ∈ capFlip '' capCarrier ↔ _
      rw [mem_image_capFlip_iff, hnorm]
    · have := capProfile_le_two (show 1 - t ≤ 1 by linarith [ht.1])
      show capProfile (1 - t) < 2 ^ 2
      linarith
  exact ⟨F₀, F₁, capCobordism, cupCobordism, b, d, rfl, HEq.rfl, rfl, rfl, hbirth, hdeath,
    fun x t => Iff.rfl, mem_image_capFlip_iff⟩

/-- Example. A flat disc is the birth of a circle: it is the elementary cobordism of a birth
step from a frame of the empty link to a frame of the round unknot, and the movie whose only
step is this birth presents the disc. -/
theorem exists_isBirthStep (o₀ : (Example.unlink 0).Orientation)
    (o₁ : (Example.unlink 1).Orientation) :
    ∃ (F₀ : Frame ⟨Example.unlink 0, o₀⟩) (F₁ : Frame ⟨Example.unlink 1, o₁⟩)
      (E : LinkCobordism F₀.link F₁.link)
      (s : MovieStep ⟨Example.unlink 0, o₀⟩ ⟨Example.unlink 1, o₁⟩),
      F₀.n = 0 ∧ HEq F₁.link Knot.unknot ∧ s.kind = MoveKind.birth ∧ s.IsRealizedBy F₀ F₁ E ∧
        (∀ x t, (x, t) ∈ E.carrier ↔ x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = capProfile t) ∧
        ((Movie.nil _).snoc s).Represents F₀ [] F₁ E := by
  obtain ⟨F₀, F₁, E, -, b, -, h0, h1, hb, -, hbE, -, hE, -⟩ :=
    exists_isRealizedBy_birth_death o₀ o₁
  exact ⟨F₀, F₁, E, b, h0, h1, hb, hbE, hE,
    Movie.represents_single_of_isShownBy hbE.isShownBy⟩

/-- Example. A birth beside a link: for every frame there is a birth step from a frame of the
same code, which adds a circle and is presented by the movie of that one step. -/
theorem exists_isRealizedBy_birth_beside {P : Σ Q : PD, Q.Orientation} (Z : Frame P) :
    ∃ (W : Σ Q : PD, Q.Orientation) (F : Frame P) (G : Frame W)
      (E : LinkCobordism F.link G.link) (s : MovieStep P W),
      s.kind = MoveKind.birth ∧ s.IsRealizedBy F G E ∧ F.n = Z.n ∧ G.n = Z.n + 1 ∧
        ((Movie.nil P).snoc s).Represents F [] G E := by
  let o₀ : (Example.unlink 0).Orientation :=
    ⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0, fun j => j.elim0⟩
  let o₁ : (Example.unlink 1).Orientation :=
    ⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0, fun _ => true⟩
  obtain ⟨F₀, F₁, E, -, b, -, h0, h1, hb, -, hbE, -, -, -⟩ :=
    exists_isRealizedBy_birth_death o₀ o₁
  have hn₁ : F₁.n = 1 := by
    have := hbE.n_eq_add_one.1 hb
    omega
  let W : Σ Q : PD, Q.Orientation := ⟨{ P.1 with loops := 1 + P.1.loops },
    ⟨P.2.out, P.2.out_edge, P.2.out_opp, Fin.addCases (fun _ => true) P.2.loopDir⟩⟩
  let u : CodeUnion ⟨Example.unlink 0, o₀⟩ P P :=
    { crossing := Equiv.emptySum (Fin 0) P.1.Crossing
      loop := Equiv.emptySum (Fin 0) (Fin P.1.loops)
      edge_inl := fun c => c.elim0
      edge_inr := fun _ _ => rfl
      isOver_inl := fun c => c.elim0
      isOver_inr := fun _ _ => rfl
      out_inl := fun c => c.elim0
      out_inr := fun _ _ => rfl }
  let u' : CodeUnion ⟨Example.unlink 1, o₁⟩ P W :=
    { crossing := Equiv.emptySum (Fin 0) P.1.Crossing
      loop := finSumFinEquiv
      edge_inl := fun c => c.elim0
      edge_inr := fun _ _ => rfl
      isOver_inl := fun c => c.elim0
      isOver_inr := fun _ _ => rfl
      out_inl := fun c => c.elim0
      out_inr := fun _ _ => rfl }
  obtain ⟨F, G, E', hF, hG, hs⟩ :=
    FurtherTheory.MovieEvents.exists_isRealizedBy_beside_move hbE u u' Z
  exact ⟨W, F, G, E', b.beside u u', hb, hs, by omega, by omega,
    Movie.represents_single_of_isShownBy hs.isShownBy⟩

end BirthExample

section DeathExample

/-- Example. The disc of the birth turned upside down is the death of a circle: it is the
elementary cobordism of a death step from a frame of the round unknot to a frame of the empty
link, and the movie whose only step is this death presents it. -/
theorem exists_isDeathStep (o₁ : (Example.unlink 1).Orientation)
    (o₀ : (Example.unlink 0).Orientation) :
    ∃ (F₁ : Frame ⟨Example.unlink 1, o₁⟩) (F₀ : Frame ⟨Example.unlink 0, o₀⟩)
      (E : LinkCobordism F₁.link F₀.link)
      (s : MovieStep ⟨Example.unlink 1, o₁⟩ ⟨Example.unlink 0, o₀⟩),
      HEq F₁.link Knot.unknot ∧ F₀.n = 0 ∧ s.kind = MoveKind.death ∧ s.IsRealizedBy F₁ F₀ E ∧
        (∀ x t, (x, t) ∈ E.carrier ↔ x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = capProfile (1 - t)) ∧
        ((Movie.nil _).snoc s).Represents F₁ [] F₀ E := by
  obtain ⟨F₀, F₁, -, E', -, d, h0, h1, -, hd, -, hdE, -, hE'⟩ :=
    exists_isRealizedBy_birth_death o₀ o₁
  exact ⟨F₁, F₀, E', d, h1, h0, hd, hdE, hE',
    Movie.represents_single_of_isShownBy hdE.isShownBy⟩

/-- Example. A movie of two steps: the birth of a circle followed by its death presents the
sphere made of the disc of the birth with the disc of the death stacked on it, a link cobordism
from the empty link to itself. -/
theorem exists_represents_birth_death (o₀ : (Example.unlink 0).Orientation)
    (o₁ : (Example.unlink 1).Orientation) :
    ∃ (F₀ : Frame ⟨Example.unlink 0, o₀⟩) (F₁ : Frame ⟨Example.unlink 1, o₁⟩)
      (E : LinkCobordism F₀.link F₁.link) (E' : LinkCobordism F₁.link F₀.link)
      (b : MovieStep ⟨Example.unlink 0, o₀⟩ ⟨Example.unlink 1, o₁⟩)
      (d : MovieStep ⟨Example.unlink 1, o₁⟩ ⟨Example.unlink 0, o₀⟩),
      b.kind = MoveKind.birth ∧ d.kind = MoveKind.death ∧
        (∀ x t, (x, t) ∈ E.carrier ↔ x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = capProfile t) ∧
        (∀ x t, (x, t) ∈ E'.carrier ↔ x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = capProfile (1 - t)) ∧
        (((Movie.nil _).snoc b).snoc d).Represents F₀ [⟨_, F₁⟩] F₀ (E.stack E') := by
  obtain ⟨F₀, F₁, E, E', b, d, -, -, hb, hd, hbE, hdE, hE, hE'⟩ :=
    exists_isRealizedBy_birth_death o₀ o₁
  exact ⟨F₀, F₁, E, E', b, d, hb, hd, hE, hE',
    (Movie.represents_single_of_isShownBy hbE.isShownBy).snoc Nat.one_pos
      hdE.isShownBy⟩

end DeathExample

section ReidemeisterExample

open Diagram.Witness

/-- Failing example. A surface whose levels are the knots `Knot.kinkFamily t`, in which the round
circle gets a kink, is the elementary cobordism of no isotopy step, whatever the frames of its
two ends and the relations of the step are: at the time when the kink appears the knot is not in
general position, as its tangent at the point `(0, 1, 0)` is vertical, so that no plane diagram
is the projection of a link with the points of that level. -/
theorem not_isIsotopyStep_of_levels_kinkFamily {X Y : Σ P : PD, P.Orientation} (F : Frame X)
    (G : Frame Y) (E : LinkCobordism F.link G.link)
    (hE : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ E.carrier ↔ x ∈ (kinkFamily t).carrier)
    (s : MovieStep X Y) : ¬ IsIsotopyStep F G E s := by
  rintro ⟨Φ, e, hT, hgen, -⟩
  obtain ⟨t, ht, hκ⟩ : ∃ t ∈ Set.Icc (1 / 3 : ℝ) (2 / 3),
      smoothStep (1 / 3) (2 / 3) t = 1 / 2 := by
    have h := intermediate_value_Icc (show (1 / 3 : ℝ) ≤ 2 / 3 by norm_num)
      (contDiff_smoothStep (1 / 3) (2 / 3)).continuous.continuousOn
    have hmem : (1 / 2 : ℝ) ∈ Set.Icc (smoothStep (1 / 3) (2 / 3) (1 / 3))
        (smoothStep (1 / 3) (2 / 3) (2 / 3)) := by
      rw [smoothStep_of_le (by norm_num) le_rfl, smoothStep_of_ge (by norm_num) le_rfl]
      constructor <;> norm_num
    exact h hmem
  have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨D, hD⟩ := hgen t ht01
  refine not_isProjectionOf_of_carrier_eq_kinkLink_half (Φ t) ?_ D hD
  ext x
  rw [← hT.2.2.2 t ht01 x, hE t ht01 x, kinkFamily, hκ]

/-- Failing example. A surface whose levels are knots `Knot.kinkLink (κ t)`, and which at two
different times passes through the knot `Knot.kinkLink (1 / 2)`, the one that is not in general
position, is the elementary cobordism of no Reidemeister step, whatever the frames of its two
ends and the relations of the step are: in a Reidemeister step the links are in general position
except at one time.  So a kink that is made, undone and made again is not one Reidemeister
move. -/
theorem not_isReidemeisterStep_of_levels_kinkLink_twice {X Y : Σ P : PD, P.Orientation}
    (F : Frame X) (G : Frame Y) (E : LinkCobordism F.link G.link) (κ : ℝ → ℝ)
    (hE : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ E.carrier ↔ x ∈ (kinkLink (κ t)).carrier)
    {t₁ t₂ : ℝ} (h₁ : t₁ ∈ Set.Icc (0 : ℝ) 1) (h₂ : t₂ ∈ Set.Icc (0 : ℝ) 1) (hne : t₁ ≠ t₂)
    (hκ₁ : κ t₁ = 1 / 2) (hκ₂ : κ t₂ = 1 / 2) (s : MovieStep X Y) :
    ¬ IsReidemeisterStep F G E s := by
  rintro ⟨Φ, e, D, c, r, t₀, hT, -, -, -, hreg, -⟩
  have key : ∀ t ∈ Set.Icc (0 : ℝ) 1, κ t = 1 / 2 → t = t₀ := by
    intro t ht hκ
    by_contra hne'
    obtain ⟨D', hD'⟩ := (hreg t ht).2 hne'
    refine not_isProjectionOf_of_carrier_eq_kinkLink_half (Φ t) ?_ D' hD'
    ext x
    rw [← hT.2.2.2 t ht x, hE t ht x, hκ]
  exact hne ((key t₁ h₁ hκ₁).trans (key t₂ h₂ hκ₂).symm)

/-- Example. The first Reidemeister move as a step of a movie.  In the knots
`Knot.kinkFamily t`, which are the curves `s ↦ (cos s · φ t (sin s), sin s, cos s)` of `ℝ³` with
`φ t` going from the constant `1` to a function that changes its sign at `1 / 2`, the round
circle of the plane gets a kink at its top, inside a round disc.  Their trace is a link
cobordism `E` whose level at every time `t` is the knot of that time.  It is the elementary
cobordism of a Reidemeister step from a frame of the first knot, whose diagram has no crossing
and shows the code with one free loop, to a frame of the last knot, whose diagram has the one
crossing `(0, 1 / 2)`; and the movie whose only step is this Reidemeister move presents `E`.
The knot of the time `t` is in general position exactly when `t` is not `1 / 2`: at the time
`1 / 2`, when the kink appears, its tangent at the point `(0, 1, 0)` is vertical.  So `E` is the
elementary cobordism of no isotopy step. -/
theorem exists_isRealizedBy_reidemeister (o : (Example.unlink 1).Orientation) :
    ∃ (Y : Σ P : PD, P.Orientation) (F : Frame ⟨Example.unlink 1, o⟩) (G : Frame Y)
      (E : LinkCobordism F.link G.link) (s : MovieStep ⟨Example.unlink 1, o⟩ Y),
      (∀ i θ, F.link i θ = !₂[Real.cos θ, Real.sin θ, Real.cos θ]) ∧
        F.diagram.crossings = ∅ ∧ G.diagram.crossings = {!₂[0, 1 / 2]} ∧
        s.kind = MoveKind.reidemeister ∧ s.IsRealizedBy F G E ∧
        (∀ s' : MovieStep ⟨Example.unlink 1, o⟩ Y,
          s'.kind = MoveKind.isotopy → ¬ s'.IsRealizedBy F G E) ∧
        (∀ x t, (x, t) ∈ E.carrier ↔ x ∈ (kinkFamily t).carrier) ∧
        (∀ t, (∃ D : PlaneDiagram 1, D.IsProjectionOf (kinkFamily t)) ↔ t ≠ 1 / 2) ∧
        ((Movie.nil _).snoc s).Represents F [] G E := by
  classical
  -- the two plane diagrams are the projections of the first and of the last knot of the family
  have e0 : kinkFamily 0 = kinkLink 0 := kinkFamily_of_le (by norm_num)
  have hp0 : (kinkDiagram false false true true).IsProjectionOf (kinkFamily 0) := by
    rw [e0]
    exact isProjectionOf_kinkLink false kinkMix_zero
  have hp1 : (kinkDiagram true false true true).IsProjectionOf (kinkFamily 1) := by
    rw [kinkFamily_of_ge (by norm_num)]
    exact isProjectionOf_kinkLink true kinkMix_one
  -- the codes placed on them
  obtain ⟨comp₀, par₀, hm₀⟩ := PD.PresentsSanity.presents_unlink_of_crossings_eq_empty
    (kinkDiagram false false true true) (crossings_kinkDiagram_false_false true true) o
  obtain ⟨P, o₁, comp₁, par₁, hm₁⟩ := PD.exists_presents (kinkDiagram true false true true)
  let F : Frame ⟨Example.unlink 1, o⟩ :=
    ⟨1, kinkFamily 0, kinkDiagram false false true true, hp0, comp₀, par₀, hm₀,
      (finCongr hm₀.2.2.2.2.2.2).trans (Finite.equivFin _).symm⟩
  let G : Frame ⟨P, o₁⟩ :=
    ⟨1, kinkFamily 1, kinkDiagram true false true true, hp1, comp₁, par₁, hm₁,
      (finCongr hm₁.2.2.2.2.2.2).trans (Finite.equivFin _).symm⟩
  -- the step relates what the family of knots carries to one another
  let s : MovieStep ⟨Example.unlink 1, o⟩ ⟨P, o₁⟩ :=
    ⟨MoveKind.reidemeister, fun d d' => CarriesDart F G kinkFamily (Equiv.refl _) d d',
      fun j j' => (G.loop j' : Fin G.n) = (F.loop j : Fin F.n),
      fun j d' => G.comp d' = (F.loop j : Fin F.n),
      fun d j' => (G.loop j' : Fin G.n) = F.comp d⟩
  have hs : s.IsRealizedBy F G kinkTrace := by
    show IsReidemeisterStep F G kinkTrace s
    refine ⟨kinkFamily, Equiv.refl _, kinkDiagram true false true true, kinkCentre, 197 / 100,
      1 / 2, ⟨contDiff_kinkFamily, rfl, fun i θ => rfl, fun t _ x => Iff.rfl⟩, hp1,
      by norm_num, by norm_num, fun t _ => exists_isProjectionOf_kinkFamily_iff t, ?_,
      Or.inl ⟨0, -kinkArc, kinkArc, Real.pi / 6, 5 * Real.pi / 6,
        Or.inl (PlaneDiagram.addsKink_kinkDiagram true true)⟩,
      ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩⟩
    intro t ht i θ
    have h := kinkLink_disc (smoothStep_nonneg (1 / 3) (2 / 3) t)
      (smoothStep_le_one (1 / 3) (2 / 3) t) i θ
    show (kinkFamily 0 i θ ∉ vertCylinder _ → kinkFamily t i θ = kinkFamily 0 i θ) ∧
      (kinkFamily 0 i θ ∈ vertCylinder _ → kinkFamily t i θ ∈ vertCylinder _)
    rw [e0]
    exact h
  -- no isotopy step: the levels of the surface are the knots of the family
  have hnot : ∀ s' : MovieStep ⟨Example.unlink 1, o⟩ ⟨P, o₁⟩,
      s'.kind = MoveKind.isotopy → ¬ s'.IsRealizedBy F G kinkTrace := fun s' hk hr =>
    not_isIsotopyStep_of_levels_kinkFamily F G kinkTrace (fun t _ x => Iff.rfl) s'
      (((isRealizedBy_iff s' F G kinkTrace).1 hk).1 hr)
  refine ⟨⟨P, o₁⟩, F, G, kinkTrace, s, fun i θ => ?_, crossings_kinkDiagram_false_false true true,
    crossings_kinkDiagram_true_false true true, rfl, hs, hnot, fun x t => Iff.rfl,
    exists_isProjectionOf_kinkFamily_iff,
    Movie.represents_single_of_isShownBy hs.isShownBy⟩
  show kinkFamily 0 i θ = _
  rw [e0, kinkLink_zero_apply]

end ReidemeisterExample

section BigonExample

open Diagram.Witness

/-- Example. The second Reidemeister move as a step of a movie.  The links `Knot.bigonFamily t`
have two components.  In the first link the component `i` is the circle of radius `1` about
`(8 i / 3, 0)` at the height `i`: the unit circle of the plane at the height `0`, and a circle
to its right at the height `1`.  In the course of the time the left part of the second circle
is pushed to the left, inside a round disc, until it reaches over the first circle.  The surface
that these links sweep out is a link cobordism `E`, and it is the elementary cobordism of a
Reidemeister step from a frame of the first link, whose diagram has no crossing and shows the
code with two free loops, to a frame of the last one: the diagram of the last frame is the
diagram of the first one with a strand pushed over another, and has the two crossings
`(1/2, √3/2)` and `(1/2, -√3/2)`.  The links of the family are in general position except at one
time, at which the two curves of the projection touch one another.  The movie whose only step is
this Reidemeister move presents `E`. -/
theorem exists_isRealizedBy_bigon (o : (Example.unlink 2).Orientation) :
    ∃ (Y : Σ P : PD, P.Orientation) (F : Frame ⟨Example.unlink 2, o⟩) (G : Frame Y)
      (E : LinkCobordism F.link G.link) (s : MovieStep ⟨Example.unlink 2, o⟩ Y)
      (D D' : PlaneDiagram 2),
      HEq F.link.toFun (fun (i : Fin 2) (θ : ℝ) =>
          (!₂[(i : ℕ) * (8 / 3) + Real.cos θ, Real.sin θ, (i : ℕ)] :
            EuclideanSpace ℝ (Fin 3))) ∧
        HEq F.diagram D ∧ HEq G.diagram D' ∧ D.crossings = ∅ ∧
        D'.crossings = {!₂[1 / 2, Real.sqrt 3 / 2], !₂[1 / 2, -(Real.sqrt 3 / 2)]} ∧
        (∃ c r a b a' b' p q, D.AddsBigon D' c r 1 0 a b a' b' p q) ∧
        s.kind = MoveKind.reidemeister ∧ s.IsRealizedBy F G E ∧
        (∀ x t, (x, t) ∈ E.carrier ↔ x ∈ (bigonFamily t).carrier) ∧
        (∃ t₀ : ℝ, 0 < t₀ ∧ t₀ < 1 ∧
          ∀ t, (∃ D : PlaneDiagram 2, D.IsProjectionOf (bigonFamily t)) ↔ t ≠ t₀) ∧
        ((Movie.nil _).snoc s).Represents F [] G E := by
  classical
  obtain ⟨t₀, ht₀, ht₁, hreg⟩ := exists_isProjectionOf_bigonFamily_iff
  -- the two plane diagrams are the projections of the first and of the last link of the family
  have e0 : bigonFamily 0 = bigonLink 0 le_rfl := bigonFamily_of_le (by norm_num)
  have hp0 : (bigonDiagram false true true).IsProjectionOf (bigonFamily 0) := by
    rw [e0]
    exact isProjectionOf_bigonLink false le_rfl bigonMix_zero
  have hp1 : (bigonDiagram true true true).IsProjectionOf (bigonFamily 1) := by
    rw [bigonFamily_of_ge (by norm_num)]
    exact isProjectionOf_bigonLink true zero_le_one bigonMix_one
  -- the codes placed on them
  obtain ⟨comp₀, par₀, hm₀⟩ := PD.PresentsSanity.presents_unlink_of_crossings_eq_empty
    (bigonDiagram false true true) (crossings_bigonDiagram_false true true) o
  obtain ⟨P, o₁, comp₁, par₁, hm₁⟩ := PD.exists_presents (bigonDiagram true true true)
  let F : Frame ⟨Example.unlink 2, o⟩ :=
    ⟨2, bigonFamily 0, bigonDiagram false true true, hp0, comp₀, par₀, hm₀,
      (finCongr hm₀.2.2.2.2.2.2).trans (Finite.equivFin _).symm⟩
  let G : Frame ⟨P, o₁⟩ :=
    ⟨2, bigonFamily 1, bigonDiagram true true true, hp1, comp₁, par₁, hm₁,
      (finCongr hm₁.2.2.2.2.2.2).trans (Finite.equivFin _).symm⟩
  -- the step relates what the family of links carries to one another
  let s : MovieStep ⟨Example.unlink 2, o⟩ ⟨P, o₁⟩ :=
    ⟨MoveKind.reidemeister, fun d d' => CarriesDart F G bigonFamily (Equiv.refl _) d d',
      fun j j' => (G.loop j' : Fin G.n) = (F.loop j : Fin F.n),
      fun j d' => G.comp d' = (F.loop j : Fin F.n),
      fun d j' => (G.loop j' : Fin G.n) = F.comp d⟩
  have hs : s.IsRealizedBy F G bigonTrace := by
    show IsReidemeisterStep F G bigonTrace s
    refine ⟨bigonFamily, Equiv.refl _, bigonDiagram true true true, bigonCentre, 5 / 3, t₀,
      ⟨contDiff_bigonFamily, rfl, fun i θ => rfl, fun t _ x => Iff.rfl⟩, hp1, ht₀, ht₁,
      fun t _ => hreg t, ?_,
      Or.inr (Or.inl ⟨1, 0, Real.pi / 2, 3 * Real.pi / 2, -(Real.pi / 2), Real.pi / 2,
        (2 * Real.pi / 3, Real.pi / 3), (4 * Real.pi / 3, -(Real.pi / 3)),
        Or.inl (PlaneDiagram.addsBigon_bigonDiagram true true)⟩),
      ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩⟩
    intro t ht i θ
    have h := bigonLink_disc (smoothStep_nonneg (1 / 3) (2 / 3) t)
      (smoothStep_le_one (1 / 3) (2 / 3) t) i θ
    show (bigonFamily 0 i θ ∉ vertCylinder _ → bigonFamily t i θ = bigonFamily 0 i θ) ∧
      (bigonFamily 0 i θ ∈ vertCylinder _ → bigonFamily t i θ ∈ vertCylinder _)
    rw [e0]
    exact h
  refine ⟨⟨P, o₁⟩, F, G, bigonTrace, s, bigonDiagram false true true,
    bigonDiagram true true true, heq_of_eq (funext fun i => funext fun θ => ?_), HEq.rfl,
    HEq.rfl, crossings_bigonDiagram_false true true, crossings_bigonDiagram_true true true,
    ⟨_, _, _, _, _, _, _, _, PlaneDiagram.addsBigon_bigonDiagram true true⟩, rfl, hs,
    fun x t => Iff.rfl, ⟨t₀, ht₀, ht₁, hreg⟩,
    Movie.represents_single_of_isShownBy hs.isShownBy⟩
  show bigonFamily 0 i θ = _
  rw [e0]
  fin_cases i
  · rw [show (⟨0, by norm_num⟩ : Fin 2) = 0 from rfl, bigonLink_zero_apply_zero]
    simp
  · rw [show (⟨1, by norm_num⟩ : Fin 2) = 1 from rfl, bigonLink_zero_apply_one]
    simp

end BigonExample

section TriangleExample

open Diagram.Witness

/-- Example. The third Reidemeister move as a step of a movie.  The links `Knot.triFamily t` have
three components at three different levels: two of them lie over two round circles of the plane
that cross one another, and the third over a closed curve with a straight part that crosses both
circles; in the course of the time the middle of this straight part is moved across a crossing
of the two circles, inside a round disc.  The surface that these links sweep out is a link
cobordism `E`, and it is the elementary cobordism of a Reidemeister step from a frame of the
first link to a frame of the last one: the diagram of the last frame is the diagram of the first
one with a strand moved across a crossing.  The links of the family are in general position
except at one time, at which the three curves of the projection pass through one point.  The
movie whose only step is this Reidemeister move presents `E`. -/
theorem exists_isRealizedBy_triangle :
    ∃ (X Y : Σ P : PD, P.Orientation) (F : Frame X) (G : Frame Y)
      (E : LinkCobordism F.link G.link) (s : MovieStep X Y) (D D' : PlaneDiagram 3),
      F.n = 3 ∧ HEq F.diagram D ∧ HEq G.diagram D' ∧
        (∃ c r a b a' b' a'' b'' x y z x' y' z',
          D.SlidesTriangle D' c r 2 1 0 a b a' b' a'' b'' x y z x' y' z') ∧
        s.kind = MoveKind.reidemeister ∧ s.IsRealizedBy F G E ∧
        (∀ x t, (x, t) ∈ E.carrier ↔ x ∈ (triFamily t).carrier) ∧
        (∃ t₀ : ℝ, 0 < t₀ ∧ t₀ < 1 ∧
          ∀ t, (∃ D : PlaneDiagram 3, D.IsProjectionOf (triFamily t)) ↔ t ≠ t₀) ∧
        ((Movie.nil _).snoc s).Represents F [] G E := by
  classical
  obtain ⟨t₀, ht₀, ht₁, hreg⟩ := exists_isProjectionOf_triFamily_iff
  -- the two plane diagrams are the projections of the first and of the last link of the family
  have e0 : triFamily 0 = triLink 0 := triFamily_of_le (by norm_num)
  have hp0 : (triDiagram false (Equiv.refl _)).IsProjectionOf (triFamily 0) := by
    rw [e0]
    exact isProjectionOf_triLink false triMixY_zero
  have hp1 : (triDiagram true (Equiv.refl _)).IsProjectionOf (triFamily 1) := by
    rw [triFamily_of_ge (by norm_num)]
    exact isProjectionOf_triLink true triMixY_one
  -- the codes placed on them
  obtain ⟨P₀, o₀, comp₀, par₀, hm₀⟩ := PD.exists_presents (triDiagram false (Equiv.refl _))
  obtain ⟨P₁, o₁, comp₁, par₁, hm₁⟩ := PD.exists_presents (triDiagram true (Equiv.refl _))
  let F : Frame ⟨P₀, o₀⟩ :=
    ⟨3, triFamily 0, triDiagram false (Equiv.refl _), hp0, comp₀, par₀, hm₀,
      (finCongr hm₀.2.2.2.2.2.2).trans (Finite.equivFin _).symm⟩
  let G : Frame ⟨P₁, o₁⟩ :=
    ⟨3, triFamily 1, triDiagram true (Equiv.refl _), hp1, comp₁, par₁, hm₁,
      (finCongr hm₁.2.2.2.2.2.2).trans (Finite.equivFin _).symm⟩
  -- the step relates what the family of links carries to one another
  let s : MovieStep ⟨P₀, o₀⟩ ⟨P₁, o₁⟩ :=
    ⟨MoveKind.reidemeister, fun d d' => CarriesDart F G triFamily (Equiv.refl _) d d',
      fun j j' => (G.loop j' : Fin G.n) = (F.loop j : Fin F.n),
      fun j d' => G.comp d' = (F.loop j : Fin F.n),
      fun d j' => (G.loop j' : Fin G.n) = F.comp d⟩
  have hs : s.IsRealizedBy F G triTrace := by
    show IsReidemeisterStep F G triTrace s
    refine ⟨triFamily, Equiv.refl _, triDiagram true (Equiv.refl _), triCentre,
      Real.sqrt (2 / 5), t₀,
      ⟨contDiff_triFamily, rfl, fun i θ => rfl, fun t _ x => Iff.rfl⟩, hp1, ht₀, ht₁,
      fun t _ => hreg t, ?_,
      Or.inr (Or.inr ⟨2, 1, 0, _, _, _, _, _, _, _, _, _, _, _, _,
        PlaneDiagram.slidesTriangle_triDiagram⟩),
      ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩⟩
    intro t ht i θ
    have h := triLink_disc (smoothStep_nonneg (1 / 3) (2 / 3) t)
      (smoothStep_le_one (1 / 3) (2 / 3) t) i θ
    show (triFamily 0 i θ ∉ vertCylinder _ → triFamily t i θ = triFamily 0 i θ) ∧
      (triFamily 0 i θ ∈ vertCylinder _ → triFamily t i θ ∈ vertCylinder _)
    rw [e0]
    exact h
  exact ⟨⟨P₀, o₀⟩, ⟨P₁, o₁⟩, F, G, triTrace, s, triDiagram false (Equiv.refl _),
    triDiagram true (Equiv.refl _), rfl, HEq.rfl, HEq.rfl,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, PlaneDiagram.slidesTriangle_triDiagram⟩, rfl, hs,
    fun x t => Iff.rfl, ⟨t₀, ht₀, ht₁, hreg⟩,
    Movie.represents_single_of_isShownBy hs.isShownBy⟩

end TriangleExample

section Saddle

variable {X Y : Σ P : PD, P.Orientation}

/-- Value. A saddle changes the link only over a compact region of the plane, the image of the
square by an affine bijection `e`.  Of the link before the saddle and the link after it, one
does not pass over the segment that joins the midpoints of the lower and the upper side of the
region, and the other passes over it exactly twice, inside the region and at the height of
the saddle. -/
theorem IsSaddleStep.carrier_spec {F : Frame X} {G : Frame Y}
    {E : LinkCobordism F.link G.link} {s : MovieStep X Y} (hs : IsSaddleStep F G E s) :
    ∃ (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) (h q₁ q₂ : ℝ),
      G.link.carrier \ vertCylinder (e '' unitSquare) =
          F.link.carrier \ vertCylinder (e '' unitSquare) ∧
        -1 < q₁ ∧ q₁ < q₂ ∧ q₂ < 1 ∧
        ((∀ q ∈ Set.Icc (-1 : ℝ) 1, ∀ x, vertProj x = e !₂[0, q] →
            x ∉ F.link.carrier ∧ (x ∈ G.link.carrier ↔ x 2 = h ∧ (q = q₁ ∨ q = q₂))) ∨
          ∀ q ∈ Set.Icc (-1 : ℝ) 1, ∀ x, vertProj x = e !₂[0, q] →
            x ∉ G.link.carrier ∧ (x ∈ F.link.carrier ↔ x 2 = h ∧ (q = q₁ ∨ q = q₂))) := by
  obtain ⟨e, h, τ, γ, hτ0, hτ1, hout, hin, -, hshape, -⟩ := hs
  obtain ⟨ε₀, hε₀, hbot⟩ := E.bottom'
  obtain ⟨ε₁, hε₁, htop⟩ := E.top'
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hF : ∀ x, (x, (0 : ℝ)) ∈ E.carrier ↔ x ∈ F.link.carrier := (hbot 0 hε₀).1
  have hG : ∀ x, (x, (1 : ℝ)) ∈ E.carrier ↔ x ∈ G.link.carrier := (htop 1 (by linarith)).1
  have hout' : G.link.carrier \ vertCylinder (e '' unitSquare) =
      F.link.carrier \ vertCylinder (e '' unitSquare) := by
    ext x
    simp only [Set.mem_sdiff]
    refine and_congr_left fun hxc => ?_
    rw [← hG x, hout 1 h1 x hxc]
  -- over the middle segment, the level at the time `t` is given by the zeros of the profile
  have key : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ Set.Icc (-1 : ℝ) 1, ∀ x, vertProj x = e !₂[0, q] →
      ((x, t) ∈ E.carrier ↔ x 2 = h ∧ γ q t = 0) := by
    intro t ht q hq01 x hx
    have hz : (!₂[0, q] : EuclideanSpace ℝ (Fin 2)) ∈ unitSquare := by
      refine ⟨by simp, ?_⟩
      simpa using abs_le.2 hq01
    have hxc : x ∈ vertCylinder (e '' unitSquare) := by
      show vertProj x ∈ e '' unitSquare
      rw [hx]
      exact Set.mem_image_of_mem _ hz
    rw [hin t ht x hxc]
    refine and_congr_right fun _ => ⟨?_, fun ht0 => ⟨!₂[0, q], hx.symm, by simpa using ht0.symm⟩⟩
    rintro ⟨z, hz1, hz2⟩
    have : z = !₂[0, q] := e.injective (hz1.trans hx)
    rw [this] at hz2
    simpa using hz2.symm
  rcases hshape with hA | hB
  · obtain ⟨q₁, q₂, hq1, hq, hq2, hγ⟩ := (hA 1 h1).2 hτ1
    refine ⟨e, h, q₁, q₂, hout', hq1, hq, hq2, Or.inl fun q hq01 x hx => ⟨fun hxF => ?_, ?_⟩⟩
    · exact ((hA 0 h0).1 hτ0 q hq01).ne' ((key 0 h0 q hq01 x hx).1 ((hF x).2 hxF)).2
    · rw [← hG x, key 1 h1 q hq01 x hx, (hγ q hq01).2]
  · obtain ⟨q₁, q₂, hq1, hq, hq2, hγ⟩ := (hB 0 h0).1 hτ0
    refine ⟨e, h, q₁, q₂, hout', hq1, hq, hq2, Or.inr fun q hq01 x hx => ⟨fun hxG => ?_, ?_⟩⟩
    · exact ((hB 1 h1).2 hτ1 q hq01).ne' ((key 1 h1 q hq01 x hx).1 ((hG x).2 hxG)).2
    · rw [← hF x, key 0 h0 q hq01 x hx, (hγ q hq01).2]

/-- Failing example. No cobordism from a frame to itself is a saddle: a saddle changes the way
in which the link passes over the middle of its region. -/
theorem not_isSaddleStep_self (F : Frame X) (E : LinkCobordism F.link F.link)
    (s : MovieStep X X) : ¬ IsSaddleStep F F E s := by
  intro hs
  obtain ⟨e, h, q₁, q₂, -, hq1, hq, hq2, hspec⟩ := hs.carrier_spec
  have hmem : q₁ ∈ Set.Icc (-1 : ℝ) 1 := ⟨hq1.le, by linarith⟩
  set x : EuclideanSpace ℝ (Fin 3) := !₂[e !₂[0, q₁] 0, e !₂[0, q₁] 1, h] with hx
  have hvx : vertProj x = e !₂[0, q₁] := by
    ext i
    fin_cases i <;> simp [vertProj, hx]
  have hx2 : x 2 = h := by simp [hx]
  rcases hspec with hA | hB
  · obtain ⟨hno, hyes⟩ := hA q₁ hmem x hvx
    exact hno (hyes.2 ⟨hx2, Or.inl rfl⟩)
  · obtain ⟨hno, hyes⟩ := hB q₁ hmem x hvx
    exact hno (hyes.2 ⟨hx2, Or.inl rfl⟩)

end Saddle

section SaddleExample

/-- Value. A positive constant profile runs through the square: the curve `p² = 1 / 2` is a pair
of vertical segments. -/
theorem isThroughProfile_const : IsThroughProfile fun _ => (1 / 2 : ℝ) := by
  intro q _
  norm_num

/-- Value. The profile `q² - 1 / 4` is cut: it is negative exactly between its zeros `-1 / 2`
and `1 / 2`, so that the curve `p² = q² - 1 / 4` is a hyperbola whose two branches turn back to
the lower and to the upper side of the square. -/
theorem isCutProfile_sq_sub : IsCutProfile fun q => q ^ 2 - 1 / 4 := by
  refine ⟨-1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, fun q _ => ⟨⟨fun h => ?_,
    fun h => ?_⟩, fun h => ?_, fun h => ?_⟩⟩
  · exact ⟨by nlinarith, by nlinarith⟩
  · show q ^ 2 - 1 / 4 < 0
    nlinarith [h.1, h.2]
  · have h1 : (q + 1 / 2) * (q - 1 / 2) = 0 := by
      have h2 : q ^ 2 - 1 / 4 = 0 := h
      linarith
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · show q ^ 2 - 1 / 4 = 0
    rcases h with rfl | rfl <;> norm_num

/-- Failing example. A profile that runs through the square is not cut: the two shapes of the
level of a saddle are different. -/
theorem not_isCutProfile_of_isThroughProfile {γ : ℝ → ℝ} (h : IsThroughProfile γ) :
    ¬ IsCutProfile γ := by
  rintro ⟨q₁, q₂, h1, h12, h2, hq⟩
  have hmem : q₁ ∈ Set.Icc (-1 : ℝ) 1 := ⟨h1.le, by linarith⟩
  have h0 : γ q₁ = 0 := (hq q₁ hmem).2.2 (Or.inl rfl)
  have hpos := h q₁ hmem
  linarith

/-- Value. The profile `γ` of the saddle.  Up to the time `1 / 4`, and at every time for
`|q| ≥ 3 / 4`, it is the profile `(4 - q²) / 16` of the ellipse `16 x₀² + x₁² = 4`.  On
`[-1, 1]` it is less than `1`; there it is positive before the time `1 / 2`, and after the time
`1 / 2` it is negative exactly between two of its zeros. -/
theorem saddleProfile_spec :
    (∀ q t, t ≤ 1 / 4 → saddleProfile q t = (4 - q ^ 2) / 16) ∧
      (∀ q t, 9 / 16 ≤ q ^ 2 → saddleProfile q t = (4 - q ^ 2) / 16) ∧
      (∀ q t, q ^ 2 ≤ 1 → saddleProfile q t < 1) ∧
      (∀ q t, q ^ 2 ≤ 1 → t < 1 / 2 → 0 < saddleProfile q t) ∧
      ∀ t, 1 / 2 < t → ∃ q₁ q₂ : ℝ, -1 < q₁ ∧ q₁ < q₂ ∧ q₂ < 1 ∧ ∀ q ∈ Set.Icc (-1 : ℝ) 1,
        (saddleProfile q t < 0 ↔ q₁ < q ∧ q < q₂) ∧ (saddleProfile q t = 0 ↔ q = q₁ ∨ q = q₂) :=
  ⟨fun q _ h => saddleProfile_of_le q h, fun _ t h => saddleProfile_of_le_sq h t,
    fun _ t h => saddleProfile_lt_one h t, fun _ _ h ht => saddleProfile_pos h ht,
    fun _ ht => exists_saddleProfile_zeros ht⟩

/-- Example. A saddle as a step of a movie.  The surface `x₂ = 0`, `x₀² = γ x₁ t`, with the
profile `γ` of `Knot.saddleProfile`, is a link cobordism `E` from the ellipse
`16 x₀² + x₁² = 4`, a knot, to a link with two components, a pair of ovals, the level of the
surface at the time `1`.  Both links lie in the plane `x₂ = 0` and are the links of frames
without crossings, which show the codes with one and with two free loops.  `E` is the elementary
cobordism of a saddle step between these frames, and the movie whose only step is this saddle
presents `E`.  In the square `[-1, 1]²` the level of `E` runs through at the time `0` and is
cut at the time `1`. -/
theorem exists_isRealizedBy_saddle (o₁ : (Example.unlink 1).Orientation)
    (o₂ : (Example.unlink 2).Orientation) :
    ∃ (F : Frame ⟨Example.unlink 1, o₁⟩) (G : Frame ⟨Example.unlink 2, o₂⟩)
      (E : LinkCobordism F.link G.link)
      (s : MovieStep ⟨Example.unlink 1, o₁⟩ ⟨Example.unlink 2, o₂⟩),
      F.n = 1 ∧ G.n = 2 ∧
        (∀ x, x ∈ F.link.carrier ↔ x 2 = 0 ∧ x 0 ^ 2 = (4 - x 1 ^ 2) / 16) ∧
        (∀ x, x ∈ G.link.carrier ↔ x 2 = 0 ∧ x 0 ^ 2 = saddleProfile (x 1) 1) ∧
        s.kind = MoveKind.saddle ∧ s.IsRealizedBy F G E ∧
        (∀ x t, (x, t) ∈ E.carrier ↔ x 2 = 0 ∧ x 0 ^ 2 = saddleProfile (x 1) t) ∧
        (IsThroughProfile fun q => saddleProfile q 0) ∧
        (IsCutProfile fun q => saddleProfile q 1) ∧
        ((Movie.nil _).snoc s).Represents F [] G E := by
  classical
  -- the two links lie in the plane, so their diagrams have no crossing
  obtain ⟨comp₁, par₁, hm₁⟩ := PD.PresentsSanity.presents_unlink_of_crossings_eq_empty
    (PlaneDiagram.ofLinkInjective saddleBottom
      (vertProj_deriv_ne_zero_of_flat _ saddleBottom_apply_two)
      (sameParam_of_vertProj_eq_of_flat _ saddleBottom_apply_two))
    (PlaneDiagram.crossings_ofLinkInjective _ _ _) o₁
  obtain ⟨comp₂, par₂, hm₂⟩ := PD.PresentsSanity.presents_unlink_of_crossings_eq_empty
    (PlaneDiagram.ofLinkInjective saddleTop
      (vertProj_deriv_ne_zero_of_flat _ saddleTop_apply_two)
      (sameParam_of_vertProj_eq_of_flat _ saddleTop_apply_two))
    (PlaneDiagram.crossings_ofLinkInjective _ _ _) o₂
  let F : Frame ⟨Example.unlink 1, o₁⟩ :=
    ⟨1, saddleBottom, _, PlaneDiagram.isProjectionOf_ofLinkInjective _ _ _, comp₁, par₁, hm₁,
      (finCongr hm₁.2.2.2.2.2.2).trans (Finite.equivFin _).symm⟩
  let G : Frame ⟨Example.unlink 2, o₂⟩ :=
    ⟨2, saddleTop, _, PlaneDiagram.isProjectionOf_ofLinkInjective _ _ _, comp₂, par₂, hm₂,
      (finCongr hm₂.2.2.2.2.2.2).trans (Finite.equivFin _).symm⟩
  -- the codes have no darts, and the step relates the free loops that are the same curve
  let s : MovieStep ⟨Example.unlink 1, o₁⟩ ⟨Example.unlink 2, o₂⟩ :=
    ⟨MoveKind.saddle, fun d _ => d.1.elim0,
      fun j j' => Set.range (F.diagram (F.loop j)) = Set.range (G.diagram (G.loop j')),
      fun _ d' => d'.1.elim0, fun d _ => d.1.elim0⟩
  have hs : s.IsRealizedBy F G saddleCobordism :=
    isSaddleStep_of_carrier_eq_saddleCarrier (F := F) (G := G) (s := s) rfl rfl
      ⟨fun d => d.1.elim0, fun _ _ => Iff.rfl, fun _ d' => d'.1.elim0, fun d => d.1.elim0⟩
  exact ⟨F, G, saddleCobordism, s, rfl, rfl, mem_carrier_saddleBottom_iff,
    fun x => mem_carrier_saddleTop_iff x (by norm_num), rfl, hs,
    mem_carrier_saddleCobordism_iff,
    fun q hq => saddleProfile_pos (by nlinarith [hq.1, hq.2]) (by norm_num),
    exists_saddleProfile_zeros (by norm_num),
    Movie.represents_single_of_isShownBy hs.isShownBy⟩

/-- Value. A saddle attaches a band: there is a saddle step whose elementary cobordism is
connected, with one circle at the bottom and two at the top, which no product is. -/
theorem exists_isRealizedBy_saddle_isConnected (o₁ : (Example.unlink 1).Orientation)
    (o₂ : (Example.unlink 2).Orientation) :
    ∃ (F : Frame ⟨Example.unlink 1, o₁⟩) (G : Frame ⟨Example.unlink 2, o₂⟩)
      (E : LinkCobordism F.link G.link)
      (s : MovieStep ⟨Example.unlink 1, o₁⟩ ⟨Example.unlink 2, o₂⟩),
      F.n = 1 ∧ G.n = 2 ∧ s.kind = MoveKind.saddle ∧ s.IsRealizedBy F G E ∧
        IsConnected E.surface := by
  obtain ⟨F, G, E, s, hF, hG, -, -, hk, hs, hE, -⟩ := exists_isRealizedBy_saddle o₁ o₂
  refine ⟨F, G, E, s, hF, hG, hk, hs, ?_⟩
  have : E.surface = saddleCobordism.surface := by
    ext ⟨x, t⟩
    simp only [LinkCobordism.surface, Set.mem_inter_iff, Set.mem_ofPred_eq, hE,
      mem_carrier_saddleCobordism_iff]
  rw [this]
  exact isConnected_surface_saddleCobordism

end SaddleExample

section OneStep

variable {X Y Z : Σ P : PD, P.Orientation}

/-- Value. The kinds of steps are five in number. -/
theorem card_moveKind : Nat.card MoveKind = 5 := by
  have e : MoveKind ≃ Fin 5 :=
    { toFun := fun k => match k with
        | .isotopy => 0
        | .reidemeister => 1
        | .birth => 2
        | .death => 3
        | .saddle => 4
      invFun := fun i => match i with
        | 0 => .isotopy
        | 1 => .reidemeister
        | 2 => .birth
        | 3 => .death
        | 4 => .saddle
      left_inv := fun k => by cases k <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  rw [Nat.card_congr e, Nat.card_fin]

/-- Property. Only an isotopy of the plane leads from a frame to itself: a step with an
elementary cobordism from a frame to the same frame is of the kind `MoveKind.isotopy`. -/
theorem MovieStep.IsRealizedBy.kind_eq_isotopy {F : Frame X} {E : LinkCobordism F.link F.link}
    {s : MovieStep X X} (h : s.IsRealizedBy F F E) : s.kind = MoveKind.isotopy := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := isRealizedBy_iff s F F E
  rcases moveKind_cases s.kind with hk | hk | hk | hk | hk
  · exact hk
  · exact absurd ((h2 hk).1 h) (not_isReidemeisterStep_self F E s)
  · exact absurd ((h3 hk).1 h) (not_isBirthStep_self F E s)
  · exact absurd ((h4 hk).1 h) (not_isDeathStep_self F E s)
  · exact absurd ((h5 hk).1 h) (not_isSaddleStep_self F E s)

/-- Failing example. A movie whose only step is a Reidemeister move, a birth, a death or a
saddle does not lead from the frame of the empty link to itself: if a movie with one step
presents a cobordism from that frame to itself, the step is of the kind `MoveKind.isotopy`.
The planar isotopies before and after the event do not help, as the empty code has one frame
only. -/
theorem kind_eq_isotopy_of_represents_empty (hc : X.1.numCrossings = 0) (hl : X.1.loops = 0)
    (F : Frame X) (s : MovieStep X X) (J : List (Σ Y : Σ P : PD, P.Orientation, Frame Y))
    (S : LinkCobordism F.link F.link) (h : ((Movie.nil X).snoc s).Represents F J F S) :
    s.kind = MoveKind.isotopy := by
  obtain ⟨-, F', G', I, E, I', -, hreal, -, -⟩ := (Movie.represents_single s F J F S).1 h
  obtain rfl : F' = G' := Frame.eq_of_empty hc hl F' G'
  exact hreal.kind_eq_isotopy

/-- Failing example. The sphere made of the discs of a birth and of a death, which the movie of
the birth of a circle followed by its death presents with the frame of the circle between its
two ends, is presented by no movie of one step from the frame of the empty link to itself,
whatever frames are listed with it: such a step is an isotopy of the plane, with planar
isotopies before and after it, and the surfaces that isotopies of the empty link sweep out have
no point. -/
theorem exists_represents_birth_death_not_represents_single
    (o₀ : (Example.unlink 0).Orientation) (o₁ : (Example.unlink 1).Orientation) :
    ∃ (F₀ : Frame ⟨Example.unlink 0, o₀⟩) (F₁ : Frame ⟨Example.unlink 1, o₁⟩)
      (b : MovieStep ⟨Example.unlink 0, o₀⟩ ⟨Example.unlink 1, o₁⟩)
      (d : MovieStep ⟨Example.unlink 1, o₁⟩ ⟨Example.unlink 0, o₀⟩)
      (S : LinkCobordism F₀.link F₀.link),
      b.kind = MoveKind.birth ∧ d.kind = MoveKind.death ∧
        (((Movie.nil _).snoc b).snoc d).Represents F₀ [⟨_, F₁⟩] F₀ S ∧
        ∀ (s : MovieStep ⟨Example.unlink 0, o₀⟩ ⟨Example.unlink 0, o₀⟩)
          (J : List (Σ Y : Σ P : PD, P.Orientation, Frame Y)),
          ¬ ((Movie.nil _).snoc s).Represents F₀ J F₀ S := by
  obtain ⟨F₀, F₁, E, E', b, d, h0, -, hb, hd, hbE, hdE, -, hE'⟩ :=
    exists_isRealizedBy_birth_death o₀ o₁
  refine ⟨F₀, F₁, b, d, E.stack E', hb, hd,
    (Movie.represents_single_of_isShownBy hbE.isShownBy).snoc Nat.one_pos
      hdE.isShownBy,
    fun s J hs => ?_⟩
  obtain ⟨-, F', G', I, T, I', hI, hT, hI', hiso⟩ :=
    (Movie.represents_single s F₀ J F₀ _).1 hs
  obtain rfl : F₀ = F' := Frame.eq_of_empty rfl rfl F₀ F'
  obtain rfl : F₀ = G' := Frame.eq_of_empty rfl rfl F₀ G'
  obtain ⟨e⟩ := hiso.nonempty_homeomorph_surface
  -- a point of the sphere, on the disc of the death
  have hp : ((!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)), (5 / 8 : ℝ)) ∈ (E.stack E').surface := by
    refine ⟨Or.inr ⟨by norm_num, ?_⟩, by norm_num, by norm_num⟩
    rw [hE']
    refine ⟨by simp, ?_⟩
    rw [(capProfile_spec.2.2.2 _ (by norm_num))]
    simp
  -- the three pieces are isotopies of the empty link, whose traces have no point
  have hempty : IsEmpty (Fin F₀.n) := by rw [h0]; infer_instance
  have key : ∀ {K : LinkCobordism F₀.link F₀.link} {r : MovieStep _ _},
      IsIsotopyStep F₀ F₀ K r → ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → (x, t) ∉ K.carrier := by
    rintro K r ⟨Φ, _, hΦ, -, -⟩ x t ht hx
    obtain ⟨i, -⟩ := Set.mem_iUnion.1 ((hΦ.2.2.2 t ht x).1 hx)
    exact hempty.elim i
  have hk : s.kind = MoveKind.isotopy := hT.kind_eq_isotopy
  have hT' := ((isRealizedBy_iff s F₀ F₀ T).1 hk).1 hT
  obtain ⟨⟨x, t⟩, ⟨hx, ht⟩⟩ := e ⟨_, hp⟩
  rcases hx with ⟨h1, hx⟩ | ⟨h1, hx⟩
  · rcases hx with ⟨h2, hx⟩ | ⟨h2, hx⟩
    · exact key hI _ _ ⟨by linarith [ht.1], by linarith⟩ hx
    · exact key hT' _ _ ⟨by linarith, by linarith⟩ hx
  · exact key hI' _ _ ⟨by linarith, by linarith [ht.2]⟩ hx

/-- Failing example. The movie of the birth of a circle followed by its death presents the
sphere, and with the same frames it does not present the product cobordism of the empty link,
whose surface has no point: every surface that it presents is isotopic to a stack whose upper
piece holds the disc of a death. -/
theorem exists_represents_birth_death_not_represents_cylinder
    (o₀ : (Example.unlink 0).Orientation) (o₁ : (Example.unlink 1).Orientation) :
    ∃ (F₀ : Frame ⟨Example.unlink 0, o₀⟩) (F₁ : Frame ⟨Example.unlink 1, o₁⟩)
      (b : MovieStep ⟨Example.unlink 0, o₀⟩ ⟨Example.unlink 1, o₁⟩)
      (d : MovieStep ⟨Example.unlink 1, o₁⟩ ⟨Example.unlink 0, o₀⟩)
      (S : LinkCobordism F₀.link F₀.link),
      b.kind = MoveKind.birth ∧ d.kind = MoveKind.death ∧
        (((Movie.nil _).snoc b).snoc d).Represents F₀ [⟨_, F₁⟩] F₀ S ∧
        ¬ (((Movie.nil _).snoc b).snoc d).Represents F₀ [⟨_, F₁⟩] F₀
          (LinkCobordism.cylinder F₀.link) := by
  obtain ⟨F₀, F₁, E₀, E₁, b, d, h0, -, hb, hd, hbE, hdE, -, -⟩ :=
    exists_isRealizedBy_birth_death o₀ o₁
  refine ⟨F₀, F₁, b, d, E₀.stack E₁, hb, hd,
    (Movie.represents_single_of_isShownBy hbE.isShownBy).snoc Nat.one_pos
      hdE.isShownBy, fun hr => ?_⟩
  obtain ⟨J, G, S₁, E, -, -, hE, hiso⟩ :=
    (Movie.represents_snoc_snoc (Movie.nil _) b d F₀ _ F₀ _).1 hr
  obtain ⟨F', G', I, T, I', -, hT, -, hE'⟩ := hE
  obtain ⟨c, a, r, hr', hF', -⟩ :=
    IsDeathStep.carrier_eq (((isRealizedBy_iff d F' G' T).2.2.2.1 hd).1 hT)
  -- a point of the circle that dies lies on the upper piece of the stack
  set x : EuclideanSpace ℝ (Fin 3) := !₂[c 0 + r, c 1, a] with hx
  have hxF : x ∈ F'.link.carrier := by
    have hproj : vertProj x - c = !₂[r, 0] := by
      ext i
      fin_cases i <;> simp [vertProj, hx]
    rw [hF']
    refine Or.inr ⟨by simp [hx], ?_⟩
    rw [hproj, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, Real.sqrt_sq hr'.le]
  obtain ⟨ε, hε, hbot⟩ := T.bottom'
  have hxT : (x, (0 : ℝ)) ∈ T.carrier := ((hbot 0 hε).1 x).2 hxF
  have hxE : (x, (1 / 4 : ℝ)) ∈ ((I.stack T).stack I').surface := by
    refine ⟨Or.inl ⟨by norm_num, Or.inr ⟨by norm_num, ?_⟩⟩, by norm_num, by norm_num⟩
    convert hxT using 2
    norm_num
  obtain ⟨e⟩ := hE'.nonempty_homeomorph_surface
  obtain ⟨⟨y, t⟩, hy, ht0, ht1⟩ := e.symm ⟨_, hxE⟩
  simp only at ht0 ht1
  have hyS : (y, (t + 1) / 2) ∈ (S₁.stack E).surface := by
    refine ⟨Or.inr ⟨by simp only; linarith, ?_⟩, by simp only; linarith, by simp only; linarith⟩
    convert hy using 2
    ring
  -- the product cobordism of the empty link has no point
  obtain ⟨e'⟩ := hiso.nonempty_homeomorph_surface
  obtain ⟨⟨z, u⟩, hz, -⟩ := e'.symm ⟨_, hyS⟩
  have hempty : IsEmpty (Fin F₀.n) := by rw [h0]; infer_instance
  obtain ⟨i, -⟩ := Set.mem_iUnion.1 hz
  exact hempty.elim i

end OneStep

section Reverse

variable {X Y Z : Σ P : PD, P.Orientation}

/-- Property. Every clip is reversible: if `E` is an elementary cobordism of a step from the
frame `F` to the frame `G`, then `E` seen backwards in time, `Knot.LinkCobordism.reverse`, is an
elementary cobordism of a step from `G` to `F`. -/
theorem MovieStep.IsRealizedBy.exists_reverse {s : MovieStep X Y} {F : Frame X} {G : Frame Y}
    {E : LinkCobordism F.link G.link} (h : s.IsRealizedBy F G E) :
    ∃ s' : MovieStep Y X, s'.IsRealizedBy G F E.reverse :=
  ⟨s.reverse, h.reverse⟩

/-- Property. The kinds of the reversed clips: the reverse of a birth is a death and the reverse
of a death is a birth; the reverse of a saddle is a saddle, the reverse of a Reidemeister move
is a Reidemeister move, and the reverse of an isotopy of the plane is one.  The darts and the
free loops that the reversed step relates are those that the step relates, read from the second
frame to the first. -/
theorem isRealizedBy_reverse_kinds {F : Frame X} {G : Frame Y} {E : LinkCobordism F.link G.link}
    {s : MovieStep X Y} (h : s.IsRealizedBy F G E) :
    ∃ s' : MovieStep Y X, s'.IsRealizedBy G F E.reverse ∧
      (∀ d d', s'.dart d' d ↔ s.dart d d') ∧ (∀ j j', s'.loop j' j ↔ s.loop j j') ∧
      (s.kind = MoveKind.birth → s'.kind = MoveKind.death) ∧
      (s.kind = MoveKind.death → s'.kind = MoveKind.birth) ∧
      (s.kind = MoveKind.saddle → s'.kind = MoveKind.saddle) ∧
      (s.kind = MoveKind.reidemeister → s'.kind = MoveKind.reidemeister) ∧
      (s.kind = MoveKind.isotopy → s'.kind = MoveKind.isotopy) := by
  refine ⟨s.reverse, h.reverse, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun hk => ?_,
    fun hk => ?_, fun hk => ?_, fun hk => ?_, fun hk => ?_⟩ <;>
  · rw [MovieStep.kind_reverse, hk]
    rfl

/-- Example. A Reidemeister step that removes a crossing: the first Reidemeister move run
backwards.  The knots `Knot.kinkFamily (1 - t)` lose their kink in the course of the time, and
the surface that they sweep out is the elementary cobordism of a Reidemeister step from a frame
whose diagram has the one crossing `(0, 1 / 2)` to a frame of the round circle, whose diagram
has no crossing; the movie whose only step is this move presents it. -/
theorem exists_isRealizedBy_reidemeister_removing (o : (Example.unlink 1).Orientation) :
    ∃ (Y : Σ P : PD, P.Orientation) (G : Frame Y) (F : Frame ⟨Example.unlink 1, o⟩)
      (E : LinkCobordism G.link F.link) (s : MovieStep Y ⟨Example.unlink 1, o⟩),
      G.diagram.crossings = {!₂[0, 1 / 2]} ∧ F.diagram.crossings = ∅ ∧
        s.kind = MoveKind.reidemeister ∧ s.IsRealizedBy G F E ∧
        (∀ x t, (x, t) ∈ E.carrier ↔ x ∈ (kinkFamily (1 - t)).carrier) ∧
        ((Movie.nil _).snoc s).Represents G [] F E := by
  obtain ⟨Y, F, G, E, s, -, hF, hG, hk, hs, -, hE, -⟩ := exists_isRealizedBy_reidemeister o
  refine ⟨Y, G, F, E.reverse, s.reverse, hG, hF, ?_, hs.reverse, fun x t => hE x (1 - t),
    Movie.represents_single_of_isShownBy hs.reverse.isShownBy⟩
  rw [MovieStep.kind_reverse, hk]
  rfl

/-- Example. A saddle that merges two circles: the saddle of `Knot.exists_isRealizedBy_saddle`
run backwards.  The surface `x₂ = 0`, `x₀² = γ x₁ (1 - t)` is a link cobordism from the pair of
ovals to the ellipse `16 x₀² + x₁² = 4`, and it is the elementary cobordism of a saddle step
from a frame with two components, showing the code with two free loops, to a frame with one
component, showing the code with one free loop; the movie whose only step is this saddle
presents it. -/
theorem exists_isRealizedBy_saddle_merge (o₂ : (Example.unlink 2).Orientation)
    (o₁ : (Example.unlink 1).Orientation) :
    ∃ (G : Frame ⟨Example.unlink 2, o₂⟩) (F : Frame ⟨Example.unlink 1, o₁⟩)
      (E : LinkCobordism G.link F.link)
      (s : MovieStep ⟨Example.unlink 2, o₂⟩ ⟨Example.unlink 1, o₁⟩),
      G.n = 2 ∧ F.n = 1 ∧
        (∀ x, x ∈ F.link.carrier ↔ x 2 = 0 ∧ x 0 ^ 2 = (4 - x 1 ^ 2) / 16) ∧
        s.kind = MoveKind.saddle ∧ s.IsRealizedBy G F E ∧
        (∀ x t, (x, t) ∈ E.carrier ↔ x 2 = 0 ∧ x 0 ^ 2 = saddleProfile (x 1) (1 - t)) ∧
        ((Movie.nil _).snoc s).Represents G [] F E := by
  obtain ⟨F, G, E, s, hF, hG, hFc, -, hk, hs, hE, -⟩ := exists_isRealizedBy_saddle o₁ o₂
  refine ⟨G, F, E.reverse, s.reverse, hG, hF, hFc, ?_, hs.reverse, fun x t => hE x (1 - t),
    Movie.represents_single_of_isShownBy hs.reverse.isShownBy⟩
  rw [MovieStep.kind_reverse, hk]
  rfl

/-- Property. The reverse of a planar isotopy is a planar isotopy. -/
theorem IsPlanarIsotopy.reverse {F G : Frame X} {I : LinkCobordism F.link G.link}
    (h : IsPlanarIsotopy F G I) : IsPlanarIsotopy G F I.reverse := by
  have h' := IsIsotopyStep.reverse h
  have e : MovieStep.reverse (X := X) (Y := X)
      (MoveKind.isotopy, Eq, Eq, fun _ _ => False, fun _ _ => False) =
      (MoveKind.isotopy, Eq, Eq, fun _ _ => False, fun _ _ => False) :=
    Prod.ext rfl (Prod.ext (funext fun _ => funext fun _ => propext eq_comm)
      (Prod.ext (funext fun _ => funext fun _ => propext eq_comm) rfl))
  rwa [e] at h'

/-- Property. A cobordism that shows a step, seen backwards in time, shows the step back: the
planar isotopies before and after the event are exchanged and reversed. -/
theorem MovieStep.IsShownBy.reverse {s : MovieStep X Y} {F : Frame X} {G : Frame Y}
    {E : LinkCobordism F.link G.link} (h : s.IsShownBy F G E) :
    s.reverse.IsShownBy G F E.reverse := by
  obtain ⟨F', G', I, E', I', h1, h2, h3, h4⟩ := h
  refine ⟨G', F', I'.reverse, E'.reverse, I.reverse, h3.reverse, h2.reverse, h1.reverse, ?_⟩
  refine (h4.reverse.trans (LinkCobordism.isotopic_reverse_stack _ I')).trans ?_
  exact ((LinkCobordism.isotopic_reverse_stack I E').stack_right I'.reverse).trans
    (LinkCobordism.isotopic_stack_assoc _ _ _).symm

/-- Value. A movie read backwards has as many steps as the movie. -/
theorem Movie.length_reverse : ∀ {X Z : Σ P : PD, P.Orientation} (m : Movie X Z),
    @Quiver.Path.length _ movieQuiver _ _ m.reverse = @Quiver.Path.length _ movieQuiver _ _ m
  | _, _, @Quiver.Path.nil _ movieQuiver _ => by rw [Movie.reverse]
  | _, _, @Quiver.Path.cons _ movieQuiver _ _ _ m s => by
    rw [Movie.reverse, @Quiver.Path.length_comp _ movieQuiver, Movie.length_reverse m]
    exact Nat.add_comm 1 _

/-- Property. A movie read backwards presents the cobordism seen backwards: if a movie presents
the cobordism `S` from the frame `F₀` to the frame `F₁`, then the movie with the codes in the
opposite order and every step reversed, `Knot.Movie.reverse`, presents the reverse of `S` from
`F₁` to `F₀`, with the frames between the ends in the opposite order. -/
theorem Movie.Represents.reverse {m : Movie X Z} {F₀ : Frame X}
    {J : List (Σ Y : Σ P : PD, P.Orientation, Frame Y)} {F₁ : Frame Z}
    {S : LinkCobordism F₀.link F₁.link} (hm : m.Represents F₀ J F₁ S) :
    m.reverse.Represents F₁ J.reverse F₀ S.reverse := by
  induction m generalizing J with
  | nil =>
    obtain ⟨rfl, rfl, hS⟩ := (Movie.represents_nil F₀ F₁ J S).1 hm
    rw [Movie.reverse_nil]
    refine (Movie.represents_nil F₀ F₀ [] _).2 ⟨rfl, rfl, ?_⟩
    have h' := hS.reverse
    rwa [LinkCobordism.reverse_cylinder] at h'
  | cons m s ih =>
    cases m with
    | nil =>
      obtain ⟨rfl, hs⟩ := (Movie.represents_single s F₀ J F₁ S).1 hm
      rw [Movie.reverse_snoc, Movie.reverse_nil]
      exact Movie.represents_single_of_isShownBy hs.reverse
    | cons m s' =>
      obtain ⟨J', G, S₁, E, rfl, hm', hs, hS⟩ :=
        (Movie.represents_snoc_snoc m s' s F₀ J F₁ S).1 hm
      have h2 : ((Movie.nil _).snoc s.reverse).Represents F₁ [] G E.reverse :=
        Movie.represents_single_of_isShownBy hs.reverse
      rw [Movie.reverse_snoc, List.reverse_append, List.reverse_singleton]
      exact (h2.comp (ih hm') Nat.one_pos
        (by rw [Movie.length_reverse]; exact Nat.succ_pos _)).of_isotopic
        (hS.reverse.trans (LinkCobordism.isotopic_reverse_stack S₁ E))

end Reverse

section Direction

variable {X Y Z : Σ P : PD, P.Orientation}

/-- Property. An isotopy of the plane keeps the number of turns of every component: when a
cobordism between two frames is the trace of an isotopy of the plane, the components of the two
links correspond so that the tangents of corresponding components of the two diagrams turn
equally often, in the same sense.  The turning `Diagram.PlaneDiagram.turning` of a component is
the winding integral of its velocity, `2πi` times the number of its turns counted
counterclockwise. -/
theorem IsIsotopyStep.exists_turning_eq {F : Frame X} {G : Frame Y}
    {E : LinkCobordism F.link G.link} {s : MovieStep X Y} (h : IsIsotopyStep F G E s) :
    ∃ e : Fin F.n ≃ Fin G.n, ∀ i, F.diagram.turning i = G.diagram.turning (e i) := by
  obtain ⟨Φ, e, ⟨hsm, h0, h1, -⟩, hD, -⟩ := h
  refine ⟨e, fun i => PlaneDiagram.turning_eq_of_family Φ i (hsm i) hD (fun θ => ?_) fun θ => ?_⟩
  · rw [h0]
    exact F.isProjectionOf.1 i θ
  · rw [h1 i θ]
    exact G.isProjectionOf.1 (e i) θ

/-- The kinds of the steps of a movie, in their order. -/
def Movie.kinds : {X Z : Σ P : PD, P.Orientation} → Movie X Z → List MoveKind
  | _, _, @Quiver.Path.nil _ movieQuiver _ => []
  | _, _, @Quiver.Path.cons _ movieQuiver _ _ _ m s => Movie.kinds m ++ [s.kind]

/-- Value. The movie without a step has no kind to list, and a movie followed by a step lists
the kinds of the movie and then the kind of the step. -/
theorem Movie.kinds_snoc (m : Movie X Y) (s : MovieStep Y Z) :
    (Movie.nil X).kinds = [] ∧ (m.snoc s).kinds = m.kinds ++ [s.kind] :=
  ⟨by rw [Movie.kinds], by rw [Movie.kinds]⟩

/-- Value. The movie of one step lists the kind of that step. -/
theorem Movie.kinds_single (s : MovieStep X Y) : ((Movie.nil X).snoc s).kinds = [s.kind] := by
  rw [(Movie.kinds_snoc (Movie.nil X) s).2, (Movie.kinds_snoc (Movie.nil X) s).1, List.nil_append]

/-- Property. A movie all of whose steps are isotopies of the plane keeps the number of turns of
every component: if it presents a cobordism between two frames, the components of their links
correspond so that corresponding components of the two diagrams turn equally often, in the same
sense. -/
theorem Movie.Represents.exists_turning_eq {m : Movie X Z} {F₀ : Frame X}
    {J : List (Σ Y : Σ P : PD, P.Orientation, Frame Y)} {F₁ : Frame Z}
    {S : LinkCobordism F₀.link F₁.link} (hm : m.Represents F₀ J F₁ S)
    (hk : ∀ k ∈ m.kinds, k = MoveKind.isotopy) :
    ∃ e : Fin F₀.n ≃ Fin F₁.n, ∀ i, F₀.diagram.turning i = F₁.diagram.turning (e i) := by
  induction m generalizing J with
  | nil =>
    obtain ⟨-, rfl, -⟩ := (Movie.represents_nil F₀ F₁ J S).1 hm
    exact ⟨Equiv.refl _, fun _ => rfl⟩
  | cons m s ih =>
    have hs : s.kind = MoveKind.isotopy := hk _ (by rw [Movie.kinds]; simp)
    have key : ∀ {G : Frame _} {E : LinkCobordism G.link F₁.link}, s.IsShownBy G F₁ E →
        ∃ e : Fin G.n ≃ Fin F₁.n, ∀ i, G.diagram.turning i = F₁.diagram.turning (e i) := by
      rintro G E ⟨F', G', I, E', I', h1, h2, h3, -⟩
      obtain ⟨e₁, he₁⟩ := IsIsotopyStep.exists_turning_eq h1
      obtain ⟨e₂, he₂⟩ := IsIsotopyStep.exists_turning_eq
        (((isRealizedBy_iff s F' G' E').1 hs).1 h2)
      obtain ⟨e₃, he₃⟩ := IsIsotopyStep.exists_turning_eq h3
      exact ⟨(e₁.trans e₂).trans e₃, fun i => ((he₁ i).trans (he₂ _)).trans (he₃ _)⟩
    cases m with
    | nil =>
      obtain ⟨-, hs'⟩ := (Movie.represents_single s F₀ J F₁ S).1 hm
      exact key hs'
    | cons m s' =>
      obtain ⟨J', G, S₁, E, rfl, hm', hs', -⟩ :=
        (Movie.represents_snoc_snoc m s' s F₀ J F₁ S).1 hm
      obtain ⟨e₁, he₁⟩ := ih hm' fun k hk' =>
        hk k (by rw [Movie.kinds]; exact List.mem_append_left _ hk')
      obtain ⟨e₂, he₂⟩ := key hs'
      exact ⟨e₁.trans e₂, fun i => (he₁ i).trans (he₂ _)⟩

/-- Example. The round unknot and its reverse, the same circle run the other way, are the links
of two frames of one code: the code without crossings and with one loop, whatever direction bit
its loop carries.  The direction of a circle without crossings is that of the link of the frame;
the code does not record it. -/
theorem exists_frame_unknot_reverse (o : (Example.unlink 1).Orientation) :
    ∃ F G : Frame ⟨Example.unlink 1, o⟩, (∀ i θ, F.link i θ = Knot.unknot 0 θ) ∧
      ∀ i θ, G.link i θ = Knot.unknot.reverse 0 θ := by
  obtain ⟨comp, par, hm⟩ := PD.PresentsSanity.presents_unlink_one_roundPlane o
  obtain ⟨comp', par', hm'⟩ :=
    (PD.PresentsSanity.presents_unlink_one_roundPlane o).reverse (o' := o) fun d => d.1.elim0
  have hcard : (Example.unlink 1).loops =
      Nat.card {i : Fin 1 // ∀ θ, Example.roundPlane i θ ∉ Example.roundPlane.crossings} :=
    hm.2.2.2.2.2.2
  have hcard' : (Example.unlink 1).loops = Nat.card {i : Fin 1 //
      ∀ θ, Example.roundPlane.reverse i θ ∉ Example.roundPlane.reverse.crossings} :=
    hm'.2.2.2.2.2.2
  exact ⟨⟨1, Knot.unknot, Example.roundPlane, Example.roundPlane_isProjectionOf_unknot, comp, par,
      hm, (finCongr hcard).trans (Finite.equivFin _).symm⟩,
    ⟨1, Knot.unknot.reverse, Example.roundPlane.reverse,
      Example.roundPlane_isProjectionOf_unknot.reverse, comp', par', hm',
      (finCongr hcard').trans (Finite.equivFin _).symm⟩,
    fun i θ => by rw [Subsingleton.elim i 0], fun i θ => by rw [Subsingleton.elim i 0]⟩

/-- Value. In a frame whose link is the round unknot the circle of the diagram turns once
counterclockwise, and in a frame whose link is the reverse of the round unknot it turns once
clockwise: the two turnings are `2πi` and `-2πi`, and they differ. -/
theorem Frame.turning_unknot_ne_reverse (F : Frame X) (G : Frame Y)
    (hF : ∀ i θ, F.link i θ = Knot.unknot 0 θ)
    (hG : ∀ i θ, G.link i θ = Knot.unknot.reverse 0 θ) (i : Fin F.n) (j : Fin G.n) :
    F.diagram.turning i = 2 * Real.pi * Complex.I ∧
      G.diagram.turning j = -(2 * Real.pi * Complex.I) ∧
      F.diagram.turning i ≠ G.diagram.turning j := by
  have h₁ : F.diagram.turning i = 2 * Real.pi * Complex.I := by
    refine PlaneDiagram.turning_of_eq_roundCurve fun θ => ?_
    rw [F.isProjectionOf.1 i θ, hF i θ, ← Example.roundPlane_isProjectionOf_unknot.1 0 θ]
    rfl
  have h₂ : G.diagram.turning j = -(2 * Real.pi * Complex.I) := by
    refine PlaneDiagram.turning_of_eq_roundCurve_neg fun θ => ?_
    rw [G.isProjectionOf.1 j θ, hG j θ,
      ← Example.roundPlane_isProjectionOf_unknot.reverse.1 0 θ]
    rfl
  refine ⟨h₁, h₂, fun h => ?_⟩
  rw [h₁, h₂] at h
  have h0 : (2 * Real.pi * Complex.I : ℂ) = 0 := by linear_combination h / 2
  exact Complex.two_pi_I_ne_zero h0

/-- Failing example. No movie all of whose steps are isotopies of the plane leads from a circle
to its reverse.  Let two frames show codes without crossings and with one loop, with any
direction bits on the two loops, the link of the first frame being the round unknot and the link
of the second its reverse, the same circle run the other way.  Then a movie whose steps are all
of the kind of an isotopy presents no link cobordism from the first frame to the second,
whatever frames are listed between them: the circle of the first diagram turns once
counterclockwise and that of the second once clockwise, and an isotopy of the plane keeps the
turning.  The direction of the circle is that of the link of a frame, whatever bits the codes
carry. -/
theorem not_represents_isotopy_unknot_reverse (o o' : (Example.unlink 1).Orientation)
    (F : Frame ⟨Example.unlink 1, o⟩) (G : Frame ⟨Example.unlink 1, o'⟩)
    (hF : ∀ i θ, F.link i θ = Knot.unknot 0 θ)
    (hG : ∀ i θ, G.link i θ = Knot.unknot.reverse 0 θ)
    (m : Movie ⟨Example.unlink 1, o⟩ ⟨Example.unlink 1, o'⟩)
    (hk : ∀ k ∈ m.kinds, k = MoveKind.isotopy)
    (J : List (Σ Y : Σ P : PD, P.Orientation, Frame Y)) (S : LinkCobordism F.link G.link) :
    ¬ m.Represents F J G S := by
  intro h
  obtain ⟨e, he⟩ := h.exists_turning_eq hk
  have hn : 1 = F.n :=
    (show (Example.unlink 1).numComponentsB = 1 by decide).symm.trans F.numComponents_eq
  exact (F.turning_unknot_ne_reverse G hF hG (Fin.cast hn 0) _).2.2 (he _)

/-- Failing example. In particular, no movie of one step that is an isotopy of the plane leads
from the round unknot to its reverse, whatever direction bits the loops of the two codes
carry. -/
theorem not_represents_single_isotopy_unknot_reverse (o o' : (Example.unlink 1).Orientation)
    (F : Frame ⟨Example.unlink 1, o⟩) (G : Frame ⟨Example.unlink 1, o'⟩)
    (hF : ∀ i θ, F.link i θ = Knot.unknot 0 θ)
    (hG : ∀ i θ, G.link i θ = Knot.unknot.reverse 0 θ)
    (s : MovieStep ⟨Example.unlink 1, o⟩ ⟨Example.unlink 1, o'⟩) (hs : s.kind = MoveKind.isotopy)
    (J : List (Σ Y : Σ P : PD, P.Orientation, Frame Y)) (S : LinkCobordism F.link G.link) :
    ¬ ((Movie.nil _).snoc s).Represents F J G S :=
  not_represents_isotopy_unknot_reverse o o' F G hF hG _
    (fun k hk => by
      rw [Movie.kinds_single, List.mem_singleton] at hk
      rw [hk, hs]) J S

/-- Failing example. A circle is not taken to its reverse by a planar isotopy.  Let two frames
show the code without crossings and with one loop, the link of the first being the round unknot
and the link of the second its reverse.  No link cobordism between them is a planar isotopy.  By
contrast the circle run from another starting point is reached by a planar isotopy
(`exists_isPlanarIsotopy_shift`). -/
theorem not_isPlanarIsotopy_unknot_reverse (o : (Example.unlink 1).Orientation)
    (F G : Frame ⟨Example.unlink 1, o⟩) (hF : ∀ i θ, F.link i θ = Knot.unknot 0 θ)
    (hG : ∀ i θ, G.link i θ = Knot.unknot.reverse 0 θ) (I : LinkCobordism F.link G.link) :
    ¬ IsPlanarIsotopy F G I := by
  intro h
  obtain ⟨e, he⟩ := IsIsotopyStep.exists_turning_eq h
  have hn : 1 = F.n :=
    (show (Example.unlink 1).numComponentsB = 1 by decide).symm.trans F.numComponents_eq
  exact (F.turning_unknot_ne_reverse G hF hG (Fin.cast hn 0) _).2.2 (he _)

end Direction

section Static

variable {X : Σ P : PD, P.Orientation}

/-- Value. Two darts of a frame that sit at the same point of the plane and leave it in the same
direction are the same dart.  The four darts at a crossing leave it in four different
directions: two opposite darts in opposite directions, and two neighbours along the tangents of
the two branches, which are independent. -/
theorem Frame.eq_of_dartPoint_eq_of_sameRay (F : Frame X) {d d' : X.1.Dart}
    (hp : F.dartPoint d = F.dartPoint d') (hr : SameRay ℝ (F.dartDir d) (F.dartDir d')) :
    d = d' := by
  have hdir : ∀ e : X.1.Dart, F.dartDir e =
      (if X.2.out e = true then (1 : ℝ) else -1) • deriv (F.diagram (F.comp e)) (F.par e) := by
    intro e
    rw [Frame.dartDir]
    split_ifs <;> simp
  have hsign : ∀ e : X.1.Dart, (if X.2.out e = true then (1 : ℝ) else -1) ≠ 0 := by
    intro e
    split_ifs <;> norm_num
  by_cases hs : SameParam (F.comp d) (F.comp d') (F.par d) (F.par d')
  · rcases F.isMarking.eq_or_eq_opp hs with h | h
    · exact h.symm
    · exfalso
      have hneg : F.dartDir d' = -F.dartDir d := by
        rw [hdir, hdir, h, (F.isMarking.1 d).1, (F.isMarking.1 d).2, X.2.out_opp]
        cases X.2.out d <;> simp
      rw [hneg] at hr
      have h0 := eq_zero_of_sameRay_self_neg hr
      rw [hdir] at h0
      exact smul_ne_zero (hsign d) (F.diagram.deriv_ne_zero _ _) h0
  · exfalso
    have hli := F.diagram.transversal hp hs
    rw [hdir, hdir] at hr
    obtain ⟨r₁, r₂, h₁, h₂, h⟩ := hr.exists_pos
      (smul_ne_zero (hsign d) (F.diagram.deriv_ne_zero _ _))
      (smul_ne_zero (hsign d') (F.diagram.deriv_ne_zero _ _))
    rw [smul_smul, smul_smul] at h
    have h0 := LinearIndependent.pair_iff.1 hli (r₁ * if X.2.out d = true then (1 : ℝ) else -1)
      (-(r₂ * if X.2.out d' = true then (1 : ℝ) else -1)) (by rw [neg_smul, h, add_neg_cancel])
    exact mul_ne_zero h₁.ne' (hsign d) h0.1

/-- Value. Two free loops of a frame that stand for the same closed curve of the plane are the
same loop: two different components of a diagram that pass through no crossing are disjoint. -/
theorem Frame.eq_of_range_loop_eq (F : Frame X) {j j' : Fin X.1.loops}
    (h : Set.range (F.diagram (F.loop j)) = Set.range (F.diagram (F.loop j'))) : j = j' := by
  by_contra hne
  have hne' : (F.loop j : Fin F.n) ≠ F.loop j' := fun h' => hne (F.loop.injective (Subtype.ext h'))
  obtain ⟨θ, hθ⟩ : F.diagram (F.loop j) 0 ∈ Set.range (F.diagram (F.loop j')) :=
    h ▸ Set.mem_range_self 0
  exact (F.loop j).2 0 ⟨F.loop j', F.loop j, θ, 0, hθ, rfl, fun hs => hne' hs.1.symm⟩

/-- Value. Let the link of the frame `G` be the link of the frame `F` with its components
numbered differently, the component `i` of `F` being the component `e i` of `G`, and let `G`
place every dart of the code and every free loop as `F` does.  A step keeps what the two frames
have in common exactly when it relates every dart to itself and to no other dart, every free
loop to itself and to no other free loop, no free loop to a dart and no dart to a free loop;
its kind is free.  So such a step compares the points, the directions and the closed curves in
the plane, not the numbers of the components, and at a crossing it tells the four darts apart
by the directions in which they leave it. -/
theorem tracksStatic_iff_of_link_eq (F G : Frame X) (e : Fin F.n ≃ Fin G.n)
    (hlink : ∀ i θ, G.link (e i) θ = F.link i θ)
    (hcomp : ∀ d, G.comp d = e (F.comp d) ∧ G.par d = F.par d)
    (hloop : ∀ j, (G.loop j : Fin G.n) = e (F.loop j)) (s : MovieStep X X) :
    TracksStatic F G s ↔ (∀ d d', s.dart d d' ↔ d = d') ∧ (∀ j j', s.loop j j' ↔ j = j') ∧
      (∀ j d, ¬ s.loopDart j d) ∧ ∀ d j, ¬ s.dartLoop d j := by
  have hD : ∀ i, G.diagram (e i) = F.diagram i := fun i => funext fun θ => by
    rw [G.isProjectionOf.1, F.isProjectionOf.1, hlink]
  have hcr : G.diagram.crossings = F.diagram.crossings := by
    ext x
    constructor
    · rintro ⟨i, j, u, v, hi, hj, hne⟩
      obtain ⟨i, rfl⟩ := e.surjective i
      obtain ⟨j, rfl⟩ := e.surjective j
      rw [hD] at hi hj
      exact ⟨i, j, u, v, hi, hj, fun hs => hne ⟨congrArg e hs.1, hs.2⟩⟩
    · rintro ⟨i, j, u, v, hi, hj, hne⟩
      exact ⟨e i, e j, u, v, by rw [hD, hi], by rw [hD, hj],
        fun hs => hne ⟨e.injective hs.1, hs.2⟩⟩
  have hpt : ∀ d, G.dartPoint d = F.dartPoint d := fun d => by
    rw [Frame.dartPoint, Frame.dartPoint, (hcomp d).1, (hcomp d).2, hD]
  have hdir : ∀ d, G.dartDir d = F.dartDir d := fun d => by
    rw [Frame.dartDir, Frame.dartDir, (hcomp d).1, (hcomp d).2, hD]
  have hstr : ∀ d, G.strand d = F.strand d := fun d => by
    rw [Frame.strand, Frame.strand, (hcomp d).1, (hcomp d).2, hD, hcr]
  have hrg : ∀ j, Set.range (G.diagram (G.loop j)) = Set.range (F.diagram (F.loop j)) :=
    fun j => by rw [hloop, hD]
  have hd : ∀ d d', F.dartPoint d = G.dartPoint d' ∧ SameRay ℝ (F.dartDir d) (G.dartDir d') ↔
      d = d' := fun d d' => by
    rw [hpt, hdir]
    exact ⟨fun h => F.eq_of_dartPoint_eq_of_sameRay h.1 h.2, fun h => h ▸ ⟨rfl, SameRay.refl _⟩⟩
  have hl : ∀ j j', Set.range (F.diagram (F.loop j)) = Set.range (G.diagram (G.loop j')) ↔
      j = j' := fun j j' => by
    rw [hrg]
    exact ⟨F.eq_of_range_loop_eq, fun h => h ▸ rfl⟩
  have hdisj : ∀ d j, F.strand d ∩ Set.range (F.diagram (F.loop j)) = ∅ := fun d j =>
    Set.disjoint_iff_inter_eq_empty.1 (F.disjoint_strand_loop d j)
  have h3 : ∀ j d', ¬ (Set.range (F.diagram (F.loop j)) ∩ G.strand d').Nonempty := fun j d' => by
    rw [hstr, Set.inter_comm, hdisj]
    exact Set.not_nonempty_empty
  have h4 : ∀ d j', ¬ (F.strand d ∩ Set.range (G.diagram (G.loop j'))).Nonempty := fun d j' => by
    rw [hrg, hdisj]
    exact Set.not_nonempty_empty
  constructor
  · intro h
    exact ⟨fun d d' => (h.1 d d').trans (hd d d'), fun j j' => (h.2.1 j j').trans (hl j j'),
      fun j d hs => h3 j d ((h.2.2.1 j d).1 hs), fun d j hs => h4 d j ((h.2.2.2 d j).1 hs)⟩
  · rintro ⟨h1, h2, h5, h6⟩
    exact ⟨fun d d' => (h1 d d').trans (hd d d').symm, fun j j' => (h2 j j').trans (hl j j').symm,
      fun j d => ⟨fun hs => absurd hs (h5 j d), fun hs => absurd hs (h3 j d)⟩,
      fun d j => ⟨fun hs => absurd hs (h6 d j), fun hs => absurd hs (h4 d j)⟩⟩

/-- Value. A step keeps what a frame has in common with itself exactly when it relates every
dart to itself and to no other dart, every free loop to itself and to no other free loop, no
free loop to a dart and no dart to a free loop; its kind is free. -/
theorem tracksStatic_self_iff (F : Frame X) (s : MovieStep X X) :
    TracksStatic F F s ↔ (∀ d d', s.dart d d' ↔ d = d') ∧ (∀ j j', s.loop j j' ↔ j = j') ∧
      (∀ j d, ¬ s.loopDart j d) ∧ ∀ d j, ¬ s.dartLoop d j :=
  tracksStatic_iff_of_link_eq F F (Equiv.refl _) (fun _ _ => rfl) (fun _ => ⟨rfl, rfl⟩)
    (fun _ => rfl) s

end Static

section Kinds

variable {X Y : Σ P : PD, P.Orientation}

/-- Property. The trace of a family of links is a product: the part of its surface over the times
from `0` to `1` is homeomorphic to the circles of the first link times that interval, the time
being kept. -/
theorem IsTrace.exists_homeomorph_prod {F : Frame X} {G : Frame Y}
    {E : LinkCobordism F.link G.link}
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n}
    {e : Fin F.n ≃ Fin G.n} (h : IsTrace F G E Φ e) :
    ∃ f : (Fin F.n × AddCircle (2 * Real.pi)) × Set.Icc (0 : ℝ) 1 ≃ₜ E.surface,
      ∀ z, ((f z : EuclideanSpace ℝ (Fin 3) × ℝ)).2 = (z.2 : ℝ) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  obtain ⟨hsm, -, -, hlev⟩ := h
  set p : (Fin F.n × AddCircle (2 * Real.pi)) × Set.Icc (0 : ℝ) 1 →
      EuclideanSpace ℝ (Fin 3) × ℝ :=
    fun z => (((Φ z.2).periodic z.1.1).lift z.1.2, (z.2 : ℝ)) with hp
  have hp' : ∀ (i : Fin F.n) (θ : ℝ) (t : Set.Icc (0 : ℝ) 1),
      p ((i, (θ : AddCircle (2 * Real.pi))), t) = (Φ t i θ, (t : ℝ)) := fun i θ t => by
    simp only [hp, Function.Periodic.lift_coe]
  have hmem : ∀ z, p z ∈ E.surface := by
    rintro ⟨⟨i, a⟩, t⟩
    induction a using QuotientAddGroup.induction_on with
    | H θ =>
      rw [hp']
      exact ⟨(hlev t t.2 _).2 ((Φ t).apply_mem_carrier i θ), t.2⟩
  have hcont : Continuous p := by
    have hq : IsOpenQuotientMap (Prod.map (Prod.map (id : Fin F.n → Fin F.n)
        ((↑) : ℝ → AddCircle (2 * Real.pi))) (id : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1)) :=
      (IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk).prodMap
        IsOpenQuotientMap.id
    rw [← hq.continuous_comp_iff]
    have e : p ∘ Prod.map (Prod.map id ((↑) : ℝ → AddCircle (2 * Real.pi))) id =
        fun z => (Φ z.2 z.1.1 z.1.2, (z.2 : ℝ)) := funext fun z => hp' _ _ _
    rw [e]
    have h1 : Continuous fun z : Fin F.n × (ℝ × ℝ) => Φ z.2.1 z.1 z.2.2 :=
      continuous_prod_of_discrete_left.2 fun j => (hsm j).continuous
    exact (h1.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_subtype_val.comp continuous_snd).prodMk
        (continuous_snd.comp continuous_fst)))).prodMk (continuous_subtype_val.comp continuous_snd)
  have hinj : Function.Injective p := by
    rintro ⟨⟨i, a⟩, t⟩ ⟨⟨j, b⟩, u⟩ hz
    induction a using QuotientAddGroup.induction_on with
    | H θ =>
      induction b using QuotientAddGroup.induction_on with
      | H θ' =>
        rw [hp', hp'] at hz
        obtain ⟨h1, h2⟩ := Prod.mk.inj hz
        obtain rfl : t = u := Subtype.ext h2
        obtain ⟨rfl, k, hk⟩ := (Φ t).injective' i j θ θ' h1
        refine Prod.ext (Prod.ext rfl ?_) rfl
        exact QuotientAddGroup.eq.2 ⟨-k, by
          show -k • (2 * Real.pi) = -θ + θ'
          rw [zsmul_eq_mul]
          push_cast
          linarith⟩
  let q : (Fin F.n × AddCircle (2 * Real.pi)) × Set.Icc (0 : ℝ) 1 → E.surface :=
    fun z => ⟨p z, hmem z⟩
  have hq : Function.Bijective q := by
    refine ⟨fun a b hab => hinj (congrArg Subtype.val hab), ?_⟩
    rintro ⟨⟨x, t⟩, hx, ht⟩
    obtain ⟨i, θ, hθ⟩ := Set.mem_iUnion.1 ((hlev t ht x).1 hx)
    exact ⟨((i, θ), ⟨t, ht⟩), Subtype.ext ((hp' i θ ⟨t, ht⟩).trans (Prod.ext hθ rfl))⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective q hq)
    (hcont.subtype_mk hmem), fun _ => rfl⟩

/-- Property. An isotopy of the plane and a Reidemeister move do not change the topology of the
surface: their elementary cobordisms are products, circles times the interval of the times. -/
theorem MovieStep.IsRealizedBy.exists_homeomorph_prod {s : MovieStep X Y} {F : Frame X}
    {G : Frame Y} {E : LinkCobordism F.link G.link} (h : s.IsRealizedBy F G E)
    (hk : s.kind = MoveKind.isotopy ∨ s.kind = MoveKind.reidemeister) :
    ∃ f : (Fin F.n × AddCircle (2 * Real.pi)) × Set.Icc (0 : ℝ) 1 ≃ₜ E.surface,
      ∀ z, ((f z : EuclideanSpace ℝ (Fin 3) × ℝ)).2 = (z.2 : ℝ) := by
  unfold MovieStep.IsRealizedBy at h
  rcases hk with hk | hk <;> rw [hk] at h
  · obtain ⟨Φ, e, hT, -⟩ := h
    exact hT.exists_homeomorph_prod
  · obtain ⟨Φ, e, D, c, r, t₀, hT, -⟩ := h
    exact hT.exists_homeomorph_prod

/-- Property. A saddle attaches one 1-handle: it has one exceptional time. Over a region of the
plane, the image of a square with a lower and an upper side, a connected piece of the slice meets
both sides at all times on one side of that time and at none on the other side, as it does or
does not in the first link; elsewhere every slice is the first link. -/
theorem IsSaddleStep.exists_time {F : Frame X} {G : Frame Y}
    {E : LinkCobordism F.link G.link} {s : MovieStep X Y} (hs : IsSaddleStep F G E s) :
    ∃ (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)),
      ∃ τ ∈ Set.Ioo (0 : ℝ) 1,
      let runsAcross : Set (EuclideanSpace ℝ (Fin 3)) → Prop := fun K =>
        ∃ C ⊆ K ∩ vertCylinder (e '' unitSquare), IsPreconnected C ∧
          (C ∩ vertCylinder (e '' {z | z 1 = -1})).Nonempty ∧
          (C ∩ vertCylinder (e '' {z | z 1 = 1})).Nonempty
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        {x | (x, t) ∈ E.carrier} \ vertCylinder (e '' unitSquare) =
            F.link.carrier \ vertCylinder (e '' unitSquare) ∧
          (t < τ → (runsAcross {x | (x, t) ∈ E.carrier} ↔ runsAcross F.link.carrier)) ∧
          (τ < t → (runsAcross {x | (x, t) ∈ E.carrier} ↔ ¬ runsAcross F.link.carrier)) := by
  obtain ⟨e, h, τ, γ, hτ0, hτ1, hout, hin, hlt, hshape, -⟩ := hs
  obtain ⟨ε₀, hε₀, hbot⟩ := E.bottom'
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hF : ∀ x, (x, (0 : ℝ)) ∈ E.carrier ↔ x ∈ F.link.carrier := (hbot 0 hε₀).1
  -- the coordinates of a point of space in the square
  set c : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) := fun x => e.symm (vertProj x)
    with hc
  have hvp : Continuous (vertProj : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> fun_prop)
  have hcc : Continuous c :=
    e.symm.toAffineMap.continuous_of_finiteDimensional.comp hvp
  have hp : Continuous fun x => c x 0 :=
    ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).comp hcc
  have hq : Continuous fun x => c x 1 :=
    ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)).comp hcc
  have hsq : ∀ x (A : Set (EuclideanSpace ℝ (Fin 2))), x ∈ vertCylinder (e '' A) ↔ c x ∈ A :=
    fun x A => ⟨fun ⟨z, hz, hzx⟩ => by simp only [hc, ← hzx, e.symm_apply_apply]; exact hz,
      fun hx => ⟨c x, hx, e.apply_symm_apply _⟩⟩
  have hlevel : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, c x ∈ unitSquare →
      ((x, t) ∈ E.carrier ↔ x 2 = h ∧ c x 0 ^ 2 = γ (c x 1) t) := by
    intro t ht x hx
    rw [hin t ht x ((hsq x _).2 hx)]
    refine and_congr_right fun _ => ⟨?_, fun hz => ⟨c x, e.apply_symm_apply _, hz⟩⟩
    rintro ⟨z, hz1, hz2⟩
    have : z = c x := by simp [hc, ← hz1]
    rwa [← this]
  have hbox : IsClosed {x | c x ∈ unitSquare ∧ 0 ≤ c x 0} :=
    (((isClosed_le hp.abs continuous_const).inter
      (isClosed_le hq.abs continuous_const)).inter (isClosed_le continuous_const hp))
  -- the two shapes
  have hthrough : ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → ∀ K : Set (EuclideanSpace ℝ (Fin 3)),
      IsCompact K → (∀ x, (x, t) ∈ E.carrier ↔ x ∈ K) → IsThroughProfile (fun q => γ q t) →
      ∃ C ⊆ K ∩ vertCylinder (e '' unitSquare), IsPreconnected C ∧
        (C ∩ vertCylinder (e '' {z | z 1 = -1})).Nonempty ∧
        (C ∩ vertCylinder (e '' {z | z 1 = 1})).Nonempty := by
    intro t ht K hK hKt hth
    -- the arc `p = √(γ q)`: a compact set on which `q` runs once over `[-1, 1]`
    set C := K ∩ {x | c x ∈ unitSquare ∧ 0 ≤ c x 0}
    have hCc : IsCompact C := hK.inter_right hbox
    have : CompactSpace C := isCompact_iff_compactSpace.1 hCc
    have hqC : ∀ x : C, c x 1 ∈ Set.Icc (-1 : ℝ) 1 := fun x => abs_le.1 x.2.2.1.2
    let φ : C → Set.Icc (-1 : ℝ) 1 := fun x => ⟨c x 1, hqC x⟩
    have hφ : Function.Bijective φ := by
      refine ⟨fun x y hxy => ?_, fun q => ?_⟩
      · have hxy' : c x 1 = c y 1 := congrArg Subtype.val hxy
        obtain ⟨hx2, hxp⟩ := (hlevel t ht x x.2.2.1).1 ((hKt x).2 x.2.1)
        obtain ⟨hy2, hyp⟩ := (hlevel t ht y y.2.2.1).1 ((hKt y).2 y.2.1)
        have hp' : c x 0 = c y 0 :=
          (pow_left_inj₀ x.2.2.2 y.2.2.2 two_ne_zero).1 (by rw [hxp, hyp, hxy'])
        have hcxy : c x = c y := by
          ext i
          fin_cases i <;> assumption
        have hv : vertProj (x : EuclideanSpace ℝ (Fin 3)) = vertProj (y : EuclideanSpace ℝ (Fin 3)) :=
          e.symm.injective hcxy
        refine Subtype.ext ?_
        ext i
        fin_cases i
        · simpa [vertProj] using congrArg (fun v => v 0) hv
        · simpa [vertProj] using congrArg (fun v => v 1) hv
        · exact hx2.trans hy2.symm
      · set z : EuclideanSpace ℝ (Fin 2) := !₂[√(γ q t), q] with hz
        set x : EuclideanSpace ℝ (Fin 3) := !₂[e z 0, e z 1, h] with hx
        have hcx : c x = z := by
          have hvx : vertProj x = e z := by
            ext i
            fin_cases i <;> simp [vertProj, hx]
          simp [hc, hvx]
        have hγ : 0 < γ q t := hth q q.2
        have hzs : z ∈ unitSquare := by
          refine ⟨?_, by simpa [hz] using abs_le.2 q.2⟩
          have : √(γ q t) ≤ 1 := by
            rw [Real.sqrt_le_one]
            exact (hlt t ht q q.2).le
          simpa [hz, abs_of_nonneg (Real.sqrt_nonneg _)] using this
        have hcxs : c x ∈ unitSquare := by rw [hcx]; exact hzs
        have hxK : x ∈ K := (hKt x).1 ((hlevel t ht x hcxs).2
          ⟨by simp [hx], by rw [hcx]; simp [hz, Real.sq_sqrt hγ.le]⟩)
        exact ⟨⟨x, hxK, hcxs, by rw [hcx]; simp [hz]⟩, Subtype.ext (by simp [φ, hcx, hz])⟩
    let Φ : C ≃ₜ Set.Icc (-1 : ℝ) 1 := Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective φ hφ) ((hq.comp continuous_subtype_val).subtype_mk _)
    have hC : IsPreconnected C := by
      have : PreconnectedSpace (Set.Icc (-1 : ℝ) 1) :=
        isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
      exact isPreconnected_iff_preconnectedSpace.2
        ⟨by simpa using isPreconnected_univ.image Φ.symm Φ.symm.continuous.continuousOn⟩
    refine ⟨C, fun x hx => ⟨hx.1, (hsq x _).2 hx.2.1⟩, hC, ?_, ?_⟩
    · obtain ⟨x, hx⟩ := hφ.2 ⟨-1, by norm_num⟩
      exact ⟨x, x.2, (hsq x _).2 (congrArg Subtype.val hx)⟩
    · obtain ⟨x, hx⟩ := hφ.2 ⟨1, by norm_num⟩
      exact ⟨x, x.2, (hsq x _).2 (congrArg Subtype.val hx)⟩
  have hcut : ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → ∀ K : Set (EuclideanSpace ℝ (Fin 3)),
      (∀ x, (x, t) ∈ E.carrier ↔ x ∈ K) → IsCutProfile (fun q => γ q t) →
      ¬ ∃ C ⊆ K ∩ vertCylinder (e '' unitSquare), IsPreconnected C ∧
        (C ∩ vertCylinder (e '' {z | z 1 = -1})).Nonempty ∧
        (C ∩ vertCylinder (e '' {z | z 1 = 1})).Nonempty := by
    rintro t ht K hKt ⟨q₁, q₂, hq1, hq12, hq2, hγ⟩ ⟨C, hCK, hC, ⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩
    have hm : (q₁ + q₂) / 2 ∈ Set.Icc (c a 1) (c b 1) := by
      rw [show c a 1 = -1 from (hsq a _).1 ha', show c b 1 = 1 from (hsq b _).1 hb']
      constructor <;> linarith
    obtain ⟨x, hx, hxm⟩ := (hC.image _ hq.continuousOn).Icc_subset ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ hm
    have hxs : c x ∈ unitSquare := (hsq x _).1 (hCK hx).2
    have hneg := ((hγ (c x 1) (abs_le.1 hxs.2)).1).2 ⟨by linarith, by linarith⟩
    have := ((hlevel t ht x hxs).1 ((hKt x).2 (hCK hx).1)).2
    nlinarith [sq_nonneg (c x 0)]
  have hcpt : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsCompact {x | (x, t) ∈ E.carrier} := fun t ht => by
    have : {x | (x, t) ∈ E.carrier} =
        Prod.fst '' ((E.carrier ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1}) ∩ {p | p.2 = t}) := by
      ext x
      constructor
      · exact fun hx => ⟨(x, t), ⟨⟨hx, ht⟩, rfl⟩, rfl⟩
      · rintro ⟨⟨y, u⟩, ⟨⟨hy, -⟩, hu⟩, rfl⟩
        obtain rfl : u = t := hu
        exact hy
    rw [this]
    exact (E.isCompact'.inter_right (isClosed_eq continuous_snd continuous_const)).image
      continuous_fst
  refine ⟨e, τ, ⟨hτ0, hτ1⟩, fun t ht => ⟨?_, fun hlt' => ?_, fun hgt => ?_⟩⟩
  · ext x
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq]
    exact and_congr_left fun hxc => hout t ht x hxc
  · rcases hshape with hA | hB
    · exact iff_of_true (hthrough t ht _ (hcpt t ht) (fun _ => Iff.rfl) ((hA t ht).1 hlt'))
        (hthrough 0 h0 _ F.link.isCompact_carrier hF ((hA 0 h0).1 hτ0))
    · exact iff_of_false (hcut t ht _ (fun _ => Iff.rfl) ((hB t ht).1 hlt'))
        (hcut 0 h0 _ hF ((hB 0 h0).1 hτ0))
  · rcases hshape with hA | hB
    · exact iff_of_false (hcut t ht _ (fun _ => Iff.rfl) ((hA t ht).2 hgt))
        (not_not.2 (hthrough 0 h0 _ F.link.isCompact_carrier hF ((hA 0 h0).1 hτ0)))
    · exact iff_of_true (hthrough t ht _ (hcpt t ht) (fun _ => Iff.rfl) ((hB t ht).2 hgt))
        (hcut 0 h0 _ hF ((hB 0 h0).1 hτ0))

/-- Value. A saddle attaches a handle: over a region of the plane, the image of a square with a
lower and an upper side, it takes away the two arcs of the link that run from the lower to the
upper side and puts in two arcs of which none does, or the other way round; elsewhere it leaves
the link as it is.  So in exactly one of the two links a connected piece of the link over the
region meets both sides. -/
theorem IsSaddleStep.exists_handle {F : Frame X} {G : Frame Y}
    {E : LinkCobordism F.link G.link} {s : MovieStep X Y} (hs : IsSaddleStep F G E s) :
    ∃ e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
      let runsAcross : Set (EuclideanSpace ℝ (Fin 3)) → Prop := fun K =>
        ∃ C ⊆ K ∩ vertCylinder (e '' unitSquare), IsPreconnected C ∧
          (C ∩ vertCylinder (e '' {z | z 1 = -1})).Nonempty ∧
          (C ∩ vertCylinder (e '' {z | z 1 = 1})).Nonempty
      F.link.carrier \ vertCylinder (e '' unitSquare) =
          G.link.carrier \ vertCylinder (e '' unitSquare) ∧
        (runsAcross F.link.carrier ↔ ¬ runsAcross G.link.carrier) := by
  obtain ⟨e, τ, hτ, h⟩ := hs.exists_time
  have hG : {x | (x, (1 : ℝ)) ∈ E.carrier} = G.link.carrier :=
    Set.ext (FurtherTheory.MovieGeneric.mem_carrier_one E)
  obtain ⟨hout, -, hrun⟩ := h 1 ⟨zero_le_one, le_rfl⟩
  rw [hG] at hout hrun
  exact ⟨e, hout.symm, by simp only [hrun hτ.2, not_not]⟩

end Kinds

section Levels

variable {X Y Z : Σ P : PD, P.Orientation}

/-- Property. The frames of a movie are levels of the surface that is cut exactly at them, at
times strictly between `0` and `1` that increase along the list: the frame number `k` between
the two ends is the slice of the surface at the time `ts[k]`.  So the movie is read off that
surface by slicing it, as the movie of a surface in generic position is. -/
theorem Movie.IsCutExactly.exists_levels {m : Movie X Z} {F₀ : Frame X}
    {J : List (Σ Y : Σ P : PD, P.Orientation, Frame Y)} {F₁ : Frame Z}
    {S : LinkCobordism F₀.link F₁.link} (h : m.IsCutExactly F₀ J F₁ S) :
    ∃ ts : List ℝ, (∀ t ∈ ts, 0 < t ∧ t < 1) ∧ ts.Pairwise (· < ·) ∧
      List.Forall₂ (fun t H => {x | (x, t) ∈ S.carrier} = H.2.link.carrier) ts J := by
  induction m generalizing J with
  | nil =>
    simp only [Movie.IsCutExactly] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨[], by simp, List.Pairwise.nil, List.Forall₂.nil⟩
  | cons m s ih =>
    cases m with
    | nil =>
      simp only [Movie.IsCutExactly] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨[], by simp, List.Pairwise.nil, List.Forall₂.nil⟩
    | cons m s' =>
      simp only [Movie.IsCutExactly] at ih h
      obtain ⟨J', G, S₁, T, rfl, hcut, -, rfl⟩ := h
      obtain ⟨ts, hmem, hinc, hlev⟩ := ih hcut
      refine ⟨ts.map (· / 2) ++ [1 / 2], fun t ht => ?_, ?_, List.rel_append ?_ ?_⟩
      · rcases List.mem_append.1 ht with ht | ht
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
          exact ⟨by linarith [hmem u hu], by linarith [hmem u hu]⟩
        · obtain rfl := List.mem_singleton.1 ht
          norm_num
      · refine List.pairwise_append.2 ⟨hinc.map _ fun a b hab => ?_, List.pairwise_singleton _ _,
          fun a ha b hb => ?_⟩
        · show a / 2 < b / 2
          linarith
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ha
          obtain rfl := List.mem_singleton.1 hb
          show u / 2 < 1 / 2
          linarith [hmem u hu]
      · rw [List.forall₂_map_left_iff]
        clear hinc hcut ih
        induction hlev with
        | nil => exact List.Forall₂.nil
        | @cons u H us Hs huH hrest ih' =>
          refine List.Forall₂.cons ?_ (ih' fun v hv => hmem v (List.mem_cons_of_mem _ hv))
          have hu := hmem u List.mem_cons_self
          rw [← huH]
          ext x
          show (_ ∧ (x, 2 * (u / 2)) ∈ S₁.carrier ∨ _ ∧ (x, 2 * (u / 2) - 1) ∈ T.carrier) ↔
            (x, u) ∈ S₁.carrier
          have h2 : 2 * (u / 2) = u := by ring
          rw [h2]
          refine ⟨?_, fun hx => Or.inl ⟨by show u / 2 ≤ 1 / 2; linarith, hx⟩⟩
          rintro (⟨-, hx⟩ | ⟨hle, -⟩)
          · exact hx
          · have : (1 : ℝ) / 2 ≤ u / 2 := hle
            linarith
      · refine List.Forall₂.cons ?_ List.Forall₂.nil
        ext x
        show (_ ∧ (x, 2 * (1 / 2 : ℝ)) ∈ S₁.carrier ∨
            _ ∧ (x, 2 * (1 / 2 : ℝ) - 1) ∈ T.carrier) ↔ x ∈ G.link.carrier
        have h1 : 2 * (1 / 2 : ℝ) = 1 := by norm_num
        have h0 : (1 : ℝ) - 1 = 0 := by norm_num
        rw [h1, h0]
        obtain ⟨ε, hε, hbot⟩ := T.bottom'
        obtain ⟨ε', hε', htop⟩ := S₁.top'
        have hS₁ := (htop 1 (by linarith)).1 x
        have hT₀ := (hbot 0 hε).1 x
        exact ⟨fun hx => hx.elim (fun h => hS₁.1 h.2) fun h => hT₀.1 h.2,
          fun hx => Or.inl ⟨le_refl (1 / 2 : ℝ), hS₁.2 hx⟩⟩

/-- Property. The notion for a surface that is already in generic position: a movie presents
every cobordism that is cut exactly at its frames, with no isotopy at all. -/
theorem Movie.IsCutExactly.represents {m : Movie X Z} {F₀ : Frame X}
    {J : List (Σ Y : Σ P : PD, P.Orientation, Frame Y)} {F₁ : Frame Z}
    {S : LinkCobordism F₀.link F₁.link} (h : m.IsCutExactly F₀ J F₁ S) :
    m.Represents F₀ J F₁ S :=
  ⟨S, LinkCobordism.IsotopicB.refl S, h⟩

/-- Property. The notion of the definition with a bound on the isotopy given back: whatever
`ε > 0` is, a movie presents `S` exactly when finitely many isotopies, none of which moves a
point of its surface as far as `ε`, carry `S` to a surface cut exactly at the frames.  So small
isotopies into generic position present just what the movie presents. -/
theorem Movie.represents_iff_small_isotopies {m : Movie X Z} {F₀ : Frame X}
    {J : List (Σ Y : Σ P : PD, P.Orientation, Frame Y)} {F₁ : Frame Z}
    {S : LinkCobordism F₀.link F₁.link} {ε : ℝ} (hε : 0 < ε) :
    m.Represents F₀ J F₁ S ↔
      ∃ S' : LinkCobordism F₀.link F₁.link,
        Relation.ReflTransGen (fun A B : LinkCobordism F₀.link F₁.link =>
          ∃ ψ : ℝ → (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ),
              𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)⟯ (EuclideanSpace ℝ (Fin 3) × ℝ),
            ContDiff ℝ ∞ (fun p : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) => ψ p.1 p.2) ∧
              (∀ p, ψ 0 p = p) ∧ (∀ u p, p.2 ≤ 0 ∨ 1 ≤ p.2 → ψ u p = p) ∧
              ψ 1 '' A.carrier = B.carrier ∧
              (∀ V φ, IsPositiveChart A.carrier A.coframe V φ →
                IsPositiveChart B.carrier B.coframe V (ψ 1 ∘ φ)) ∧
              ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ A.carrier, dist (ψ u p) p < ε) S S' ∧
          m.IsCutExactly F₀ J F₁ S' := by
  constructor
  · rintro ⟨S', hS, hcut⟩
    refine ⟨S', Relation.ReflTransGen.mono (fun A B h => ?_) _ _
      (FurtherTheory.MovedCobordism.exists_chain hε hS), hcut⟩
    obtain ⟨ψ, h₁, h₂, h₃, ⟨h₄, h₅⟩, h₆⟩ := h
    exact ⟨ψ, h₁, h₂, h₃, h₄, h₅, h₆⟩
  · rintro ⟨S', hS, hcut⟩
    refine ⟨S', FurtherTheory.MovedCobordism.isotopicB_of_chain (ε := ε)
      (Relation.ReflTransGen.mono (fun A B h => ?_) _ _ hS), hcut⟩
    obtain ⟨ψ, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
    exact ⟨ψ, h₁, h₂, h₃, ⟨h₄, h₅⟩, h₆⟩

/-- Example. The sphere of a birth and a death is cut exactly at the round unknot: there is a
movie of two steps, a birth and a death, and a link cobordism from the empty link to itself that
is cut exactly at the frame of the unknot between the two, so that its slice at the time `1 / 2`
is that unknot, and which the movie presents. -/
theorem exists_isCutExactly_birth_death (o₀ : (Example.unlink 0).Orientation)
    (o₁ : (Example.unlink 1).Orientation) :
    ∃ (F₀ : Frame ⟨Example.unlink 0, o₀⟩) (F₁ : Frame ⟨Example.unlink 1, o₁⟩)
      (b : MovieStep ⟨Example.unlink 0, o₀⟩ ⟨Example.unlink 1, o₁⟩)
      (d : MovieStep ⟨Example.unlink 1, o₁⟩ ⟨Example.unlink 0, o₀⟩)
      (S : LinkCobordism F₀.link F₀.link),
      F₀.n = 0 ∧ HEq F₁.link Knot.unknot ∧ b.kind = MoveKind.birth ∧ d.kind = MoveKind.death ∧
        (((Movie.nil _).snoc b).snoc d).IsCutExactly F₀ [⟨_, F₁⟩] F₀ S ∧
        (∀ x, (x, (1 / 2 : ℝ)) ∈ S.carrier ↔ x ∈ F₁.link.carrier) ∧
        (((Movie.nil _).snoc b).snoc d).Represents F₀ [⟨_, F₁⟩] F₀ S := by
  obtain ⟨F₀, F₁, E, E', b, d, h0, h1, hb, hd, hbE, hdE, -, -⟩ :=
    exists_isRealizedBy_birth_death o₀ o₁
  set P := ((LinkCobordism.cylinder F₀.link).stack E).stack (LinkCobordism.cylinder F₁.link)
  set Q := ((LinkCobordism.cylinder F₁.link).stack E').stack (LinkCobordism.cylinder F₀.link)
  have hcut : (((Movie.nil _).snoc b).snoc d).IsCutExactly F₀ [⟨_, F₁⟩] F₀ (P.stack Q) := by
    simp only [Movie.IsCutExactly]
    exact ⟨[], F₁, P, Q, rfl,
      ⟨rfl, F₀, F₁, _, E, _, isPlanarIsotopy_cylinder F₀, hbE, isPlanarIsotopy_cylinder F₁, rfl⟩,
      ⟨F₁, F₀, _, E', _, isPlanarIsotopy_cylinder F₁, hdE, isPlanarIsotopy_cylinder F₀, rfl⟩,
      rfl⟩
  refine ⟨F₀, F₁, b, d, P.stack Q, h0, h1, hb, hd, hcut, fun x => ?_, hcut.represents⟩
  show (_ ∧ (x, 2 * (1 / 2 : ℝ)) ∈ P.carrier ∨ _ ∧ (x, 2 * (1 / 2 : ℝ) - 1) ∈ Q.carrier) ↔
    x ∈ F₁.link.carrier
  have h1' : 2 * (1 / 2 : ℝ) = 1 := by norm_num
  have h0' : (1 : ℝ) - 1 = 0 := by norm_num
  rw [h1', h0']
  obtain ⟨ε, hε, hbot⟩ := Q.bottom'
  obtain ⟨ε', hε', htop⟩ := P.top'
  exact ⟨fun hx => hx.elim (fun h => ((htop 1 (by linarith)).1 x).1 h.2)
    fun h => ((hbot 0 hε).1 x).1 h.2,
    fun hx => Or.inl ⟨le_refl (1 / 2 : ℝ), ((htop 1 (by linarith)).1 x).2 hx⟩⟩

/-- Failing example, and the two notions differ. Over a link with a component there is a
cobordism, the product pushed sideways at the middle times, that the movie with a single frame
presents, as it is isotopic to the product, although it is not cut exactly at that frame. -/
theorem exists_represents_not_isCutExactly {k : ℕ} (F : Frame X) (hF : F.n = k + 1) :
    ∃ S : LinkCobordism F.link F.link,
      (Movie.nil X).Represents F [] F S ∧ ¬ (Movie.nil X).IsCutExactly F [] F S := by
  obtain ⟨n, L, D, hD, comp, par, hm, loop⟩ := F
  obtain rfl : n = k + 1 := hF
  have he : (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun h => by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  refine ⟨shearedCylinder L !₂[1, 0, 0], (Movie.represents_nil _ _ _ _).2
    ⟨rfl, rfl, (isotopic_cylinder_shearedCylinder L _).symm⟩, fun h => ?_⟩
  simp only [Movie.IsCutExactly] at h
  obtain ⟨-, hh, hS⟩ := h
  exact shearedCylinder_carrier_ne L he (congrArg LinkCobordism.carrier hS).symm

/-- Property. Generic position. A surface presented by a movie of steps none of which is a saddle
is moved by an isotopy relative to the boundary onto a presented surface in generic position: its
slices are links with diagrams at all but finitely many times. -/
theorem Movie.Represents.exists_isGeneric {m : Movie X Z}
    (hm : FurtherTheory.MovieGeneric.HasNoSaddle m) {F₀ : Frame X}
    {J : List (Σ Y : Σ P : PD, P.Orientation, Frame Y)} {F₁ : Frame Z}
    {S : LinkCobordism F₀.link F₁.link} (h : m.Represents F₀ J F₁ S) :
    ∃ S' : LinkCobordism F₀.link F₁.link,
      S.IsotopicB S' ∧ S'.IsGeneric ∧ m.Represents F₀ J F₁ S' :=
  FurtherTheory.MovieGeneric.exists_isGeneric_of_represents hm h

/-- Example. A small isotopy into generic position. The round unknot stood upright for an interval
of times and laid back sweeps out a surface that is not in generic position; isotopies that move
its points as little as one likes carry it to elementary cobordisms of one isotopy of the plane,
which are in generic position, and the movie of that one step presents it. -/
theorem exists_represents_not_isGeneric (o : (Example.unlink 1).Orientation) :
    ∃ (F : Frame ⟨Example.unlink 1, o⟩)
      (s : MovieStep ⟨Example.unlink 1, o⟩ ⟨Example.unlink 1, o⟩)
      (S : LinkCobordism F.link F.link),
      HEq F.link Knot.unknot ∧ s.kind = MoveKind.isotopy ∧ ¬ S.IsGeneric ∧
        (∀ ε > 0, ∃ S' : LinkCobordism F.link F.link,
          FurtherTheory.MovieGeneric.IsNearIsotopic ε S S' ∧ S'.IsGeneric ∧
            s.IsRealizedBy F F S') ∧
        ((Movie.nil _).snoc s).Represents F [] F S := by
  obtain ⟨F, hn, hL⟩ := exists_frame_unknot o
  obtain ⟨n, L, D, hD, comp, par, hm, loop⟩ := F
  obtain rfl : n = 1 := hn
  obtain rfl := eq_of_heq hL
  obtain ⟨S, hgen, -, hnear, hS⟩ := FurtherTheory.MovieGeneric.exists_tipped
    (⟨1, _, D, hD, comp, par, hm, loop⟩ : Frame ⟨Example.unlink 1, o⟩)
    (fun i θ => by
      obtain rfl := Subsingleton.elim i (0 : Fin 1)
      show (!₂[Real.cos θ, Real.sin θ, (0 : ℝ)] : EuclideanSpace ℝ (Fin 3)) 2 = 0
      simp) Nat.one_pos
  exact ⟨_, _, S, HEq.rfl, rfl, hgen, hnear, hS⟩

/-- Failing example. A presented surface need not be a stack of pieces: the tipped round unknot
is presented by the movie of one isotopy step and is not cut exactly at its frames. -/
theorem exists_represents_single_not_isCutExactly (o : (Example.unlink 1).Orientation) :
    ∃ (F : Frame ⟨Example.unlink 1, o⟩)
      (s : MovieStep ⟨Example.unlink 1, o⟩ ⟨Example.unlink 1, o⟩)
      (S : LinkCobordism F.link F.link),
      s.kind = MoveKind.isotopy ∧ ((Movie.nil _).snoc s).Represents F [] F S ∧
        ¬ ((Movie.nil _).snoc s).IsCutExactly F [] F S := by
  obtain ⟨F, hn, hL⟩ := exists_frame_unknot o
  obtain ⟨n, L, D, hD, comp, par, hm, loop⟩ := F
  obtain rfl : n = 1 := hn
  obtain rfl := eq_of_heq hL
  obtain ⟨S, hS, hne⟩ := FurtherTheory.MovieGeneric.exists_represents_ne_stack
    (⟨1, _, D, hD, comp, par, hm, loop⟩ : Frame ⟨Example.unlink 1, o⟩)
    (fun i θ => by
      obtain rfl := Subsingleton.elim i (0 : Fin 1)
      show (!₂[Real.cos θ, Real.sin θ, (0 : ℝ)] : EuclideanSpace ℝ (Fin 3)) 2 = 0
      simp) Nat.one_pos
  refine ⟨_, _, S, rfl, hS, fun h => ?_⟩
  simp only [Movie.IsCutExactly] at h
  obtain ⟨-, F', G', I, E, I', hI, hE, hI', hSeq⟩ := h
  exact hne F' G' I E I' hI hE hI' hSeq

/-- Example. A saddle in generic position: there is a saddle step whose elementary cobordism is
generic, its slices being links with diagrams at all but one time. -/
theorem exists_isRealizedBy_saddle_isGeneric (o₁ : (Example.unlink 1).Orientation)
    (o₂ : (Example.unlink 2).Orientation) :
    ∃ (F : Frame ⟨Example.unlink 1, o₁⟩) (G : Frame ⟨Example.unlink 2, o₂⟩)
      (E : LinkCobordism F.link G.link)
      (s : MovieStep ⟨Example.unlink 1, o₁⟩ ⟨Example.unlink 2, o₂⟩),
      s.kind = MoveKind.saddle ∧ s.IsRealizedBy F G E ∧ E.IsGeneric ∧
        ((Movie.nil _).snoc s).Represents F [] G E := by
  obtain ⟨F, G, E, s, -, -, -, -, hk, hs, hE, -, -, hR⟩ := exists_isRealizedBy_saddle o₁ o₂
  exact ⟨F, G, E, s, hk, hs,
    FurtherTheory.MovieGeneric.isGeneric_of_carrier_eq_saddleCarrier
      (Set.ext fun p => hE p.1 p.2), hR⟩

end Levels

end Knot
