/-
Tests for Reidemeister moves in a named disc.
-/
import Canon.Diagram.MoveInDisc
import Canon.Diagram.PlaneMoves.Sanity
import Canon.Lemmas.Diagram.DiscTransversal
import Canon.Lemmas.Diagram.PlaneDisc

/-!
# Tests for `Diagram.PlaneDiagram.IsReidemeisterMoveIn`

* The named set is a closed disc, compact and connected, and it need not be round: a kink is added
  in a round disc cut by a line.  A set that is not a closed disc carries no move, even if it
  contains the same points of the diagrams as a disc of a move.
* The boundary of the disc crosses the two diagrams transversally.  For a round disc this says
  that no tangent vector of the diagrams on the boundary circle is orthogonal to the radius.  It
  is a condition near the points where the diagram meets the boundary; there the diagram passes
  from the inside of the set to the outside; and a boundary that crosses one of two diagrams that
  differ only inside the set transversally crosses the other one too, in the same direction.  A
  round disc that touches the round circle is not transversal to it, and a disc with a corner on
  the diagram carries no move, even if it is a closed disc that contains the same points of the
  diagrams as a disc of a move.
* The descriptions of the moves in a subset of the plane are, for a round disc, the descriptions
  in a round disc; so a move in a round disc is a Reidemeister move whose round disc has a
  boundary circle transversal to the two diagrams.
* A move in a disc can be undone by a move in the same disc.
* Outside the disc nothing changes: the two diagrams have the same points, overcrossings and
  tangent vectors there, meet the disc at the same points of the circles, and have the same
  crossings outside its interior; outside a round disc the crossings have the same signs.
* The boundary of the disc meets the two diagrams in the same finitely many points; the boundary
  circle of a round disc passes through no crossing.
* The interior of the disc contains a piece of both diagrams; a round disc never contains a whole
  diagram: the diagram leaves it through the boundary circle.  No diagram arises from itself, and
  a move changes the diagram inside the interior of the disc.
* The disc enters only through what it contains and through the way its boundary crosses the
  diagrams: a move in a disc is a move in every closed disc that contains, in itself and in its
  interior, the same points of the two diagrams and whose boundary crosses them transversally; and
  the remainder of the diagram is unchanged context.
* A move in a round disc changes the number of crossings by one (type I), by two (type II) or not
  at all (type III), and does not change the link.
* Examples in explicit discs: a kink added to the round circle and removed again, in a disc whose
  boundary circle is transversal to the two circles; a finger pushed over a circle, a circle pushed
  over the finger, and the finger withdrawn; a strand moved across a crossing.
* Non-examples: the clasp does not arise from two disjoint circles by a move in any round disc;
  the kink of the example is not added in a disc elsewhere on the circle, nor in a larger disc
  around the disc of the example, nor in a disc away from the circle, nor in the disc of the
  example cut along the chord between the two points where its boundary meets the circle.
-/

namespace Diagram

namespace PlaneDiagram

open Set Witness

variable {n : ℕ} {D D' : PlaneDiagram n} {Δ : Set (EuclideanSpace ℝ (Fin 2))}
  {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}

/-! ### The named disc -/

/-- **The named set of a move is a closed disc**: it is the image of the closed unit disc under an
embedding, and so it is compact and connected. -/
theorem IsReidemeisterMoveIn.isClosedDisc (h : D.IsReidemeisterMoveIn D' Δ) :
    (∃ e : Metric.closedBall (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 2),
        Topology.IsEmbedding e ∧ range e = Δ) ∧ IsCompact Δ ∧ IsConnected Δ :=
  ⟨h.1.1, isCompact_of_isClosedDisc h.1.1, isConnected_of_isClosedDisc h.1.1⟩

/-! ### The boundary crosses the diagrams transversally -/

/-- **Transversality to a round disc**: the boundary circle of a round disc of positive radius
crosses a diagram transversally exactly if, wherever the diagram meets the circle, its tangent
vector is not orthogonal to the radius, that is, not tangent to the circle. -/
theorem isTransversalToBoundary_closedBall_iff (hr : 0 < r) :
    D.IsTransversalToBoundary (Metric.closedBall c r) ↔
      ∀ j u, D j u ∈ Metric.sphere c r → inner ℝ (D j u - c) (deriv (D j) u) ≠ 0 :=
  ⟨inner_ne_zero_of_transversal_closedBall hr,
    transversal_of_eventually_iff_closedBall hr
      fun _ _ _ => Filter.Eventually.of_forall fun _ => Iff.rfl⟩

/-- **Transversality is a condition near the points where the diagram meets the boundary**: if
`Δ'` agrees with `Δ` near every point where the diagram meets the boundary of `Δ'`, and the
boundary of `Δ` crosses the diagram transversally, then so does the boundary of `Δ'`. -/
theorem IsTransversalToBoundary.congr_nhds {Δ' : Set (EuclideanSpace ℝ (Fin 2))}
    (h : D.IsTransversalToBoundary Δ)
    (hΔ : ∀ j u, D j u ∈ frontier Δ' → ∀ᶠ x in nhds (D j u), x ∈ Δ' ↔ x ∈ Δ) :
    D.IsTransversalToBoundary Δ' := by
  intro j u hu
  obtain ⟨f, hf, hfΔ, hd⟩ := h j u ((mem_frontier_congr (hΔ j u hu)).1 hu)
  exact ⟨f, hf, by filter_upwards [hΔ j u hu, hfΔ] with x h1 h2 using h1.trans h2, hd⟩

/-- **At a transversal crossing the diagram passes through the boundary**: a point of the circles
that the diagram maps to the boundary of `Δ` is mapped into `Δ`, and arbitrarily near it there are
points of the circle that the diagram maps into `Δ` and points that it maps outside `Δ`.  So the
diagram does not touch the boundary from one side. -/
theorem IsTransversalToBoundary.frequently_mem_and_notMem (h : D.IsTransversalToBoundary Δ)
    {j : Fin n} {u : ℝ} (hu : D j u ∈ frontier Δ) :
    D j u ∈ Δ ∧ (∃ᶠ v in nhdsWithin u {u}ᶜ, D j v ∈ Δ) ∧ ∃ᶠ v in nhdsWithin u {u}ᶜ, D j v ∉ Δ := by
  obtain ⟨f, hf, hfΔ, hd⟩ := h j u hu
  exact ⟨(eq_zero_of_mem_frontier hf.continuous hfΔ hu).2,
    frequently_mem_of_transversal (D.differentiableAt j u).continuousAt hf.continuous hfΔ hu hd,
    frequently_notMem_of_transversal (D.differentiableAt j u).continuousAt hf.continuous hfΔ hu hd⟩

/-- **A diagram that agrees with `D` outside the set crosses the boundary in the same
direction**: where the boundary of `Δ` crosses `D` transversally, a diagram that has the same
points as `D` wherever `D` is outside the interior of `Δ` has the same tangent vector. -/
theorem IsTransversalToBoundary.deriv_eq (h : D.IsTransversalToBoundary Δ) {j : Fin n} {u : ℝ}
    (hu : D j u ∈ frontier Δ) (heq : ∀ v, D j v ∉ interior Δ → D' j v = D j v) :
    deriv (D' j) u = deriv (D j) u := by
  obtain ⟨f, hf, hfΔ, hd⟩ := h j u hu
  exact deriv_eq_of_transversal hf.continuous hfΔ hu hd heq

/-- **The boundary crosses two diagrams that differ only inside the set transversally
together.** -/
theorem ChangedInRegion.isTransversalToBoundary {C O : Fin n → ℝ → Prop}
    (h : ChangedInRegion D D' Δ C O) (hT : D.IsTransversalToBoundary Δ) :
    D'.IsTransversalToBoundary Δ :=
  transversal_of_eq_off hT (fun j u hu => (h.1 j u fun hO => hu ((h.2.1.2 j u).2 hO)).1)
    fun j u hu => (h.2.2.2 j u).2 ((h.2.1.2 j u).1 hu)

/-- **A round disc that touches the round circle is not transversal to it**: the boundary circle
of the disc with centre `(2, 0)` and radius `1` does not cross the round circle transversally. -/
theorem not_isTransversalToBoundary_kinkDiagram_tangent (r₁ r₂ : Bool) :
    ¬ (kinkDiagram false false r₁ r₂).IsTransversalToBoundary (Metric.closedBall !₂[2, 0] 1) := by
  intro h
  refine (isTransversalToBoundary_closedBall_iff one_pos).1 h 0 0 ?_ ?_
  · rw [kinkDiagram_false_false_apply, Real.cos_zero, Real.sin_zero,
      mk_mem_sphere_iff (by norm_num)]
    norm_num
  · rw [deriv_kinkDiagram_of_abs_sin_lt false false r₁ r₂ 0 (by rw [Real.sin_zero]; norm_num),
      kinkDiagram_false_false_apply, Real.cos_zero, Real.sin_zero, inner_mk_sub_mk]
    norm_num

/-- **A corner on the diagram is not a transversal crossing**: the boundary of the round disc of
the first example cut along the chord between the two points where its boundary circle meets the
kinked circles does not cross the kinked circles transversally. -/
theorem not_isTransversalToBoundary_kinkDiagram_cornerDisc (a b r₁ r₂ : Bool) :
    ¬ (kinkDiagram a b r₁ r₂).IsTransversalToBoundary
      (Metric.closedBall kinkCentre (197 / 100) ∩ {p | -24 / 25 ≤ p 0}) := by
  intro h
  obtain ⟨f, hf, hfΔ, hd⟩ :=
    h 0 kinkArc (kinkDiagram_kinkArc_mem_frontier_cornerDisc a b r₁ r₂ 0)
  exact hd (deriv_kinkDiagram_cornerDisc_eq_zero a b r₁ r₂ 0
    (hf.differentiable (by simp)).differentiableAt hfΔ)

/-! ### Round discs -/

/-- A round disc of non-zero radius meets a diagram in arcs as a subset of the plane exactly if it
does so as a round disc. -/
theorem meetsRegion_closedBall_iff (hr : r ≠ 0) {C O : Fin n → ℝ → Prop} :
    D.MeetsRegion (Metric.closedBall c r) C O ↔ D.MeetsDisc c r C O := by
  unfold MeetsRegion MeetsDisc
  rw [interior_closedBall c hr]

/-- Two diagrams differ only inside a round disc of non-zero radius, taken as a subset of the
plane, exactly if they differ only inside the round disc. -/
theorem changedInRegion_closedBall_iff (hr : r ≠ 0) {C O : Fin n → ℝ → Prop} :
    ChangedInRegion D D' (Metric.closedBall c r) C O ↔ ChangedInDisc D D' c r C O := by
  unfold ChangedInRegion ChangedInDisc
  rw [meetsRegion_closedBall_iff hr, meetsRegion_closedBall_iff hr]

/-- A kink is added inside a round disc of non-zero radius, taken as a subset of the plane,
exactly if it is added inside the round disc. -/
theorem addsKinkIn_closedBall_iff (hr : r ≠ 0) {i : Fin n} {a b s t : ℝ} :
    AddsKinkIn D D' (Metric.closedBall c r) i a b s t ↔ AddsKink D D' c r i a b s t := by
  unfold AddsKinkIn AddsKink
  rw [changedInRegion_closedBall_iff hr]

/-- A strand is pushed over another inside a round disc of non-zero radius, taken as a subset of
the plane, exactly if it is pushed over it inside the round disc. -/
theorem addsBigonIn_closedBall_iff (hr : r ≠ 0) {i j : Fin n} {a b a' b' : ℝ} {p q : ℝ × ℝ} :
    AddsBigonIn D D' (Metric.closedBall c r) i j a b a' b' p q ↔
      AddsBigon D D' c r i j a b a' b' p q := by
  unfold AddsBigonIn AddsBigon
  rw [changedInRegion_closedBall_iff hr]

/-- A round disc of non-zero radius, taken as a subset of the plane, meets a diagram in a triangle
of three layered arcs exactly if the round disc does. -/
theorem isTriangleIn_closedBall_iff (hr : r ≠ 0) {i j k : Fin n} {a b a' b' a'' b'' : ℝ}
    {x y z : ℝ × ℝ} :
    D.IsTriangleIn (Metric.closedBall c r) i j k a b a' b' a'' b'' x y z ↔
      D.IsTriangle c r i j k a b a' b' a'' b'' x y z := by
  unfold IsTriangleIn IsTriangle
  rw [meetsRegion_closedBall_iff hr]

/-- Two pairs of parameters come in opposite orders exactly if the first pair is increasing and
the second decreasing, or the first decreasing and the second increasing. -/
theorem oppositeOrder_iff {s t s' t' : ℝ} :
    OppositeOrder s t s' t' ↔ s < t ∧ t' < s' ∨ t < s ∧ s' < t' := by
  unfold OppositeOrder
  rw [mul_neg_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr ⟨sub_pos.1 h1, sub_neg.1 h2⟩
    · exact Or.inl ⟨sub_neg.1 h1, sub_pos.1 h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr ⟨sub_neg.2 h1, sub_pos.2 h2⟩
    · exact Or.inl ⟨sub_pos.2 h1, sub_neg.2 h2⟩

/-- A strand is moved across a crossing inside a round disc of non-zero radius, taken as a subset
of the plane, exactly if it is moved across it inside the round disc. -/
theorem slidesTriangleIn_closedBall_iff (hr : r ≠ 0) {i j k : Fin n} {a b a' b' a'' b'' : ℝ}
    {x y z x' y' z' : ℝ × ℝ} :
    SlidesTriangleIn D D' (Metric.closedBall c r) i j k a b a' b' a'' b'' x y z x' y' z' ↔
      SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z' := by
  unfold SlidesTriangleIn SlidesTriangle
  rw [isTriangleIn_closedBall_iff hr, isTriangleIn_closedBall_iff hr, oppositeOrder_iff,
    oppositeOrder_iff, oppositeOrder_iff]

/-- **A move in a round disc**: the diagram `D'` arises from `D` by a move in the round disc with
centre `c` and radius `r` exactly if the tangent vectors of the two diagrams on the boundary
circle are not orthogonal to the radius, and inside this disc a kink is added or removed, or a
strand is pushed over another or withdrawn, or a strand is moved across a crossing, as the moves
are described in a round disc; the radius is then positive. -/
theorem isReidemeisterMoveIn_closedBall_iff :
    D.IsReidemeisterMoveIn D' (Metric.closedBall c r) ↔
      ((∀ j u, D j u ∈ Metric.sphere c r → inner ℝ (D j u - c) (deriv (D j) u) ≠ 0) ∧
        ∀ j u, D' j u ∈ Metric.sphere c r → inner ℝ (D' j u - c) (deriv (D' j) u) ≠ 0) ∧
      ((∃ i a b s t, AddsKink D D' c r i a b s t ∨ AddsKink D' D c r i a b s t) ∨
        (∃ i j a b a' b' p q,
          AddsBigon D D' c r i j a b a' b' p q ∨ AddsBigon D' D c r i j a b a' b' p q) ∨
        ∃ i j k a b a' b' a'' b'' x y z x' y' z',
          SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') := by
  constructor
  · rintro ⟨⟨hd, hT, hT'⟩, h⟩
    have hr : 0 < r := pos_of_isClosedDisc_closedBall hd
    simp only [addsKinkIn_closedBall_iff hr.ne', addsBigonIn_closedBall_iff hr.ne',
      slidesTriangleIn_closedBall_iff hr.ne'] at h
    exact ⟨⟨(isTransversalToBoundary_closedBall_iff hr).1 hT,
      (isTransversalToBoundary_closedBall_iff hr).1 hT'⟩, h⟩
  · rintro ⟨⟨hT, hT'⟩, h⟩
    have hr : 0 < r := by
      rcases h with ⟨i, a, b, s, t, h | h⟩ | ⟨i, j, a, b, a', b', p, q, h | h⟩ |
        ⟨i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', h⟩
      · exact Metric.pos_of_mem_ball h.apply_mem_ball
      · exact Metric.pos_of_mem_ball h.apply_mem_ball
      · exact Metric.pos_of_mem_ball (h.apply_mem_ball h.fst_mem_arcMeet)
      · exact Metric.pos_of_mem_ball (h.apply_mem_ball h.fst_mem_arcMeet)
      · exact Metric.pos_of_mem_ball h.apply_top_middle_mem_ball
    refine ⟨⟨isClosedDisc_closedBall c hr, (isTransversalToBoundary_closedBall_iff hr).2 hT,
      (isTransversalToBoundary_closedBall_iff hr).2 hT'⟩, ?_⟩
    simp only [addsKinkIn_closedBall_iff hr.ne', addsBigonIn_closedBall_iff hr.ne',
      slidesTriangleIn_closedBall_iff hr.ne']
    exact h

/-- **A move in a round disc is a Reidemeister move.** -/
theorem IsReidemeisterMoveIn.isReidemeisterMove
    (h : D.IsReidemeisterMoveIn D' (Metric.closedBall c r)) : D.IsReidemeisterMove D' := by
  rcases (isReidemeisterMoveIn_closedBall_iff.1 h).2 with
    ⟨i, a, b, s, t, h | h⟩ | ⟨i, j, a, b, a', b', p, q, h | h⟩ |
    ⟨i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', h⟩
  · exact Or.inl (Or.inl ⟨c, r, i, a, b, s, t, h⟩)
  · exact Or.inl (Or.inr ⟨c, r, i, a, b, s, t, h⟩)
  · exact Or.inr (Or.inl (Or.inl ⟨c, r, i, j, a, b, a', b', p, q, h⟩))
  · exact Or.inr (Or.inl (Or.inr ⟨c, r, i, j, a, b, a', b', p, q, h⟩))
  · exact Or.inr (Or.inr ⟨c, r, i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', h⟩)

/-- **On the boundary circle of a round disc of a move no tangent vector of the two diagrams is
orthogonal to the radius.** -/
theorem IsReidemeisterMoveIn.inner_deriv_ne_zero
    (h : D.IsReidemeisterMoveIn D' (Metric.closedBall c r)) {j : Fin n} {u : ℝ}
    (hu : D j u ∈ Metric.sphere c r) :
    inner ℝ (D j u - c) (deriv (D j) u) ≠ 0 ∧ inner ℝ (D' j u - c) (deriv (D' j) u) ≠ 0 := by
  have hr : r ≠ 0 := (pos_of_isClosedDisc_closedBall h.1.1).ne'
  have e : D' j u = D j u := by
    rcases h with ⟨-, ⟨i, a, b, s, t, h | h⟩ | ⟨i, j', a, b, a', b', p, q, h | h⟩ |
      ⟨i, j', k, a, b, a', b', a'', b'', x, y, z, x', y', z', h⟩⟩
    · exact (h.1.1 j u fun hO => (Metric.mem_ball.1 (by
        have := (h.1.2.1.2 j u).2 hO; rwa [interior_closedBall c hr] at this)).ne
        (Metric.mem_sphere.1 hu)).1
    · exact ((h.1.1 j u fun hO => (Metric.mem_ball.1 (by
        have := (h.1.2.2.2 j u).2 hO; rwa [interior_closedBall c hr] at this)).ne
        (Metric.mem_sphere.1 hu)).1).symm
    · exact (h.1.1 j u fun hO => (Metric.mem_ball.1 (by
        have := (h.1.2.1.2 j u).2 hO; rwa [interior_closedBall c hr] at this)).ne
        (Metric.mem_sphere.1 hu)).1
    · exact ((h.1.1 j u fun hO => (Metric.mem_ball.1 (by
        have := (h.1.2.2.2 j u).2 hO; rwa [interior_closedBall c hr] at this)).ne
        (Metric.mem_sphere.1 hu)).1).symm
    · refine (h.1 j u ?_ ?_ ?_).1 <;>
      · intro hO
        have := (h.2.1.1.2 j u).2 (by first | exact Or.inl hO | exact Or.inr (Or.inl hO) |
          exact Or.inr (Or.inr hO))
        rw [interior_closedBall c hr] at this
        exact (Metric.mem_ball.1 this).ne (Metric.mem_sphere.1 hu)
  exact ⟨(isReidemeisterMoveIn_closedBall_iff.1 h).1.1 j u hu,
    (isReidemeisterMoveIn_closedBall_iff.1 h).1.2 j u (e ▸ hu)⟩

/-- **A round disc of a move has positive radius.** -/
theorem IsReidemeisterMoveIn.radius_pos (h : D.IsReidemeisterMoveIn D' (Metric.closedBall c r)) :
    0 < r :=
  pos_of_isClosedDisc_closedBall h.1.1

/-! ### A move in a disc is undone in the same disc -/

/-- Differing only inside a subset of the plane is a symmetric relation. -/
theorem ChangedInRegion.symm {C O : Fin n → ℝ → Prop} (h : ChangedInRegion D D' Δ C O) :
    ChangedInRegion D' D Δ C O :=
  ⟨fun j u hO => ⟨(h.1 j u hO).1.symm, (h.1 j u hO).2.symm⟩, h.2.2, h.2.1⟩

/-- Coming in opposite orders is a symmetric relation between two pairs of parameters. -/
theorem OppositeOrder.symm {s t s' t' : ℝ} (h : OppositeOrder s t s' t') :
    OppositeOrder s' t' s t := by
  unfold OppositeOrder at h ⊢
  rwa [mul_comm]

/-- Moving a strand across a crossing inside a subset of the plane can be undone by moving it
back. -/
theorem SlidesTriangleIn.reverse {i j k : Fin n} {a b a' b' a'' b'' : ℝ}
    {x y z x' y' z' : ℝ × ℝ}
    (h : SlidesTriangleIn D D' Δ i j k a b a' b' a'' b'' x y z x' y' z') :
    SlidesTriangleIn D' D Δ i j k a b a' b' a'' b'' x' y' z' x y z := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨fun l u hi hj hk => ⟨(h1 l u hi hj hk).1.symm, (h1 l u hi hj hk).2.symm⟩, h3, h2,
    h4.symm, h5.symm, h6.symm⟩

/-- Two diagrams of which one is the other with a strand moved across a crossing inside a subset
of the plane differ only inside the subset. -/
theorem SlidesTriangleIn.changedInRegion {i j k : Fin n} {a b a' b' a'' b'' : ℝ}
    {x y z x' y' z' : ℝ × ℝ}
    (h : SlidesTriangleIn D D' Δ i j k a b a' b' a'' b'' x y z x' y' z') :
    ChangedInRegion D D' Δ
      (fun l u => OnArc i a b l u ∨ OnArc j a' b' l u ∨ OnArc k a'' b'' l u)
      (fun l u => InArc i a b l u ∨ InArc j a' b' l u ∨ InArc k a'' b'' l u) :=
  ⟨fun l u hO => h.1 l u (fun e => hO (Or.inl e)) (fun e => hO (Or.inr (Or.inl e)))
    fun e => hO (Or.inr (Or.inr e)), h.2.1.1, h.2.2.1.1⟩

/-- **A move in a disc is undone by a move in the same disc.** -/
theorem IsReidemeisterMoveIn.symm (h : D.IsReidemeisterMoveIn D' Δ) :
    D'.IsReidemeisterMoveIn D Δ := by
  obtain ⟨⟨hd, hT, hT'⟩, h⟩ := h
  refine ⟨⟨hd, hT', hT⟩, ?_⟩
  rcases h with ⟨i, a, b, s, t, h⟩ | ⟨i, j, a, b, a', b', p, q, h⟩ |
    ⟨i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', h⟩
  · exact Or.inl ⟨i, a, b, s, t, h.symm⟩
  · exact Or.inr (Or.inl ⟨i, j, a, b, a', b', p, q, h.symm⟩)
  · exact Or.inr (Or.inr ⟨i, j, k, a, b, a', b', a'', b'', x', y', z', x, y, z, h.reverse⟩)

/-- A move in a disc is a move in the same disc read backwards. -/
theorem isReidemeisterMoveIn_comm :
    D.IsReidemeisterMoveIn D' Δ ↔ D'.IsReidemeisterMoveIn D Δ :=
  ⟨IsReidemeisterMoveIn.symm, IsReidemeisterMoveIn.symm⟩

/-! ### Outside the disc nothing changes -/

/-- A point of a closed arc that is not on the open arc is mapped to an end point of the arc. -/
theorem apply_mem_pair_of_onArc (E : PlaneDiagram n) {i j : Fin n} {a b u : ℝ}
    (h : OnArc i a b j u) (h' : ¬ InArc i a b j u) : E j u ∈ ({E i a, E i b} : Set _) := by
  obtain ⟨rfl, k, hk⟩ := h
  have hper : E j (u + k * (2 * Real.pi)) = E j u := (E.periodic j).int_mul k u
  by_cases ha : u + k * (2 * Real.pi) = a
  · exact Or.inl (by rw [← ha, hper])
  · by_cases hb : u + k * (2 * Real.pi) = b
    · exact Or.inr (by rw [← hb, hper]; exact mem_singleton _)
    · exact absurd ⟨rfl, k, lt_of_le_of_ne hk.1 (Ne.symm ha), lt_of_le_of_ne hk.2 hb⟩ h'

/-- **The content of the disc of a move**: the two diagrams differ only inside the disc, which
meets both of them in the same closed arcs, described by predicates `C` (the closed arcs) and `O`
(the open arcs) on the points of the circles; and the points of the closed arcs that are not on
the open arcs are mapped into a finite set, the end points of the arcs. -/
theorem IsReidemeisterMoveIn.exists_changedInRegion (h : D.IsReidemeisterMoveIn D' Δ) :
    ∃ (C O : Fin n → ℝ → Prop) (F : Set (EuclideanSpace ℝ (Fin 2))),
      ChangedInRegion D D' Δ C O ∧ F.Finite ∧ ∀ j u, C j u → ¬ O j u → D j u ∈ F := by
  rcases h with ⟨-, ⟨i, a, b, s, t, h | h⟩ | ⟨i, j, a, b, a', b', p, q, h | h⟩ |
    ⟨i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', h⟩⟩
  · exact ⟨_, _, {D i a, D i b}, h.1, toFinite _, fun l u hC hO => apply_mem_pair_of_onArc D hC hO⟩
  · refine ⟨_, _, {D' i a, D' i b}, h.1.symm, toFinite _, fun l u hC hO => ?_⟩
    rw [(h.1.1 l u hO).1]
    exact apply_mem_pair_of_onArc D' hC hO
  · refine ⟨_, _, {D i a, D i b} ∪ {D j a', D j b'}, h.1, toFinite _, fun l u hC hO => ?_⟩
    rcases hC with hC | hC
    · exact Or.inl (apply_mem_pair_of_onArc D hC fun e => hO (Or.inl e))
    · exact Or.inr (apply_mem_pair_of_onArc D hC fun e => hO (Or.inr e))
  · refine ⟨_, _, {D' i a, D' i b} ∪ {D' j a', D' j b'}, h.1.symm, toFinite _,
      fun l u hC hO => ?_⟩
    rw [(h.1.1 l u hO).1]
    rcases hC with hC | hC
    · exact Or.inl (apply_mem_pair_of_onArc D' hC fun e => hO (Or.inl e))
    · exact Or.inr (apply_mem_pair_of_onArc D' hC fun e => hO (Or.inr e))
  · refine ⟨_, _, {D i a, D i b} ∪ ({D j a', D j b'} ∪ {D k a'', D k b''}), h.changedInRegion,
      toFinite _, fun l u hC hO => ?_⟩
    rcases hC with hC | hC | hC
    · exact Or.inl (apply_mem_pair_of_onArc D hC fun e => hO (Or.inl e))
    · exact Or.inr (Or.inl (apply_mem_pair_of_onArc D hC fun e => hO (Or.inr (Or.inl e))))
    · exact Or.inr (Or.inr (apply_mem_pair_of_onArc D hC fun e => hO (Or.inr (Or.inr e))))

/-- **Outside the disc the two diagrams agree**, as parametrized curves and in their crossing
information: at every point of the circles that the first diagram maps outside the interior of
the disc, the second diagram has the same point and the same overcrossing. -/
theorem IsReidemeisterMoveIn.eq_of_notMem_interior (h : D.IsReidemeisterMoveIn D' Δ) {j : Fin n}
    {u : ℝ} (hu : D j u ∉ interior Δ) :
    D' j u = D j u ∧ (D'.IsOver j u ↔ D.IsOver j u) := by
  obtain ⟨C, O, F, hch, -, -⟩ := h.exists_changedInRegion
  exact hch.1 j u fun hO => hu ((hch.2.1.2 j u).2 hO)

/-- **The two diagrams meet the disc at the same points of the circles**, the disc and its
interior. -/
theorem IsReidemeisterMoveIn.mem_iff (h : D.IsReidemeisterMoveIn D' Δ) (j : Fin n) (u : ℝ) :
    (D' j u ∈ Δ ↔ D j u ∈ Δ) ∧ (D' j u ∈ interior Δ ↔ D j u ∈ interior Δ) := by
  obtain ⟨C, O, F, hch, -, -⟩ := h.exists_changedInRegion
  exact ⟨(hch.2.2.1 j u).trans (hch.2.1.1 j u).symm, (hch.2.2.2 j u).trans (hch.2.1.2 j u).symm⟩

/-- **Outside the interior of the disc the strands keep their directions**: at every point of the
circles that the first diagram maps outside the interior of the disc, the two curves have the same
tangent vector.  In particular the two diagrams cross the boundary of the disc in the same
directions. -/
theorem IsReidemeisterMoveIn.deriv_eq (h : D.IsReidemeisterMoveIn D' Δ) {j : Fin n} {u : ℝ}
    (hu : D j u ∉ interior Δ) : deriv (D' j) u = deriv (D j) u := by
  have hcl : IsClosed Δ := (isCompact_of_isClosedDisc h.1.1).isClosed
  by_cases hm : D j u ∈ Δ
  · exact h.1.2.1.deriv_eq ⟨subset_closure hm, hu⟩ fun v hv => (h.eq_of_notMem_interior hv).1
  · have hopen : IsOpen {v : ℝ | D j v ∉ Δ} :=
      (hcl.preimage (D.contDiff j).continuous).isOpen_compl
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hopen.mem_nhds hm] with v hv
    exact (h.eq_of_notMem_interior fun hi => hv (interior_subset hi)).1

/-- **Outside the disc the crossings are the same**: a point outside the interior of the disc is a
crossing of both diagrams or of none. -/
theorem IsReidemeisterMoveIn.mem_crossings_iff (h : D.IsReidemeisterMoveIn D' Δ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∉ interior Δ) :
    p ∈ D'.crossings ↔ p ∈ D.crossings := by
  constructor
  · rintro ⟨j, k, s, t, hs, ht, hne⟩
    have e1 := (h.symm.eq_of_notMem_interior (j := j) (u := s) (hs ▸ hp)).1
    have e2 := (h.symm.eq_of_notMem_interior (j := k) (u := t) (ht ▸ hp)).1
    exact ⟨j, k, s, t, e1.trans hs, e2.trans ht, hne⟩
  · rintro ⟨j, k, s, t, hs, ht, hne⟩
    have e1 := (h.eq_of_notMem_interior (j := j) (u := s) (hs ▸ hp)).1
    have e2 := (h.eq_of_notMem_interior (j := k) (u := t) (ht ▸ hp)).1
    exact ⟨j, k, s, t, e1.trans hs, e2.trans ht, hne⟩

/-- **Outside a round disc the crossings have the same signs.** -/
theorem IsReidemeisterMoveIn.localWrithe_eq (h : D.IsReidemeisterMoveIn D' (Metric.closedBall c r))
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∉ Metric.closedBall c r) :
    D'.localWrithe p = D.localWrithe p := by
  obtain ⟨C, O, F, hch, -, -⟩ := h.exists_changedInRegion
  exact ((changedInDisc_crossings ((changedInRegion_closedBall_iff h.radius_pos.ne').1 hch)) p).2 hp

/-! ### The boundary of the disc -/

/-- **The boundary of the disc meets the two diagrams in one common set of points.** -/
theorem IsReidemeisterMoveIn.frontier_inter_eq (h : D.IsReidemeisterMoveIn D' Δ) :
    frontier Δ ∩ ⋃ j, range (D' j) = frontier Δ ∩ ⋃ j, range (D j) := by
  have key : ∀ {E E' : PlaneDiagram n}, E.IsReidemeisterMoveIn E' Δ →
      frontier Δ ∩ ⋃ j, range (E j) ⊆ frontier Δ ∩ ⋃ j, range (E' j) := by
    rintro E E' hE p ⟨hp, hr⟩
    obtain ⟨j, u, rfl⟩ := mem_iUnion.1 hr
    exact ⟨hp, mem_iUnion.2 ⟨j, u, (hE.eq_of_notMem_interior hp.2).1⟩⟩
  exact Subset.antisymm (key h.symm) (key h)

/-- **The boundary of the disc meets the diagrams in finitely many points.** -/
theorem IsReidemeisterMoveIn.finite_frontier_inter (h : D.IsReidemeisterMoveIn D' Δ) :
    (frontier Δ ∩ ⋃ j, range (D j)).Finite ∧ (frontier Δ ∩ ⋃ j, range (D' j)).Finite := by
  have key : (frontier Δ ∩ ⋃ j, range (D j)).Finite := by
    obtain ⟨C, O, F, hch, hF, hCO⟩ := h.exists_changedInRegion
    refine hF.subset ?_
    rintro p ⟨hp, hr⟩
    obtain ⟨j, u, rfl⟩ := mem_iUnion.1 hr
    have hcl : D j u ∈ Δ := by
      have := hp.1
      rwa [(isCompact_of_isClosedDisc h.1.1).isClosed.closure_eq] at this
    exact hCO j u ((hch.2.1.1 j u).1 hcl) fun hO => hp.2 ((hch.2.1.2 j u).2 hO)
  exact ⟨key, h.frontier_inter_eq ▸ key⟩

/-- A kink is added away from the boundary circle: no crossing of either diagram lies on it. -/
theorem AddsKink.notMem_crossings_of_mem_sphere {i : Fin n} {a b s t : ℝ}
    (h : AddsKink D D' c r i a b s t) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ Metric.sphere c r) : p ∉ D.crossings ∧ p ∉ D'.crossings := by
  have h1 : p ∉ D.crossings :=
    h.notMem_crossings_of_mem_closedBall (Metric.sphere_subset_closedBall hp)
  refine ⟨h1, fun h2 => ?_⟩
  rw [h.crossings_eq] at h2
  rcases h2 with rfl | h2
  · exact (Metric.mem_ball.1 h.apply_mem_ball).ne (Metric.mem_sphere.1 hp)
  · exact h1 h2

/-- A strand is pushed over another away from the boundary circle: no crossing of either diagram
lies on it. -/
theorem AddsBigon.notMem_crossings_of_mem_sphere {i j : Fin n} {a b a' b' : ℝ} {p q : ℝ × ℝ}
    (h : AddsBigon D D' c r i j a b a' b' p q) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.sphere c r) : x ∉ D.crossings ∧ x ∉ D'.crossings := by
  have h1 : x ∉ D.crossings :=
    h.notMem_crossings_of_mem_closedBall (Metric.sphere_subset_closedBall hx)
  refine ⟨h1, fun h2 => ?_⟩
  rw [h.crossings_eq] at h2
  rcases h2 with rfl | rfl | h2
  · exact (Metric.mem_ball.1 (h.apply_mem_ball h.fst_mem_arcMeet)).ne (Metric.mem_sphere.1 hx)
  · exact (Metric.mem_ball.1 (h.apply_mem_ball h.snd_mem_arcMeet)).ne (Metric.mem_sphere.1 hx)
  · exact h1 h2

/-- The triangle of a third move lies away from the boundary circle: no crossing of the first
diagram lies on it. -/
theorem SlidesTriangle.notMem_crossings_of_mem_sphere {i j k : Fin n} {a b a' b' a'' b'' : ℝ}
    {x y z x' y' z' : ℝ × ℝ}
    (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z')
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ Metric.sphere c r) : p ∉ D.crossings := by
  intro hc
  have hmem : p ∈ D.crossings ∩ Metric.closedBall c r :=
    ⟨hc, Metric.sphere_subset_closedBall hp⟩
  rw [h.crossings_inter_closedBall] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact (Metric.mem_ball.1 h.apply_top_middle_mem_ball).ne (Metric.mem_sphere.1 hp)
  · exact (Metric.mem_ball.1 h.apply_top_bottom_mem_ball).ne (Metric.mem_sphere.1 hp)
  · exact (Metric.mem_ball.1 h.apply_middle_bottom_mem_ball).ne (Metric.mem_sphere.1 hp)

/-- **The boundary circle of a round disc passes through no crossing** of either diagram. -/
theorem IsReidemeisterMoveIn.disjoint_sphere_crossings
    (h : D.IsReidemeisterMoveIn D' (Metric.closedBall c r)) :
    Disjoint (Metric.sphere c r) D.crossings ∧ Disjoint (Metric.sphere c r) D'.crossings := by
  have key : ∀ p ∈ Metric.sphere c r, p ∉ D.crossings ∧ p ∉ D'.crossings := by
    intro p hp
    rcases (isReidemeisterMoveIn_closedBall_iff.1 h).2 with
      ⟨i, a, b, s, t, h | h⟩ | ⟨i, j, a, b, a', b', p', q, h | h⟩ |
      ⟨i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', h⟩
    · exact h.notMem_crossings_of_mem_sphere hp
    · exact (h.notMem_crossings_of_mem_sphere hp).symm
    · exact h.notMem_crossings_of_mem_sphere hp
    · exact (h.notMem_crossings_of_mem_sphere hp).symm
    · exact ⟨h.notMem_crossings_of_mem_sphere hp, h.reverse.notMem_crossings_of_mem_sphere hp⟩
  exact ⟨disjoint_left.2 fun p hp => (key p hp).1, disjoint_left.2 fun p hp => (key p hp).2⟩

/-! ### The disc contains a piece of the diagram -/

/-- **The interior of the disc of a move contains points of both diagrams.** -/
theorem IsReidemeisterMoveIn.exists_mem_interior (h : D.IsReidemeisterMoveIn D' Δ) :
    ∃ j u, D j u ∈ interior Δ ∧ D' j u ∈ interior Δ := by
  have key : ∀ {E : PlaneDiagram n} {C O : Fin n → ℝ → Prop} {i : Fin n} {a b : ℝ},
      E.MeetsRegion Δ C O → (∀ l u, InArc i a b l u → O l u) → a < b →
      ∃ j u, E j u ∈ interior Δ := fun {E C O i a b} hE hO hab =>
    ⟨i, (a + b) / 2, (hE.2 _ _).2 (hO _ _ (inArc_of_mem ⟨by linarith, by linarith⟩))⟩
  have fin : (∃ j u, D j u ∈ interior Δ) → ∃ j u, D j u ∈ interior Δ ∧ D' j u ∈ interior Δ :=
    fun ⟨j, u, hu⟩ => ⟨j, u, hu, ((h.mem_iff j u).2).2 hu⟩
  rcases h with ⟨-, ⟨i, a, b, s, t, h | h⟩ | ⟨i, j, a, b, a', b', p, q, h | h⟩ |
    ⟨i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', h⟩⟩
  · have hm : (s, t) ∈ D'.arcSelfMeet i a b := by rw [h.2.2]; exact mem_singleton _
    exact fin (key h.1.2.1 (fun l u e => e)
      (lt_of_le_of_lt hm.1.1 (lt_of_lt_of_le hm.2.2.1 hm.2.1.2)))
  · have hm : (s, t) ∈ D.arcSelfMeet i a b := by rw [h.2.2]; exact mem_singleton _
    exact fin (key h.1.2.2 (fun l u e => e)
      (lt_of_le_of_lt hm.1.1 (lt_of_lt_of_le hm.2.2.1 hm.2.1.2)))
  · have hp : p ∈ D'.arcMeet i a b j a' b' := by
      rw [h.2.2.2.2.2.2.1]; exact mem_insert _ _
    have hq : q ∈ D'.arcMeet i a b j a' b' := by
      rw [h.2.2.2.2.2.2.1]; exact mem_insert_of_mem _ (mem_singleton _)
    exact fin (key h.1.2.1 (fun l u e => Or.inl e)
      (lt_of_le_of_lt hp.1.1 (lt_of_lt_of_le h.2.2.2.2.2.2.2.1 hq.1.2)))
  · have hp : p ∈ D.arcMeet i a b j a' b' := by
      rw [h.2.2.2.2.2.2.1]; exact mem_insert _ _
    have hq : q ∈ D.arcMeet i a b j a' b' := by
      rw [h.2.2.2.2.2.2.1]; exact mem_insert_of_mem _ (mem_singleton _)
    exact fin (key h.1.2.2 (fun l u e => Or.inl e)
      (lt_of_le_of_lt hp.1.1 (lt_of_lt_of_le h.2.2.2.2.2.2.2.1 hq.1.2)))
  · have hx : x ∈ D.arcMeet i a b j a' b' := by
      rw [h.2.1.2.2.2.2.1]; exact mem_singleton _
    have hy : y ∈ D.arcMeet i a b k a'' b'' := by
      rw [h.2.1.2.2.2.2.2.1]; exact mem_singleton _
    have hab : a < b := by
      rcases oppositeOrder_iff.1 h.2.2.2.1 with ⟨hlt, -⟩ | ⟨hlt, -⟩
      · exact lt_of_le_of_lt hx.1.1 (lt_of_lt_of_le hlt hy.1.2)
      · exact lt_of_le_of_lt hy.1.1 (lt_of_lt_of_le hlt hx.1.2)
    exact fin (key h.2.1.1 (fun l u e => Or.inl e) hab)

/-- A point of a closed disc that is not in the open disc lies on the boundary circle. -/
theorem mem_sphere_of_mem_closedBall_of_notMem_ball {x : EuclideanSpace ℝ (Fin 2)}
    (h1 : x ∈ Metric.closedBall c r) (h2 : x ∉ Metric.ball c r) : x ∈ Metric.sphere c r :=
  Metric.mem_sphere.2 (le_antisymm (Metric.mem_closedBall.1 h1)
    (not_lt.1 fun hlt => h2 (Metric.mem_ball.2 hlt)))

/-- **The diagram leaves a round disc of a move**: some point of the circles is mapped by both
diagrams to one and the same point of the boundary circle.  So the disc of a move contains arcs of
the diagram only, never a whole diagram. -/
theorem IsReidemeisterMoveIn.exists_mem_sphere
    (h : D.IsReidemeisterMoveIn D' (Metric.closedBall c r)) :
    ∃ j u, D j u ∈ Metric.sphere c r ∧ D' j u = D j u := by
  have hr : r ≠ 0 := h.radius_pos.ne'
  have key : ∀ {E E' : PlaneDiagram n}, E.IsReidemeisterMoveIn E' (Metric.closedBall c r) →
      ∀ {j : Fin n} {u : ℝ}, E j u ∈ Metric.closedBall c r → E j u ∉ Metric.ball c r →
      ∃ j u, E j u ∈ Metric.sphere c r ∧ E' j u = E j u :=
    fun hE j u h1 h2 => ⟨j, u, mem_sphere_of_mem_closedBall_of_notMem_ball h1 h2,
      (hE.eq_of_notMem_interior (by rwa [interior_closedBall c hr])).1⟩
  have swap : (∃ j u, D' j u ∈ Metric.sphere c r ∧ D j u = D' j u) →
      ∃ j u, D j u ∈ Metric.sphere c r ∧ D' j u = D j u := by
    rintro ⟨j, u, h1, h2⟩
    exact ⟨j, u, h2 ▸ h1, h2.symm⟩
  have h0 := h
  rcases (isReidemeisterMoveIn_closedBall_iff.1 h).2 with
    ⟨i, a, b, s, t, h | h⟩ | ⟨i, j, a, b, a', b', p, q, h | h⟩ |
    ⟨i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', h⟩
  · exact key h0 ((h.1.2.1.1 i a).2 (onArc_of_mem (left_mem_Icc.2 h.left_lt_right.le)))
      fun hb => not_inArc_left h.lt_add_two_pi ((h.1.2.1.2 i a).1 hb)
  · exact swap (key h0.symm
      ((h.1.2.1.1 i a).2 (onArc_of_mem (left_mem_Icc.2 h.left_lt_right.le)))
      fun hb => not_inArc_left h.lt_add_two_pi ((h.1.2.1.2 i a).1 hb))
  · have hab : a ≤ b := h.fst_mem_arcMeet.1.1.trans h.fst_mem_arcMeet.1.2
    refine key h0 ((h.1.2.1.1 i a).2 (Or.inl (onArc_of_mem (left_mem_Icc.2 hab)))) fun hb => ?_
    rcases (h.1.2.1.2 i a).1 hb with h1 | ⟨hij, m, hm⟩
    · exact not_inArc_left h.lt_add_two_pi h1
    · exact h.not_sameParam (left_mem_Icc.2 hab) (Ioo_subset_Icc_self hm)
        ⟨hij, -m, by push_cast; ring⟩
  · have hab : a ≤ b := h.fst_mem_arcMeet.1.1.trans h.fst_mem_arcMeet.1.2
    refine swap (key h0.symm ((h.1.2.1.1 i a).2 (Or.inl (onArc_of_mem (left_mem_Icc.2 hab))))
      fun hb => ?_)
    rcases (h.1.2.1.2 i a).1 hb with h1 | ⟨hij, m, hm⟩
    · exact not_inArc_left h.lt_add_two_pi h1
    · exact h.not_sameParam (left_mem_Icc.2 hab) (Ioo_subset_Icc_self hm)
        ⟨hij, -m, by push_cast; ring⟩
  · have hab : a ≤ b := h.2.1.mem_top_middle.1.1.trans h.2.1.mem_top_middle.1.2
    obtain ⟨d1, d2, -⟩ := h.2.1.disjoint_arcs h.top_ne
    refine key h0 ((h.2.1.1.1 i a).2 (Or.inl (onArc_of_mem (left_mem_Icc.2 hab)))) fun hb => ?_
    rcases (h.2.1.1.2 i a).1 hb with h1 | ⟨hij, m, hm⟩ | ⟨hik, m, hm⟩
    · exact not_inArc_left h.top_lt_add_two_pi h1
    · exact d1 hij a (left_mem_Icc.2 hab) m (Ioo_subset_Icc_self hm)
    · exact d2 hik a (left_mem_Icc.2 hab) m (Ioo_subset_Icc_self hm)

/-- **No move takes place in a disc whose interior misses the diagram.** -/
theorem not_isReidemeisterMoveIn_of_forall_notMem_interior (hD : ∀ j u, D j u ∉ interior Δ) :
    ¬ D.IsReidemeisterMoveIn D' Δ := fun h => by
  obtain ⟨j, u, hu, -⟩ := h.exists_mem_interior
  exact hD j u hu

/-- **No diagram arises from itself by a move**, in any disc. -/
theorem not_isReidemeisterMoveIn_self (D : PlaneDiagram n)
    (Δ : Set (EuclideanSpace ℝ (Fin 2))) : ¬ D.IsReidemeisterMoveIn D Δ := by
  rintro ⟨-, ⟨i, a, b, s, t, h | h⟩ | ⟨i, j, a, b, a', b', p, q, h | h⟩ |
    ⟨i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', h⟩⟩
  · exact singleton_ne_empty (s, t) (h.2.2.symm.trans h.2.1)
  · exact singleton_ne_empty (s, t) (h.2.2.symm.trans h.2.1)
  · exact (insert_nonempty p {q}).ne_empty (h.2.2.2.2.2.2.1.symm.trans h.2.2.2.1)
  · exact (insert_nonempty p {q}).ne_empty (h.2.2.2.2.2.2.1.symm.trans h.2.2.2.1)
  · have ex : x' = x := by
      have e : ({x} : Set (ℝ × ℝ)) = {x'} := h.2.1.2.2.2.2.1 ▸ h.2.2.1.2.2.2.2.1
      exact (singleton_eq_singleton_iff.1 e).symm
    have ey : y' = y := by
      have e : ({y} : Set (ℝ × ℝ)) = {y'} := h.2.1.2.2.2.2.2.1 ▸ h.2.2.1.2.2.2.2.2.1
      exact (singleton_eq_singleton_iff.1 e).symm
    rcases oppositeOrder_iff.1 h.2.2.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [ex, ey] at h2
      exact lt_asymm h1 h2
    · rw [ex, ey] at h2
      exact lt_asymm h1 h2

/-- **A move in a disc changes the diagram inside the interior of the disc**: at some point of the
circles that the first diagram maps into the interior, the two diagrams differ in their points or
in their overcrossings. -/
theorem IsReidemeisterMoveIn.exists_ne (h : D.IsReidemeisterMoveIn D' Δ) :
    ∃ j u, D j u ∈ interior Δ ∧ ¬ (D' j u = D j u ∧ (D'.IsOver j u ↔ D.IsOver j u)) := by
  by_contra hcon
  have hall : ∀ j u, D' j u = D j u ∧ (D'.IsOver j u ↔ D.IsOver j u) := fun j u => by
    by_cases hu : D j u ∈ interior Δ
    · by_contra hne
      exact hcon ⟨j, u, hu, hne⟩
    · exact h.eq_of_notMem_interior hu
  have e : D' = D := PlaneDiagram.ext (fun j u => (hall j u).1) fun j u => (hall j u).2
  rw [e] at h
  exact not_isReidemeisterMoveIn_self D Δ h

/-! ### The disc enters only through what it contains -/

/-- A subset of the plane that contains, in itself and in its interior, the same points of a
diagram as another meets the diagram in the same arcs. -/
theorem MeetsRegion.congr_region {E : PlaneDiagram n} {Δ' : Set (EuclideanSpace ℝ (Fin 2))}
    {C O : Fin n → ℝ → Prop} (h : E.MeetsRegion Δ C O)
    (hE : ∀ j u, (E j u ∈ Δ' ↔ E j u ∈ Δ) ∧ (E j u ∈ interior Δ' ↔ E j u ∈ interior Δ)) :
    E.MeetsRegion Δ' C O :=
  ⟨fun j u => (hE j u).1.trans (h.1 j u), fun j u => (hE j u).2.trans (h.2 j u)⟩

/-- **The disc enters only through what it contains and through the way its boundary crosses the
diagrams.**  If `D'` arises from `D` by a move in a disc, it arises from `D` by a move in every
closed disc that contains the same points of the two diagrams, whose interior contains the same
points of the two diagrams, and whose boundary crosses the two diagrams transversally. -/
theorem IsReidemeisterMoveIn.congr_region {Δ' : Set (EuclideanSpace ℝ (Fin 2))}
    (h : D.IsReidemeisterMoveIn D' Δ)
    (hΔ' : ∃ e : Metric.closedBall (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 2),
      Topology.IsEmbedding e ∧ range e = Δ')
    (hT : D.IsTransversalToBoundary Δ') (hT' : D'.IsTransversalToBoundary Δ')
    (hD : ∀ j u, (D j u ∈ Δ' ↔ D j u ∈ Δ) ∧ (D j u ∈ interior Δ' ↔ D j u ∈ interior Δ))
    (hD' : ∀ j u, (D' j u ∈ Δ' ↔ D' j u ∈ Δ) ∧ (D' j u ∈ interior Δ' ↔ D' j u ∈ interior Δ)) :
    D.IsReidemeisterMoveIn D' Δ' := by
  refine ⟨⟨hΔ', hT, hT'⟩, ?_⟩
  rcases h with ⟨-, ⟨i, a, b, s, t, h | h⟩ | ⟨i, j, a, b, a', b', p, q, h | h⟩ |
    ⟨i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', h⟩⟩
  · exact Or.inl ⟨i, a, b, s, t, Or.inl
      ⟨⟨h.1.1, h.1.2.1.congr_region hD, h.1.2.2.congr_region hD'⟩, h.2⟩⟩
  · exact Or.inl ⟨i, a, b, s, t, Or.inr
      ⟨⟨h.1.1, h.1.2.1.congr_region hD', h.1.2.2.congr_region hD⟩, h.2⟩⟩
  · exact Or.inr (Or.inl ⟨i, j, a, b, a', b', p, q, Or.inl
      ⟨⟨h.1.1, h.1.2.1.congr_region hD, h.1.2.2.congr_region hD'⟩, h.2⟩⟩)
  · exact Or.inr (Or.inl ⟨i, j, a, b, a', b', p, q, Or.inr
      ⟨⟨h.1.1, h.1.2.1.congr_region hD', h.1.2.2.congr_region hD⟩, h.2⟩⟩)
  · obtain ⟨h1, ⟨h2, h2'⟩, ⟨h3, h3'⟩, h4⟩ := h
    exact Or.inr (Or.inr ⟨i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', h1,
      ⟨h2.congr_region hD, h2'⟩, ⟨h3.congr_region hD', h3'⟩, h4⟩)

/-- **A move in a round disc depends only on what the disc contains.**  Let `D'` arise from `D` by
a move in a round disc, and let `E` and `E'` be two diagrams that agree with `D` and with `D'`, in
their curves and their overcrossings, at the points of the circles that `D` maps into the closed
disc, that stay outside the closed disc at all other points of the circles and agree with each
other there.  Then `E'` arises from `E` by a move in the same disc. -/
theorem IsReidemeisterMoveIn.congr {E E' : PlaneDiagram n}
    (h : D.IsReidemeisterMoveIn D' (Metric.closedBall c r))
    (hE : ∀ k u, D k u ∈ Metric.closedBall c r →
      E k u = D k u ∧ (E.IsOver k u ↔ D.IsOver k u) ∧
        E' k u = D' k u ∧ (E'.IsOver k u ↔ D'.IsOver k u))
    (hout : ∀ k u, D k u ∉ Metric.closedBall c r →
      E k u ∉ Metric.closedBall c r ∧ E' k u = E k u ∧ (E'.IsOver k u ↔ E.IsOver k u)) :
    E.IsReidemeisterMoveIn E' (Metric.closedBall c r) := by
  have hout' : ∀ k u, D k u ∉ Metric.closedBall c r →
      E' k u ∉ Metric.closedBall c r ∧ E k u = E' k u ∧ (E.IsOver k u ↔ E'.IsOver k u) :=
    fun k u hk => ⟨by rw [(hout k u hk).2.1]; exact (hout k u hk).1, (hout k u hk).2.1.symm,
      (hout k u hk).2.2.symm⟩
  have hE' : ∀ k u, D k u ∈ Metric.closedBall c r →
      E' k u = D' k u ∧ (E'.IsOver k u ↔ D'.IsOver k u) ∧
        E k u = D k u ∧ (E.IsOver k u ↔ D.IsOver k u) :=
    fun k u hk => ⟨(hE k u hk).2.2.1, (hE k u hk).2.2.2, (hE k u hk).1, (hE k u hk).2.1⟩
  have hr : 0 < r := h.radius_pos
  have hmem : ∀ k u, D' k u ∈ Metric.closedBall c r ↔ D k u ∈ Metric.closedBall c r :=
    fun k u => (h.mem_iff k u).1
  have key : ∀ {F G : PlaneDiagram n}, (∀ k u, F k u ∈ Metric.closedBall c r → G k u = F k u) →
      (∀ k u, F k u ∉ Metric.closedBall c r → G k u ∉ Metric.closedBall c r) →
      (∀ k u, F k u ∈ Metric.sphere c r → inner ℝ (F k u - c) (deriv (F k) u) ≠ 0) →
      ∀ k u, G k u ∈ Metric.sphere c r → inner ℝ (G k u - c) (deriv (G k) u) ≠ 0 := by
    intro F G hin hnot hF k u hu
    have hb : F k u ∈ Metric.closedBall c r :=
      by_contra fun hb => hnot k u hb (Metric.sphere_subset_closedBall hu)
    have e : G k u = F k u := hin k u hb
    rw [e] at hu ⊢
    rw [deriv_eq_of_eq_on_closedBall hr hu (hF k u hu) fun v hv => hin k v hv]
    exact hF k u hu
  refine isReidemeisterMoveIn_closedBall_iff.2
    ⟨⟨key (fun k u hk => (hE k u hk).1) (fun k u hk => (hout k u hk).1)
        (isReidemeisterMoveIn_closedBall_iff.1 h).1.1,
      key (fun k u hk => (hE k u ((hmem k u).1 hk)).2.2.1)
        (fun k u hk => (hout' k u fun hb => hk ((hmem k u).2 hb)).1)
        (isReidemeisterMoveIn_closedBall_iff.1 h).1.2⟩, ?_⟩
  rcases (isReidemeisterMoveIn_closedBall_iff.1 h).2 with
    ⟨i, a, b, s, t, h | h⟩ | ⟨i, j, a, b, a', b', p, q, h | h⟩ |
    ⟨i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', h⟩
  · exact Or.inl ⟨i, a, b, s, t, Or.inl (h.congr
      (fun l u hC => hE l u ((h.1.2.1.1 l u).2 hC))
      fun l u hC => hout l u fun hb => hC ((h.1.2.1.1 l u).1 hb))⟩
  · exact Or.inl ⟨i, a, b, s, t, Or.inr (h.congr
      (fun l u hC => hE' l u ((h.1.2.2.1 l u).2 hC))
      fun l u hC => hout' l u fun hb => hC ((h.1.2.2.1 l u).1 hb))⟩
  · exact Or.inr (Or.inl ⟨i, j, a, b, a', b', p, q, Or.inl (h.congr
      (fun l u hC => hE l u ((h.1.2.1.1 l u).2 hC))
      fun l u hC => hout l u fun hb => hC ((h.1.2.1.1 l u).1 hb))⟩)
  · exact Or.inr (Or.inl ⟨i, j, a, b, a', b', p, q, Or.inr (h.congr
      (fun l u hC => hE' l u ((h.1.2.2.1 l u).2 hC))
      fun l u hC => hout' l u fun hb => hC ((h.1.2.2.1 l u).1 hb))⟩)
  · exact Or.inr (Or.inr ⟨i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', h.congr
      (fun l u hC => hE l u ((h.2.1.1.1 l u).2 hC))
      fun l u hC => hout l u fun hb => hC ((h.2.1.1.1 l u).1 hb)⟩)

/-! ### What a move does to the crossings and to the link -/

/-- **The three types are told apart by the number of crossings**: a move in a round disc changes
it by one, by two, or not at all. -/
theorem IsReidemeisterMoveIn.crossingNumber
    (h : D.IsReidemeisterMoveIn D' (Metric.closedBall c r)) :
    (D'.crossingNumber = D.crossingNumber + 1 ∨ D.crossingNumber = D'.crossingNumber + 1) ∨
      (D'.crossingNumber = D.crossingNumber + 2 ∨ D.crossingNumber = D'.crossingNumber + 2) ∨
      D'.crossingNumber = D.crossingNumber := by
  rcases (isReidemeisterMoveIn_closedBall_iff.1 h).2 with
    ⟨i, a, b, s, t, h | h⟩ | ⟨i, j, a, b, a', b', p, q, h | h⟩ |
    ⟨i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', h⟩
  · exact Or.inl (Or.inl h.crossingNumber_eq)
  · exact Or.inl (Or.inr h.crossingNumber_eq)
  · exact Or.inr (Or.inl (Or.inl h.crossingNumber_eq))
  · exact Or.inr (Or.inl (Or.inr h.crossingNumber_eq))
  · exact Or.inr (Or.inr h.crossingNumber_eq)

/-- **A move in a round disc does not change the link**: the links with the first diagram are the
links with the second. -/
theorem IsReidemeisterMoveIn.isDiagramOf_iff
    (h : D.IsReidemeisterMoveIn D' (Metric.closedBall c r))
    (L : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) (EuclideanSpace ℝ (Fin 3))
      n) :
    D.IsDiagramOf L ↔ D'.IsDiagramOf L :=
  h.isReidemeisterMove.isDiagramOf_iff L

/-! ### Examples in explicit discs -/

section Examples

variable (r₁ r₂ o₁ o₂ : Bool)

/-- **A move of type I in a named disc**: the circle with a kink at the top arises from the round
circle by a move in the round disc with centre `(99/100, 0)` and radius `197/100`. -/
theorem isReidemeisterMoveIn_kinkDiagram :
    (kinkDiagram false false r₁ r₂).IsReidemeisterMoveIn (kinkDiagram true false r₁ r₂)
      (Metric.closedBall kinkCentre (197 / 100)) :=
  isReidemeisterMoveIn_closedBall_iff.2
    ⟨⟨fun j _ hu => kinkDiagram_inner_deriv_ne_zero false false r₁ r₂ j hu,
      fun j _ hu => kinkDiagram_inner_deriv_ne_zero true false r₁ r₂ j hu⟩,
      Or.inl ⟨_, _, _, _, _, Or.inl (addsKink_kinkDiagram r₁ r₂)⟩⟩

/-- **A move of type I may remove its crossing**: the round circle arises from the circle with a
kink at the top by a move in the same disc. -/
theorem isReidemeisterMoveIn_kinkDiagram_remove :
    (kinkDiagram true false r₁ r₂).IsReidemeisterMoveIn (kinkDiagram false false r₁ r₂)
      (Metric.closedBall kinkCentre (197 / 100)) :=
  (isReidemeisterMoveIn_kinkDiagram r₁ r₂).symm

/-- **The boundary circle of the first example is transversal to the two circles**: where the
round circle or the circle with a kink meets the boundary circle of the disc, its tangent vector
is not orthogonal to the radius of the boundary circle. -/
theorem isReidemeisterMoveIn_kinkDiagram_transversal :
    (kinkDiagram false false r₁ r₂).IsReidemeisterMoveIn (kinkDiagram true false r₁ r₂)
        (Metric.closedBall kinkCentre (197 / 100)) ∧
      ∀ (a : Bool) (j : Fin 1) (u : ℝ),
        kinkDiagram a false r₁ r₂ j u ∈ Metric.sphere kinkCentre (197 / 100) →
          inner ℝ (kinkDiagram a false r₁ r₂ j u - kinkCentre)
            (deriv (kinkDiagram a false r₁ r₂ j) u) ≠ 0 :=
  ⟨isReidemeisterMoveIn_kinkDiagram r₁ r₂,
    fun a j _ hu => kinkDiagram_inner_deriv_ne_zero a false r₁ r₂ j hu⟩

/-- **The named disc need not be round**: the part of the round disc of the example on which the
first coordinate is at most `2` is not a round disc, and the circle with a kink at the top arises
from the round circle by a move in it. -/
theorem isReidemeisterMoveIn_kinkDiagram_cutDisc :
    (∀ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ),
        Metric.closedBall kinkCentre (197 / 100) ∩ {p | p 0 ≤ 2} ≠ Metric.closedBall c r) ∧
      (kinkDiagram false false r₁ r₂).IsReidemeisterMoveIn (kinkDiagram true false r₁ r₂)
        (Metric.closedBall kinkCentre (197 / 100) ∩ {p | p 0 ≤ 2}) := by
  have key : ∀ (a b : Bool) (j : Fin 1) (u : ℝ),
      (kinkDiagram a b r₁ r₂ j u ∈ cutDisc ↔
          kinkDiagram a b r₁ r₂ j u ∈ Metric.closedBall kinkCentre (197 / 100)) ∧
        (kinkDiagram a b r₁ r₂ j u ∈ interior cutDisc ↔
          kinkDiagram a b r₁ r₂ j u ∈ interior (Metric.closedBall kinkCentre (197 / 100))) := by
    intro a b j u
    refine ⟨(kinkDiagram_mem_cutDisc_iff a b r₁ r₂ j u).trans
      (kinkDiagram_mem_closedBall_iff a b r₁ r₂ j u).symm, ?_⟩
    rw [interior_closedBall _ (by norm_num)]
    exact (kinkDiagram_mem_interior_cutDisc_iff a b r₁ r₂ j u).trans
      (kinkDiagram_mem_ball_iff a b r₁ r₂ j u).symm
  exact ⟨cutDisc_ne_closedBall, (isReidemeisterMoveIn_kinkDiagram r₁ r₂).congr_region
    isClosedDisc_cutDisc (kinkDiagram_transversal_cutDisc false false r₁ r₂)
    (kinkDiagram_transversal_cutDisc true false r₁ r₂) (key false false) (key true false)⟩

/-- **A move of type II in a named disc**: the circle with the finger passing over it arises from
the two disjoint circles by a move in the round disc with centre `(4/3, 0)` and radius `5/3`. -/
theorem isReidemeisterMoveIn_bigonDiagram :
    (bigonDiagram false o₁ o₂).IsReidemeisterMoveIn (bigonDiagram true true true)
      (Metric.closedBall bigonCentre (5 / 3)) :=
  isReidemeisterMoveIn_closedBall_iff.2
    ⟨⟨fun j _ hu => bigonDiagram_inner_deriv_ne_zero false o₁ o₂ j hu,
      fun j _ hu => bigonDiagram_inner_deriv_ne_zero true true true j hu⟩,
      Or.inr (Or.inl ⟨_, _, _, _, _, _, _, _, Or.inl (addsBigon_bigonDiagram o₁ o₂)⟩)⟩

/-- A move of type II in the same disc, with the other strand on top: the circle passing over the
finger arises from the two disjoint circles. -/
theorem isReidemeisterMoveIn_bigonDiagram_under :
    (bigonDiagram false o₁ o₂).IsReidemeisterMoveIn (bigonDiagram true false false)
      (Metric.closedBall bigonCentre (5 / 3)) :=
  isReidemeisterMoveIn_closedBall_iff.2
    ⟨⟨fun j _ hu => bigonDiagram_inner_deriv_ne_zero false o₁ o₂ j hu,
      fun j _ hu => bigonDiagram_inner_deriv_ne_zero true false false j hu⟩,
      Or.inr (Or.inl ⟨_, _, _, _, _, _, _, _, Or.inl (addsBigon_bigonDiagram_under o₁ o₂)⟩)⟩

/-- **A move of type II may remove its two crossings**: the two disjoint circles arise from the
circle with the finger passing over it by a move in the same disc. -/
theorem isReidemeisterMoveIn_bigonDiagram_remove :
    (bigonDiagram true true true).IsReidemeisterMoveIn (bigonDiagram false o₁ o₂)
      (Metric.closedBall bigonCentre (5 / 3)) :=
  (isReidemeisterMoveIn_bigonDiagram o₁ o₂).symm

/-- **A move of type III in a named disc**: the three circles with the strand moved across the
crossing arise from the three circles by a move in the round disc with centre `(3/5, 4/5)` and
radius `√(2/5)`. -/
theorem isReidemeisterMoveIn_triDiagram :
    (triDiagram false (Equiv.refl _)).IsReidemeisterMoveIn (triDiagram true (Equiv.refl _))
      (Metric.closedBall triCentre (Real.sqrt (2 / 5))) :=
  isReidemeisterMoveIn_closedBall_iff.2
    ⟨⟨fun j _ hu => triDiagram_inner_deriv_ne_zero false (Equiv.refl _) j hu,
      fun j _ hu => triDiagram_inner_deriv_ne_zero true (Equiv.refl _) j hu⟩,
      Or.inr (Or.inr ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, slidesTriangle_triDiagram⟩)⟩

/-! ### Non-examples -/

/-- **The named set has to be a disc**: the round disc of the first example with the point
`(10, 0)` added contains the same points of the two circles as the round disc, and so does its
interior, but the circle with a kink at the top does not arise from the round circle by a move in
this set. -/
theorem not_isReidemeisterMoveIn_kinkDiagram_union :
    (∀ (a b : Bool) (j : Fin 1) (u : ℝ),
        (kinkDiagram a b r₁ r₂ j u ∈ Metric.closedBall kinkCentre (197 / 100) ∪ {!₂[10, 0]} ↔
            kinkDiagram a b r₁ r₂ j u ∈ Metric.closedBall kinkCentre (197 / 100)) ∧
          (kinkDiagram a b r₁ r₂ j u ∈
              interior (Metric.closedBall kinkCentre (197 / 100) ∪ {!₂[10, 0]}) ↔
            kinkDiagram a b r₁ r₂ j u ∈ interior (Metric.closedBall kinkCentre (197 / 100)))) ∧
      ¬ (kinkDiagram false false r₁ r₂).IsReidemeisterMoveIn (kinkDiagram true false r₁ r₂)
        (Metric.closedBall kinkCentre (197 / 100) ∪ {!₂[10, 0]}) := by
  refine ⟨fun a b j u => ⟨(kinkDiagram_mem_union_iff a b r₁ r₂ j u).trans
    (kinkDiagram_mem_closedBall_iff a b r₁ r₂ j u).symm, ?_⟩, fun h => ?_⟩
  · rw [interior_closedBall _ (by norm_num)]
    exact (kinkDiagram_mem_interior_union_iff a b r₁ r₂ j u).trans
      (kinkDiagram_mem_ball_iff a b r₁ r₂ j u).symm
  · exact not_isClosedDisc_union_singleton Metric.isClosed_closedBall
      ⟨kinkCentre, Metric.mem_closedBall_self (by norm_num)⟩ far_notMem_closedBall h.1.1

/-- **The boundary of the disc has to cross the diagrams transversally**: the round disc of the
first example cut along the chord between the two points where its boundary circle meets the two
circles is a closed disc; it contains the same points of the two circles as the round disc, and so
does its interior; its boundary crosses the two circles transversally away from the end point of
the arc, where it has a corner; but the circle with a kink at the top does not arise from the round
circle by a move in this disc. -/
theorem not_isReidemeisterMoveIn_kinkDiagram_cornerDisc :
    (∃ e : Metric.closedBall (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 2), Topology.IsEmbedding e ∧
        range e = Metric.closedBall kinkCentre (197 / 100) ∩ {p | -24 / 25 ≤ p 0}) ∧
      (∀ (a b : Bool) (j : Fin 1) (u : ℝ),
        (kinkDiagram a b r₁ r₂ j u ∈
              Metric.closedBall kinkCentre (197 / 100) ∩ {p | -24 / 25 ≤ p 0} ↔
            kinkDiagram a b r₁ r₂ j u ∈ Metric.closedBall kinkCentre (197 / 100)) ∧
          (kinkDiagram a b r₁ r₂ j u ∈
              interior (Metric.closedBall kinkCentre (197 / 100) ∩ {p | -24 / 25 ≤ p 0}) ↔
            kinkDiagram a b r₁ r₂ j u ∈ interior (Metric.closedBall kinkCentre (197 / 100)))) ∧
      ¬ (kinkDiagram false false r₁ r₂).IsReidemeisterMoveIn (kinkDiagram true false r₁ r₂)
        (Metric.closedBall kinkCentre (197 / 100) ∩ {p | -24 / 25 ≤ p 0}) := by
  refine ⟨isClosedDisc_cornerDisc, fun a b j u =>
    ⟨(kinkDiagram_mem_cornerDisc_iff a b r₁ r₂ j u).trans
      (kinkDiagram_mem_closedBall_iff a b r₁ r₂ j u).symm, ?_⟩, fun h =>
    not_isTransversalToBoundary_kinkDiagram_cornerDisc false false r₁ r₂ h.1.2.1⟩
  rw [interior_closedBall _ (by norm_num)]
  exact (kinkDiagram_mem_interior_cornerDisc_iff a b r₁ r₂ j u).trans
    (kinkDiagram_mem_ball_iff a b r₁ r₂ j u).symm

/-- **The clasp**: the diagram in which the finger passes over the circle at one crossing and
under it at the other does not arise from the two disjoint circles by a move in any round disc,
although the two diagrams differ only inside the disc of the second move of the example. -/
theorem not_isReidemeisterMoveIn_clasp (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    ¬ (bigonDiagram false o₁ o₂).IsReidemeisterMoveIn (bigonDiagram true true false)
      (Metric.closedBall c r) :=
  fun h => (not_reidemeisterStep_clasp o₁ o₂ ∅).1 h.isReidemeisterMove.reidemeisterStep

/-- **The disc matters**: the circle with a kink at the top does not arise from the round circle
by a move in the round disc with centre `(-1, 0)` and radius `1/2`.  That disc contains an arc of
the circle, through the point of parameter `π`, but the two diagrams differ outside it. -/
theorem not_isReidemeisterMoveIn_kinkDiagram_left :
    kinkDiagram false false r₁ r₂ 0 Real.pi ∈
        Metric.ball (!₂[-1, 0] : EuclideanSpace ℝ (Fin 2)) (1 / 2) ∧
      ¬ (kinkDiagram false false r₁ r₂).IsReidemeisterMoveIn (kinkDiagram true false r₁ r₂)
        (Metric.closedBall !₂[-1, 0] (1 / 2)) := by
  constructor
  · rw [kinkDiagram_false_false_apply, Real.cos_pi, Real.sin_pi, mk_mem_ball_iff (by norm_num)]
    norm_num
  · intro h
    have h3 := sqrt_three_pos
    have hout : kinkDiagram false false r₁ r₂ 0 (Real.pi / 6) ∉
        interior (Metric.closedBall (!₂[-1, 0] : EuclideanSpace ℝ (Fin 2)) (1 / 2)) := by
      rw [interior_closedBall _ (by norm_num), kinkDiagram_false_false_apply,
        Real.cos_pi_div_six, Real.sin_pi_div_six, mk_mem_ball_iff (by norm_num)]
      intro hlt
      nlinarith
    have e := (h.eq_of_notMem_interior hout).1
    rw [kinkDiagram_pi_div_six, kinkDiagram_false_false_apply, Real.cos_pi_div_six] at e
    have e0 := congrFun (congrArg WithLp.ofLp e) 0
    simp at e0
    linarith

/-- **The disc of a move is not any disc around the change**: the circle with a kink at the top
does not arise from the round circle by a move in the round disc with the centre of the example
and radius `3`, which contains the disc of the example and the whole of both circles. -/
theorem not_isReidemeisterMoveIn_kinkDiagram_large :
    ¬ (kinkDiagram false false r₁ r₂).IsReidemeisterMoveIn (kinkDiagram true false r₁ r₂)
      (Metric.closedBall kinkCentre 3) := by
  intro h
  obtain ⟨j, u, hu, -⟩ := h.exists_mem_sphere
  rw [kinkDiagram_false_false_apply, kinkCentre] at hu
  have hball : (!₂[Real.cos u, Real.sin u] : EuclideanSpace ℝ (Fin 2)) ∈
      Metric.ball !₂[99 / 100, 0] 3 := by
    rw [mk_mem_ball_iff (by norm_num)]
    nlinarith [Real.sin_sq_add_cos_sq u, Real.cos_le_one u, Real.neg_one_le_cos u]
  exact (Metric.mem_ball.1 hball).ne (Metric.mem_sphere.1 hu)

/-- **No move in a disc away from the diagram**: the circle with a kink at the top does not arise
from the round circle by a move in the round disc with centre `(10, 0)` and radius `1`, which
misses both circles. -/
theorem not_isReidemeisterMoveIn_kinkDiagram_far :
    ¬ (kinkDiagram false false r₁ r₂).IsReidemeisterMoveIn (kinkDiagram true false r₁ r₂)
      (Metric.closedBall !₂[10, 0] 1) := by
  refine not_isReidemeisterMoveIn_of_forall_notMem_interior fun j u => ?_
  rw [interior_closedBall _ (by norm_num), kinkDiagram_false_false_apply,
    mk_mem_ball_iff (by norm_num)]
  intro hlt
  nlinarith [Real.cos_le_one u, Real.neg_one_le_cos u, sq_nonneg (Real.sin u)]

end Examples

end PlaneDiagram

end Diagram
