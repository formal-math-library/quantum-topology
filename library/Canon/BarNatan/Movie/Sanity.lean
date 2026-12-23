/-
Tests for movies of link diagrams.
-/
import Canon.BarNatan.Movie
import Canon.Lemmas.BarNatan.BracketInvariance
import Canon.Lemmas.BarNatan.HopfChains
import Canon.Lemmas.BarNatan.ReidemeisterThree
import Canon.Lemmas.BarNatan.StrandPair
import Canon.Lemmas.BarNatan.SubstAssoc
import Canon.Lemmas.BarNatan.TangleComposite

namespace BarNatan.MovieSanity

open OrientedTangleDiagram (strand kink parallel bigon triangle triangle' circles flat turnback)

/-! ### The local pictures -/

/-- The end of a tangle diagram to which the arc from the end `q` leads, if it leads to an
end. -/
def outerPartner {k : ℕ} (T : TangleDiagram k) (q : Fin k) : Option (Fin k) :=
  Sum.elim some (fun _ => none) (T.arcs.pair (Sum.inl q))

/-- The two crossingless diagrams with four ends: in one the arc from the end `0` leads to the
end `3` and the arc from the end `1` to the end `2`, in the other the arc from the end `0` leads
to the end `1` and the arc from the end `2` to the end `3`. -/
theorem outerPartner_parallel_turnback :
    outerPartner TangleDiagram.parallel 0 = some 3 ∧
    outerPartner TangleDiagram.parallel 1 = some 2 ∧
    outerPartner TangleDiagram.turnback 0 = some 1 ∧
    outerPartner TangleDiagram.turnback 2 = some 3 := by
  decide

/-- The number of ends `q` of a tangle diagram such that the piece of the boundary of the disk
between the ends `q` and `q + 1` borders the region of the base point. -/
def baseEnds {k : ℕ} (T : TangleDiagram k) : ℕ :=
  (Finset.univ.filter fun q : Fin k => T.region (Sum.inl q) = T.base none).card

/-- Both crossingless diagrams with four ends cut the disk into three regions.  The base point
of the two parallel strands lies beyond the first strand, in a region that meets the boundary
of the disk in one piece; the base point of the two strands that turn back lies between them,
in a region that meets the boundary in two pieces. -/
theorem regions_parallel_turnback :
    TangleDiagram.parallel.regions = 3 ∧ TangleDiagram.turnback.regions = 3 ∧
    baseEnds TangleDiagram.parallel = 1 ∧ baseEnds TangleDiagram.turnback = 2 := by
  decide

/-- The oriented local pictures of a saddle are the two crossingless diagrams with four
ends. -/
theorem flat_turnback_toTangleDiagram (a : Bool) :
    (flat a).toTangleDiagram = TangleDiagram.parallel ∧
    (turnback a).toTangleDiagram = TangleDiagram.turnback :=
  ⟨rfl, rfl⟩

/-- The directions at the four ends of the local pictures of a saddle alternate: when `a` is
true the strands enter at the ends `0` and `2` and leave at the ends `1` and `3`, and when `a`
is false they enter at the ends `1` and `3`. -/
theorem flat_turnback_start (a : Bool) :
    (flat a).start (Sum.inl 0) = a ∧ (flat a).start (Sum.inl 1) = !a ∧
    (flat a).start (Sum.inl 2) = a ∧ (flat a).start (Sum.inl 3) = !a ∧
    (turnback a).start (Sum.inl 0) = a ∧ (turnback a).start (Sum.inl 1) = !a ∧
    (turnback a).start (Sum.inl 2) = a ∧ (turnback a).start (Sum.inl 3) = !a :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The first picture of a saddle is the picture of two parallel strands between which the
second Reidemeister move takes place, with the two strands directed in opposite ways. -/
theorem flat_eq_parallel : flat true = parallel true false ∧ flat false = parallel false true := by
  constructor <;>
  · dsimp only [flat, parallel]
    congr 1
    funext x
    rcases x with q | ⟨c, -⟩
    · fin_cases q <;> rfl
    · exact c.elim0

/-- The diagram of `n` circles has no crossing, `n` closed curves and `n + 1` regions.  Every
circle borders the region of the base point, and different circles border different regions on
their other side: no circle lies inside another. -/
theorem circles_count (n : ℕ) :
    (TangleDiagram.circles n).numCrossings = 0 ∧ (TangleDiagram.circles n).arcs.loops = n ∧
    (TangleDiagram.circles n).regions = n + 1 ∧
    (∀ l, (TangleDiagram.circles n).base none ∈ (TangleDiagram.circles n).sides l) ∧
    ∀ l l', (TangleDiagram.circles n).sides l = (TangleDiagram.circles n).sides l' → l = l' := by
  refine ⟨rfl, rfl, rfl, fun l => Sym2.mem_mk_left _ _, fun l l' h => ?_⟩
  rcases Sym2.eq_iff.1 h with ⟨-, h⟩ | ⟨h, -⟩
  · exact Fin.succ_injective n h
  · exact absurd h.symm (Fin.succ_ne_zero l')

/-- The oriented diagram of `n` circles is the diagram of `n` circles, and the circle `l` has
the region of the base point, which is its outside, on its left exactly when it does not run
counterclockwise. -/
theorem circles_left (n : ℕ) (ccw : Fin n → Bool) :
    (circles n ccw).toTangleDiagram = TangleDiagram.circles n ∧
    ∀ l, (circles n ccw).left l = (circles n ccw).base none ↔ ccw l = false := by
  refine ⟨rfl, fun l => ?_⟩
  change (if ccw l then Fin.succ (n := n) l else (0 : Fin (n + 1))) = 0 ↔ _
  cases h : ccw l with
  | false => simp
  | true =>
    rw [if_pos rfl]
    exact ⟨fun h' => absurd h' (Fin.succ_ne_zero (n := n) l), fun h' => absurd h' (by decide)⟩

/-- A circle that runs counterclockwise and a circle that runs clockwise are different oriented
diagrams: the two records are not records of one diagram. -/
theorem not_iso_circles : ¬ (circles 1 fun _ => true).Iso (circles 1 fun _ => false) := by
  rintro ⟨e, r, eL, eR, -, -, -, -, hb, -, hl⟩
  exact absurd (eR.injective (hb.symm.trans (hl (0 : Fin 1)))) (by decide)

/-! ### Local steps -/

/-- The numbers of crossings and of closed curves without crossings before and after a local
step: a curl has one crossing and a strand none, the diagram of the second move has two and the
parallel strands none, the third move keeps three crossings, a birth adds a closed curve to the
empty disk and a death removes it, and a saddle changes neither number. -/
theorem localStep_count {s : List Bool} {L L' : OrientedTangleDiagram s} (σ : LocalStep L L') :
    (L.numCrossings, L.arcs.loops, L'.numCrossings, L'.arcs.loops) ∈
      ({(1, 0, 0, 0), (0, 0, 1, 0), (2, 0, 0, 0), (0, 0, 2, 0), (3, 0, 3, 0), (0, 0, 0, 1),
        (0, 1, 0, 0), (0, 0, 0, 0)} : Set (ℕ × ℕ × ℕ × ℕ)) := by
  cases σ with
  | r1 b a => exact Or.inl rfl
  | r1Inv b a => exact Or.inr (Or.inl rfl)
  | r2 a c => exact Or.inr (Or.inr (Or.inl rfl))
  | r2Inv a c => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | r3 h a b c => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | r3Inv h a b c => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | birth b => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  | death b => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  | saddle a => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))

/-- Every kind of elementary string interaction occurs, however the strands are directed.  A
circle is born and a circle dies, whichever way it runs; two strands are reconnected, whichever
way their ends alternate; a curl is removed or added; two strands are separated or pushed over
one another; and a strand is moved across the crossing of two others, at any three heights, in
either direction. -/
theorem nonempty_localStep (a b c : Bool) (h : Equiv.Perm (Fin 3)) :
    Nonempty (LocalStep (circles 0 Fin.elim0) (circles 1 fun _ => b)) ∧
    Nonempty (LocalStep (circles 1 fun _ => b) (circles 0 Fin.elim0)) ∧
    Nonempty (LocalStep (flat a) (turnback a)) ∧
    Nonempty (LocalStep (kink b a) (strand a)) ∧ Nonempty (LocalStep (strand a) (kink b a)) ∧
    Nonempty (LocalStep (bigon a c) (parallel a c)) ∧
    Nonempty (LocalStep (parallel a c) (bigon a c)) ∧
    Nonempty (LocalStep (triangle h a b c) (triangle' h a b c)) ∧
    Nonempty (LocalStep (triangle' h a b c) (triangle h a b c)) :=
  ⟨⟨.birth b⟩, ⟨.death b⟩, ⟨.saddle a⟩, ⟨.r1 b a⟩, ⟨.r1Inv b a⟩, ⟨.r2 a c⟩, ⟨.r2Inv a c⟩,
    ⟨.r3 h a b c⟩, ⟨.r3Inv h a b c⟩⟩

/-- The clips are reversible.  Every elementary string interaction other than the saddle, which
is recorded in one direction only, has the interaction that undoes it: a local step that changes
the number of crossings or of closed curves, or that takes place at crossings, has a local step
back. -/
theorem localStep_reversible {s : List Bool} {L L' : OrientedTangleDiagram s}
    (σ : LocalStep L L')
    (h : L.numCrossings ≠ 0 ∨ L'.numCrossings ≠ 0 ∨ L.arcs.loops ≠ L'.arcs.loops) :
    Nonempty (LocalStep L' L) := by
  cases σ with
  | r1 b a => exact ⟨.r1Inv b a⟩
  | r1Inv b a => exact ⟨.r1 b a⟩
  | r2 a c => exact ⟨.r2Inv a c⟩
  | r2Inv a c => exact ⟨.r2 a c⟩
  | r3 p a b c => exact ⟨.r3Inv p a b c⟩
  | r3Inv p a b c => exact ⟨.r3 p a b c⟩
  | birth b => exact ⟨.death b⟩
  | death b => exact ⟨.birth b⟩
  | saddle a => rcases h with h | h | h <;> exact absurd rfl h

/-- The end to which the arc from the end `0` of a tangle diagram leads, as a number. -/
def firstPartner {k : ℕ} (T : TangleDiagram k) : Option ℕ :=
  if h : 0 < k then (outerPartner T ⟨0, h⟩).map Fin.val else none

/-- A local step between two diagrams without crossings that have the same number of closed
curves is a saddle: before it the arc from the end `0` leads to the end `3`, and after it to the
end `1`. -/
theorem localStep_firstPartner {s : List Bool} {L L' : OrientedTangleDiagram s}
    (σ : LocalStep L L') (h0 : L.numCrossings = 0) (h0' : L'.numCrossings = 0)
    (hl : L.arcs.loops = L'.arcs.loops) :
    firstPartner L.toTangleDiagram = some 3 ∧ firstPartner L'.toTangleDiagram = some 1 := by
  cases σ with
  | r1 b a => exact absurd h0 Nat.one_ne_zero
  | r1Inv b a => exact absurd h0' Nat.one_ne_zero
  | r2 a c => exact absurd h0 (Nat.succ_ne_zero 1)
  | r2Inv a c => exact absurd h0' (Nat.succ_ne_zero 1)
  | r3 h a b c => exact absurd h0 (Nat.succ_ne_zero 2)
  | r3Inv h a b c => exact absurd h0 (Nat.succ_ne_zero 2)
  | birth b => exact absurd hl Nat.zero_ne_one
  | death b => exact absurd hl Nat.one_ne_zero
  | saddle a =>
    exact ⟨(by decide : firstPartner TangleDiagram.parallel = some 3),
      (by decide : firstPartner TangleDiagram.turnback = some 1)⟩

/-- Changing a crossing is not an elementary string interaction, and neither is doing nothing
or reversing a circle: there is no local step from the curl to the curl with the other passage
over, nor from the strand, the circle or the two parallel strands to themselves, nor from the
circle to the circle that runs the other way.  A saddle is recorded in one direction: no local
step leads from the two strands that turn back to the parallel ones. -/
theorem isEmpty_localStep (a b : Bool) : IsEmpty (LocalStep (kink true a) (kink false a)) ∧
    IsEmpty (LocalStep (strand a) (strand a)) ∧
    IsEmpty (LocalStep (circles 1 fun _ => b) (circles 1 fun _ => b)) ∧
    IsEmpty (LocalStep (circles 1 fun _ => b) (circles 1 fun _ => !b)) ∧
    IsEmpty (LocalStep (flat a) (flat a)) ∧
    IsEmpty (LocalStep (turnback a) (flat a)) := by
  refine ⟨⟨fun σ => ?_⟩, ⟨fun σ => ?_⟩, ⟨fun σ => ?_⟩, ⟨fun σ => ?_⟩, ⟨fun σ => ?_⟩,
    ⟨fun σ => ?_⟩⟩
  · exact absurd (localStep_count σ) (by decide +revert)
  · exact absurd (localStep_firstPartner σ rfl rfl rfl).1
      (by decide : ¬ firstPartner TangleDiagram.strand = some 3)
  · exact absurd (localStep_count σ) (by decide +revert)
  · exact absurd (localStep_count σ) (by decide +revert)
  · exact absurd (localStep_firstPartner σ rfl rfl rfl).2
      (by decide : ¬ firstPartner TangleDiagram.parallel = some 1)
  · exact absurd (localStep_firstPartner σ rfl rfl rfl).1
      (by decide : ¬ firstPartner TangleDiagram.turnback = some 3)

/-- A saddle respects the directions: two parallel strands that are directed the same way cannot
be reconnected, since no oriented diagram with their directions at the ends turns back. -/
theorem isEmpty_localStep_parallel (L : OrientedTangleDiagram [true, true, false, false])
    (hL : L.toTangleDiagram = TangleDiagram.turnback) : False := by
  have h1 := L.start_pair (Sum.inl 0)
  have h2 : L.arcs.pair (Sum.inl 0) = Sum.inl 1 := by
    obtain ⟨T, st, p1, p2, p3, lf, hlf⟩ := L
    subst hL
    exact (by decide : TangleDiagram.turnback.arcs.pair (Sum.inl 0) = Sum.inl 1)
  rw [h2, L.start_outer, L.start_outer] at h1
  exact absurd h1 (by decide)

/-- A local step that keeps the number of crossings keeps the number of negative crossings: the
third move keeps the signs of its three crossings, and births, deaths and saddles take place
away from the crossings. -/
theorem localStep_numNegative {s : List Bool} {L L' : OrientedTangleDiagram s}
    (σ : LocalStep L L') (hi : L.numCrossings = L'.numCrossings) :
    L.numNegative = L'.numNegative := by
  have zero : ∀ {s : List Bool} (L : OrientedTangleDiagram s), L.numCrossings = 0 →
      L.numNegative = 0 := fun L h0 =>
    Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun c => (Fin.cast h0 c).elim0)
  cases σ with
  | r1 b a => exact absurd hi Nat.one_ne_zero
  | r1Inv b a => exact absurd hi Nat.zero_ne_one
  | r2 a c => exact absurd hi (Nat.succ_ne_zero 1)
  | r2Inv a c => exact absurd hi.symm (Nat.succ_ne_zero 1)
  | r3 h a b c => exact OrientedTangleDiagram.numNegative_triangle_eq h _ _ rfl rfl
  | r3Inv h a b c => exact (OrientedTangleDiagram.numNegative_triangle_eq h _ _ rfl rfl).symm
  | birth b => rw [zero _ rfl, zero _ rfl]
  | death b => rw [zero _ rfl, zero _ rfl]
  | saddle a => rw [zero _ rfl, zero _ rfl]

/-! ### Planar arc diagrams with one hole -/

/-- The strings of the holes of an arc diagram whose only hole is the hole `0`. -/
abbrev alone (s₀ : List Bool) : Fin (0 + 1) → List Bool :=
  withActiveString s₀ fun i : Fin 0 => i.elim0

/-- The arcs of an arc diagram without outer marked points whose only hole is the hole `0`: the
marked point `p` of the hole is joined to the marked point `f p`. -/
def aroundPair {s₀ : List Bool} (f : Fin s₀.length → Fin s₀.length) :
    ArcEnd (Fin (0 + 1)) (fun j => (alone s₀ j).length) ([] : List Bool).length →
      ArcEnd (Fin (0 + 1)) (fun j => (alone s₀ j).length) ([] : List Bool).length
  | Sum.inl q => q.elim0
  | Sum.inr ⟨⟨0, _⟩, p⟩ => Sum.inr ⟨0, f p⟩
  | Sum.inr ⟨⟨n + 1, h⟩, _⟩ => absurd h (by omega)

/-- The regions at the marked points of a planar arc diagram without outer marked points whose
only hole is the hole `0`: the piece of the boundary of the hole that ends at its marked point
`p`, counterclockwise, borders the region `f p`. -/
def aroundRegion {s₀ : List Bool} {n : ℕ} (f : Fin s₀.length → Fin n) :
    ArcEnd (Fin (0 + 1)) (fun j => (alone s₀ j).length) ([] : List Bool).length → Fin n
  | Sum.inl q => q.elim0
  | Sum.inr ⟨⟨0, _⟩, p⟩ => f p
  | Sum.inr ⟨⟨n + 1, h⟩, _⟩ => absurd h (by omega)

/-- The planar arc diagram without arcs that has one hole, which carries no marked point: the
disk with the hole removed is its only region. -/
def island : OrientedPlanarArcCode (Fin (0 + 1)) (alone []) [] :=
  .mk (.mk { pair := aroundPair (s₀ := []) id, loops := 0 } 1 (fun _ => 0) (fun _ => 0) Fin.elim0)
    Fin.elim0 fun l => l.elim0

/-- The planar arc diagram with one hole carrying two marked points, which are joined by an arc.
The region `0` lies between the arc and the hole, along the piece of the boundary of the hole
from its point `0` to its point `1`; the region `1` borders the other piece of that boundary,
where the base point of the hole is, and the outer circle. -/
def loop (a : Bool) : OrientedPlanarArcCode (Fin (0 + 1)) (alone [a, !a]) [] :=
  .mk (.mk { pair := aroundPair (s₀ := [a, !a]) ![1, 0]
             pair_pair := by cases a <;> decide
             pair_ne := by cases a <;> decide
             loops := 0 } 2 (aroundRegion (s₀ := [a, !a]) ![1, 0]) (fun _ => 1) Fin.elim0)
    Fin.elim0 fun l => l.elim0

/-- The planar arc diagram with one hole carrying four marked points and two arcs, one from the
point `0` to the point `1` and one from the point `2` to the point `3`.  The region `0` lies
between the first arc and the hole, the region `1` between the second arc and the hole, and the
region `2` borders the other two pieces of the boundary of the hole and the outer circle. -/
def ring (a : Bool) : OrientedPlanarArcCode (Fin (0 + 1)) (alone [a, !a, a, !a]) [] :=
  .mk (.mk { pair := aroundPair (s₀ := [a, !a, a, !a]) ![1, 0, 3, 2]
             pair_pair := by cases a <;> decide
             pair_ne := by cases a <;> decide
             loops := 0 } 3 (aroundRegion (s₀ := [a, !a, a, !a]) ![2, 0, 2, 1]) (fun _ => 2)
    Fin.elim0) Fin.elim0 fun l => l.elim0

/-- The planar arc diagram with one hole carrying four marked points and two arcs, one from the
point `0` to the point `3` and one from the point `1` to the point `2`.  The region `0` lies
between the second arc and the hole, the region `1` between the first arc and the hole, where
the base point of the hole is, and the region `2` borders the other two pieces of the boundary
of the hole and the outer circle. -/
def band (a : Bool) : OrientedPlanarArcCode (Fin (0 + 1)) (alone [a, !a, a, !a]) [] :=
  .mk (.mk { pair := aroundPair (s₀ := [a, !a, a, !a]) ![3, 2, 1, 0]
             pair_pair := by cases a <;> decide
             pair_ne := by cases a <;> decide
             loops := 0 } 3 (aroundRegion (s₀ := [a, !a, a, !a]) ![1, 2, 0, 2])
    (fun c => c.elim 2 fun _ => 1) Fin.elim0) Fin.elim0 fun l => l.elim0

/-- The number of pieces of the boundary of the only hole of a planar arc diagram that border
the region of the base point of the outer circle. -/
def outerPieces {s₀ : List Bool} (D : OrientedPlanarArcCode (Fin (0 + 1)) (alone s₀) []) : ℕ :=
  (Finset.univ.filter fun p : Fin s₀.length =>
    D.toPlanarArcCode.region (Sum.inr ⟨0, p⟩) = D.toPlanarArcCode.base none).card

/-- The numbers of regions of these planar arc diagrams are `1`, `2`, `3` and `3`, and no arc
goes around the hole: the region of the base point of the outer circle borders one of the two
pieces of the boundary of the hole of `loop a`, and two of the four pieces of the boundary of
the hole of `ring a` and of `band a`. -/
theorem regions_island_ring (a : Bool) :
    island.toPlanarArcCode.regions = 1 ∧ (loop a).toPlanarArcCode.regions = 2 ∧
    (ring a).toPlanarArcCode.regions = 3 ∧ (band a).toPlanarArcCode.regions = 3 ∧
    outerPieces (loop a) = 1 ∧ outerPieces (ring a) = 2 ∧ outerPieces (band a) = 2 := by
  cases a <;> decide

/-! ### Composite diagrams and their numberings -/

section Numbering

variable {d : ℕ} {ss : Fin d → List Bool}

/-- A numbering of the regions and of the closed curves through the seams of the diagram
obtained by placing the oriented tangle diagrams `T i` into the holes of `D`: the number of its
regions, the number of every region of `D` and of the pieces, which are numbered as they are
glued, and the closed curves through the seams in their order. -/
def Numbering (D : OrientedPlanarArcCode (Fin d) ss [])
    (T : ∀ i, OrientedTangleDiagram (ss i)) : Type :=
  Σ m : ℕ, {p : (D.PieceRegion T → Fin m) ×
    (Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) // D.IsRegionGluing T p.1}

variable {D : OrientedPlanarArcCode (Fin d) ss []} {T : ∀ i, OrientedTangleDiagram (ss i)}

/-- The numbering with `m` regions in which the regions of `D` and of the pieces have the
numbers `J` and the closed curves through the seams come in the order `ν`. -/
def Numbering.mk (m : ℕ) (J : D.PieceRegion T → Fin m)
    (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) (hJ : D.IsRegionGluing T J) :
    Numbering D T :=
  ⟨m, ⟨(J, ν), hJ⟩⟩

/-- The number of regions of the composite diagram. -/
abbrev Numbering.regions (N : Numbering D T) : ℕ := N.1

/-- The number of a region of `D` or of one of the pieces. -/
abbrev Numbering.region (N : Numbering D T) : D.PieceRegion T → Fin N.regions := N.2.1.1

/-- The closed curves through the seams, in their order. -/
abbrev Numbering.seam (N : Numbering D T) :
    Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T :=
  N.2.1.2

/-- The regions are numbered as they are glued. -/
theorem Numbering.isRegionGluing (N : Numbering D T) : D.IsRegionGluing T N.region := N.2.2

/-- The record of the composite diagram with the numbering `N`. -/
abbrev Numbering.frame (N : Numbering D T) : OrientedTangleDiagram [] :=
  D.composite T N.region N.seam N.isRegionGluing

variable (D T) in
/-- Every composite diagram has a numbering. -/
theorem nonempty_numbering : Nonempty (Numbering D T) :=
  let ⟨_, J, hJ⟩ := D.exists_isRegionGluing T
  ⟨.mk _ J (Fintype.equivFin _).symm hJ⟩

variable (D T) in
/-- The numbers of crossings and of closed curves without crossings of the diagram obtained by
placing the diagrams `T i` into the holes of `D`: its crossings are those of the pieces, and its
closed curves without crossings are the closed arcs of `D`, those of the pieces and the closed
curves through the seams. -/
def counts : ℕ × ℕ :=
  (∑ i, (T i).numCrossings, D.toPlanarArcCode.toArcDiagram.loops + ∑ i, (T i).arcs.loops +
    Fintype.card (D.SeamLoop T))

/-- The numbers of crossings and of closed curves without crossings of a composite record are
those of the composite diagram, whatever the numbering. -/
theorem counts_frame (N : Numbering D T) :
    (N.frame.numCrossings, N.frame.arcs.loops) = counts D T :=
  rfl

/-- The number of negative crossings of a composite record is the sum of those of the pieces,
whatever the numbering. -/
theorem numNegative_composite (D : OrientedPlanarArcCode (Fin d) ss [])
    (T : ∀ i, OrientedTangleDiagram (ss i)) {m : ℕ} (J : D.PieceRegion T → Fin m)
    (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) (hJ : D.IsRegionGluing T J) :
    (D.composite T J ν hJ).numNegative = ∑ i, (T i).numNegative := by
  unfold OrientedTangleDiagram.numNegative
  simp only [Finset.card_filter]
  rw [← Fintype.sum_sigma' (fun i (j : Fin (T i).numCrossings) =>
    if (T i).sign j = -1 then 1 else 0)]
  exact Fintype.sum_equiv finSigmaFinEquiv.symm _ _ fun c => rfl

/-- The numbering of a finite type by a list of its elements without repetition that contains
all of them. -/
def numberingOfList {S : Type} [Fintype S] [DecidableEq S] (l : List S) (hl : l.Nodup)
    (hm : ∀ c, c ∈ l) : Fin (Fintype.card S) ≃ S :=
  have h : Fintype.card S = l.length := by
    rw [← List.toFinset_card_of_nodup hl]
    exact congrArg Finset.card (Finset.eq_univ_of_forall fun c => List.mem_toFinset.2 (hm c)).symm
  { toFun := fun q => l.get (q.cast h)
    invFun := fun c => (⟨l.idxOf c, List.idxOf_lt_length_of_mem (hm c)⟩ : Fin l.length).cast h.symm
    left_inv := fun q => Fin.ext (by simp [List.Nodup.idxOf_getElem hl])
    right_inv := fun c => by simp }

end Numbering

/-- The empty family of pieces outside the hole `0`. -/
abbrev noPieces : ∀ j : Fin 0, OrientedTangleDiagram ((fun i : Fin 0 => i.elim0) j) :=
  fun j => j.elim0

/-- The diagram in the only hole of an arc diagram, with no other piece. -/
abbrev solo {s₀ : List Bool} (L : OrientedTangleDiagram s₀) :
    ∀ j : Fin (0 + 1), OrientedTangleDiagram (alone s₀ j) :=
  withActive L noPieces

/-- A numbering of the regions of the diagram obtained by placing `L` into the only hole of
`D`, given by two tables: the region `r` of `D` gets the number `f r`, and the region `r` of `L`
the number `g r`. -/
def soloRegion {s₀ : List Bool} (D : OrientedPlanarArcCode (Fin (0 + 1)) (alone s₀) [])
    (L : OrientedTangleDiagram s₀) {m : ℕ} (f : Fin D.toPlanarArcCode.regions → Fin m)
    (g : Fin L.regions → Fin m) : D.PieceRegion (solo L) → Fin m
  | Sum.inl r => f r
  | Sum.inr ⟨⟨0, _⟩, r⟩ => g r
  | Sum.inr ⟨⟨n + 1, h⟩, _⟩ => absurd h (by omega)

/-- The closed curve through the seams that passes through the marked point `p` of the only
hole of `D`, when the curve through that point is closed. -/
def seamAt {s₀ : List Bool} (D : OrientedPlanarArcCode (Fin (0 + 1)) (alone s₀) [])
    (L : OrientedTangleDiagram s₀) (p : Fin s₀.length)
    (h : ∀ x, (curveSetoid (ArcDiagram.substArc_involutive D.toPlanarArcCode.toArcDiagram
        fun i => (solo L i).arcs)
      ArcDiagram.substSeam_involutive).r (Sum.inl (Sum.inr ⟨0, p⟩)) x →
        ArcDiagram.substSeam x ≠ x) : D.SeamLoop (solo L) :=
  ClosedCurve.ofPoint _ _ (Sum.inl (Sum.inr ⟨0, p⟩)) h

/-- The empty diagram. -/
abbrev empty : OrientedTangleDiagram [] := circles 0 Fin.elim0

/-- The circle, which runs counterclockwise iff `b`. -/
abbrev circle (b : Bool) : OrientedTangleDiagram [] := circles 1 fun _ => b

set_option synthInstance.maxSize 1024

/-- The empty diagram in the hole of the island: one region. -/
def islandEmpty : Numbering island (solo empty) :=
  .mk 1 (fun _ => 0)
    (numberingOfList [] List.nodup_nil (by decide +kernel))
    (by unfold OrientedPlanarArcCode.IsRegionGluing; decide +kernel)

/-- The circle in the hole of the island: the regions are numbered as those of the circle. -/
def islandCircle (b : Bool) : Numbering island (solo (circle b)) :=
  .mk 2 (soloRegion island (circle b) (fun _ => 0) id)
    (numberingOfList [] List.nodup_nil (by cases b <;> decide +kernel))
    (by unfold OrientedPlanarArcCode.IsRegionGluing; cases b <;> decide +kernel)

/-- The curl closed up by the arc of `loop a`: the regions are numbered as those of the curl. -/
def loopKink (b a : Bool) : Numbering (loop a) (solo (kink b a)) :=
  .mk 3 (soloRegion (loop a) (kink b a) ![0, 1] id)
    (numberingOfList [] List.nodup_nil (by cases a <;> cases b <;> decide +kernel))
    (by
      unfold OrientedPlanarArcCode.IsRegionGluing; cases a <;> cases b <;> decide +kernel)

/-- The strand closed up by the arc of `loop a`, which gives a circle: the regions are numbered
as those of the strand, the region `0` being the inside of the circle. -/
def loopStrand (a : Bool) : Numbering (loop a) (solo (strand a)) :=
  .mk 2 (soloRegion (loop a) (strand a) ![0, 1] id)
    (numberingOfList [seamAt (loop a) (strand a) 0 (by cases a <;> decide +kernel)]
      (List.nodup_singleton _) (by cases a <;> decide +kernel))
    (by unfold OrientedPlanarArcCode.IsRegionGluing; cases a <;> decide +kernel)

/-- The two parallel strands closed up by the arcs of `ring a`, which gives one circle: the
region `0` is its outside and the region `1` its inside. -/
def ringFlat (a : Bool) : Numbering (ring a) (solo (flat a)) :=
  .mk 2 (soloRegion (ring a) (flat a) ![1, 1, 0] ![1, 0, 0])
    (numberingOfList [seamAt (ring a) (flat a) 0 (by cases a <;> decide +kernel)]
      (List.nodup_singleton _) (by cases a <;> decide +kernel))
    (by unfold OrientedPlanarArcCode.IsRegionGluing; cases a <;> decide +kernel)

/-- The two strands that turn back closed up by the arcs of `ring a`, which gives two circles:
the region `0` is the outside of both, and the regions `1` and `2` are their insides. -/
def ringTurnback (a : Bool) : Numbering (ring a) (solo (turnback a)) :=
  .mk 3 (soloRegion (ring a) (turnback a) ![1, 2, 0] ![1, 0, 2])
    (numberingOfList [seamAt (ring a) (turnback a) 0 (by cases a <;> decide +kernel),
        seamAt (ring a) (turnback a) 2 (by cases a <;> decide +kernel)]
      (by cases a <;> decide +kernel) (by cases a <;> decide +kernel))
    (by unfold OrientedPlanarArcCode.IsRegionGluing; cases a <;> decide +kernel)

/-- The two parallel strands closed up by the arcs of `band a`, which gives two circles: the
region `0` is the outside of both, and the regions `1` and `2` are their insides. -/
def bandFlat (a : Bool) : Numbering (band a) (solo (flat a)) :=
  .mk 3 (soloRegion (band a) (flat a) ![2, 1, 0] ![0, 2, 1])
    (numberingOfList [seamAt (band a) (flat a) 0 (by cases a <;> decide +kernel),
        seamAt (band a) (flat a) 1 (by cases a <;> decide +kernel)]
      (by cases a <;> decide +kernel) (by cases a <;> decide +kernel))
    (by unfold OrientedPlanarArcCode.IsRegionGluing; cases a <;> decide +kernel)

/-- The two strands that turn back closed up by the arcs of `band a`, which gives one circle:
the region `0` is its outside and the region `1` its inside. -/
def bandTurnback (a : Bool) : Numbering (band a) (solo (turnback a)) :=
  .mk 2 (soloRegion (band a) (turnback a) ![1, 1, 0] ![0, 1, 0])
    (numberingOfList [seamAt (band a) (turnback a) 0 (by cases a <;> decide +kernel)]
      (List.nodup_singleton _) (by cases a <;> decide +kernel))
    (by unfold OrientedPlanarArcCode.IsRegionGluing; cases a <;> decide +kernel)

/-- The numbers of crossings and of closed curves of the diagrams used below: the empty diagram
and the circle on the island; the two parallel strands close up around the ring to one circle
and the two strands that turn back to two circles, and around the band it is the other way; the
closed curl is a single curve through one crossing, and the closed strand is a circle. -/
theorem count_examples (a b : Bool) :
    counts island (solo empty) = (0, 0) ∧ counts island (solo (circle b)) = (0, 1) ∧
    counts (ring a) (solo (flat a)) = (0, 1) ∧ counts (ring a) (solo (turnback a)) = (0, 2) ∧
    counts (band a) (solo (flat a)) = (0, 2) ∧ counts (band a) (solo (turnback a)) = (0, 1) ∧
    counts (loop a) (solo (kink b a)) = (1, 0) ∧ counts (loop a) (solo (strand a)) = (0, 1) := by
  cases a <;> cases b <;> decide +kernel

/-- The closed curves without crossings of a record without ends: the number of its regions, the
region of the base point of the disk and, for every closed curve without crossings, the two
regions that it separates and the one of them on its left. -/
def loopData (X : OrientedTangleDiagram []) : ℕ × ℕ × List (Sym2 ℕ × ℕ) :=
  (X.regions, (X.base none : ℕ), List.ofFn fun l => ((X.sides l).map Fin.val, (X.left l : ℕ)))

/-- The regions and the circles of the composite records used below.  The base point of the
disk lies outside all circles, no circle lies inside another, and every circle separates its
inside from the outside.  The circle born on the island runs counterclockwise, with its inside
on its left, iff `a`; so do the closed strand iff `a` is false, the circle made of the parallel
strands and the ring iff `a` is false, the two circles made of the strands that turn back and
the ring iff `a` is false, the two circles made of the parallel strands and the band iff `a`,
and the circle made of the strands that turn back and the band iff `a`. -/
theorem loopData_examples (a : Bool) :
    loopData islandEmpty.frame = (1, 0, []) ∧
    loopData (islandCircle a).frame = (2, 0, [(s(0, 1), if a then 1 else 0)]) ∧
    loopData (loopStrand a).frame = (2, 1, [(s(0, 1), if a then 1 else 0)]) ∧
    loopData (ringFlat a).frame = (2, 0, [(s(0, 1), if a then 0 else 1)]) ∧
    loopData (ringTurnback a).frame =
      (3, 0, [(s(0, 1), if a then 0 else 1), (s(0, 2), if a then 0 else 2)]) ∧
    loopData (bandFlat a).frame =
      (3, 0, [(s(0, 1), if a then 1 else 0), (s(0, 2), if a then 2 else 0)]) ∧
    loopData (bandTurnback a).frame = (2, 0, [(s(0, 1), if a then 1 else 0)]) := by
  cases a <;> decide +kernel

/-! ### Steps of a movie -/

/-- The step of a movie in which the interaction `σ` takes place in the hole `0` of `D`, from
the composite record with the numbering `N` to the composite record with the numbering `N'`. -/
def actStep {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
    {L L' : OrientedTangleDiagram s₀} (σ : LocalStep L L') (T : ∀ j, OrientedTangleDiagram (ss j))
    (N : Numbering D (withActive L T)) (N' : Numbering D (withActive L' T)) :
    MovieStep N.frame N'.frame :=
  .act D σ T N.region N.seam N.isRegionGluing N'.region N'.seam N'.isRegionGluing

/-- The birth of a circle in the empty diagram. -/
def birthStep (b : Bool) : MovieStep islandEmpty.frame (islandCircle b).frame :=
  actStep island (.birth b) noPieces islandEmpty (islandCircle b)

/-- The death of the circle, which leaves the empty diagram. -/
def deathStep (b : Bool) : MovieStep (islandCircle b).frame islandEmpty.frame :=
  actStep island (.death b) noPieces (islandCircle b) islandEmpty

/-- The saddle that splits a circle into two: the two parallel strands, closed up around the
ring to one circle, are reconnected. -/
def splitStep (a : Bool) : MovieStep (ringFlat a).frame (ringTurnback a).frame :=
  actStep (ring a) (.saddle a) noPieces (ringFlat a) (ringTurnback a)

/-- The saddle that merges two circles into one: the two parallel strands, closed up around the
band to two circles, are reconnected. -/
def mergeStep (a : Bool) : MovieStep (bandFlat a).frame (bandTurnback a).frame :=
  actStep (band a) (.saddle a) noPieces (bandFlat a) (bandTurnback a)

/-- The first Reidemeister move on the closed curl: the curl is removed, and a circle is left. -/
def uncurlStep (b a : Bool) : MovieStep (loopKink b a).frame (loopStrand a).frame :=
  actStep (loop a) (.r1 b a) noPieces (loopKink b a) (loopStrand a)

/-- The planar arc diagram without arcs that has two holes, which carry no marked point: the
disk with the two holes removed is its only region. -/
def twoIslands :
    OrientedPlanarArcCode (Fin (1 + 1)) (withActiveString [] fun _ : Fin 1 => []) [] :=
  .mk (.mk { pair := id, pair_pair := fun _ => rfl, pair_ne := by decide, loops := 0 } 1
    (fun _ => 0) (fun _ => 0) Fin.elim0) Fin.elim0 fun l => l.elim0

/-- The birth of a circle beside the two closed curves that cross twice, for any numberings of
the two composite diagrams: the interaction takes place in one hole of a planar arc diagram, and
the rest of the diagram fills the other hole. -/
def birthBesideHopf (b : Bool)
    (N : Numbering twoIslands (withActive empty fun _ : Fin 1 => hopfLink true))
    (N' : Numbering twoIslands (withActive (circle b) fun _ : Fin 1 => hopfLink true)) :
    MovieStep N.frame N'.frame :=
  actStep twoIslands (.birth b) (fun _ => hopfLink true) N N'

/-- The rest of a diagram may lie beside the small disk of an interaction, in other holes of the
planar arc diagram: a circle is born beside the two closed curves that cross twice, whichever way
it runs and whatever the numberings of the two composite diagrams. -/
theorem nonempty_birthBesideHopf (b : Bool)
    (N : Numbering twoIslands (withActive empty fun _ : Fin 1 => hopfLink true))
    (N' : Numbering twoIslands (withActive (circle b) fun _ : Fin 1 => hopfLink true)) :
    Nonempty (MovieStep N.frame N'.frame) :=
  ⟨birthBesideHopf b N N'⟩

/-- The circle born beside the two closed curves adds a closed curve without crossings and
leaves the two crossings and their signs as they are. -/
theorem besideHopf_count (b : Bool)
    (N : Numbering twoIslands (withActive empty fun _ : Fin 1 => hopfLink true))
    (N' : Numbering twoIslands (withActive (circle b) fun _ : Fin 1 => hopfLink true)) :
    (N.frame.numCrossings, N.frame.arcs.loops, N.frame.numNegative) = (2, 0, 0) ∧
    (N'.frame.numCrossings, N'.frame.arcs.loops, N'.frame.numNegative) = (2, 1, 0) := by
  have h : ∀ b, counts twoIslands (withActive empty fun _ : Fin 1 => hopfLink true) = (2, 0) ∧
      counts twoIslands (withActive (circle b) fun _ : Fin 1 => hopfLink true) = (2, 1) ∧
      ∑ i, (withActive empty (fun _ : Fin 1 => hopfLink true) i).numNegative = 0 ∧
      ∑ i, (withActive (circle b) (fun _ : Fin 1 => hopfLink true) i).numNegative = 0 := by
    decide +kernel
  have h1 := (counts_frame N).trans (h b).1
  have h2 := (counts_frame N').trans (h b).2.1
  have h3 := (numNegative_composite _ _ N.region N.seam N.isRegionGluing).trans (h b).2.2.1
  have h4 := (numNegative_composite _ _ N'.region N'.seam N'.isRegionGluing).trans (h b).2.2.2
  exact ⟨Prod.ext (Prod.mk.inj h1).1 (Prod.ext (Prod.mk.inj h1).2 h3),
    Prod.ext (Prod.mk.inj h2).1 (Prod.ext (Prod.mk.inj h2).2 h4)⟩

/-! ### Relabellings -/

/-- The records that a relabelling joins are the records of one oriented tangle diagram. -/
theorem exists_isRelabelling_iff_iso {s : List Bool} (X Y : OrientedTangleDiagram s) :
    (∃ e r π, X.IsRelabelling Y e r π) ↔ X.Iso Y :=
  ⟨fun ⟨e, r, π, h1, h2, h3, eR, h4, h5, h6, h7⟩ => ⟨e, r, π, eR, h1, h2, h3, h4, h5, h6, h7⟩,
    fun ⟨e, r, π, eR, h1, h2, h3, h4, h5, h6, h7⟩ => ⟨e, r, π, h1, h2, h3, eR, h4, h5, h6, h7⟩⟩

/-- Two records of one oriented diagram are joined by a step of a movie. -/
theorem nonempty_movieStep_of_iso {X Y : OrientedTangleDiagram []} (h : X.Iso Y) :
    Nonempty (MovieStep X Y) := by
  obtain ⟨e, r, π, h⟩ := (exists_isRelabelling_iff_iso X Y).2 h
  exact ⟨.relabel e r π h⟩

/-- Relabelling a record by the identity gives the record itself. -/
theorem isRelabelling_refl {s : List Bool} (X : OrientedTangleDiagram s) :
    X.IsRelabelling X (Equiv.refl _) (fun _ => 0) (Equiv.refl _) :=
  ⟨fun x => (congrArg _ (TangleDiagram.relabel_refl_zero x)).trans
      (TangleDiagram.relabel_refl_zero _).symm,
    fun _ => (Bool.xor_false _).symm,
    fun x => congrArg _ (TangleDiagram.relabel_refl_zero x),
    Equiv.refl _, fun x => congrArg _ (TangleDiagram.relabel_refl_zero x), rfl,
    fun l => (congrFun Sym2.map_id' (X.sides l)).symm, fun _ => rfl⟩

/-- Every record can be followed by itself in a movie: an idle frame. -/
theorem nonempty_movieStep_self (X : OrientedTangleDiagram []) : Nonempty (MovieStep X X) :=
  ⟨.relabel (Equiv.refl _) (fun _ => 0) (Equiv.refl _) (isRelabelling_refl X)⟩

/-- The composite records with two numberings of the regions and of the closed curves through
the seams are records of one diagram, and a step of a movie leads from one to the other. -/
theorem nonempty_movieStep_frame {d : ℕ} {ss : Fin d → List Bool}
    {D : OrientedPlanarArcCode (Fin d) ss []} {T : ∀ i, OrientedTangleDiagram (ss i)}
    (N N' : Numbering D T) : N.frame.Iso N'.frame ∧ Nonempty (MovieStep N.frame N'.frame) :=
  ⟨OrientedPlanarArcCode.composite_iso N.isRegionGluing N.seam N'.isRegionGluing N'.seam,
    nonempty_movieStep_of_iso
      (OrientedPlanarArcCode.composite_iso N.isRegionGluing N.seam N'.isRegionGluing N'.seam)⟩

/-- A relabelling keeps the number of negative crossings. -/
theorem numNegative_eq_of_isRelabelling {s : List Bool} {X Y : OrientedTangleDiagram s}
    {e : Fin X.numCrossings ≃ Fin Y.numCrossings} {r : Fin X.numCrossings → Fin 4}
    {π : Fin X.arcs.loops ≃ Fin Y.arcs.loops} (h : X.IsRelabelling Y e r π) :
    X.numNegative = Y.numNegative :=
  OrientedTangleDiagram.CodeIso.numNegative_eq
    ⟨by simpa using Fintype.card_congr π, e, r, h.1, h.2.1, h.2.2.1⟩

/-- A relabelling does not change a crossing: no relabelling leads from the curl to the curl
with the other passage over. -/
theorem not_isRelabelling_kink (a : Bool) :
    ¬ ∃ e r π, (kink true a).IsRelabelling (kink false a) e r π := by
  rintro ⟨e, r, π, h⟩
  exact absurd (numNegative_eq_of_isRelabelling h) (by cases a <;> decide)

/-- A relabelling does not change the direction of a strand: no relabelling leads from the two
closed curves that cross twice to the same curves with one of them reversed. -/
theorem not_isRelabelling_hopfLink :
    ¬ ∃ e r π, (hopfLink true).IsRelabelling (hopfLink false) e r π := by
  rintro ⟨e, r, π, h⟩
  exact absurd (numNegative_eq_of_isRelabelling h) (by decide)

/-- A relabelling does not change the direction of a circle: no relabelling leads from the
circle that runs counterclockwise to the circle that runs clockwise. -/
theorem not_isRelabelling_circle :
    ¬ ∃ e r π, (circles 1 fun _ => true).IsRelabelling (circles 1 fun _ => false) e r π :=
  fun h => not_iso_circles ((exists_isRelabelling_iff_iso _ _).1 h)

/-- Two circles without crossings, the second inside the first, both running counterclockwise:
the region `0` is outside both, the region `1` between them and the region `2` inside both. -/
def nested : OrientedTangleDiagram [] where
  numCrossings := 0
  arcs := TangleDiagram.circlesArcs 2
  oddOver := Fin.elim0
  regions := 3
  region := fun x => Sum.elim (fun q : Fin 0 => q.elim0) (fun y => y.1.elim0) x
  base := fun _ => 0
  sides := (![s(0, 1), s(1, 2)] : Fin 2 → Sym2 (Fin 3))
  isRegions := by
    unfold ArcDiagram.IsRegions
    decide +kernel
  start := fun x => Sum.elim (fun q : Fin 0 => q.elim0) (fun y => y.1.elim0) x
  start_pair := fun x => Sum.elim (fun q : Fin 0 => q.elim0) (fun y => y.1.elim0) x
  start_opp := fun c => c.elim0
  start_outer := fun q => q.elim0
  left := (![1, 2] : Fin 2 → Fin 3)
  left_mem := (by decide : ∀ l : Fin 2, (![1, 2] : Fin 2 → Fin 3) l ∈
    (![s(0, 1), s(1, 2)] : Fin 2 → Sym2 (Fin 3)) l)

/-- The number of closed curves without crossings of a record that border the region of the
base point of the disk. -/
def outerLoops {s : List Bool} (X : OrientedTangleDiagram s) : ℕ :=
  (Finset.univ.filter fun l => X.base none ∈ X.sides l).card

/-- A relabelling keeps the number of closed curves without crossings that border the region of
the base point of the disk. -/
theorem outerLoops_eq_of_isRelabelling {s : List Bool} {X Y : OrientedTangleDiagram s}
    {e : Fin X.numCrossings ≃ Fin Y.numCrossings} {r : Fin X.numCrossings → Fin 4}
    {π : Fin X.arcs.loops ≃ Fin Y.arcs.loops} (h : X.IsRelabelling Y e r π) :
    outerLoops X = outerLoops Y := by
  obtain ⟨-, -, -, eR, -, hb, hs, -⟩ := h
  refine Finset.card_equiv π fun l => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hs, hb, Sym2.mem_map]
  exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨a, ha, hab⟩ => eR.injective hab ▸ ha⟩

/-- A relabelling does not move a circle into another: no relabelling leads from two circles
side by side to two circles of which one lies inside the other. -/
theorem not_isRelabelling_nested :
    ¬ ∃ e r π, (circles 2 fun _ => true).IsRelabelling nested e r π := by
  rintro ⟨e, r, π, h⟩
  exact absurd (outerLoops_eq_of_isRelabelling h) (by decide)

/-- A relabelling step joins two records of one oriented diagram: it changes no crossing, no
direction of a strand or of a closed curve, no region that a closed curve separates, and it
keeps the region of the base point of the disk. -/
theorem iso_of_relabel {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y)
    (h : ∃ e r π h, σ = MovieStep.relabel e r π h) : X.Iso Y := by
  obtain ⟨e, r, π, h, -⟩ := h
  exact (exists_isRelabelling_iff_iso X Y).1 ⟨e, r, π, h⟩

/-- The two closed curves that cross twice, with the other strand passing over at both
crossings. -/
def hopfMirror : OrientedTangleDiagram [] :=
  { hopfLink true with oddOver := fun c => !(hopfLink true).oddOver c }

/-- No relabelling step changes a crossing: none leads from the two closed curves that cross
twice, where both crossings are positive, to the same curves with the other strand passing over
at both crossings, where both are negative. -/
theorem not_relabel_hopfMirror (σ : MovieStep (hopfLink true) hopfMirror) :
    ¬ ∃ e r π h, σ = MovieStep.relabel e r π h := by
  rintro ⟨e, r, π, h, -⟩
  exact absurd (numNegative_eq_of_isRelabelling h) (by decide)

/-- No relabelling step reverses a strand: none leads from the two closed curves that cross
twice to the same curves with one of them reversed. -/
theorem not_relabel_hopfLink (σ : MovieStep (hopfLink true) (hopfLink false)) :
    ¬ ∃ e r π h, σ = MovieStep.relabel e r π h := by
  rintro ⟨e, r, π, h, -⟩
  exact absurd (numNegative_eq_of_isRelabelling h) (by decide)

/-- No relabelling step reverses a circle: none leads from the circle that runs counterclockwise
to the circle that runs clockwise. -/
theorem not_relabel_circle (σ : MovieStep (circles 1 fun _ => true) (circles 1 fun _ => false)) :
    ¬ ∃ e r π h, σ = MovieStep.relabel e r π h := by
  rintro ⟨e, r, π, h, -⟩
  exact not_isRelabelling_circle ⟨e, r, π, h⟩

/-- No relabelling step moves a circle into another: none leads from two circles side by side
to two circles of which one lies inside the other. -/
theorem not_relabel_nested (σ : MovieStep (circles 2 fun _ => true) nested) :
    ¬ ∃ e r π h, σ = MovieStep.relabel e r π h := by
  rintro ⟨e, r, π, h, -⟩
  exact not_isRelabelling_nested ⟨e, r, π, h⟩

/-- Relabelling a record by the identity is a step of a movie from the record to itself. -/
theorem exists_relabel_refl (X : OrientedTangleDiagram []) :
    ∃ (σ : MovieStep X X) (h : _),
      σ = MovieStep.relabel (Equiv.refl _) (fun _ => 0) (Equiv.refl _) h :=
  ⟨_, isRelabelling_refl X, rfl⟩

/-- Two records without crossings and without ends whose closed curves and regions correspond,
with the same region at the base point of the disk, the same two sides of every closed curve
and the same side on its left, are joined by a relabelling step. -/
def relabelCrossingless {X Y : OrientedTangleDiagram []} (h : X.numCrossings = 0)
    (h' : Y.numCrossings = 0) (π : Fin X.arcs.loops ≃ Fin Y.arcs.loops)
    (eR : Fin X.regions ≃ Fin Y.regions) (hb : Y.base none = eR (X.base none))
    (hs : ∀ l, Y.sides (π l) = (X.sides l).map eR) (hl : ∀ l, Y.left (π l) = eR (X.left l)) :
    MovieStep X Y :=
  .relabel (finCongr (h.trans h'.symm)) (fun _ => 0) π
    ⟨fun x => x.elim (fun q => q.elim0) (fun y => (Fin.cast h y.1).elim0),
      fun c => (Fin.cast h c).elim0,
      fun x => x.elim (fun q => q.elim0) (fun y => (Fin.cast h y.1).elim0),
      eR, fun x => x.elim (fun q => q.elim0) (fun y => (Fin.cast h y.1).elim0), hb, hs, hl⟩

/-- The crossings of a diagram in which an interaction takes place are the crossings in the
small disk and the crossings of the other pieces. -/
theorem numCrossings_withActive {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
    (L : OrientedTangleDiagram s₀) (T : ∀ j, OrientedTangleDiagram (ss j)) {m : ℕ}
    (J : D.PieceRegion (withActive L T) → Fin m)
    (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
    (hJ : D.IsRegionGluing (withActive L T) J) :
    (D.composite (withActive L T) J ν hJ).numCrossings =
      L.numCrossings + ∑ j, (T j).numCrossings :=
  Fin.sum_univ_succ fun j => (withActive L T j).numCrossings

/-- The negative crossings of a diagram in which an interaction takes place are the negative
crossings in the small disk and those of the other pieces. -/
theorem numNegative_withActive {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
    (L : OrientedTangleDiagram s₀) (T : ∀ j, OrientedTangleDiagram (ss j)) {m : ℕ}
    (J : D.PieceRegion (withActive L T) → Fin m)
    (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
    (hJ : D.IsRegionGluing (withActive L T) J) :
    (D.composite (withActive L T) J ν hJ).numNegative =
      L.numNegative + ∑ j, (T j).numNegative :=
  (numNegative_composite D (withActive L T) J ν hJ).trans
    (Fin.sum_univ_succ fun j => (withActive L T j).numNegative)

/-- A step of a movie changes the number of crossings by at most two. -/
theorem movieStep_numCrossings {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y) :
    Y.numCrossings ≤ X.numCrossings + 2 ∧ X.numCrossings ≤ Y.numCrossings + 2 := by
  cases σ with
  | act D σ T J ν hJ J' ν' hJ' =>
    rw [numCrossings_withActive, numCrossings_withActive]
    have h6 := localStep_count σ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h6
    omega
  | relabel e r π h =>
    have := Fintype.card_congr e
    simp only [Fintype.card_fin] at this
    omega

/-- A step of a movie that keeps the number of crossings keeps the number of negative crossings:
no step changes a crossing. -/
theorem movieStep_numNegative {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y)
    (h : X.numCrossings = Y.numCrossings) : X.numNegative = Y.numNegative := by
  cases σ with
  | act D σ T J ν hJ J' ν' hJ' =>
    rw [numCrossings_withActive, numCrossings_withActive] at h
    rw [numNegative_withActive, numNegative_withActive,
      localStep_numNegative σ (Nat.add_right_cancel h)]
  | relabel e r π h' => exact numNegative_eq_of_isRelabelling h'

/-- Changing the crossing of the closed curl is not a step of a movie, whatever the numberings
of the two records. -/
theorem isEmpty_movieStep_closed_kink (a : Bool) (N : Numbering (loop a) (solo (kink true a)))
    (N' : Numbering (loop a) (solo (kink false a))) : IsEmpty (MovieStep N.frame N'.frame) :=
  ⟨fun σ => absurd
    ((numNegative_withActive (loop a) (kink true a) noPieces N.region N.seam
        N.isRegionGluing).symm.trans
      ((movieStep_numNegative σ
        ((numCrossings_withActive (loop a) (kink true a) noPieces N.region N.seam
            N.isRegionGluing).trans
          (numCrossings_withActive (loop a) (kink false a) noPieces N'.region N'.seam
            N'.isRegionGluing).symm)).trans
        (numNegative_withActive (loop a) (kink false a) noPieces N'.region N'.seam
          N'.isRegionGluing)))
    (by cases a <;> decide)⟩

/-! ### Movies -/

attribute [local instance] movieQuiver

/-- The contribution of a local step to the Euler characteristic of the surface that a movie
sweeps out: a birth or a death adds a disk, a saddle adds a band, and a Reidemeister move adds
nothing. -/
def eulerLocal {s : List Bool} {L L' : OrientedTangleDiagram s} : LocalStep L L' → ℤ
  | .r1 _ _ | .r1Inv _ _ | .r2 _ _ | .r2Inv _ _ | .r3 _ _ _ _ | .r3Inv _ _ _ _ => 0
  | .birth _ => 1
  | .death _ => 1
  | .saddle _ => -1

/-- The contribution of a step of a movie to the Euler characteristic of the surface that the
movie sweeps out; a relabelling contributes nothing. -/
def eulerStep {X Y : OrientedTangleDiagram []} : MovieStep X Y → ℤ
  | .act _ σ _ _ _ _ _ _ _ => eulerLocal σ
  | .relabel _ _ _ _ => 0

/-- The Euler characteristic of the surface that a movie sweeps out: the number of births and
deaths minus the number of saddles. -/
def eulerChar {X : OrientedTangleDiagram []} : ∀ {Y : OrientedTangleDiagram []}, Movie X Y → ℤ
  | _, Quiver.Path.nil => 0
  | _, Quiver.Path.cons m σ => eulerChar m + eulerStep σ

/-- The movie with the single step `σ`. -/
abbrev single {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y) : Movie X Y :=
  (Movie.nil X).snoc σ

/-- Movies are composed by playing one after the other: the numbers of steps and the Euler
characteristics add up. -/
theorem comp_count {X Y Z : OrientedTangleDiagram []} (M : Movie X Y) (N : Movie Y Z) :
    (M.comp N).length = M.length + N.length ∧
      eulerChar (M.comp N) = eulerChar M + eulerChar N := by
  refine ⟨Quiver.Path.length_comp M N, ?_⟩
  induction N with
  | nil => exact (add_zero (eulerChar M)).symm
  | cons N σ ih =>
    change eulerChar (M.comp N) + eulerStep σ = eulerChar M + (eulerChar N + eulerStep σ)
    rw [ih, add_assoc]

/-- A sphere as a movie from the empty diagram to itself: a circle is born and dies. -/
def sphere (b : Bool) : Movie islandEmpty.frame islandEmpty.frame :=
  (single (birthStep b)).snoc (deathStep b)

/-- The bijection between `Fin n` and `Fin n'`, for `n` and `n'` equal to `k`, that a
permutation of `Fin k` gives. -/
abbrev viaPerm {n n' : ℕ} (k : ℕ) (h : n = k) (h' : n' = k) (σ : Equiv.Perm (Fin k)) :
    Fin n ≃ Fin n' :=
  (finCongr h).trans (σ.trans (finCongr h'.symm))

/-- The circle on the island is the circle made of the two parallel strands and the ring, when
they run the same way: a relabelling step. -/
def circleToRing (a : Bool) : MovieStep (islandCircle (!a)).frame (ringFlat a).frame :=
  relabelCrossingless (by cases a <;> decide +kernel) (by cases a <;> decide +kernel)
    (viaPerm 1 (by cases a <;> decide +kernel) (by cases a <;> decide +kernel) 1)
    (viaPerm 2 rfl rfl 1)
    (by cases a <;> decide +kernel) (by cases a <;> decide +kernel)
    (by cases a <;> decide +kernel)

/-- The two circles made of the strands that turn back and the ring are the two circles made of
the parallel strands and the band, when they run the same way: a relabelling step. -/
def ringToBand (a : Bool) : MovieStep (ringTurnback a).frame (bandFlat (!a)).frame :=
  relabelCrossingless (by cases a <;> decide +kernel) (by cases a <;> decide +kernel)
    (viaPerm 2 (by cases a <;> decide +kernel) (by cases a <;> decide +kernel) 1)
    (viaPerm 3 rfl rfl 1)
    (by cases a <;> decide +kernel) (by cases a <;> decide +kernel)
    (by cases a <;> decide +kernel)

/-- The circle made of the strands that turn back and the band is the circle on the island: a
relabelling step. -/
def bandToCircle (a : Bool) : MovieStep (bandTurnback a).frame (islandCircle a).frame :=
  relabelCrossingless (by cases a <;> decide +kernel) (by cases a <;> decide +kernel)
    (viaPerm 1 (by cases a <;> decide +kernel) (by cases a <;> decide +kernel) 1)
    (viaPerm 2 rfl rfl 1)
    (by cases a <;> decide +kernel) (by cases a <;> decide +kernel)
    (by cases a <;> decide +kernel)

/-- The closed strand is the circle on the island that runs the same way: a relabelling step,
which exchanges the numbers of the two regions. -/
def strandToCircle (a : Bool) : MovieStep (loopStrand a).frame (islandCircle (!a)).frame :=
  relabelCrossingless (by cases a <;> decide +kernel) (by cases a <;> decide +kernel)
    (viaPerm 1 (by cases a <;> decide +kernel) (by cases a <;> decide +kernel) 1)
    (viaPerm 2 rfl rfl (Equiv.swap 0 1))
    (by cases a <;> decide +kernel) (by cases a <;> decide +kernel)
    (by cases a <;> decide +kernel)

/-- A torus as a movie from the empty diagram to itself: a circle is born, splits into two
circles which merge again, and dies; between these interactions the record of the diagram is
relabelled. -/
def torus (a : Bool) : Movie islandEmpty.frame islandEmpty.frame :=
  ((((((single (birthStep (!a))).snoc (circleToRing a)).snoc (splitStep a)).snoc
    (ringToBand a)).snoc (mergeStep (!a))).snoc (bandToCircle (!a))).snoc (deathStep (!a))

/-- A disk as a movie from the circle to the empty diagram: the circle dies. -/
def disk (b : Bool) : Movie (islandCircle b).frame islandEmpty.frame :=
  single (deathStep b)

/-- An annulus as a movie from the closed curl to the circle: the curl is removed, and the
record of the closed strand is relabelled. -/
def uncurl (b a : Bool) : Movie (loopKink b a).frame (islandCircle (!a)).frame :=
  (single (uncurlStep b a)).snoc (strandToCircle a)

/-- The Euler characteristics of the surfaces swept out by these movies are those of the sphere,
the torus, the disk and the annulus, gluing the annulus to the disk gives a disk, and the movies
have two, seven, one and two steps. -/
theorem eulerChar_examples (a b : Bool) :
    eulerChar (sphere b) = 2 ∧ eulerChar (torus a) = 0 ∧ eulerChar (disk b) = 1 ∧
    eulerChar (uncurl b a) = 0 ∧ eulerChar ((uncurl b a).comp (disk (!a))) = 1 ∧
    (sphere b).length = 2 ∧ (torus a).length = 7 ∧ (disk b).length = 1 ∧
    (uncurl b a).length = 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The movie with one frame, the round circle, and no step, which is the movie of the product
cobordism of the unknot: it has no step, its Euler characteristic is `0`, that of an annulus, and
playing it before the movie of the disk or after the movie that removes a curl changes
nothing. -/
theorem nil_circle (a b : Bool) :
    (Movie.nil (islandCircle b).frame).length = 0 ∧
    eulerChar (Movie.nil (islandCircle b).frame) = 0 ∧
    (Movie.nil (islandCircle b).frame).comp (disk b) = disk b ∧
    (uncurl b a).comp (Movie.nil (islandCircle (!a)).frame) = uncurl b a :=
  ⟨rfl, rfl, Quiver.Path.nil_comp _, rfl⟩

/-- The saddle is reversible too.  The saddle that splits the circle made of the parallel
strands and the ring into two circles is undone by a movie of four steps, in which the two
circles are merged by the saddle in the band, between relabellings; the surface that it sweeps
out has Euler characteristic `-1`, as one saddle has. -/
theorem exists_movie_undo_split (a : Bool) :
    ∃ M : Movie (ringTurnback a).frame (ringFlat a).frame, M.length = 4 ∧ eulerChar M = -1 :=
  ⟨(((single (ringToBand a)).snoc (mergeStep (!a))).snoc (bandToCircle (!a))).snoc
    (circleToRing a), rfl, rfl⟩

/-- The saddle is reversible in the other closure too.  The saddle that merges the two circles
made of the parallel strands and the band into one circle is undone by a movie of four steps, in
which the circle is split by the saddle in the ring, between relabellings; the surface that it
sweeps out has Euler characteristic `-1`, as one saddle has. -/
theorem exists_movie_undo_merge (a : Bool) :
    ∃ M : Movie (bandTurnback a).frame (bandFlat a).frame, M.length = 4 ∧ eulerChar M = -1 := by
  cases a
  · exact ⟨(((single (bandToCircle false)).snoc (circleToRing true)).snoc (splitStep true)).snoc
      (ringToBand true), rfl, rfl⟩
  · exact ⟨(((single (bandToCircle true)).snoc (circleToRing false)).snoc (splitStep false)).snoc
      (ringToBand false), rfl, rfl⟩

/-- Every step of a movie changes the number of crossings by at most two, so a movie with `n`
steps adds at most `2 * n` crossings. -/
theorem movie_numCrossings {X Y : OrientedTangleDiagram []} (M : Movie X Y) :
    Y.numCrossings ≤ X.numCrossings + 2 * M.length := by
  induction M with
  | nil => exact Nat.le_refl _
  | cons M σ ih =>
    have h6 := (movieStep_numCrossings σ).1
    rw [Quiver.Path.length_cons]
    omega

/-- A movie from a diagram without crossings to a diagram with four crossings has at least two
steps. -/
theorem two_le_length_movie {X Y : OrientedTangleDiagram []} (M : Movie X Y)
    (h0 : X.numCrossings = 0) (h4 : Y.numCrossings = 4) : 2 ≤ M.length := by
  have h := movie_numCrossings M
  omega

/-- Two copies, side by side, of the two closed curves that cross twice have four crossings,
whatever the numbering: a movie from the empty diagram to them has at least two steps. -/
theorem two_le_length_movie_twoHopf
    (N : Numbering twoIslands (withActive (hopfLink true) fun _ : Fin 1 => hopfLink true))
    (M : Movie islandEmpty.frame N.frame) : N.frame.numCrossings = 4 ∧ 2 ≤ M.length :=
  ⟨(numCrossings_withActive twoIslands (hopfLink true) (fun _ => hopfLink true) N.region N.seam
      N.isRegionGluing).trans (by decide),
    two_le_length_movie M (by decide +kernel)
      ((numCrossings_withActive twoIslands (hopfLink true) (fun _ => hopfLink true) N.region
        N.seam N.isRegionGluing).trans (by decide))⟩

/-! ### The second move with the other strand on top -/

/-- The two strands of `TangleDiagram.bigon`, the first joining the ends `0` and `3` and the
second the ends `1` and `2`, with the second strand on top at both crossings; the regions are
those of `TangleDiagram.bigon`. -/
def mirrorBigonCode : TangleDiagram 4 :=
  TangleDiagram.ofTable 4 2 ![4, 5, 10, 11, 0, 1, 9, 8, 7, 6, 2, 3] ![true, false] 5
    ![0, 1, 2, 3, 3, 0, 1, 4, 3, 4, 1, 2] 3

/-- The diagram of the second move with the second strand on top at both crossings, directed as
`bigon true true`: the first strand runs from the end `0` to the end `3`, the second from the
end `1` to the end `2`. -/
def mirrorBigon : OrientedTangleDiagram [true, true, false, false] where
  toTangleDiagram := mirrorBigonCode
  start := (bigon true true).start
  start_pair := (bigon true true).start_pair
  start_opp := (bigon true true).start_opp
  start_outer := (bigon true true).start_outer
  left := Fin.elim0
  left_mem := fun l => l.elim0

/-- The over strands of a tangle diagram with four ends, crossing by crossing. -/
def overList (T : TangleDiagram 4) : List Bool := List.ofFn T.oddOver

/-- A local step whose first diagram has two crossings starts at the diagram of the second
move, in which the first strand is on top. -/
theorem localStep_two {s : List Bool} {L L' : OrientedTangleDiagram s} (σ : LocalStep L L')
    (h2 : L.numCrossings = 2) : HEq L.toTangleDiagram TangleDiagram.bigon := by
  cases σ with
  | r1 b a => exact absurd h2 (by decide : ¬ (1 : ℕ) = 2)
  | r1Inv b a => exact absurd h2 (by decide : ¬ (0 : ℕ) = 2)
  | r2 a c => exact HEq.rfl
  | r2Inv a c => exact absurd h2 (by decide : ¬ (0 : ℕ) = 2)
  | r3 h a b c => exact absurd h2 (by decide : ¬ (3 : ℕ) = 2)
  | r3Inv h a b c => exact absurd h2 (by decide : ¬ (3 : ℕ) = 2)
  | birth b => exact absurd h2 (by decide : ¬ (0 : ℕ) = 2)
  | death b => exact absurd h2 (by decide : ¬ (0 : ℕ) = 2)
  | saddle a => exact absurd h2 (by decide : ¬ (0 : ℕ) = 2)

/-- In the small disk itself the second move is recorded in one position only, with the first
strand on top: no local step starts at the diagram whose second strand passes over the first and
back. -/
theorem isEmpty_localStep_mirrorBigon (L : OrientedTangleDiagram [true, true, false, false]) :
    IsEmpty (LocalStep mirrorBigon L) :=
  ⟨fun σ => absurd (congrArg overList (eq_of_heq (localStep_two σ rfl))) (by decide)⟩

/-- The planar arc diagram with one hole carrying four marked points and two arcs, one from the
point `0` to the point `3` and one from the point `1` to the point `2`, for a hole whose first
two points are both incoming or both outgoing; its regions are those of `band`. -/
def belt (a : Bool) : OrientedPlanarArcCode (Fin (0 + 1)) (alone [a, a, !a, !a]) [] :=
  .mk (.mk { pair := aroundPair (s₀ := [a, a, !a, !a]) ![3, 2, 1, 0]
             pair_pair := by cases a <;> decide
             pair_ne := by cases a <;> decide
             loops := 0 } 3 (aroundRegion (s₀ := [a, a, !a, !a]) ![1, 2, 0, 2])
    (fun c => c.elim 2 fun _ => 1) Fin.elim0) Fin.elim0 fun l => l.elim0

/-- The diagram of the second move with the second strand on top, closed up by the arcs of the
belt: the region `0` is the outside, and the region `3` lies between the two crossings. -/
def beltMirror : Numbering (belt true) (solo mirrorBigon) :=
  .mk 4 (soloRegion (belt true) mirrorBigon ![1, 2, 0] ![0, 1, 0, 2, 3])
    (numberingOfList [] List.nodup_nil (by decide +kernel))
    (by unfold OrientedPlanarArcCode.IsRegionGluing; decide +kernel)

/-- The diagram of the second move, with the first strand on top, closed up by the arcs of the
belt: the region `0` is the outside, and the region `3` lies between the two crossings. -/
def beltBigon : Numbering (belt false) (solo (bigon false false)) :=
  .mk 4 (soloRegion (belt false) (bigon false false) ![1, 2, 0] ![0, 1, 0, 2, 3])
    (numberingOfList [] List.nodup_nil (by decide +kernel))
    (by unfold OrientedPlanarArcCode.IsRegionGluing; decide +kernel)

/-- The two parallel strands closed up by the arcs of the belt, which gives two circles: the
region `0` is the outside of both, and the regions `1` and `2` are their insides. -/
def beltParallel (a : Bool) : Numbering (belt a) (solo (parallel a a)) :=
  .mk 3 (soloRegion (belt a) (parallel a a) ![2, 1, 0] ![0, 2, 1])
    (numberingOfList [seamAt (belt a) (parallel a a) 0 (by cases a <;> decide +kernel),
        seamAt (belt a) (parallel a a) 1 (by cases a <;> decide +kernel)]
      (by cases a <;> decide +kernel) (by cases a <;> decide +kernel))
    (by unfold OrientedPlanarArcCode.IsRegionGluing; cases a <;> decide +kernel)

/-- The numbers of crossings and of closed curves without crossings of the diagrams closed up
around the belt: two crossings for the diagrams of the second move, and two circles for the
parallel strands. -/
theorem count_onBelt :
    counts (belt true) (solo mirrorBigon) = (2, 0) ∧
    counts (belt false) (solo (bigon false false)) = (2, 0) ∧
    counts (belt false) (solo (parallel false false)) = (0, 2) ∧
    counts (belt true) (solo (parallel true true)) = (0, 2) := by
  decide +kernel

/-- A half turn of the small disk, as a relabelling: the closed diagram of the second move with
the second strand on top is the diagram of the second move with the first strand on top, placed
in a hole whose base point is moved by two ends.  The two crossings are exchanged, the numbering
of their darts is rotated by a half turn, and the two regions inside the closed curves are
exchanged. -/
def turnStep : MovieStep beltMirror.frame beltBigon.frame :=
  .relabel (viaPerm 2 (by decide +kernel) (by decide +kernel) (Equiv.swap 0 1)) (fun _ => 2)
    (viaPerm 0 (by decide +kernel) (by decide +kernel) 1)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel,
      viaPerm 4 rfl rfl (Equiv.swap 1 2), by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩

/-- The second Reidemeister move in the hole whose base point is moved by two ends: the two
strands, of which the first passes over the second and back, are separated. -/
def separateStep : MovieStep beltBigon.frame (beltParallel false).frame :=
  actStep (belt false) (.r2 false false) noPieces beltBigon (beltParallel false)

/-- A half turn of the small disk in which two parallel strands lie, as a relabelling: the two
circles, and the two regions inside them, are exchanged. -/
def turnParallelStep : MovieStep (beltParallel false).frame (beltParallel true).frame :=
  relabelCrossingless (by decide +kernel) (by decide +kernel)
    (viaPerm 2 (by decide +kernel) (by decide +kernel) (Equiv.swap 0 1))
    (viaPerm 3 rfl rfl (Equiv.swap 1 2))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The second Reidemeister move with the other strand on top, as a movie: the record of the
closed diagram is relabelled by a half turn of the small disk, the two strands are separated by
the second move in its local form, and the record of the result is relabelled by a half turn
back. -/
def mirrorSeparate : Movie beltMirror.frame (beltParallel true).frame :=
  ((single turnStep).snoc separateStep).snoc turnParallelStep

/-- The second Reidemeister move with the other strand on top is performed by a movie: the local
move takes place in a small disk turned by a half turn.  The movie has three steps, of which
two are relabellings, and the surface it sweeps out has Euler characteristic zero: it is a pair
of annuli. -/
theorem nonempty_movie_mirrorBigon :
    Nonempty (Movie beltMirror.frame (beltParallel true).frame) ∧
    mirrorSeparate.length = 3 ∧ eulerChar mirrorSeparate = 0 :=
  ⟨⟨mirrorSeparate⟩, rfl, rfl⟩

/-! ### The curl on the other side of its strand -/

/-- A strand with a curl on the other side than in `TangleDiagram.kink`: the strand enters at
the end `0`, runs through the crossing from the dart `0` to the dart `2`, comes back to it at
the dart `3` and leaves at the dart `1` towards the end `1`.  The regions `0` and `1` are those
of `TangleDiagram.strand`, the curl lies in the region `1`, on the side of the base point, and
the region `2` is its inside. -/
def kinkOtherCode (b : Bool) : TangleDiagram 2 :=
  TangleDiagram.ofTable 2 1 ![2, 3, 0, 1, 5, 4] (fun _ => b) 3 ![0, 1, 1, 0, 1, 2] 1

/-- The strand with a curl on the other side, directed from the end `0` to the end `1` if `a`
is true and from the end `1` to the end `0` otherwise. -/
def kinkOther (b a : Bool) : OrientedTangleDiagram [a, !a] where
  toTangleDiagram := kinkOtherCode b
  start := OrientedTangleDiagram.tableStart 2 1 ![a, !a, !a, a, a, !a]
  start_pair := by decide +revert
  start_opp := by decide +revert
  start_outer := by decide +revert
  left := Fin.elim0
  left_mem := fun l => l.elim0

/-- The number of marked points of a tangle diagram, ends and darts of crossings, at which the
region of the base point of the disk lies. -/
def basePoints {k : ℕ} (T : TangleDiagram k) : ℕ :=
  Fintype.card {x : ArcEnd (Fin T.numCrossings) (fun _ => 4) k // T.region x = T.base none}

/-- The two curls differ in the side of the strand on which they lie: the region of the base
point lies at one dart of the crossing of `TangleDiagram.kink` and at two darts of the crossing
of the curl on the other side, besides the end `1`. -/
theorem basePoints_kink (b : Bool) :
    basePoints (TangleDiagram.kink b) = 2 ∧ basePoints (kinkOtherCode b) = 3 := by
  cases b <;> decide +kernel

/-- A local step whose first diagram has one crossing starts at the curl of
`TangleDiagram.kink`. -/
theorem localStep_one {s : List Bool} {L L' : OrientedTangleDiagram s} (σ : LocalStep L L')
    (h1 : L.numCrossings = 1) : ∃ b, HEq L.toTangleDiagram (TangleDiagram.kink b) := by
  cases σ with
  | r1 b a => exact ⟨b, HEq.rfl⟩
  | r1Inv b a => exact absurd h1 (by decide : ¬ (0 : ℕ) = 1)
  | r2 a c => exact absurd h1 (by decide : ¬ (2 : ℕ) = 1)
  | r2Inv a c => exact absurd h1 (by decide : ¬ (0 : ℕ) = 1)
  | r3 h a b c => exact absurd h1 (by decide : ¬ (3 : ℕ) = 1)
  | r3Inv h a b c => exact absurd h1 (by decide : ¬ (3 : ℕ) = 1)
  | birth b => exact absurd h1 (by decide : ¬ (0 : ℕ) = 1)
  | death b => exact absurd h1 (by decide : ¬ (0 : ℕ) = 1)
  | saddle a => exact absurd h1 (by decide : ¬ (0 : ℕ) = 1)

/-- In the small disk itself the first move is recorded in one position only, with the curl on
the side away from the base point: no local step starts at the curl on the other side of its
strand. -/
theorem isEmpty_localStep_kinkOther (b a : Bool) (L : OrientedTangleDiagram [a, !a]) :
    IsEmpty (LocalStep (kinkOther b a) L) :=
  ⟨fun σ => by
    obtain ⟨b', h⟩ := localStep_one σ rfl
    exact absurd (congrArg basePoints (eq_of_heq h))
      (by rw [(basePoints_kink b').1]; exact ne_of_eq_of_ne (basePoints_kink b).2 (by decide))⟩

/-- The planar arc diagram with one hole carrying two marked points, which are joined by an arc
that passes on the other side of the hole than the arc of `loop`: the region `0` lies between
the arc and the hole, along the piece of the boundary of the hole from its point `1` to its
point `0`, where the base point of the hole is, and the region `1` borders the other piece of
that boundary and the outer circle. -/
def loopOther (a : Bool) : OrientedPlanarArcCode (Fin (0 + 1)) (alone [a, !a]) [] :=
  .mk (.mk { pair := aroundPair (s₀ := [a, !a]) ![1, 0]
             pair_pair := by cases a <;> decide
             pair_ne := by cases a <;> decide
             loops := 0 } 2 (aroundRegion (s₀ := [a, !a]) ![0, 1])
    (fun c => c.elim 1 fun _ => 0) Fin.elim0) Fin.elim0 fun l => l.elim0

/-- The curl on the other side of its strand, closed up by the arc of `loop a`: the region `0`
is the inside of the closed curve, the region `1` its outside, in which the curl lies, and the
region `2` the inside of the curl. -/
def loopKinkOther (b a : Bool) : Numbering (loop a) (solo (kinkOther b a)) :=
  .mk 3 (soloRegion (loop a) (kinkOther b a) ![0, 1] id)
    (numberingOfList [] List.nodup_nil (by cases a <;> cases b <;> decide +kernel))
    (by
      unfold OrientedPlanarArcCode.IsRegionGluing; cases a <;> cases b <;> decide +kernel)

/-- The curl of `kink b a`, closed up by the arc of `loopOther a`: the regions are numbered as
those of `loopKinkOther`, and the curl lies outside the closed curve. -/
def loopOtherKink (b a : Bool) : Numbering (loopOther a) (solo (kink b a)) :=
  .mk 3 (soloRegion (loopOther a) (kink b a) ![0, 1] ![1, 0, 2])
    (numberingOfList [] List.nodup_nil (by cases a <;> cases b <;> decide +kernel))
    (by
      unfold OrientedPlanarArcCode.IsRegionGluing; cases a <;> cases b <;> decide +kernel)

/-- The strand closed up by the arc of `loopOther a`, which gives a circle: the region `0` is
the inside of the circle and the region `1` its outside. -/
def loopOtherStrand (a : Bool) : Numbering (loopOther a) (solo (strand a)) :=
  .mk 2 (soloRegion (loopOther a) (strand a) ![0, 1] ![1, 0])
    (numberingOfList [seamAt (loopOther a) (strand a) 0 (by cases a <;> decide +kernel)]
      (List.nodup_singleton _) (by cases a <;> decide +kernel))
    (by unfold OrientedPlanarArcCode.IsRegionGluing; cases a <;> decide +kernel)

/-- The closed curls are single curves through one crossing, and the strand closed up by the
arc of `loopOther a` is a circle, which runs counterclockwise, with its inside on its left, iff
`a`.  The region of the base point of the disk lies at one dart of the crossing when the curl
lies inside the closed curve, as in `loopKink`, and at two darts when it lies outside. -/
theorem count_kinkOther (b a : Bool) :
    counts (loop a) (solo (kinkOther b a)) = (1, 0) ∧
    counts (loopOther a) (solo (kink b a)) = (1, 0) ∧
    counts (loopOther a) (solo (strand a)) = (0, 1) ∧
    loopData (loopOtherStrand a).frame = (2, 1, [(s(0, 1), if a then 0 else 1)]) ∧
    basePoints (loopKink b a).frame.toTangleDiagram = 1 ∧
    basePoints (loopKinkOther b a).frame.toTangleDiagram = 2 ∧
    basePoints (loopOtherKink b a).frame.toTangleDiagram = 2 := by
  cases a <;> cases b <;> decide +kernel

/-- A relabelling keeps the number of marked points at which the region of the base point of
the disk lies. -/
theorem basePoints_eq_of_isRelabelling {s : List Bool} {X Y : OrientedTangleDiagram s}
    {e : Fin X.numCrossings ≃ Fin Y.numCrossings} {r : Fin X.numCrossings → Fin 4}
    {π : Fin X.arcs.loops ≃ Fin Y.arcs.loops} (h : X.IsRelabelling Y e r π) :
    basePoints X.toTangleDiagram = basePoints Y.toTangleDiagram := by
  obtain ⟨-, -, -, eR, hregion, hbase, -, -⟩ := h
  refine Fintype.card_congr ((TangleDiagram.relabelEquiv e r).subtypeEquiv fun x => ?_)
  rw [show TangleDiagram.relabelEquiv e r x = TangleDiagram.relabel e r x from rfl, hregion,
    hbase]
  exact eR.injective.eq_iff.symm

/-- The closed curl with the curl inside the closed curve and the closed curl with the curl
outside are two diagrams: no relabelling step leads from one to the other. -/
theorem not_relabel_kinkOther (b b' a a' : Bool)
    (σ : MovieStep (loopKink b a).frame (loopKinkOther b' a').frame) :
    ¬ ∃ e r π h, σ = MovieStep.relabel e r π h := by
  rintro ⟨e, r, π, h, -⟩
  exact absurd (basePoints_eq_of_isRelabelling h)
    (by rw [(count_kinkOther b a).2.2.2.2.1, (count_kinkOther b' a').2.2.2.2.2.1]; decide)

/-- A half turn of the small disk, as a relabelling: the closed diagram of the curl on the other
side of its strand is the curl of `kink`, with the other passage named by its bit and the strand
directed from its other end, placed in a hole whose base point is moved by one end.  The
numbering of the darts of the crossing is rotated by three quarters of a turn. -/
def turnCurlStep (b a : Bool) :
    MovieStep (loopKinkOther b a).frame (loopOtherKink (!b) (!a)).frame :=
  .relabel (viaPerm 1 (by cases a <;> cases b <;> decide +kernel)
      (by cases a <;> cases b <;> decide +kernel) 1) (fun _ => 3)
    (viaPerm 0 (by cases a <;> cases b <;> decide +kernel)
      (by cases a <;> cases b <;> decide +kernel) 1)
    ⟨by cases a <;> cases b <;> decide +kernel, by cases a <;> cases b <;> decide +kernel,
      by cases a <;> cases b <;> decide +kernel, viaPerm 3 rfl rfl 1,
      by cases a <;> cases b <;> decide +kernel, by cases a <;> cases b <;> decide +kernel,
      by cases a <;> cases b <;> decide +kernel, by cases a <;> cases b <;> decide +kernel⟩

/-- The first Reidemeister move in the hole whose base point is moved by one end: the curl,
which lies outside the closed curve, is removed, and a circle is left. -/
def uncurlOtherStep (b a : Bool) :
    MovieStep (loopOtherKink b a).frame (loopOtherStrand a).frame :=
  actStep (loopOther a) (.r1 b a) noPieces (loopOtherKink b a) (loopOtherStrand a)

/-- A half turn of the small disk in which a strand lies, as a relabelling: the strand closed up
by the arc of `loopOther` is the strand directed from its other end, closed up by the arc of
`loop`. -/
def turnStrandStep (a : Bool) : MovieStep (loopOtherStrand (!a)).frame (loopStrand a).frame :=
  relabelCrossingless (by cases a <;> decide +kernel) (by cases a <;> decide +kernel)
    (viaPerm 1 (by cases a <;> decide +kernel) (by cases a <;> decide +kernel) 1)
    (viaPerm 2 rfl rfl 1)
    (by cases a <;> decide +kernel) (by cases a <;> decide +kernel)
    (by cases a <;> decide +kernel)

/-- The first Reidemeister move on the curl on the other side of its strand, as a movie: the
record of the closed diagram is relabelled by a half turn of the small disk, the curl is removed
by the first move in its local form, and the record of the result is relabelled by a half turn
back. -/
def uncurlOther (b a : Bool) : Movie (loopKinkOther b a).frame (loopStrand a).frame :=
  ((single (turnCurlStep b a)).snoc (uncurlOtherStep (!b) (!a))).snoc (turnStrandStep a)

/-- The first Reidemeister move on the curl on the other side of its strand is performed by a
movie: the local move takes place in a small disk turned by a half turn.  The movie leads to the
closed strand, as the first move on the curl of `kink` does; it has three steps, of which two
are relabellings, and the surface it sweeps out has Euler characteristic zero: it is an
annulus. -/
theorem nonempty_movie_kinkOther (b a : Bool) :
    Nonempty (Movie (loopKinkOther b a).frame (loopStrand a).frame) ∧
    (uncurlOther b a).length = 3 ∧ eulerChar (uncurlOther b a) = 0 :=
  ⟨⟨uncurlOther b a⟩, rfl, rfl⟩

/-! ### The third move -/

/-- The passages of the strand that enters a tangle diagram at the end number `q`: the crossings
that it runs through, in order, each with the bit telling whether the strand passes over there.
A strand that arrives at a crossing by the dart `d` leaves it by the opposite dart `d + 2`, and
passes over exactly when `d` is odd and the strand through the darts `1` and `3` is over, or `d`
is even and it is not. -/
def passages {k : ℕ} (T : TangleDiagram k) (q : ℕ) : List (ℕ × Bool) :=
  if h : q < k then go (2 * T.numCrossings) (T.arcs.pair (Sum.inl ⟨q, h⟩)) else []
where
  /-- The passages from a marked point on, at most `n` of them. -/
  go : ℕ → ArcEnd (Fin T.numCrossings) (fun _ => 4) k → List (ℕ × Bool)
    | 0, _ => []
    | _ + 1, Sum.inl _ => []
    | n + 1, Sum.inr ⟨c, d⟩ =>
      ((c : ℕ), decide (d = 1 ∨ d = 3) == T.oddOver c) :: go n (T.arcs.pair (Sum.inr ⟨c, d + 2⟩))

/-- The passages of the strands that enter a tangle diagram at the ends `0`, `1` and `2`. -/
def strands {k : ℕ} (T : TangleDiagram k) : List (List (ℕ × Bool)) :=
  (List.range 3).map (passages T)

/-- The two diagrams of the third move.  Before it the strand from the end `0` runs through the
crossing `1` and then the crossing `0`, the strand from the end `1` through the crossings `2`
and `0`, the strand from the end `2` through the crossings `2` and `1`: the strands `0` and `1`
meet at the crossing `0`, the strands `0` and `2` at the crossing `1`, the strands `1` and `2`
at the crossing `2`, and the strands lie at three different heights `p 0`, `p 1`, `p 2`, the
higher one passing over.  After it every strand runs through its two crossings in the opposite
order, passing over at the same ones. -/
theorem strands_triangle (p : Equiv.Perm (Fin 3)) :
    strands (TangleDiagram.triangle p) = [[(1, decide (p 2 < p 0)), (0, decide (p 1 < p 0))],
      [(2, decide (p 2 < p 1)), (0, decide (p 0 < p 1))],
      [(2, decide (p 1 < p 2)), (1, decide (p 0 < p 2))]] ∧
    strands (TangleDiagram.triangle' p) =
      (strands (TangleDiagram.triangle p)).map List.reverse := by
  revert p
  decide

/-- A local step whose first diagram has three crossings is the third move, in one of its two
directions: three strands cross the disk at three different heights `p 0`, `p 1`, `p 2`, the
higher one passing over, and the step reverses the order in which every strand meets the other
two, keeping the strand that passes over at each crossing.  In one of the two diagrams the strand
from the end `0` runs through the crossing `1`, where it meets the strand from the end `2`, and
then through the crossing `0`, where it meets the strand from the end `1`; the strand from the
end `1` runs through the crossings `2` and `0`, and the strand from the end `2` through the
crossings `2` and `1`. -/
theorem localStep_three {s : List Bool} {L L' : OrientedTangleDiagram s} (σ : LocalStep L L')
    (h3 : L.numCrossings = 3) :
    strands L'.toTangleDiagram = (strands L.toTangleDiagram).map List.reverse ∧
    ∃ p : Equiv.Perm (Fin 3), [[(1, decide (p 2 < p 0)), (0, decide (p 1 < p 0))],
      [(2, decide (p 2 < p 1)), (0, decide (p 0 < p 1))],
      [(2, decide (p 1 < p 2)), (1, decide (p 0 < p 2))]] ∈
        [strands L.toTangleDiagram, strands L'.toTangleDiagram] := by
  cases σ with
  | r1 b a => exact absurd h3 (by decide : ¬ (1 : ℕ) = 3)
  | r1Inv b a => exact absurd h3 (by decide : ¬ (0 : ℕ) = 3)
  | r2 a c => exact absurd h3 (by decide : ¬ (2 : ℕ) = 3)
  | r2Inv a c => exact absurd h3 (by decide : ¬ (0 : ℕ) = 3)
  | r3 p a b c =>
    exact ⟨(strands_triangle p).2, p, List.mem_cons.2 (Or.inl (strands_triangle p).1.symm)⟩
  | r3Inv p a b c =>
    refine ⟨?_, p, List.mem_cons_of_mem _ (List.mem_cons.2 (Or.inl (strands_triangle p).1.symm))⟩
    change strands (TangleDiagram.triangle p) =
      (strands (TangleDiagram.triangle' p)).map List.reverse
    rw [(strands_triangle p).2, List.map_map]
    simp
  | birth b => exact absurd h3 (by decide : ¬ (0 : ℕ) = 3)
  | death b => exact absurd h3 (by decide : ¬ (0 : ℕ) = 3)
  | saddle a => exact absurd h3 (by decide : ¬ (0 : ℕ) = 3)

/-! ### The first and second moves, strand by strand -/

/-- The pictures of the first two moves, strand by strand.  In the curl the strand from the end
`0` passes through its one crossing twice, once over and once under, first under exactly when
`b` is true, and the crossing is negative exactly when `b` is true, whichever way the strand is
directed.  In the picture of the second move the strand from the end `0` passes over the strand
from the end `1` at both crossings, and for all directions of the two strands one of the two
crossings is positive and the other negative. -/
theorem passages_kink_bigon (a b c : Bool) :
    passages (TangleDiagram.kink b) 0 = [(0, !b), (0, b)] ∧
    ((kink b a).numNegative, (kink b a).numPositive) = (if b then (1, 0) else (0, 1)) ∧
    passages TangleDiagram.bigon 0 = [(0, true), (1, true)] ∧
    passages TangleDiagram.bigon 1 = [(0, false), (1, false)] ∧
    (bigon a c).numNegative = 1 ∧ (bigon a c).numPositive = 1 := by
  revert a b c
  decide

/-- The first diagrams of the local steps that remove crossings, strand by strand.  A local step
whose first diagram has one crossing starts at a curl: the strand from the end `0` passes
through the crossing twice, once over and once under, and the crossing is negative exactly when
the strand passes under first.  A local step whose first diagram has two crossings starts at the
picture of the second move: the strand from the end `0` passes over the strand from the end `1`
at both crossings, of which one is positive and one negative. -/
theorem localStep_passages {s : List Bool} {L L' : OrientedTangleDiagram s}
    (σ : LocalStep L L') :
    (L.numCrossings = 1 → ∃ b : Bool, passages L.toTangleDiagram 0 = [(0, !b), (0, b)] ∧
      (L.numNegative, L.numPositive) = if b then (1, 0) else (0, 1)) ∧
    (L.numCrossings = 2 → passages L.toTangleDiagram 0 = [(0, true), (1, true)] ∧
      passages L.toTangleDiagram 1 = [(0, false), (1, false)] ∧
      L.numNegative = 1 ∧ L.numPositive = 1) := by
  cases σ with
  | r1 b a =>
    exact ⟨fun _ => ⟨b, (passages_kink_bigon a b a).1, (passages_kink_bigon a b a).2.1⟩,
      fun h => absurd h (by decide : ¬ (1 : ℕ) = 2)⟩
  | r1Inv b a =>
    exact ⟨fun h => absurd h (by decide : ¬ (0 : ℕ) = 1),
      fun h => absurd h (by decide : ¬ (0 : ℕ) = 2)⟩
  | r2 a c =>
    exact ⟨fun h => absurd h (by decide : ¬ (2 : ℕ) = 1),
      fun _ => (passages_kink_bigon a a c).2.2⟩
  | r2Inv a c =>
    exact ⟨fun h => absurd h (by decide : ¬ (0 : ℕ) = 1),
      fun h => absurd h (by decide : ¬ (0 : ℕ) = 2)⟩
  | r3 h a b c =>
    exact ⟨fun h => absurd h (by decide : ¬ (3 : ℕ) = 1),
      fun h => absurd h (by decide : ¬ (3 : ℕ) = 2)⟩
  | r3Inv h a b c =>
    exact ⟨fun h => absurd h (by decide : ¬ (3 : ℕ) = 1),
      fun h => absurd h (by decide : ¬ (3 : ℕ) = 2)⟩
  | birth b =>
    exact ⟨fun h => absurd h (by decide : ¬ (0 : ℕ) = 1),
      fun h => absurd h (by decide : ¬ (0 : ℕ) = 2)⟩
  | death b =>
    exact ⟨fun h => absurd h (by decide : ¬ (0 : ℕ) = 1),
      fun h => absurd h (by decide : ¬ (0 : ℕ) = 2)⟩
  | saddle a =>
    exact ⟨fun h => absurd h (by decide : ¬ (0 : ℕ) = 1),
      fun h => absurd h (by decide : ¬ (0 : ℕ) = 2)⟩

/-- The number of positive crossings minus the number of negative crossings of an oriented
tangle diagram. -/
def writhe {s : List Bool} (L : OrientedTangleDiagram s) : ℤ :=
  (L.numPositive : ℤ) - L.numNegative

/-- What the elementary string interactions do to the writhe: the first move changes it by one,
and every other local step keeps it.  In particular the two crossings that the second move
removes have opposite signs, as they must when the same strand is on top at both. -/
theorem localStep_writhe {s : List Bool} {L L' : OrientedTangleDiagram s} (σ : LocalStep L L') :
    (L.numCrossings + L'.numCrossings = 1 → writhe L - writhe L' ∈ ({1, -1} : Set ℤ)) ∧
    (L.numCrossings + L'.numCrossings ≠ 1 → writhe L = writhe L') := by
  have zero : ∀ {s : List Bool} (L : OrientedTangleDiagram s), L.numCrossings = 0 →
      writhe L = 0 := fun L h0 => by
    have h1 : L.numNegative = 0 :=
      Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun c => (Fin.cast h0 c).elim0)
    have h2 : L.numPositive = 0 :=
      Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun c => (Fin.cast h0 c).elim0)
    simp [writhe, h1, h2]
  have hk : ∀ b a : Bool, writhe (kink b a) = if b then -1 else 1 := by
    unfold writhe; decide
  have hb : ∀ a c : Bool, writhe (bigon a c) = 0 := by
    unfold writhe; decide
  have ht : ∀ (h : Equiv.Perm (Fin 3)) (a b c : Bool),
      writhe (triangle h a b c) = writhe (triangle' h a b c) := by
    unfold writhe; decide
  cases σ with
  | r1 b a =>
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    rw [hk, zero _ rfl]; cases b <;> simp
  | r1Inv b a =>
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    rw [hk, zero _ rfl]; cases b <;> simp
  | r2 a c =>
    exact ⟨fun h => absurd h (by decide : ¬ (2 + 0 : ℕ) = 1), fun _ => by rw [hb, zero _ rfl]⟩
  | r2Inv a c =>
    exact ⟨fun h => absurd h (by decide : ¬ (0 + 2 : ℕ) = 1), fun _ => by rw [hb, zero _ rfl]⟩
  | r3 h a b c => exact ⟨fun h => absurd h (by decide : ¬ (3 + 3 : ℕ) = 1), fun _ => ht h a b c⟩
  | r3Inv h a b c =>
    exact ⟨fun h => absurd h (by decide : ¬ (3 + 3 : ℕ) = 1), fun _ => (ht h a b c).symm⟩
  | birth b =>
    exact ⟨fun h => absurd h (by decide : ¬ (0 + 0 : ℕ) = 1),
      fun _ => by rw [zero _ rfl, zero _ rfl]⟩
  | death b =>
    exact ⟨fun h => absurd h (by decide : ¬ (0 + 0 : ℕ) = 1),
      fun _ => by rw [zero _ rfl, zero _ rfl]⟩
  | saddle a =>
    exact ⟨fun h => absurd h (by decide : ¬ (0 + 0 : ℕ) = 1),
      fun _ => by rw [zero _ rfl, zero _ rfl]⟩

/-! ### Interactions, Reidemeister moves and oriented tangles -/

/-- An elementary string interaction with a crossing in one of its two pictures is a Reidemeister
move of oriented tangle diagrams, forwards or backwards. -/
theorem rMove_of_localStep {s : List Bool} {L L' : OrientedTangleDiagram s} (σ : LocalStep L L')
    (h : L.numCrossings ≠ 0 ∨ L'.numCrossings ≠ 0) : OrientedTangleDiagram.RMove L L' := by
  cases σ with
  | r1 b a => exact .r1 b a
  | r1Inv b a => exact .symm (.r1 b a)
  | r2 a c => exact .r2 a c
  | r2Inv a c => exact .symm (.r2 a c)
  | r3 p a b c => exact .r3 p a b c
  | r3Inv p a b c => exact .symm (.r3 p a b c)
  | birth b => rcases h with h | h <;> exact absurd rfl h
  | death b => rcases h with h | h <;> exact absurd rfl h
  | saddle a => rcases h with h | h <;> exact absurd rfl h

/-- An elementary string interaction without crossings is not a Reidemeister move, and its two
pictures are diagrams of different oriented tangles: a birth and a death change the number of
closed strands, and a saddle changes the ends that the strands join. -/
theorem mk_ne_of_localStep {s : List Bool} {L L' : OrientedTangleDiagram s} (σ : LocalStep L L')
    (h : L.numCrossings = 0 ∧ L'.numCrossings = 0) :
    ¬ OrientedTangleDiagram.RMove L L' ∧ OrientedTangle.mk L ≠ OrientedTangle.mk L' := by
  suffices h' : OrientedTangle.mk L ≠ OrientedTangle.mk L' from
    ⟨fun hm => h' (Quot.sound (Or.inr hm)), h'⟩
  cases σ with
  | r1 b a => exact absurd h.1 (Nat.succ_ne_zero 0)
  | r1Inv b a => exact absurd h.2 (Nat.succ_ne_zero 0)
  | r2 a c => exact absurd h.1 (Nat.succ_ne_zero 1)
  | r2Inv a c => exact absurd h.2 (Nat.succ_ne_zero 1)
  | r3 p a b c => exact absurd h.1 (Nat.succ_ne_zero 2)
  | r3Inv p a b c => exact absurd h.2 (Nat.succ_ne_zero 2)
  | birth b =>
    exact fun h' => absurd (congrArg OrientedTangle.numClosed h') (by decide : ¬ (0 : ℕ) = 1)
  | death b =>
    exact fun h' => absurd (congrArg OrientedTangle.numClosed h') (by decide : ¬ (1 : ℕ) = 0)
  | saddle a =>
    exact fun h' => absurd (congrFun (congrArg OrientedTangle.strandPair h') 0)
      (by decide : ¬ (3 : Fin 4) = 1)

/-- A step of a movie in which an interaction with a crossing takes place is a Reidemeister move
performed inside the diagram, whatever the numberings of the two records. -/
theorem rMove_of_act {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
    {L L' : OrientedTangleDiagram s₀} (σ : LocalStep L L')
    (h : L.numCrossings ≠ 0 ∨ L'.numCrossings ≠ 0) (T : ∀ j, OrientedTangleDiagram (ss j))
    {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
    (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
    (hJ : D.IsRegionGluing (withActive L T) J)
    {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
    (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
    (hJ' : D.IsRegionGluing (withActive L' T) J') :
    OrientedTangleDiagram.RMove (D.composite (withActive L T) J ν hJ)
      (D.composite (withActive L' T) J' ν' hJ') :=
  OrientedTangleDiagram.RMove.act D (withActive L T) (withActive L' T) 0 J ν hJ J' ν' hJ'
    (rMove_of_localStep σ h) fun j hj => by
      induction j using Fin.cases with
      | zero => exact absurd rfl hj
      | succ j => rfl

/-- A step of a movie that adds nothing to the Euler characteristic of the surface, that is a
relabelling or an interaction with a crossing, does not change the oriented link: its two
records are diagrams of one oriented tangle. -/
theorem mk_eq_of_movieStep {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y)
    (h : eulerStep σ = 0) : OrientedTangle.mk X = OrientedTangle.mk Y := by
  cases σ with
  | act D σ T J ν hJ J' ν' hJ' =>
    refine Quot.sound (Or.inr (rMove_of_act D σ ?_ T J ν hJ J' ν' hJ'))
    cases σ with
    | r1 b a => exact Or.inl (Nat.succ_ne_zero 0)
    | r1Inv b a => exact Or.inr (Nat.succ_ne_zero 0)
    | r2 a c => exact Or.inl (Nat.succ_ne_zero 1)
    | r2Inv a c => exact Or.inr (Nat.succ_ne_zero 1)
    | r3 p a b c => exact Or.inl (Nat.succ_ne_zero 2)
    | r3Inv p a b c => exact Or.inr (Nat.succ_ne_zero 2)
    | birth b => exact absurd h (by decide : ¬ (1 : ℤ) = 0)
    | death b => exact absurd h (by decide : ¬ (1 : ℤ) = 0)
    | saddle a => exact absurd h (by decide : ¬ (-1 : ℤ) = 0)
  | relabel e r π h' =>
    exact Quot.sound (Or.inl ((exists_isRelabelling_iff_iso X Y).1 ⟨e, r, π, h'⟩))

/-- The steps of the movie are relabellings and interactions with a crossing: none is a birth, a
death or a saddle. -/
def IsIsotopy {X : OrientedTangleDiagram []} : ∀ {Y : OrientedTangleDiagram []}, Movie X Y → Prop
  | _, Quiver.Path.nil => True
  | _, Quiver.Path.cons M σ => IsIsotopy M ∧ eulerStep σ = 0

/-- A movie without births, deaths and saddles leads from a diagram of an oriented link to a
diagram of the same oriented link. -/
theorem mk_eq_of_isIsotopy {X Y : OrientedTangleDiagram []} (M : Movie X Y) (h : IsIsotopy M) :
    OrientedTangle.mk X = OrientedTangle.mk Y := by
  induction M with
  | nil => rfl
  | cons M σ ih => exact (ih h.1).trans (mk_eq_of_movieStep σ h.2)

/-- The movie that removes the curl of the closed curl has no birth, death or saddle, so the
closed curl and the circle are diagrams of one oriented link, the unknot; the movie of the disk
is not of this kind, and its two ends, the circle and the empty diagram, are diagrams of
different oriented links. -/
theorem isIsotopy_examples (a b : Bool) :
    IsIsotopy (uncurl b a) ∧
    OrientedTangle.mk (loopKink b a).frame = OrientedTangle.mk (islandCircle (!a)).frame ∧
    ¬ IsIsotopy (disk b) ∧
    OrientedTangle.mk (islandCircle b).frame ≠ OrientedTangle.mk islandEmpty.frame := by
  have h1 : IsIsotopy (uncurl b a) := ⟨⟨trivial, rfl⟩, rfl⟩
  have h2 : ∀ b : Bool, (OrientedTangle.mk (islandCircle b).frame).numClosed ≠
      (OrientedTangle.mk islandEmpty.frame).numClosed := by
    decide +kernel
  exact ⟨h1, mk_eq_of_isIsotopy _ h1, fun h => absurd h.2 (by decide : ¬ (1 : ℤ) = 0),
    fun h => h2 b (congrArg OrientedTangle.numClosed h)⟩

end BarNatan.MovieSanity
