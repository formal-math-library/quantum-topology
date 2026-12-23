/-
A ring that leaves another ring over it and comes back under it, as a movie.
-/
import Canon.BarNatan.Movie
import Canon.Lemmas.BarNatan.SubstAssoc

/-!
# A ring passes through a ring

A small ring lies inside a large one.  It leaves the large ring, passing over it, and comes back,
passing under it.  Each of the two passages is a second Reidemeister move that makes the two rings
cross and another one that separates them again.  A half turn between these moves, which changes the
record alone, brings the diagram into the position of the next move.

## Main definitions

* `AdditionalLemmas.Rings.apart`, `AdditionalLemmas.Rings.crossed`: the frames.
* `AdditionalLemmas.Rings.through`: the movie.
-/

open BarNatan OrientedTangleDiagram

set_option synthInstance.maxSize 1024

namespace AdditionalLemmas.Rings

/-- The strings of the only hole. -/
abbrev hole (a c : Bool) : Fin (0 + 1) → List Bool :=
  withActiveString [a, c, !c, !a] fun i : Fin 0 => i.elim0

/-- The marked points of the hole. -/
abbrev Point (a c : Bool) : Type :=
  ArcEnd (Fin (0 + 1)) (fun j => (hole a c j).length) ([] : List Bool).length

/-- One arc joins the first marked point to the last one, another joins the two others. -/
def pair (a c : Bool) : Point a c → Point a c
  | Sum.inl q => q.elim0
  | Sum.inr ⟨⟨0, _⟩, p⟩ => Sum.inr ⟨0, (![3, 2, 1, 0] : Fin 4 → Fin 4) p⟩
  | Sum.inr ⟨⟨n + 1, h⟩, _⟩ => absurd h (by omega)

/-- The regions at the marked points of the hole. -/
def side (a c : Bool) : Point a c → Fin 3
  | Sum.inl q => q.elim0
  | Sum.inr ⟨⟨0, _⟩, p⟩ => (![1, 2, 0, 2] : Fin 4 → Fin 3) p
  | Sum.inr ⟨⟨n + 1, h⟩, _⟩ => absurd h (by omega)

/-- The arcs that close up two strands to two circles; the outer region is `o`. -/
def arcs (a c : Bool) (o : Fin 3) : OrientedPlanarArcCode (Fin (0 + 1)) (hole a c) [] :=
  .mk (.mk { pair := pair a c
             pair_pair := by cases a <;> cases c <;> decide
             pair_ne := by cases a <;> cases c <;> decide
             loops := 0 } 3 (side a c) (fun x => x.elim o fun _ => 1) Fin.elim0
      (by unfold BarNatan.ArcDiagram.IsRegions; revert a c o; decide +kernel))
    Fin.elim0 (fun l => l.elim0) (by revert a c o; decide +kernel)

/-- No diagrams in further holes. -/
abbrev others : ∀ j : Fin 0, OrientedTangleDiagram ((fun i : Fin 0 => i.elim0) j) :=
  fun j => j.elim0

/-- A diagram in the only hole. -/
abbrev inside {a c : Bool} (L : OrientedTangleDiagram [a, c, !c, !a]) :
    ∀ j : Fin (0 + 1), OrientedTangleDiagram (hole a c j) :=
  withActive L others

variable (a c : Bool) (o : Fin 3)

/-- The regions of the two circles when they cross. -/
def crossedRegion : (arcs a c o).PieceRegion (inside (bigon a c)) → Fin 4
  | Sum.inl r => (![1, 2, 0] : Fin 3 → Fin 4) r
  | Sum.inr ⟨⟨0, _⟩, r⟩ => (![0, 1, 0, 2, 3] : Fin 5 → Fin 4) r
  | Sum.inr ⟨⟨n + 1, h⟩, _⟩ => absurd h (by omega)

/-- The regions of the two circles when they do not cross. -/
def apartRegion : (arcs a c o).PieceRegion (inside (parallel a c)) → Fin 3
  | Sum.inl r => (![2, 1, 0] : Fin 3 → Fin 3) r
  | Sum.inr ⟨⟨0, _⟩, r⟩ => (![0, 2, 1] : Fin 3 → Fin 3) r
  | Sum.inr ⟨⟨n + 1, h⟩, _⟩ => absurd h (by omega)

theorem card_crossed : Fintype.card ((arcs a c o).SeamLoop (inside (bigon a c))) = 0 := by
  revert a c o
  decide +kernel

theorem card_apart : Fintype.card ((arcs a c o).SeamLoop (inside (parallel a c))) = 2 := by
  revert a c o
  decide +kernel

/-- When the circles cross, there is no closed curve without crossings. -/
def crossedSeam : Fin (Fintype.card ((arcs a c o).SeamLoop (inside (bigon a c)))) ≃
    (arcs a c o).SeamLoop (inside (bigon a c)) where
  toFun i := (Fin.cast (card_crossed a c o) i).elim0
  invFun x := ((Fintype.card_eq_zero_iff.1 (card_crossed a c o)).false x).elim
  left_inv i := (Fin.cast (card_crossed a c o) i).elim0
  right_inv x := ((Fintype.card_eq_zero_iff.1 (card_crossed a c o)).false x).elim

/-- The circle through one of the first two marked points of the hole. -/
def circle (p : Fin 2) : (arcs a c o).SeamLoop (inside (parallel a c)) :=
  ClosedCurve.ofPoint _ _ (Sum.inl (Sum.inr ⟨0, (![0, 1] : Fin 2 → Fin 4) p⟩))
    (by revert a c o p; decide +kernel)

theorem circle_left : ∀ i, (if circle a c o i = circle a c o 0 then 0 else 1) = i := by
  revert a c o
  decide +kernel

theorem circle_right : ∀ x, circle a c o (if x = circle a c o 0 then 0 else 1) = x := by
  revert a c o
  decide +kernel

/-- When the circles do not cross, they are the two closed curves without crossings. -/
def apartSeam : Fin (Fintype.card ((arcs a c o).SeamLoop (inside (parallel a c)))) ≃
    (arcs a c o).SeamLoop (inside (parallel a c)) :=
  (finCongr (card_apart a c o)).trans
    ⟨circle a c o, fun x => if x = circle a c o 0 then 0 else 1, circle_left a c o,
      circle_right a c o⟩

theorem isRegionGluing_crossed :
    (arcs a c o).IsRegionGluing (inside (bigon a c)) (crossedRegion a c o) := by
  unfold OrientedPlanarArcCode.IsRegionGluing
  revert a c o
  decide +kernel

theorem isRegionGluing_apart :
    (arcs a c o).IsRegionGluing (inside (parallel a c)) (apartRegion a c o) := by
  unfold OrientedPlanarArcCode.IsRegionGluing
  revert a c o
  decide +kernel

/-- Two circles that cross twice, the first one passing over the second one. -/
abbrev crossed : OrientedTangleDiagram [] :=
  (arcs a c o).composite (inside (bigon a c)) (crossedRegion a c o) (crossedSeam a c o)
    (isRegionGluing_crossed a c o)

/-- Two circles that do not cross. -/
abbrev apart : OrientedTangleDiagram [] :=
  (arcs a c o).composite (inside (parallel a c)) (apartRegion a c o) (apartSeam a c o)
    (isRegionGluing_apart a c o)

/-- The first circle is moved over the second one. -/
def cross : MovieStep (apart a c o) (crossed a c o) :=
  .act (arcs a c o) (.r2Inv a c) others (apartRegion a c o) (apartSeam a c o)
    (isRegionGluing_apart a c o) (crossedRegion a c o) (crossedSeam a c o)
    (isRegionGluing_crossed a c o)

/-- The first circle, which lies over the second one, is moved off it. -/
def separate : MovieStep (crossed a c o) (apart a c o) :=
  .act (arcs a c o) (.r2 a c) others (crossedRegion a c o) (crossedSeam a c o)
    (isRegionGluing_crossed a c o) (apartRegion a c o) (apartSeam a c o)
    (isRegionGluing_apart a c o)

/-- The bijection between `Fin m` and `Fin n`, for `m` and `n` equal to `k`, that a permutation
gives. -/
abbrev renumber {m n : ℕ} (k : ℕ) (hm : m = k) (hn : n = k) (σ : Equiv.Perm (Fin k)) :
    Fin m ≃ Fin n :=
  (finCongr hm).trans (σ.trans (finCongr hn.symm))

theorem numCrossings_crossed : (crossed a c o).numCrossings = 2 := by
  revert a c o
  decide +kernel

theorem loops_crossed : (crossed a c o).arcs.loops = 0 := by
  revert a c o
  decide +kernel

theorem numCrossings_apart : (apart a c o).numCrossings = 0 := by
  revert a c o
  decide +kernel

theorem loops_apart : (apart a c o).arcs.loops = 2 := by
  revert a c o
  decide +kernel

/-- The crossing circles are seen from the other side of the crossings: the first strand is now the
outer arc. -/
def turn : MovieStep (crossed false false 0) (crossed false true 2) :=
  .relabel (renumber 2 (numCrossings_crossed _ _ _) (numCrossings_crossed _ _ _) (Equiv.swap 0 1))
    (fun x => if x = Fin.cast (numCrossings_crossed _ _ _).symm 0 then 1 else 3)
    (renumber 0 (loops_crossed _ _ _) (loops_crossed _ _ _) 1)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel,
      renumber 4 rfl rfl (Equiv.swap 0 1 * Equiv.swap 2 3), by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩

/-- The same, for the way back. -/
def turnBack : MovieStep (crossed false true 2) (crossed true true 1) :=
  .relabel (renumber 2 (numCrossings_crossed _ _ _) (numCrossings_crossed _ _ _) (Equiv.swap 0 1))
    (fun x => if x = Fin.cast (numCrossings_crossed _ _ _).symm 0 then 3 else 1)
    (renumber 0 (loops_crossed _ _ _) (loops_crossed _ _ _) 1)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel,
      renumber 4 rfl rfl (Equiv.swap 0 2 * Equiv.swap 1 3), by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩

/-- Two circles side by side are seen from the other side. -/
def exchange : MovieStep (apart false true 2) (apart false true 2) :=
  .relabel (renumber 0 (numCrossings_apart _ _ _) (numCrossings_apart _ _ _) 1) (fun _ => 0)
    (renumber 2 (loops_apart _ _ _) (loops_apart _ _ _) (Equiv.swap 0 1))
    ⟨by decide +kernel, by decide +kernel, by decide +kernel,
      renumber 3 rfl rfl (Equiv.swap 1 2), by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩

/-- Two nested circles are seen from the other side. -/
def exchangeNested : MovieStep (apart true true 1) (apart false false 0) :=
  .relabel (renumber 0 (numCrossings_apart _ _ _) (numCrossings_apart _ _ _) 1) (fun _ => 0)
    (renumber 2 (loops_apart _ _ _) (loops_apart _ _ _) (Equiv.swap 0 1))
    ⟨by decide +kernel, by decide +kernel, by decide +kernel,
      renumber 3 rfl rfl (Equiv.swap 1 2), by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩

/-- **A ring passes through a ring**: the inner one of two nested circles leaves the outer one,
passing over it, and comes back, passing under it. -/
def through : Movie (apart false false 0) (apart false false 0) :=
  ((((((((Movie.nil _).snoc (cross false false 0)).snoc turn).snoc (separate false true 2)).snoc
    exchange).snoc (cross false true 2)).snoc turnBack).snoc (separate true true 1)).snoc
      exchangeNested

end AdditionalLemmas.Rings
