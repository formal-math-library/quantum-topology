/-
The two rings in the frames of the movie in which a ring passes through a ring.
-/
import Canon.BarNatan.MovieCode
import Canon.Lemmas.BarNatan.RingThroughRing.Movie
import Canon.Lemmas.BarNatan.RingThroughRing.Steps

/-!
# The small ring in the frames of the movie

The small ring is followed through the movie in which it passes through the large one: at first it
is the ring `0` and lies over the large ring, and on the way back it lies under it.

## Main definitions and results

* `AdditionalLemmas.Rings.ring`, `AdditionalLemmas.Rings.dart`: names of the rings in the frames.
* `AdditionalLemmas.Rings.follows_cross`, `AdditionalLemmas.Rings.follows_separate`,
  `AdditionalLemmas.Rings.follows_turn`, `AdditionalLemmas.Rings.follows_exchange`: the small ring along the
  steps.
* `AdditionalLemmas.Rings.isHighest_crossed`: it lies over the large ring, and then under it.
-/

open BarNatan OrientedTangleDiagram

set_option synthInstance.maxSize 1024

namespace AdditionalLemmas.Rings

variable (a c : Bool) (o : Fin 3)

/-- The number of one of the two rings that do not cross. -/
def ring (i : Fin 2) : Fin (apart a c o).arcs.loops := Fin.cast (loops_apart a c o).symm i

/-- The dart `p` of the crossing `i` of the two rings that cross. -/
def dart (i : Fin 2) (p : Fin 4) : (crossed a c o).toCode.1.Dart :=
  (Fin.cast (numCrossings_crossed a c o).symm i, p)

variable {a c o}

theorem ring_ne {i j : Fin 2} (h : i ≠ j) : ring a c o i ≠ ring a c o j :=
  (Fin.cast_injective _).ne h

/-- A number below `2` is one of two different ones. -/
theorem eq_cast_or {n : ℕ} (h : n = 2) {i j : Fin 2} (hij : i ≠ j) (m : Fin n) :
    m = Fin.cast h.symm i ∨ m = Fin.cast h.symm j := by
  subst h
  revert i j m
  decide

/-- There are only two rings. -/
theorem eq_ring_or {i j : Fin 2} (hij : i ≠ j) (m : Fin (apart a c o).arcs.loops) :
    m = ring a c o i ∨ m = ring a c o j :=
  eq_cast_or (loops_apart a c o) hij m

/-- The ring `0` lies inside the ring `1` in the first frame: the outer region does not touch it. -/
theorem inner (r : Fin (apart false false 0).regions) :
    r = (apart false false 0).base none ∨ r ∈ (apart false false 0).sides (ring _ _ _ 0) := by
  revert r
  decide +kernel

/-- The ring `0` lies beside the ring `1` after it has left it: the outer region touches it. -/
theorem outer : (apart false true 2).base none ∈ (apart false true 2).sides (ring _ _ _ 0) := by
  decide +kernel

/-- The small ring when it begins to cross the large one. -/
theorem follows_cross :
    Follows (cross false false 0).toKnot (.inr (ring _ _ _ 0)) (.inl (dart _ _ _ 0 0)) ∧
      Follows (cross false true 2).toKnot (.inr (ring _ _ _ 1)) (.inl (dart _ _ _ 0 1)) := by
  constructor <;>
  · show ArcDiagram.LoopOnStrand _ _ _ _ _ _ _
    unfold ArcDiagram.LoopOnStrand
    decide +kernel

/-- The small ring when the two rings come apart. -/
theorem follows_separate :
    Follows (separate false true 2).toKnot (.inl (dart _ _ _ 1 1)) (.inr (ring _ _ _ 0)) ∧
      Follows (separate true true 1).toKnot (.inl (dart _ _ _ 1 0)) (.inr (ring _ _ _ 1)) := by
  constructor <;>
  · show ArcDiagram.LoopOnStrand _ _ _ _ _ _ _
    unfold ArcDiagram.LoopOnStrand
    decide +kernel

/-- The small ring when the crossing rings are turned. -/
theorem follows_turn :
    Follows turn.toKnot (.inl (dart _ _ _ 0 0)) (.inl (dart _ _ _ 1 1)) ∧
      Follows turnBack.toKnot (.inl (dart _ _ _ 0 1)) (.inl (dart _ _ _ 1 0)) :=
  ⟨Prod.ext (by decide +kernel) (by decide +kernel),
    Prod.ext (by decide +kernel) (by decide +kernel)⟩

/-- The small ring when the separate rings are turned. -/
theorem follows_exchange :
    Follows exchange.toKnot (.inr (ring _ _ _ 0)) (.inr (ring _ _ _ 1)) ∧
      Follows exchangeNested.toKnot (.inr (ring _ _ _ 1)) (.inr (ring _ _ _ 0)) :=
  ⟨Fin.ext (by decide +kernel), Fin.ext (by decide +kernel)⟩

instance (X : Σ P : Diagram.PD, P.Orientation) (b : Bool) (d : X.1.Dart) :
    Decidable (IsOverMark X b d) := by
  unfold IsOverMark
  infer_instance

/-- The small ring lies over the large one when it leaves it, and under it when it comes back. -/
theorem isHighest_crossed :
    (∀ G : Knot.Frame (crossed false false 0).toCode,
      IsHighest 1 G.link (G.comp (dart _ _ _ 0 0))) ∧
    (∀ G : Knot.Frame (crossed false true 2).toCode, IsHighest 1 G.link (G.comp (dart _ _ _ 1 1)) ∧
      IsHighest (-1) G.link (G.comp (dart _ _ _ 0 1))) ∧
    ∀ G : Knot.Frame (crossed true true 1).toCode,
      IsHighest (-1) G.link (G.comp (dart _ _ _ 1 0)) :=
  ⟨fun G => isHighest_of_isOverMark (b := true) G (by decide +kernel),
    fun G => ⟨isHighest_of_isOverMark (b := true) G (by decide +kernel),
      isHighest_of_isOverMark (b := false) G (by decide +kernel)⟩,
    fun G => isHighest_of_isOverMark (b := false) G (by decide +kernel)⟩

end AdditionalLemmas.Rings
