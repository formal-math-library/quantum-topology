/-
Chord diagrams on circles, as Gauss codes.
-/
import Mathlib.Data.List.Rotate
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.InsertIdx

/-!
# Chord diagrams on circles

A chord diagram on `k` numbered oriented circles is a finite set of chords, each joining two
points of the circles, all end points distinct, up to orientation preserving reparametrisation of
each circle. Such a diagram is recorded by a *Gauss code*: name the chords by natural numbers and
read, for each circle, the names of the chords met on one trip around it in the direction of its
orientation. The code is determined up to the starting point on each circle and the names of the
chords. We represent a diagram by the finite set of all its codes in which the names are the
standard ones.

## Main definitions

* `ChordDiagram.OnCircles k`: chord diagrams of all orders on `k` circles.
* `ChordDiagram.OnCircles.mk`: the diagram of a Gauss code.
* `ChordDiagram.OnCircles.order`: the number of chords.
* `ChordDiagram.OnCircles.ofOrder k m`: the finite set of the diagrams with `m` chords.
-/

namespace ChordDiagram

variable {k : ℕ}

/-- A family of `k` words in natural numbers is a Gauss code when every letter that occurs in it
occurs exactly twice in the whole family. -/
def IsCode (w : Fin k → List ℕ) : Prop :=
  ∀ c, ∀ a ∈ w c, ∑ c', (w c').count a = 2

instance (w : Fin k → List ℕ) : Decidable (IsCode w) := by
  unfold IsCode; infer_instance

/-- Rename the letters of a family of words: each letter becomes the place of its first occurrence
in the concatenation of the words. Two families have the same standard form exactly when one is
obtained from the other by renaming letters injectively. -/
def standardize (w : Fin k → List ℕ) : Fin k → List ℕ :=
  fun c => (w c).map fun a => (List.ofFn w).flatten.idxOf a

/-- The standard codes of a family of words: the standard forms of all families obtained from it
by rotating each word cyclically. -/
def codes (w : Fin k → List ℕ) : Finset (Fin k → List ℕ) :=
  (Fintype.piFinset fun c => Finset.range ((w c).length + 1)).image
    fun r => standardize fun c => (w c).rotate (r c)

/-- The chord diagrams, of all orders, on `k` numbered oriented circles. A diagram is given by a
Gauss code, that is `k` cyclic words in which every chord is named twice, and two Gauss codes give
the same diagram when they differ by rotating each word and renaming the chords; the diagram is
stored as the set of its standard codes.

Convention: the support is k numbered oriented circles, without line components; a diagram is recorded by its Gauss code, the cyclic word of the names of the chords met along each circle in the direction of its orientation, up to the starting points and the names; the empty diagram is included.
See more: le-murakami-universal-vk p.3
See more: chmutov-duzhin-kontsevich-integral p.2
See more: cdm-vassiliev-book p.80 -/
def OnCircles (k : ℕ) : Type :=
  {S : Finset (Fin k → List ℕ) // ∃ w, IsCode w ∧ codes w = S}

instance : DecidableEq (OnCircles k) :=
  inferInstanceAs (DecidableEq {S : Finset (Fin k → List ℕ) // ∃ w, IsCode w ∧ codes w = S})

/-- The chord diagram with the Gauss code `w`. -/
def OnCircles.mk (w : Fin k → List ℕ) (h : IsCode w) : OnCircles k :=
  ⟨codes w, w, h, rfl⟩

/-- The order of a chord diagram: its number of chords, half the total length of any of its
codes.

See more: cdm-vassiliev-book p.80 -/
def OnCircles.order (D : OnCircles k) : ℕ :=
  D.1.sup fun w => (∑ c, (w c).length) / 2

/-- The family of words obtained from `w` by putting the letter `b` into its `c`-th word, just
before place `i` (so after the last letter when `i` is the length of the word). -/
def insertAt (w : Fin k → List ℕ) (c : Fin k) (i : ℕ) (b : ℕ) : Fin k → List ℕ :=
  Function.update w c ((w c).insertIdx i b)

/-- Gauss codes of all the chord diagrams with `m` chords on `k` circles, one code at least for
each diagram. The chords are put in one at a time: the chord `m` is added to a code with the
chords `0, …, m - 1` by putting one of its feet at any place of any word, and then the other foot
at the start of any word. -/
def codesOfOrder (k : ℕ) : ℕ → Finset (Fin k → List ℕ)
  | 0 => {fun _ => []}
  | m + 1 => (codesOfOrder k m).biUnion fun w => Finset.univ.biUnion fun c =>
      (Finset.range ((w c).length + 1)).biUnion fun i => Finset.univ.image
        fun c' => insertAt (insertAt w c i m) c' 0 m

/-- The finite set of all chord diagrams of order `m` on `k` numbered oriented circles; for one
circle this is the set `A_m` of chord diagrams of order `m`.

Convention: the diagrams are listed by adding the chords one at a time, one foot at any place and the other at the start of any word; after rotating the words every diagram with m chords arises, so this is the set of all diagrams of order m on k circles.
See more: cdm-vassiliev-book p.80 -/
def OnCircles.ofOrder (k m : ℕ) : Finset (OnCircles k) :=
  ((codesOfOrder k m).subtype IsCode).image fun w => OnCircles.mk w.1 w.2

end ChordDiagram
