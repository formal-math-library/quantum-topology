/-
The deframing operator on the space of chord diagrams, and the section it gives of the projection
onto unframed chord diagrams.
-/
import Canon.ChordDiagram.Space
import Canon.Lemmas.ChordDiagram.Kirchhoff
import Canon.Lemmas.LinearAlgebra.QuotientLift

/-!
# The deframing operator

A chord of a chord diagram on circles can be made isolated: both its feet are taken away and an
isolated chord is put on the same circle instead. For a diagram on one circle this is the product
of the isolated chord `Θ` with the diagram from which the chord has been removed. The deframing of
a diagram `D` is the alternating sum, over all sets `S` of chords of `D` with both feet on one
circle, of the diagrams in which the chords of `S` have been made isolated; on one circle this is
`∑ (-Θ) ^ (n - |J|) D_J`, the sum over the sets `J` of chords that are kept. It is the case
`ε = -1` of the sums `∑ (ε Θ) ^ (n - |J|) D_J`, which all respect the four-term relations.

The deframing respects the four-term relations and kills the diagrams with an isolated chord. It
therefore gives a linear operator on the space of chord diagrams, and a linear map from the space
of unframed chord diagrams back to the space of chord diagrams, which is a section of the
projection: it identifies the unframed chord diagrams with a direct summand of the chord
diagrams.

## Main definitions

* `ChordDiagram.selfLetters`: the chords of a Gauss code with both feet on one circle.
* `ChordDiagram.isolate`: a Gauss code in which some chords are made isolated.
* `ChordDiagram.OnCircles.isolateSum`: the sum of the diagrams with some chords made isolated,
  weighted by powers of a scalar, in the space of chord diagrams modulo the four-term relations;
  the deframing of a chord diagram is the case of the scalar `-1`.
* `ChordDiagram.deframe R k`: the deframing operator `p` on the space of chord diagrams.
* `ChordDiagram.unframedSection R k`: the map induced by `p` on the space of unframed chord
  diagrams.
-/

noncomputable section

namespace ChordDiagram

variable {k : ℕ}

/-- The letters that occur twice in one word of a family of words: for a Gauss code, the names of
the chords with both feet on one circle. -/
def selfLetters (w : Fin k → List ℕ) : Finset ℕ :=
  Finset.univ.biUnion fun c : Fin k => (w c).toFinset.filter fun a => (w c).count a = 2

/-- The word `l` in which every letter of `S` is doubled where it first occurs and left out where
it occurs again; the letters of `seen` count as letters that have occurred before. -/
def isolateAux (S : Finset ℕ) : Finset ℕ → List ℕ → List ℕ
  | _, [] => []
  | seen, x :: l =>
    (if x ∈ S then (if x ∈ seen then [] else [x, x]) else [x]) ++ isolateAux S (insert x seen) l

/-- The family of words `w` in which every chord named in `S` is made isolated: in each word, a
letter of `S` is doubled where it first occurs and left out where it occurs again. For a chord
with both feet on one circle this takes away the two feet and puts an isolated chord on that
circle, at the place of the first foot. -/
def isolate (w : Fin k → List ℕ) (S : Finset ℕ) : Fin k → List ℕ :=
  fun c => isolateAux S ∅ (w c)

/-- The sum, over all sets `S` of chords of a chord diagram `D` on `k` circles with both feet on
one circle, of `ε ^ |S|` times the class of the diagram obtained from `D` by making the chords of
`S` isolated, an element of the space of chord diagrams modulo the four-term relations. On one
circle the diagram with the chords of `S` made isolated is the product `Θ ^ |S| · D_J` of a power
of the isolated chord `Θ` and the diagram `D_J` of the remaining chords `J`, so that the sum is
`∑ (ε Θ) ^ (n - |J|) · D_J`, over all sets `J` of chords of `D`, where `n` is the number of
chords of `D`; for `ε = -1` this is the deframing `p(D)` of `D`. The diagram is read through one
of its Gauss codes; the class obtained does not depend on the code. -/
def OnCircles.isolateSum {R : Type*} [CommRing R] (ε : R) (D : OnCircles k) : Space R k :=
  OnCircles.lift (fun w => ∑ S ∈ (selfLetters w).powerset,
    ε ^ S.card • Space.ofWords R (isolate w S)) D

variable (R : Type*) [CommRing R] (k : ℕ)

/-- The deframing operator `p` on the space of chord diagrams on `k` circles: the linear map that
sends the class of a chord diagram `D` to its deframing, the alternating sum over all sets of
chords of `D` with both feet on one circle of the diagrams in which these chords are made
isolated. On one circle, `p(D) = ∑ (-Θ) ^ (n - |J|) · D_J` over all sets `J` of chords of a
diagram `D` with `n` chords, where `Θ` is the diagram with one chord and `D_J` keeps only the
chords of `J`.

See more: cdm-vassiliev-book p.110
Convention: the source has one circle; on several circles only chords with both feet on one circle are removed, each replaced by an isolated chord on its circle; the sum respects the four-term relations, so the zero default of `LinearMap.liftQOrZero` is never taken. -/
def deframe : Space R k →ₗ[R] Space R k :=
  LinearMap.liftQOrZero (fourTerm R k)
    (Finsupp.linearCombination R (OnCircles.isolateSum (-1 : R)))

/-- The map from unframed chord diagrams to chord diagrams induced by the deframing operator `p`,
which vanishes on the diagrams with an isolated chord: the class of a chord diagram `D` modulo
the four-term and one-term relations is sent to the deframing `p(D)`, the alternating sum over
all sets of chords of `D` with both feet on one circle of the diagrams in which these chords are
made isolated. It identifies the space of unframed chord diagrams with a direct summand of the
space of chord diagrams.

See more: cdm-vassiliev-book p.110
See more: cdm-vassiliev-book p.262
Convention: the source has one circle; on several circles only chords with both feet on one circle are removed, each replaced by an isolated chord on its circle; the sum vanishes on the four-term and one-term relations, so the zero default of `LinearMap.liftQOrZero` is never taken. -/
def unframedSection : ReducedSpace R k →ₗ[R] Space R k :=
  LinearMap.liftQOrZero (fourTerm R k ⊔ oneTerm R k)
    (Finsupp.linearCombination R (OnCircles.isolateSum (-1 : R)))

end ChordDiagram

end
