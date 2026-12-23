/-
The graded algebra of the horizontal chord diagrams all of whose chords end on the last strand.
-/
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.GroupTheory.Congruence.Basic
import Canon.ChordDiagram.Horizontal
import Canon.Lemmas.Algebra.MonoidAlgebraDegree
import Canon.RingTheory.GradedAlgebra.NatGraded

/-!
# The graded algebra `A'(F_m)` of chord diagrams of paths

A horizontal chord diagram on vertical strands is a stack of horizontal chords, and a deformation
through horizontal diagrams can only let two neighbouring chords without a common strand exchange
their levels. Among the diagrams on `m + 1` strands, those in which every chord has an end on the
last strand are closed under stacking. The formal linear combinations of their classes form the
algebra `A'(F_m)`, the algebra of the chord diagrams of singular paths in the plane with `m`
punctures; the number of chords of a diagram is its degree. The algebra is free on the `m`
diagrams with one chord, which have degree one.

## Main definitions

* `ChordDiagram.PathChordAlgebra.Diagram n`: the monoid of the horizontal chord diagrams on `n`
  strands up to deformation through horizontal diagrams, under stacking.
* `ChordDiagram.PathChordAlgebra.diagrams m`: the diagrams on `m + 1` strands in which every chord
  has an end on the last strand.
* `ChordDiagram.PathChordAlgebra.Diagram.numChords`: the number of chords of a diagram.
* `ChordDiagram.PathChordAlgebra.degreePart k m d`: the combinations of the diagrams with `d`
  chords.
* `ChordDiagram.PathChordAlgebra k m`: the graded algebra `A'(F_m)`, the algebra of the formal
  linear combinations of these diagrams together with its parts by the number of chords.
-/

universe u

namespace ChordDiagram

namespace PathChordAlgebra

/-- The moves of a deformation of a horizontal chord diagram through horizontal diagrams, on the
words that list the chords of a diagram from top to bottom: two neighbouring chords that have no
strand in common exchange their levels. -/
def Exchange (n : ℕ) (v w : FreeMonoid (Chord n)) : Prop :=
  ∃ c d : Chord n, (∀ i, i ∈ c.1 → i ∉ d.1) ∧
    v = FreeMonoid.of c * FreeMonoid.of d ∧ w = FreeMonoid.of d * FreeMonoid.of c

/-- The horizontal chord diagrams on `n` vertical strands, two diagrams being the same when one
is deformed into the other through horizontal diagrams: the words in the chords, which list the
chords of a diagram from top to bottom, up to the exchanges of neighbouring chords without a
common strand. They form a monoid under stacking, the first factor on top. -/
abbrev Diagram (n : ℕ) : Type :=
  (conGen (Exchange n)).Quotient

/-- The class of the horizontal chord diagram whose chords are the letters of a word, from top
to bottom; a product of words goes to the stack of the diagrams. -/
def Diagram.mk {n : ℕ} : FreeMonoid (Chord n) →* Diagram n :=
  (conGen (Exchange n)).mk'

/-- The horizontal chord diagrams on `m + 1` vertical strands in which every chord has one of
its two ends on the last strand, up to deformation through horizontal diagrams. A stack of two
such diagrams is again one, and so is the diagram without chords. -/
def diagrams (m : ℕ) : Submonoid (Diagram (m + 1)) where
  carrier := {D | ∃ w : FreeMonoid (Chord (m + 1)),
    (∀ c ∈ FreeMonoid.toList w, Fin.last m ∈ c.1) ∧ D = Diagram.mk w}
  mul_mem' := by
    rintro _ _ ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩
    refine ⟨v * w, fun c hc => ?_, (map_mul _ v w).symm⟩
    rw [FreeMonoid.toList_mul, List.mem_append] at hc
    exact hc.elim (hv c) (hw c)
  one_mem' := ⟨1, fun c hc => absurd hc List.not_mem_nil, (map_one _).symm⟩

/-- The number of chords of a horizontal chord diagram: every chord counts for one, and the
number of chords of a stack is the sum of the numbers of chords of its pieces. A deformation
through horizontal diagrams keeps the number of chords. -/
def Diagram.numChords {n : ℕ} : Diagram n →* Multiplicative ℕ :=
  Con.lift (conGen (Exchange n)) (FreeMonoid.lift fun _ => Multiplicative.ofAdd 1)
    (Con.conGen_le.2 (by
      rintro v w ⟨c, d, -, rfl, rfl⟩
      rfl))

/-- The part of degree `d` of the algebra of the formal linear combinations of the diagrams in
which every chord has an end on the last strand: the combinations of the diagrams with `d`
chords. -/
noncomputable def degreePart (k : Type*) [CommRing k] (m d : ℕ) :
    Submodule k (MonoidAlgebra k (diagrams m)) :=
  MonoidAlgebra.supported k k
    {D | Diagram.numChords (D : Diagram (m + 1)) = Multiplicative.ofAdd d}

/-- The algebra of the formal linear combinations of the diagrams in which every chord has an
end on the last strand is graded by the number of chords: it is the direct sum of the parts
`PathChordAlgebra.degreePart k m d`, the diagram without chords has no chord, and the number of
chords of a stack is the sum of the numbers of chords of its pieces. -/
noncomputable instance degreePart.gradedAlgebra (k : Type*) [CommRing k] (m : ℕ) :
    GradedAlgebra (degreePart k m) :=
  MonoidAlgebra.gradedAlgebraOfDegree k (Diagram.numChords.comp (diagrams m).subtype)

end PathChordAlgebra

/-- The graded algebra **`A'(F_m)`**. Take the horizontal chord diagrams on `m + 1` upward
vertical strands in which every chord has one of its two ends on the last strand, two diagrams
being the same when one is deformed into the other through horizontal diagrams. The algebra
`A'(F_m)` consists of the formal linear combinations of these diagrams with coefficients in
`k`, and its multiplication is the stacking of diagrams: its carrier is the algebra
`MonoidAlgebra k (PathChordAlgebra.diagrams m)`. It is graded by the number of chords: its part
of degree `d` is `PathChordAlgebra.degreePart k m d`, formed by the combinations of the diagrams
with exactly `d` chords. It is free on the `m` diagrams with one chord, joining a strand `i ≤ m`
to the strand `m + 1`, which have degree one.

See more: cdm-vassiliev-book p.359
See more: cdm-vassiliev-book p.360
Convention: a graded algebra is a term of `NatGradedAlgebra k`: here the algebra `MonoidAlgebra k (PathChordAlgebra.diagrams m)` of formal combinations of the diagram classes, stacking as product, with its parts by number of chords; strands are numbered from 0; any commutative ring `k`, any `m`. -/
noncomputable abbrev PathChordAlgebra (k : Type u) [CommRing k] (m : ℕ) :
    NatGradedAlgebra.{u, u} k where
  carrier := MonoidAlgebra k (PathChordAlgebra.diagrams m)
  grading := PathChordAlgebra.degreePart k m

end ChordDiagram
