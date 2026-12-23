/-
Even associators of chord diagrams.
-/
import Canon.Associator.DrinfeldSeries
import Canon.StrandChord.Associator
import Canon.StrandChord.Coproduct
import Canon.StrandChord.KZAssociator

/-!
# Even associators

An associator may be given as a series `φ(A, B)` in two free variables, which becomes the element
`φ(t₁₂, t₂₃)` of the completed algebra of chord diagrams on three strands, or as such an element
from the start.  It is even when it has no part of odd degree.

## Main definitions

* `Associator.IsEven φ`: the series `φ` satisfies `φ(-A, -B) = φ(A, B)`.
* `StrandChord.associatorOfSeries K φ`: the element `φ(t₁₂, t₂₃)`.
* `StrandChord.IsGroupLike Φ`: an element of the completed algebra of chord diagrams is
  group-like.
* `StrandChord.IsEvenAssociator K Φ`: the even associators on three strands.
-/

open TensorProduct

namespace Associator

/-- A series `φ(A, B)` in noncommuting variables is **even** when `φ(-A, -B) = φ(A, B)`: the
term of degree `d` is not changed by the sign `(-1) ^ d`.

See more: standard textbooks -/
def IsEven {k : Type*} [CommRing k] {X : Type*}
    (φ : GradedCompletion (FreeAlgebra.gradedPart k X)) : Prop :=
  ∀ d : ℕ, (-1 : k) ^ d • GradedCompletion.component (FreeAlgebra.gradedPart k X) d φ =
    GradedCompletion.component (FreeAlgebra.gradedPart k X) d φ

end Associator

namespace StrandChord

open CompletedChordAlgebra

variable (R : Type*) [CommRing R]

/-- The element `Φ = φ(t₁₂, t₂₃)` of the completed algebra of chord diagrams on three strands
obtained from a series `φ(A, B)` by putting for `A` the chord of the first two strands and for
`B` the chord of the last two.

See more: standard textbooks
Convention: any series over any commutative ring; the source takes a Drinfel'd series over `ℂ`. -/
noncomputable def associatorOfSeries (φ : GradedCompletion (FreeAlgebra.gradedPart R (Fin 2))) :
    CompletedChordAlgebra R (Fin 3) :=
  evalChords R 1 φ

variable {R} in
/-- An element of the completed algebra of chord diagrams on strands is **group-like** when its
term of degree `0` is `1` and, for the coproduct that splits the chords of a diagram in all
ways, `Δ Φ = Φ ⊗ Φ` degree by degree.

See more: standard textbooks -/
structure IsGroupLike {ι : Type*} [DecidableEq ι] (Φ : CompletedChordAlgebra R ι) : Prop where
  /-- The term of degree `0` is `1`. -/
  component_zero : GradedCompletion.component (ChordAlgebra.degreePart R ι) 0 Φ = 1
  /-- `Δ Φ = Φ ⊗ Φ`, degree by degree. -/
  comul_component : ∀ d : ℕ,
    ChordAlgebra.comul R ι (GradedCompletion.component (ChordAlgebra.degreePart R ι) d Φ) =
      ∑ p ∈ Finset.antidiagonal d,
        GradedCompletion.component (ChordAlgebra.degreePart R ι) p.1 Φ ⊗ₜ[R]
          GradedCompletion.component (ChordAlgebra.degreePart R ι) p.2 Φ

/-- An **even associator** on three strands (an even Drinfeld associator) is a special kind of
associator: a group-like element `Φ` of the completed algebra of chord diagrams on three strands
that is sent to `1` by deleting any strand, satisfies skew symmetry, the pentagon relation and
both hexagon relations, and is even: the automorphism that multiplies the part of degree `d` by
`(-1) ^ d` fixes it, so its parts of odd degree vanish.  For `Φ = φ(t₁₂, t₂₃)` this is the case as
soon as `φ(-A, -B) = φ(A, B)`.

The associators without these two extra properties are those of `IsAssociator`; `Φ_KZ` is one
of them and is not even.

See more: standard textbooks
Convention: group-likeness and evenness belong to this notion, narrower than `IsAssociator`, whose strands and relations it keeps; `hexagon'` adds no hypothesis to those, nor does skew symmetry to both hexagons and group-likeness; `Φ` need not be horizontal. -/
structure IsEvenAssociator [Algebra ℚ R] (Φ : CompletedChordAlgebra R (Fin 3)) : Prop
    extends IsAssociator R Φ where
  /-- `Φ` is group-like. -/
  groupLike : IsGroupLike Φ
  /-- The hexagon relation that doubles the first strand. -/
  hexagon' : double R 0 (rMatrix R (0 : Fin 2) 1).val =
    permute R (finRotate 3).symm Φ * (rMatrix R (0 : Fin 3) 2).val *
      Ring.inverse (permute R (Equiv.swap 1 2) Φ) * (rMatrix R (1 : Fin 3) 2).val * Φ
  /-- `Φ` has no part of odd degree. -/
  even : ∀ d : ℕ,
    (-1 : R) ^ d • GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) d Φ =
      GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) d Φ

end StrandChord
