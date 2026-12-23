/-
The coproduct of the space of chord diagrams.
-/
import Canon.ChordDiagram.Space
import Canon.Lemmas.ChordDiagram.Kirchhoff
import Canon.Lemmas.LinearAlgebra.QuotientLift
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# The coproduct of chord diagrams

A set `J` of chords of a chord diagram `D` gives the diagram `D_J` that retains the chords of `J`
and the diagram `D_J̄` that retains the other chords. The coproduct of `D` is the sum of the
tensors `D_J ⊗ D_J̄` over all sets `J` of chords of `D`. This sum respects the four-term
relations, so it gives a linear map `δ` from the space of chord diagrams modulo the four-term
relations to its tensor square, the coproduct of the bialgebra of chord diagrams.

## Main definitions

* `ChordDiagram.restrict w J`: the Gauss code `w` with only the chords named in `J` kept.
* `ChordDiagram.comulWords R w`, `ChordDiagram.OnCircles.comulSum D`: the sum of the tensors
  `D_J ⊗ D_J̄`, for a Gauss code and for a chord diagram.
* `ChordDiagram.comul R k`: the coproduct `δ` of the space of chord diagrams.
-/

noncomputable section

open scoped TensorProduct

namespace ChordDiagram

variable {k : ℕ}

/-- The family of words `w` in which only the letters of `J` are kept. For a Gauss code `w` of a
chord diagram `D` and a set `J` of names of chords of `D`, this is a Gauss code of the diagram
`D_J` that retains exactly the chords of `D` named in `J`. -/
def restrict (w : Fin k → List ℕ) (J : Finset ℕ) : Fin k → List ℕ :=
  fun c => (w c).filter (· ∈ J)

/-- The sum, over all sets `J` of letters of a family of words `w`, of the tensors of the class
of the family in which only the letters of `J` are kept and the class of the family in which only
the other letters are kept. For a Gauss code of a chord diagram `D` this is the sum of the
tensors `D_J ⊗ D_J̄` over all sets `J` of chords of `D`. -/
def comulWords (R : Type*) [CommRing R] (w : Fin k → List ℕ) : Space R k ⊗[R] Space R k :=
  ∑ J ∈ (flat w).toFinset.powerset,
    Space.ofWords R (restrict w J) ⊗ₜ[R] Space.ofWords R (restrict w ((flat w).toFinset \ J))

/-- The sum, over all sets `J` of chords of a chord diagram `D` on `k` circles, of the tensors
`D_J ⊗ D_J̄` of the classes, modulo the four-term relations, of the diagram `D_J` that retains
the chords of `J` and of the diagram `D_J̄` that retains the other chords of `D`. The diagram is
read through one of its Gauss codes; the sum does not depend on the code. -/
def OnCircles.comulSum {R : Type*} [CommRing R] (D : OnCircles k) : Space R k ⊗[R] Space R k :=
  OnCircles.lift (comulWords R) D

/-- The coproduct `δ` of the space of chord diagrams on `k` circles modulo the four-term
relations: the linear map to the tensor square of the space that sends the class of a chord
diagram `D` to `∑ D_J ⊗ D_J̄`, the sum over all sets `J` of chords of `D`, where `D_J` retains
exactly the chords of `J` and `D_J̄` exactly the chords of `D` that are not in `J`. For a diagram
with `n` chords the sum has `2 ^ n` terms, and the term of `J` lies in the tensor product of the
parts of degrees `|J|` and `n - |J|`.

See more: cdm-vassiliev-book p.108
See more: cdm-vassiliev-book p.108
Convention: the source has one circle; here the diagrams are on `k` numbered circles and the coefficients are any commutative ring; the map is defined on the space of all degrees at once; the sum respects the four-term relations, so the zero default of `LinearMap.liftQOrZero` is never taken. -/
def comul (R : Type*) [CommRing R] (k : ℕ) : Space R k →ₗ[R] Space R k ⊗[R] Space R k :=
  LinearMap.liftQOrZero (fourTerm R k) (Finsupp.linearCombination R OnCircles.comulSum)

end ChordDiagram

end
