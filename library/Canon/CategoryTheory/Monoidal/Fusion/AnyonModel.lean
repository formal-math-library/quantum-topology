import Canon.BraidRep.HomRep
import Canon.TensorCat.Scalar
import Canon.TensorCat.Unitary

/-!
# Anyonic quantum computation

In a unitary modular category the simple objects are the anyon types and the unit object is the
vacuum. A computation with `n` anyons of one type `X` has three stages: the anyons are created
from the vacuum in a state `ψ : 𝟙 ⟶ X^{⊗n}`; they are moved around one another along a braid `β`
on `n` strands, which acts on the states through the braiding of the category, `ψ ↦ U_β ψ`; and
a measurement `m : X^{⊗n} ⟶ 𝟙` is made. The morphisms `𝟙 ⟶ X^{⊗n}` carry the Hermitian inner
product `⟨φ, χ⟩`, the scalar of the endomorphism `χ ≫ φ†` of the unit object, for which the
braids act by unitary maps, and Born's rule gives the probability of the measured outcome.

## Main definitions

* `CategoryTheory.MonoidalCategory.AnyonicComputation C`: the data of a computation, an anyon
  type, the number of anyons, the initial state, the braid and the measurement.
* `CategoryTheory.MonoidalCategory.AnyonicComputation.finalState`: the state `U_β ψ` after the
  braid.
* `CategoryTheory.MonoidalCategory.AnyonicComputation.vacuumProbability`: the probability of the
  measured outcome.
-/

universe v u

namespace CategoryTheory.MonoidalCategory

open TensorCat BraidRep DaggerCategory

/-- An anyonic (topological) quantum computation in a unitary modular category `C`, whose simple
objects are the anyon types and whose unit object is the vacuum. It consists of an anyon type
`X`, a simple object of `C`; a positive number `n` of anyons; the initialization, a morphism
`𝟙 ⟶ X^{⊗n}` (the anyons are created out of the vacuum); the evolution, a braid on `n` strands
(the anyons are moved around one another); and the measurement, a morphism `X^{⊗n} ⟶ 𝟙` (the
anyons are fused back to the vacuum).

See more: rowell-wang-math-tqc p.15
See more: rowell-wang-math-tqc p.16
Convention: the source defines the computation with its evolution `ψ ↦ U_β ψ` and its output: this is the data of the three stages, the anyon type and the number of anyons among them; the others are AnyonicComputation.finalState and AnyonicComputation.vacuumProbability. -/
structure AnyonicComputation (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C]
    [IsUnitaryModular C] where
  /-- The type `X` of the anyons of the computation. -/
  anyon : C
  /-- The anyon type is a simple object. -/
  simple : Simple anyon
  /-- The number `n` of anyons. -/
  count : ℕ
  /-- The number of anyons is positive. -/
  count_pos : 0 < count
  /-- Initialization: the state in which the anyons are created out of the vacuum. -/
  init : 𝟙_ C ⟶ tensorPow anyon count
  /-- Evolution: the braid along which the anyons are moved around one another. -/
  braid : Braid.BraidGroup count
  /-- Measurement: the fusion of the anyons back to the vacuum whose outcome is tested. -/
  measure : tensorPow anyon count ⟶ 𝟙_ C

namespace AnyonicComputation

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryModular C]
  (P : AnyonicComputation C)

/-- The state of an anyonic computation after the evolution: the image `U_β ψ` of the initial
state `ψ` under the action of the braid `β` on the morphisms `𝟙 ⟶ X^{⊗n}`, which is `ψ`
followed by the automorphism of `X^{⊗n}` that the braiding of the category attaches to `β`. -/
def finalState : 𝟙_ C ⟶ tensorPow P.anyon P.count :=
  homRep ℂ (𝟙_ C) P.anyon P.count P.braid P.init

/-- The probability that the measurement of an anyonic computation gives the outcome that its
measurement morphism `m` stands for, all the anyons fusing back to the vacuum. By Born's rule
it is `|⟨m†, U_β ψ⟩|² / (⟨ψ, ψ⟩ ⟨m†, m†⟩)`, where `ψ` is the initial state, `U_β ψ` the state
after the braid, and the inner product `⟨φ, χ⟩` of two states `φ, χ : 𝟙 ⟶ X^{⊗n}` is the scalar
by which the endomorphism `χ ≫ φ†` of the unit object acts; so `⟨m†, U_β ψ⟩` is the scalar of
`U_β ψ ≫ m`.

See more: rowell-wang-math-tqc p.15
See more: rowell-wang-math-tqc p.16
Convention: the source defines the computation with its output distribution: this is the probability, by Born's rule, of the one outcome that `measure` stands for, for states of any norm, and 0 if the initial state or the measurement is 0; the data are AnyonicComputation. -/
noncomputable def vacuumProbability : ℝ :=
  Complex.normSq (endScalar ℂ (P.finalState ≫ P.measure)) /
    ((endScalar ℂ (P.init ≫ dagger P.init)).re *
      (endScalar ℂ (dagger P.measure ≫ P.measure)).re)

end AnyonicComputation

end CategoryTheory.MonoidalCategory
