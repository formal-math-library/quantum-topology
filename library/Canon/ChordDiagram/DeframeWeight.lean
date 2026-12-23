/-
The deframing operator on weight systems.
-/
import Canon.ChordDiagram.DeframingProjector
import Canon.ChordDiagram.WeightSystem
import Canon.Lemmas.ChordDiagram.FramedFunctional
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Deframing the weight systems

A weight system of order `n` is a linear functional on the part of degree `n` of the algebra
`𝒜ᶠʳ` of chord diagrams on a circle modulo the four-term relations. The deframing projector `p`
of `𝒜ᶠʳ` maps each such part to itself, so it acts on the weight systems by duality:
`p*(w)(D) = w(p(D))`. The operator `p*` is a projector onto the unframed weight systems, those
that vanish on the diagrams with an isolated chord.

## Main definitions

* `ChordDiagram.weightSystem.extend R n`: a weight system of order `n` as a linear functional on
  the space of chord diagrams, zero on the diagrams of other orders.
* `ChordDiagram.deframeWeightSystem R n`: the operator `p*` on the weight systems of order `n`.
-/

noncomputable section

namespace ChordDiagram

/-- The linear extension of the weight systems of order `n` to the space of chord diagrams on a
circle modulo the four-term relations: the linear map that sends a weight system `w` to the
linear functional whose value at the class of a chord diagram `D` is `w D` if `D` has `n` chords
and zero otherwise. -/
def weightSystem.extend (R : Type*) [CommRing R] (n : ℕ) :
    weightSystem R n →ₗ[R] Module.Dual R (Space R 1) where
  toFun w := (fourTerm R 1).liftQ (Finsupp.linearCombination R (extendByZero R n w.1))
    (fourTerm_le_ker R n w)
  map_add' w w' := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact linearCombination_extendByZero_add R n w.1 w'.1 y
  map_smul' c w := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact linearCombination_extendByZero_smul R n c w.1 y

/-- The deframing operator `p*` on the weight systems of order `n`, the operator dual to the
deframing projector `p` of the algebra of chord diagrams on a circle modulo the four-term
relations: it sends a weight system `w` of order `n` to the weight system `w'` with
`w'(D) = w(p(D))` for every chord diagram `D` with `n` chords, where `w` is extended linearly
and `p(D) = ∑ (-Θ) ^ (n - |J|) · D_J` is the value at `D` of the deframing projector
`ChordDiagram.deframingProjector`. The space of all weight systems is the direct sum of the
spaces of weight systems of order `n`, and `p*` acts on each summand by this operator.

See more: cdm-vassiliev-book p.113
See more: cdm-vassiliev-book p.113
Convention: weight systems of order `n` are the functions on the chord diagrams with `n` chords that satisfy the four-term relations, `ChordDiagram.weightSystem`, with values in any commutative ring; the operator is given on each order `n` separately. -/
def deframeWeightSystem (R : Type*) [CommRing R] (n : ℕ) :
    weightSystem R n →ₗ[R] weightSystem R n where
  toFun w := ⟨fun D => weightSystem.extend R n w (deframingProjector R (Space.of R D.1)),
    apply_class_mem_weightSystem R n
      ((weightSystem.extend R n w ∘ₗ deframingProjector R).domRestrict (Space.degree R 1 n))⟩
  map_add' w w' := Subtype.ext (funext fun D => by
    rw [map_add]
    rfl)
  map_smul' c w := Subtype.ext (funext fun D => by
    rw [map_smul]
    rfl)

end ChordDiagram

end
