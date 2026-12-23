/-
The bialgebra of framed weight systems: the graded dual of the bialgebra of chord diagrams.
-/
import Canon.ChordDiagram.Algebra
import Canon.ChordDiagram.Coproduct
import Canon.ChordDiagram.UnitCounit
import Canon.Lemmas.ChordDiagram.UnitCounit
import Canon.Lemmas.LinearAlgebra.DualTensor

/-!
# The bialgebra of framed weight systems

The space `A = ChordDiagram.Space K 1` of chord diagrams on a circle modulo the four-term
relations is a bialgebra: the product is the connected sum, the coproduct is
`ChordDiagram.comul`, and the unit and the counit are those of `ChordDiagram.Space.unitCounit`.
It is graded by the number of chords. A framed weight system is a linear functional on `A` that
vanishes on the parts of all but finitely many degrees; these functionals form the graded dual
`W` of `A`. Each operation of `A` has a transpose, and the transposes make `W` a bialgebra.

## Main definitions

* `ChordDiagram.gradedWeightSystems K`: the space `W` of framed weight systems.
* `ChordDiagram.weightTensor K`: the functional on `A ⊗ A` that a tensor of two framed weight
  systems gives.
* `ChordDiagram.weightBialgebra K`: the bialgebra `W`, as the space `W` with its product,
  coproduct, unit and counit.
* `ChordDiagram.weightProduct K`, `ChordDiagram.weightCoproduct K`, `ChordDiagram.weightUnit K`,
  `ChordDiagram.weightCounit K`: the four structure maps by name.
-/

noncomputable section

open scoped TensorProduct

namespace ChordDiagram

variable (K : Type*) [Field K]

/-- The space `W^fr` of framed weight systems with values in the field `K`: the linear
functionals `w` on the space `A^fr = ChordDiagram.Space K 1` of chord diagrams on a circle modulo
the four-term relations that vanish on the part `A^fr_n` of degree `n` for all but finitely many
`n`. This is the graded dual of `A^fr`: the sum, inside the space of all linear functionals on
`A^fr`, of the spaces `W^fr_n` of the functionals that vanish on the parts of all degrees other
than `n`, and `W^fr_n` is the dual of `A^fr_n`. -/
def gradedWeightSystems : Submodule K (Module.Dual K (Space K 1)) where
  carrier := {w | {n : ℕ | ∃ x ∈ Space.degree K 1 n, w x ≠ 0}.Finite}
  zero_mem' := Set.finite_empty.subset fun _ ⟨_, _, h⟩ => h rfl
  add_mem' := fun {v w} hv hw => (hv.union hw).subset fun _ ⟨x, hx, h⟩ =>
    or_iff_not_imp_left.mpr fun hv' => ⟨x, hx, fun hw' => h (by
      rw [LinearMap.add_apply, hw', add_zero]
      exact not_not.mp fun h' => hv' ⟨x, hx, h'⟩)⟩
  smul_mem' := fun c w hw => hw.subset fun _ ⟨x, hx, h⟩ =>
    ⟨x, hx, fun hw' => h (by rw [LinearMap.smul_apply, hw', smul_zero])⟩

/-- The functional on `A^fr ⊗ A^fr` that a tensor of two framed weight systems gives: the tensor
`w₁ ⊗ w₂` sends `D₁ ⊗ D₂` to `w₁ D₁ * w₂ D₂`. -/
def weightTensor :
    ↥(gradedWeightSystems K) ⊗[K] ↥(gradedWeightSystems K) →ₗ[K]
      Module.Dual K (Space K 1 ⊗[K] Space K 1) :=
  TensorProduct.dualDistrib K (Space K 1) (Space K 1) ∘ₗ
    TensorProduct.map (gradedWeightSystems K).subtype (gradedWeightSystems K).subtype

/-- The bialgebra `W^fr` of framed weight systems with values in the field `K`, the graded dual
of the bialgebra `A^fr = ChordDiagram.Space K 1` of chord diagrams on a circle modulo the
four-term relations: the space `ChordDiagram.gradedWeightSystems K` of the linear functionals
on `A^fr` that vanish on the parts of all but finitely many degrees, with its four structure
maps, each the transpose of an operation of `A^fr`. After the space they are, in this order,

* the product, a linear map on the tensor square of the space: the product `w₁ · w₂` of two
  framed weight systems is its value at `w₁ ⊗ w₂`, the framed weight system with
  `(w₁ · w₂) D = (w₁ ⊗ w₂) (δ D)`, where `δ = ChordDiagram.comul K 1` is the coproduct of chord
  diagrams and a tensor of framed weight systems acts on `A^fr ⊗ A^fr` by
  `ChordDiagram.weightTensor`;
* the coproduct, the linear map `δ` for which `δ w` is the tensor of framed weight systems with
  `(δ w) (D₁ ⊗ D₂) = w (D₁ · D₂)`, where `D₁ · D₂` is the product of the algebra of chord
  diagrams, the connected sum;
* the unit, the weight system `I₀` whose value is `1` at the chord diagram without chords and
  `0` at every other chord diagram, which is the counit of `A^fr`, the second map of
  `ChordDiagram.Space.unitCounit K`;
* the counit, the linear map that sends a framed weight system `w` to its value `w 1` at the
  chord diagram without chords, the unit element of the algebra of chord diagrams.

Convention: the zero defaults of `LinearMap.codRestrictOrZero` (product) and `LinearMap.factorOrZero` (coproduct) are never taken; the ground field is any field, ℝ in the source; the bialgebra is given as its space, a subspace of the dual of `A^fr`, with its product, coproduct, unit and counit.
See more: cdm-vassiliev-book p.110
See more: cdm-vassiliev-book p.105 -/
def weightBialgebra :
    Σ W : Submodule K (Module.Dual K (Space K 1)),
      (↥W ⊗[K] ↥W →ₗ[K] ↥W) × (↥W →ₗ[K] ↥W ⊗[K] ↥W) × ↥W × (↥W →ₗ[K] K) :=
  ⟨gradedWeightSystems K,
    LinearMap.codRestrictOrZero (gradedWeightSystems K) ((comul K 1).dualMap ∘ₗ weightTensor K),
    LinearMap.factorOrZero (weightTensor K)
      ((LinearMap.mul' K (Space K 1)).dualMap ∘ₗ (gradedWeightSystems K).subtype),
    ⟨(Space.unitCounit K).2, (Set.finite_singleton 0).subset fun _ ⟨_, hx, h⟩ =>
      not_not.mp fun hn => h (Space.unitCounit_snd_eq_zero_of_mem_degree K hn hx)⟩,
    LinearMap.applyₗ (1 : Space K 1) ∘ₗ (gradedWeightSystems K).subtype⟩

/-- The product of the bialgebra of framed weight systems, the first structure map of
`ChordDiagram.weightBialgebra`: the transpose of the coproduct of chord diagrams. -/
def weightProduct :
    ↥(gradedWeightSystems K) ⊗[K] ↥(gradedWeightSystems K) →ₗ[K] ↥(gradedWeightSystems K) :=
  (weightBialgebra K).2.1

/-- The coproduct of the bialgebra of framed weight systems, the second structure map of
`ChordDiagram.weightBialgebra`: the transpose of the product of chord diagrams. -/
def weightCoproduct :
    ↥(gradedWeightSystems K) →ₗ[K] ↥(gradedWeightSystems K) ⊗[K] ↥(gradedWeightSystems K) :=
  (weightBialgebra K).2.2.1

/-- The unit of the bialgebra of framed weight systems, the third structure map of
`ChordDiagram.weightBialgebra`: the weight system `I₀`. -/
def weightUnit : ↥(gradedWeightSystems K) :=
  (weightBialgebra K).2.2.2.1

/-- The counit of the bialgebra of framed weight systems, the fourth structure map of
`ChordDiagram.weightBialgebra`: the value at the chord diagram without chords. -/
def weightCounit : ↥(gradedWeightSystems K) →ₗ[K] K :=
  (weightBialgebra K).2.2.2.2

end ChordDiagram

end
