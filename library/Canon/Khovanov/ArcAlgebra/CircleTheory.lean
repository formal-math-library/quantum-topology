/-
The graded algebra of a circle over the integers and the graded groups that its theory gives to
collections of circles.
-/
import Canon.GradedModule.HomogeneousModuleCat
import Canon.Khovanov.FrobeniusAlgebra
import Canon.Lemmas.FurtherTheory.CircleTheory.LabelPieces
import Mathlib.Data.Fintype.EquivFin

/-!
# The two-dimensional theory on circles

Khovanov's two-dimensional theory `F` comes from the Frobenius algebra `A = ℤ[X]/(X²)`, graded
as in the tangle paper by `deg 1 = -1` and `deg X = 1`; a finite collection of circles goes to the
tensor power of `A` over it.

## Main definitions

* `FurtherTheory.CircleTheory.gradedAlgebra`: the algebra `A` with its grading.
* `FurtherTheory.CircleTheory.space C`: the graded group `F(C) = A^⊗C`.
-/

open scoped TensorProduct DualNumber

noncomputable section

namespace FurtherTheory.CircleTheory

/-- The degrees of the two basis vectors: `1` (label `false`) has degree `-1`, `X` (label `true`)
has degree `1`. -/
def generatorDegree (b : Bool) : ℤ := if b then 1 else -1

/-- The dual numbers of degree `d`: the span of the basis vectors of that degree. -/
def algebraPart (d : ℤ) : Submodule ℤ ℤ[ε] :=
  Submodule.span ℤ (LabelTensor.vec '' {b | generatorDegree b = d})

/-- The dual numbers are the direct sum of their homogeneous parts. -/
theorem isInternal_algebraPart : DirectSum.IsInternal algebraPart :=
  isInternal_of_coordinates coeffEquiv _ (mem_span_vec_iff _)

/-- Khovanov's graded Frobenius algebra `A` over the integers: the ring `ℤ[X]/(X²)`, free on `1`
and `X`, with the counit `ε 1 = 0`, `ε X = 1` and the comultiplication
`Δ 1 = 1 ⊗ X + X ⊗ 1`, `Δ X = X ⊗ X`, in which `1` spans the part of degree `-1`, `X` the part
of degree `1` and every other part is zero.

See more: khovanov-functor-valued-tangles p.8
See more: khovanov-functor-valued-tangles p.7
Convention: `deg 1 = -1` and `deg X = 1`, the grading of the tangle paper; that of link homology is its negative. -/
def gradedAlgebra :
    Σ A : CommFrobAlgCat.{0, 0} ℤ, {grade : ℤ → Submodule ℤ A // DirectSum.IsInternal grade} :=
  ⟨KhovanovB.frobeniusAlgebra ℤ, algebraPart, isInternal_algebraPart⟩

/-- The part of degree `d` of the tensor power of `A` over `C`: the span of the pure tensors of
homogeneous elements whose degrees add up to `d`. -/
def powerPart (C : Type) (d : ℤ) : Submodule ℤ (⨂[ℤ] _ : C, gradedAlgebra.1.carrier) :=
  Submodule.span ℤ {t | ∃ (p : C → ℤ) (z : C → gradedAlgebra.1.carrier),
    (∀ i, z i ∈ gradedAlgebra.2.1 (p i)) ∧ ∑ᶠ i, p i = d ∧ PiTensorProduct.tprod ℤ z = t}

/-- The tensor power is the direct sum of its homogeneous parts. -/
theorem isInternal_powerPart (C : Type) [Finite C] : DirectSum.IsInternal (powerPart C) := by
  classical
  have := Fintype.ofFinite C
  exact isInternal_of_coordinates (labelEquiv C) (fun ℓ => ∑ i, generatorDegree (ℓ i))
    (mem_span_homogeneous_iff generatorDegree)

/-- The graded abelian group `F(C)` that Khovanov's two-dimensional theory `F`, the one of the
graded Frobenius algebra `A`, gives to a closed one-manifold with the finite set `C` of circles:
the tensor power of `A` over `C`, a pure tensor of homogeneous elements having the sum of their
degrees, so `ℤ` in degree `0` when there is no circle.

See more: khovanov-functor-valued-tangles p.8
Convention: only the value of the functor on objects, a one-manifold being given by its finite set of circles; the degrees add, with `deg 1 = -1` and `deg X = 1` as in the tangle paper. -/
def space (C : Type) [Finite C] : HomogeneousModuleCat ℤ where
  carrier := ModuleCat.of ℤ (⨂[ℤ] _ : C, gradedAlgebra.1.carrier)
  part := powerPart C
  isInternal := isInternal_powerPart C

end FurtherTheory.CircleTheory
