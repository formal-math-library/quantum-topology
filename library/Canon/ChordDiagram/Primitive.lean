/-
The coproduct of unframed chord diagrams and their primitive elements.
-/
import Canon.ChordDiagram.Algebra
import Canon.Lemmas.ChordDiagram.ReducedCoproduct

/-!
# Primitive unframed chord diagrams

The coproduct of chord diagrams, `D ↦ ∑ D_J ⊗ D_J̄`, passes to the algebra `A` of unframed chord
diagrams, the quotient by the four-term and the one-term relations. An element `x` of `A` is
primitive when its coproduct is `x ⊗ 1 + 1 ⊗ x`, where `1` is the class of the diagram without
chords.

## Main definitions

* `ChordDiagram.ReducedSpace.comul R k`: the coproduct of unframed chord diagrams.
* `ChordDiagram.ReducedSpace.primitivePart R n`: the space `P_n` of the primitive elements of
  degree `n` of the algebra of unframed chord diagrams on a circle.
-/

noncomputable section

open scoped TensorProduct

namespace ChordDiagram

/-- The coproduct of the space of unframed chord diagrams on `k` circles: the linear map to the
tensor square that sends the class of a chord diagram `D` to the sum, over all sets `J` of chords
of `D`, of the tensor of the classes of the diagram that retains the chords of `J` and of the
diagram that retains the others. It is the coproduct `ChordDiagram.comul` of framed chord
diagrams followed by the projection of both factors, and is induced on the quotient by the
four-term and the one-term relations.

See more: cdm-vassiliev-book p.108
See more: cdm-vassiliev-book p.109
See more: cdm-vassiliev-book p.249
Convention: the source writes the formula on the framed space A^fr (`ChordDiagram.comul`) and uses the same δ on the unframed A = A^fr/(Θ); this is the map induced on that quotient by the one-term relations; `k` numbered circles and any commutative ring, where the source has one circle over the reals. -/
def ReducedSpace.comul (R : Type*) [CommRing R] (k : ℕ) :
    ReducedSpace R k →ₗ[R] ReducedSpace R k ⊗[R] ReducedSpace R k :=
  Submodule.liftQ (fourTerm R k ⊔ oneTerm R k)
    (Finsupp.linearCombination R fun D : OnCircles k =>
      TensorProduct.map (Space.toReduced R k) (Space.toReduced R k)
        (ChordDiagram.comul R k (Space.of R D)))
    (OnCircles.fourTerm_sup_oneTerm_le_ker_map_comul R)

/-- The space `P_n` of primitive unframed chord diagrams of degree `n`: the elements `x` of the
part `A_n` of degree `n` of the algebra `A` of unframed chord diagrams on a circle whose
coproduct is `x ⊗ 1 + 1 ⊗ x`, with `1` the class of the diagram without chords. It is the
homogeneous component `A_n ∩ P(A)` of the primitive subspace `P(A)` of the bialgebra `A`, whose
elements are the sums of such components. Over the rationals its dimension is the number `p_n`,
which is `0, 0, 1, 1` for `n = 0, 1, 2, 3`.

See more: cdm-vassiliev-book p.430
See more: cdm-vassiliev-book p.437
See more: cdm-vassiliev-book p.474
See more: cdm-vassiliev-book p.109
See more: cdm-vassiliev-book p.113
Convention: P_n as counted on p.430 (dim P_1 = 0): A_n ∩ P(A) for A = A^fr/(Θ). The P_n of p.113, inside A^fr, maps onto it under the projection, one to one for n ≥ 2 in characteristic zero, and differs only by Θ in degree 1; any commutative ring. -/
def ReducedSpace.primitivePart (R : Type*) [CommRing R] (n : ℕ) :
    Submodule R (ReducedSpace R 1) :=
  ReducedSpace.degree R 1 n ⊓ LinearMap.ker (ReducedSpace.comul R 1 -
    (TensorProduct.mk R (ReducedSpace R 1) (ReducedSpace R 1)).flip 1 -
    TensorProduct.mk R (ReducedSpace R 1) (ReducedSpace R 1) 1)

end ChordDiagram

end
