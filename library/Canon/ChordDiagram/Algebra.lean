/-
The algebras of chord diagrams on one circle.
-/
import Canon.Lemmas.ChordDiagram.Product
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.GradedMonoid

/-!
# The algebra of chord diagrams

The space of chord diagrams on one circle, and the space of unframed chord diagrams on one circle,
are commutative algebras: the product is the connected sum and the unit is the class of the
diagram without chords.  The product adds the numbers of chords, so the homogeneous parts form a
graded monoid.
-/

noncomputable section

namespace ChordDiagram

variable {R : Type*} [CommRing R]

/-- The algebra of chord diagrams on a circle: the product of two classes is their connected sum,
and the unit is the class of the diagram without chords. -/
instance Space.instCommRing : CommRing (Space R 1) :=
  { (inferInstance : AddCommGroup (Space R 1)) with
    mul := fun a b => Space.connectedSum 0 a b
    one := Space.of R (OnCircles.mk (fun _ => []) isCode_empty)
    mul_assoc := fun a b c => Space.connectedSum_assoc 0 a b c
    one_mul := fun a => Space.connectedSum_of_empty 0 a
    mul_one := fun a => (Space.connectedSum_comm a _).trans (Space.connectedSum_of_empty 0 a)
    left_distrib := fun a b c => map_add (Space.connectedSum 0 a) b c
    right_distrib := fun a b c => LinearMap.map_add₂ (Space.connectedSum 0) a b c
    zero_mul := fun a => LinearMap.map_zero₂ (Space.connectedSum 0) a
    mul_zero := fun a => map_zero (Space.connectedSum 0 a)
    mul_comm := fun a b => Space.connectedSum_comm a b }

/-- The product of the algebra of chord diagrams is the connected sum. -/
theorem Space.mul_eq_connectedSum (a b : Space R 1) : a * b = Space.connectedSum 0 a b :=
  rfl

/-- The unit of the algebra of chord diagrams is the class of the diagram without chords. -/
theorem Space.one_eq_of :
    (1 : Space R 1) = Space.of R (OnCircles.mk (fun _ => []) isCode_empty) :=
  rfl

/-- The algebra of chord diagrams on a circle is an algebra over the ring of coefficients. -/
instance Space.instAlgebra : Algebra R (Space R 1) :=
  Algebra.ofModule (fun r a b => LinearMap.map_smul₂ (Space.connectedSum 0) r a b)
    (fun r a b => map_smul (Space.connectedSum 0 a) r b)

/-- The product of chord diagrams adds the numbers of chords. -/
instance Space.instGradedMonoid : SetLike.GradedMonoid (Space.degree R 1) where
  one_mem := Space.of_empty_mem_degree
  mul_mem := fun _ _ _ _ ha hb => Space.connectedSum_mem_degree 0 ha hb

/-- The algebra of unframed chord diagrams on a circle: the product of two classes is their
connected sum, and the unit is the class of the diagram without chords. -/
instance ReducedSpace.instCommRing : CommRing (ReducedSpace R 1) :=
  { (inferInstance : AddCommGroup (ReducedSpace R 1)) with
    mul := fun a b => ReducedSpace.connectedSum 0 a b
    one := ReducedSpace.of R (OnCircles.mk (fun _ => []) isCode_empty)
    mul_assoc := fun a b c => ReducedSpace.connectedSum_assoc 0 a b c
    one_mul := fun a => ReducedSpace.connectedSum_of_empty 0 a
    mul_one := fun a =>
      (ReducedSpace.connectedSum_comm a _).trans (ReducedSpace.connectedSum_of_empty 0 a)
    left_distrib := fun a b c => map_add (ReducedSpace.connectedSum 0 a) b c
    right_distrib := fun a b c => LinearMap.map_add₂ (ReducedSpace.connectedSum 0) a b c
    zero_mul := fun a => LinearMap.map_zero₂ (ReducedSpace.connectedSum 0) a
    mul_zero := fun a => map_zero (ReducedSpace.connectedSum 0 a)
    mul_comm := fun a b => ReducedSpace.connectedSum_comm a b }

/-- The product of the algebra of unframed chord diagrams is the connected sum. -/
theorem ReducedSpace.mul_eq_connectedSum (a b : ReducedSpace R 1) :
    a * b = ReducedSpace.connectedSum 0 a b :=
  rfl

/-- The unit of the algebra of unframed chord diagrams is the class of the diagram without
chords. -/
theorem ReducedSpace.one_eq_of :
    (1 : ReducedSpace R 1) = ReducedSpace.of R (OnCircles.mk (fun _ => []) isCode_empty) :=
  rfl

/-- The algebra of unframed chord diagrams on a circle is an algebra over the ring of
coefficients. -/
instance ReducedSpace.instAlgebra : Algebra R (ReducedSpace R 1) :=
  Algebra.ofModule (fun r a b => LinearMap.map_smul₂ (ReducedSpace.connectedSum 0) r a b)
    (fun r a b => map_smul (ReducedSpace.connectedSum 0 a) r b)

/-- The product of unframed chord diagrams adds the numbers of chords. -/
instance ReducedSpace.instGradedMonoid : SetLike.GradedMonoid (ReducedSpace.degree R 1) where
  one_mem := ReducedSpace.of_empty_mem_degree
  mul_mem := fun _ _ _ _ ha hb => ReducedSpace.connectedSum_mem_degree 0 ha hb

end ChordDiagram

end
