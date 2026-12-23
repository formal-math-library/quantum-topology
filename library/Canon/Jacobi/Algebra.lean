import Canon.Jacobi.Product
import Canon.Lemmas.Jacobi.ProductLaws
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.GradedMonoid

/-!
# The algebras of open and of closed Jacobi diagrams

The space `B` of open diagrams is a commutative algebra under disjoint union and the space `C` of
closed diagrams is a commutative algebra under connected sum; in both the unit is the class of the
empty diagram, and the parts of given degree form a grading of the product.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram

variable (k : Type*) [CommRing k] [Invertible (2 : k)]

/-- The ring of open diagrams: the product is the disjoint union, the unit is the class of the
empty diagram. -/
instance OpenSpace.instCommRing : CommRing (OpenSpace k) :=
  { (inferInstance : AddCommGroup (OpenSpace k)) with
    mul := fun a b => union k (fun _ : Unit => SiteKind.asterisk) () (Or.inl rfl) a b
    one := of k _ (empty Unit)
    left_distrib := fun a b c => map_add _ b c
    right_distrib := fun a b c => LinearMap.map_add₂ _ a b c
    zero_mul := fun a => LinearMap.map_zero₂ _ a
    mul_zero := fun a => map_zero _
    mul_assoc := fun a b c => union_union k _ () (Or.inl rfl) a b c
    one_mul := fun a => union_empty_left k _ () (Or.inl rfl) a
    mul_one := fun a => union_empty_right k a
    mul_comm := fun a b => union_comm k a b }

instance OpenSpace.instAlgebra : Algebra k (OpenSpace k) :=
  Algebra.ofModule (fun r a b => LinearMap.map_smul₂ _ r a b) (fun r _ b => map_smul _ r b)

instance OpenSpace.instGradedMonoid :
    SetLike.GradedMonoid (degreePart k (fun _ : Unit => SiteKind.asterisk)) where
  one_mem := of_empty_mem_degreePart k _
  mul_mem := fun _ _ _ _ ha hb => union_mem_degreePart k _ () (Or.inl rfl) ha hb

theorem OpenSpace.mul_def (a b : OpenSpace k) :
    a * b = union k (fun _ : Unit => SiteKind.asterisk) () (Or.inl rfl) a b :=
  rfl

theorem OpenSpace.one_def : (1 : OpenSpace k) = of k _ (empty Unit) :=
  rfl

theorem OpenSpace.of_mul_of (D E : TangleDiagram Unit) :
    (of k _ D : OpenSpace k) * of k _ E = of k _ (unionAt () D E) :=
  union_of_of k _ () _ D E

/-- The ring of closed diagrams: the product is the connected sum, the unit is the class of the
diagram without vertices. -/
instance ClosedSpace.instCommRing : CommRing (ClosedSpace k) :=
  { (inferInstance : AddCommGroup (ClosedSpace k)) with
    mul := fun a b => connSum k (fun _ : Unit => SiteKind.circle) () (Or.inr rfl) a b
    one := of k _ (empty Unit)
    left_distrib := fun a b c => map_add _ b c
    right_distrib := fun a b c => LinearMap.map_add₂ _ a b c
    zero_mul := fun a => LinearMap.map_zero₂ _ a
    mul_zero := fun a => map_zero _
    mul_assoc := fun a b c => connSum_connSum k _ () (Or.inr rfl) a b c
    one_mul := fun a => connSum_empty_left k _ () (Or.inr rfl) a
    mul_one := fun a => connSum_empty_right k a
    mul_comm := fun a b => connSum_comm k a b }

instance ClosedSpace.instAlgebra : Algebra k (ClosedSpace k) :=
  Algebra.ofModule (fun r a b => LinearMap.map_smul₂ _ r a b) (fun r _ b => map_smul _ r b)

instance ClosedSpace.instGradedMonoid :
    SetLike.GradedMonoid (degreePart k (fun _ : Unit => SiteKind.circle)) where
  one_mem := of_empty_mem_degreePart k _
  mul_mem := fun _ _ _ _ ha hb => connSum_mem_degreePart k _ () (Or.inr rfl) ha hb

theorem ClosedSpace.mul_def (a b : ClosedSpace k) :
    a * b = connSum k (fun _ : Unit => SiteKind.circle) () (Or.inr rfl) a b :=
  rfl

theorem ClosedSpace.one_def : (1 : ClosedSpace k) = of k _ (empty Unit) :=
  rfl

theorem ClosedSpace.of_mul_of (D E : TangleDiagram Unit) :
    (of k _ D : ClosedSpace k) * of k _ E = of k _ (unionAt () D E) :=
  connSum_of_of k _ () _ D E

end Jacobi
