import Canon.Jacobi.Stack
import Canon.Lemmas.Jacobi.StackLaws
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.GradedMonoid

/-!
# The algebra of Jacobi diagrams on strands

The space of Jacobi diagrams on a skeleton of strands is an algebra under the stacking product;
the unit is the class of the empty diagram, and the parts of given degree form a grading of the
product. For `n` strands this is the algebra of diagrams for string links on `n` strands.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open TangleDiagram

variable (k : Type*) [CommRing k] (S : Type)

/-- The ring of Jacobi diagrams on the strands `S`: the product is the stacking product, the unit
is the class of the empty diagram. -/
instance strandRing : Ring (TangleSpace k (fun _ : S => SiteKind.interval)) :=
  { (inferInstance : AddCommGroup (TangleSpace k (fun _ : S => SiteKind.interval))) with
    mul := fun a b => stack k _ (fun _ => Or.inl rfl) a b
    one := of k _ (empty S)
    left_distrib := fun a b c => map_add _ b c
    right_distrib := fun a b c => LinearMap.map_add₂ _ a b c
    zero_mul := fun a => LinearMap.map_zero₂ _ a
    mul_zero := fun a => map_zero _
    mul_assoc := fun a b c => stack_assoc k _ _ a b c
    one_mul := fun a => stack_empty_left k _ _ a
    mul_one := fun a => stack_empty_right k _ _ a }

instance strandAlgebra : Algebra k (TangleSpace k (fun _ : S => SiteKind.interval)) :=
  Algebra.ofModule (fun r a b => LinearMap.map_smul₂ _ r a b) (fun r _ b => map_smul _ r b)

instance strandGradedMonoid :
    SetLike.GradedMonoid (degreePart k (fun _ : S => SiteKind.interval)) where
  one_mem := of_empty_mem_degreePart k _
  mul_mem := fun _ _ _ _ ha hb => stack_mem_degreePart k _ _ ha hb

end TangleSpace

end Jacobi

end
