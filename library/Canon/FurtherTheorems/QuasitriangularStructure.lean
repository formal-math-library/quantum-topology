/-
Quasitriangular structures for a product and a coproduct on the same space.
-/
import Canon.Hopf.Quasitriangular
import Mathlib.RingTheory.Bialgebra.Equiv

/-!
# Quasitriangular structures for a product and a coproduct

A quasitriangular Hopf algebra is a Hopf algebra with a universal R-matrix.  When only a coproduct
and an element `R` are given, one may ask for which products on the same space they make up a
quasitriangular Hopf algebra.  So let `A` be an algebra that is also a coalgebra, where nothing is
known about the two together.

## Main definition

* `FurtherTheorems.IsQuasitriangularStructure k R`: with its product and its coproduct `A` is a Hopf
  algebra, and `R` is a universal R-matrix of it.
-/

open TensorProduct

universe u v

namespace FurtherTheorems

/-- Let `A` be an algebra that is also a coalgebra.  An element `R` of `A ⊗ A` is a
**quasitriangular structure** on `A` when `A`, with this product and this coproduct, is a Hopf
algebra and `R` is a universal R-matrix of it.  In other words, an isomorphism `φ` of algebras and
of coalgebras takes `A` to a Hopf algebra `B` and `R` to a universal R-matrix of `B`.

See more: egno-tensor-categories p.215
See more: egno-tensor-categories p.216 -/
def IsQuasitriangularStructure (k : Type u) {A : Type v} [CommRing k] [Ring A] [Algebra k A]
    [Coalgebra k A] (R : A ⊗[k] A) : Prop :=
  ∃ (B : Type v) (_ : Ring B) (_ : HopfAlgebra k B) (φ : A ≃ₐc[k] B),
    Hopf.IsUniversalRMatrix k (TensorProduct.map (φ : A →ₗ[k] B) (φ : A →ₗ[k] B) R)

end FurtherTheorems
