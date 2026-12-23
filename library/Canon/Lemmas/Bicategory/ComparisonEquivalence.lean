/-
The components of the comparison of a monoidal homomorphism.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Homomorphism

/-!
# The comparison of a monoidal homomorphism

The 1-cells that compare the images of tensor products with the tensor products of the images are
equivalences.

## Main results

* `CategoryTheory.Bicategory.MonoidalHomomorphismData.isEquivalence_χApp`: the components.
-/

open CategoryTheory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

universe w₂ w₃ v₂ v₃ u₂ u₃

namespace CategoryTheory.Bicategory.MonoidalHomomorphismData

variable {M' : Type u₂} [Bicategory.{w₂, v₂} M'] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {S' : TensorAssociator M'} {T : TensorAssociator N} {U' : TensorUnit S'} {V : TensorUnit T}
  {G : MonoidalHomomorphismData V U'}

/-- A component of the comparison of a homomorphism is an equivalence. -/
theorem isEquivalence_χApp (A B : N) : Bicategory.IsEquivalence (G.χApp A B) :=
  ⟨G.χ.inv.app (A, B),
    ⟨{ hom := G.χ.unit.hom.as.app (A, B)
       inv := G.χ.unit.inv.as.app (A, B)
       hom_inv_id := congrArg (fun m => m.as.app (A, B)) G.χ.unit.hom_inv_id
       inv_hom_id := congrArg (fun m => m.as.app (A, B)) G.χ.unit.inv_hom_id }⟩,
    ⟨{ hom := G.χ.counit.hom.as.app (A, B)
       inv := G.χ.counit.inv.as.app (A, B)
       hom_inv_id := congrArg (fun m => m.as.app (A, B)) G.χ.counit.hom_inv_id
       inv_hom_id := congrArg (fun m => m.as.app (A, B)) G.χ.counit.inv_hom_id }⟩⟩

end CategoryTheory.Bicategory.MonoidalHomomorphismData
