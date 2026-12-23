/-
Rotation invariance of the vertices of the network of a symmetric Frobenius algebra.
-/
import Canon.Lemmas.DefectTQFT.FRS.FrobeniusNetwork
import Canon.Lemmas.TensorCat.FRS.SymmetricPairing

/-!
# Rotations of the network

For a ribbon structure `θ`, moving the first leg of an element `1 ⟶ A ⊗ X` to the last place is
the braiding followed by the twist of that leg.  A symmetric Frobenius object has an invariant
pairing and copairing.

## Main results

* `DefectTQFT.FrobeniusNetwork.pairing_braiding_twist`: the pairing is invariant.
* `DefectTQFT.FrobeniusNetwork.copairing_braiding_twist`: the copairing is invariant.
-/

universe w v u

open CategoryTheory MonoidalCategory MonObj ComonObj

namespace DefectTQFT.FrobeniusNetwork

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The first leg of an element moved to the last place, around the back. -/
def rotate (θ : 𝟭 C ≅ 𝟭 C) {A X : C} (f : 𝟙_ C ⟶ A ⊗ X) : 𝟙_ C ⟶ X ⊗ A :=
  f ≫ (β_ A X).hom ≫ X ◁ θ.hom.app A

variable [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (A : C) [FrobeniusObj A]

/-- The pairing of a symmetric Frobenius object is invariant under the twist and the braiding:
the two ways of placing the fragment on an edge agree. -/
theorem pairing_braiding_twist (hθ : TensorCat.IsRibbon θ)
    (hs : TensorCat.IsSymmetricAlgebra A θ ε[A]) :
    θ.hom.app A ▷ A ≫ (β_ A A).hom ≫ pairing A = pairing A :=
  TensorCat.app_whiskerRight_comp_braiding_comp_of_symmetric hθ A ε[A] hs

/-- The copairing of a symmetric Frobenius object is invariant under the braiding followed by the
twist of either leg. -/
theorem copairing_braiding_twist (hθ : TensorCat.IsRibbon θ)
    (hs : TensorCat.IsSymmetricAlgebra A θ ε[A]) :
    copairing A ≫ (β_ A A).hom ≫ A ◁ θ.hom.app A = copairing A ∧
      copairing A ≫ (β_ A A).hom ≫ θ.hom.app A ▷ A = copairing A := by
  refine hθ.copairing_braiding_twist (pairing_braiding_twist A hθ hs)
    (copairing_whiskerRight_pairing A) ?_
  rw [reassoc_of% whiskerLeft_copairing_pairing A, Iso.inv_hom_id_assoc, Iso.inv_hom_id]

end DefectTQFT.FrobeniusNetwork
