import Canon.CategoryTheory.Monoidal.TensorCategory.Basic

universe u

namespace MonoidGradedVectFamilies

open CategoryTheory

/-- The morphisms `V ⟶ W` of `MonoidGradedVect k G` are the families of `ModuleCat k` morphisms
`V g ⟶ W g`, one for each `g : Additive G`. That these are the printed morphisms of `k-Vec_G`. -/
theorem monoidGradedVect_hom_eq (k : Type u) [Field k] (G : Type u)
    (V W : MonoidGradedVect k G) :
    (V ⟶ W) = ∀ g : Additive G, V g ⟶ W g :=
  rfl

end MonoidGradedVectFamilies
