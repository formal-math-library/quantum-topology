import Canon.Lemmas.TensorCat.ProdBraided
import Canon.Lemmas.TensorCat.SymmetricFrobeniusModels
import Canon.TensorCat.Deligne
import Canon.TensorCat.ProdBraided
import Canon.TensorCat.ProdTwist
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.LinearAlgebra.Contraction

/-!
# Vector spaces as the product of two copies of themselves

The tensor product exhibits the finite-dimensional rational vector spaces as the Deligne product
of two copies of themselves, braided also for the reversed braiding of the second copy.
-/

open CategoryTheory MonoidalCategory TensorCat
open scoped TensorProduct

noncomputable section

namespace DefectTQFT.RTDefect

/-- The finite-dimensional rational vector spaces. -/
abbrev Vec : Type 1 := FGModuleCat.{0} ℚ

/-- The morphisms of vector spaces are the linear maps. -/
def vecHomEquiv (X Y : Vec) : (X ⟶ Y) ≃ₗ[ℚ] (X →ₗ[ℚ] Y) where
  toFun f := f.hom.hom
  invFun f := FGModuleCat.ofHom f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The tensor product is a Deligne product of vector spaces. -/
theorem isDeligneProduct_tensor_vec : IsDeligneProduct ℚ (tensor Vec) where
  hasFiniteBiproducts := Limits.HasFiniteBiproducts.of_hasFiniteProducts
  exists_homEquiv X X' Y Y' :=
    ⟨((TensorProduct.congr (vecHomEquiv X X') (vecHomEquiv Y Y')).trans
        (homTensorHomEquiv ℚ X Y X' Y')).trans (vecHomEquiv (X ⊗ Y) (X' ⊗ Y')).symm, fun f g => by
      refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext ?_)
      change homTensorHomEquiv ℚ X Y X' Y' (f.hom.hom ⊗ₜ[ℚ] g.hom.hom) = _
      rw [homTensorHomEquiv_apply, TensorProduct.homTensorHomMap_apply]
      rfl⟩
  exists_biproduct Z := by
    refine ⟨1, fun _ => Z, fun _ => 𝟙_ Vec,
      { pt := Z
        π := fun _ => (ρ_ Z).inv
        ι := fun _ => (ρ_ Z).hom
        ι_π := fun j j' => ?_ }, ⟨Limits.isBilimitOfTotal _ ?_⟩, ⟨Iso.refl Z⟩⟩
    · rw [dif_pos (Subsingleton.elim j j')]
      obtain rfl := Subsingleton.elim j j'
      exact (ρ_ Z).hom_inv_id
    · rw [Fin.sum_univ_one]
      exact (ρ_ Z).inv_hom_id

/-- For vector spaces the tensor product is braided for the reversed second braiding. -/
theorem isProdBraided_tensor_vec :
    letI := reverseBraiding Vec
    @IsProdBraided Vec _ _ _ Vec _ _ (reverseBraiding Vec) Vec _ _ _ (tensor Vec) _ := by
  intro X X' Y Y'
  have h := tensor_braiding_iff.2
    (fun A B => SymmetricCategory.symmetry (C := Vec) A B) X X' Y Y'
  refine Eq.trans ?_ h
  refine congrArg (fun b => Functor.LaxMonoidal.μ (tensor Vec) (X, Y) (X', Y') ≫
    (tensor Vec).map (Prod.mkHom (β_ X X').hom b)) ?_
  exact (SymmetricCategory.braiding_swap_eq_inv_braiding Y' Y).symm

end DefectTQFT.RTDefect

end
