import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.Data.Finset.Basic

/-!
# Maps out of tensor products of simplicial modules

A natural family of bilinear maps gives a map out of the tensor product of simplicial modules, and
such maps are determined on pure tensors.

## Main definitions and results

* `SimplicialDifferential.bilinearHom`, with `bilinearHom_tmul`.
* `SimplicialDifferential.tensor_hom_ext`, `tensorHom_app_tmul`, `whiskerRight_app_tmul`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory TensorProduct

namespace SimplicialDifferential

variable {A : SimplicialObject CommRingCat.{u}}
  {K L K' L' T : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)}

/-- A map out of a tensor product is determined on pure tensors. -/
theorem tensor_hom_ext {f g : K ⊗ L ⟶ T}
    (h : ∀ (n : SimplexCategoryᵒᵖ) (x : K.obj n) (y : L.obj n),
      f.app n (x ⊗ₜ[A.obj n] y) = g.app n (x ⊗ₜ[A.obj n] y)) : f = g :=
  PresheafOfModules.hom_ext fun n =>
    ModuleCat.MonoidalCategory.tensor_ext (R := A.obj n) fun x y => h n x y

theorem tensorHom_app_tmul (f : K ⟶ K') (g : L ⟶ L') (n : SimplexCategoryᵒᵖ) (x : K.obj n)
    (y : L.obj n) :
    (f ⊗ₘ g).app n (x ⊗ₜ[A.obj n] y) = f.app n x ⊗ₜ[A.obj n] g.app n y :=
  rfl

theorem whiskerRight_app_tmul (f : K ⟶ K') (n : SimplexCategoryᵒᵖ) (x : K.obj n) (y : L.obj n) :
    (f ▷ L).app n (x ⊗ₜ[A.obj n] y) = f.app n x ⊗ₜ[A.obj n] y :=
  rfl

theorem braiding_app_tmul (n : SimplexCategoryᵒᵖ) (x : K.obj n) (y : L.obj n) :
    (β_ K L).hom.app n (x ⊗ₜ[A.obj n] y) = y ⊗ₜ[A.obj n] x :=
  rfl

variable (β : ∀ n : SimplexCategoryᵒᵖ, K.obj n → L.obj n → T.obj n)
  (add_left : ∀ n x x' y, β n (x + x') y = β n x y + β n x' y)
  (smul_left : ∀ n (r : A.obj n) x y, β n (r • x) y = r • β n x y)
  (add_right : ∀ n x y y', β n x (y + y') = β n x y + β n x y')
  (smul_right : ∀ n (r : A.obj n) x y, β n x (r • y) = r • β n x y)
  (natural : ∀ {n l : SimplexCategoryᵒᵖ} (f : n ⟶ l) x y,
    T.map f (β n x y) = β l (K.map f x) (L.map f y))

/-- The map out of a tensor product given by a natural family of bilinear maps. -/
noncomputable def bilinearHom : K ⊗ L ⟶ T where
  app n := ModuleCat.MonoidalCategory.tensorLift (R := A.obj n) (M₁ := K.obj n) (M₂ := L.obj n)
    (M₃ := T.obj n) (β n) (add_left n) (smul_left n) (add_right n) (smul_right n)
  naturality {n _} f := ModuleCat.MonoidalCategory.tensor_ext (R := A.obj n) fun x y =>
    (natural f x y).symm

theorem bilinearHom_tmul (n : SimplexCategoryᵒᵖ) (x : K.obj n) (y : L.obj n) :
    (bilinearHom β add_left smul_left add_right smul_right natural).app n (x ⊗ₜ[A.obj n] y) =
      β n x y :=
  rfl

end SimplicialDifferential
