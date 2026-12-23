import Canon.AlgebraicGeometry.Prestack.Morphism
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

universe u

open CategoryTheory MonoidalCategory

namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction

open scoped MonoidalLeftAction TensorProduct

/-- The currying inner Hom `M →ₗ[R] N` of `R`-modules, for `ModuleCat R` acting on itself.
-/
noncomputable def moduleCatInnerHom (R : Type u) [CommRing R] (M N : ModuleCat.{u} R) :
    InnerHom (C := ModuleCat.{u} R) M N (ModuleCat.of R (M →ₗ[R] N)) where
  homEquiv {_} :=
    { toFun := fun f => ModuleCat.ofHom (TensorProduct.lift f.hom)
      invFun := fun g => ModuleCat.ofHom (TensorProduct.curry g.hom)
      left_inv := fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => LinearMap.ext fun _ => rfl)
      right_inv := fun _ => ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl) }
  homEquiv_comp := fun _ _ => ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)

/-- Sanity (regime, the printed case, classically): for `ModuleCat R` acting on itself, the module
`M →ₗ[R] N` of linear maps is an inner Hom of `M`, `N`: `Hom(X, M →ₗ N) ≃ Hom(X ⊗ M, N)`, natural
in `X`.
Catalogue: rt-def-inner-hom-object-tensor-hom-comparison-map. -/
theorem nonempty_innerHom_moduleCat (R : Type u) [CommRing R] (M N : ModuleCat.{u} R) :
    Nonempty (InnerHom (C := ModuleCat.{u} R) M N (ModuleCat.of R (M →ₗ[R] N))) :=
  ⟨moduleCatInnerHom R M N⟩

/-- Sanity (regime, the printed case, classically): for `R`-modules the comparison
`F ⊗ Hom(M, N) → Hom(M, F ⊗ N)` of the source sends `x ⊗ φ` to
`m ↦ x ⊗ φ m`.
Catalogue: rt-def-inner-hom-object-tensor-hom-comparison-map. -/
theorem comparison_moduleCat (R : Type u) [CommRing R] (F M N : ModuleCat.{u} R) (x : F)
    (φ : M →ₗ[R] N) (m : M) :
    (InnerHom.comparison F (moduleCatInnerHom R M N) (moduleCatInnerHom R M (F ⊙ₗ N))).hom
      (x ⊗ₜ[R] φ) m = (x ⊗ₜ[R] φ m : F ⊗[R] N) :=
  rfl

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
