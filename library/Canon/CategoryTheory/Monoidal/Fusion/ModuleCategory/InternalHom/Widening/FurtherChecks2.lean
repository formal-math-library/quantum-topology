import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.InternalHom
import Mathlib.CategoryTheory.Linear.LinearFunctor

namespace CategoryTheory

open MonoidalCategory

universe v₁ u₁ v₂ u₂

namespace MonoidalCategory.MonoidalLeftAction

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M] [HasInternalHom C M]

/-- When `C` and `M` are preadditive and `X ↦ X ⊙ₗ m` is additive, the transpose
`(X ⊙ₗ m ⟶ n) ≃ (X ⟶ Hom(m, n))` of the defining adjunction preserves sums.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 7.9.2.
Catalogue: qt-def-internal-hom-of-a-module-category. -/
theorem internalHomAdjunction_homEquiv_add [Preadditive C] [Preadditive M] (m : M)
    [(actionRight C m).Additive] (X : C) (n : M) (g g' : X ⊙ₗ m ⟶ n) :
    (internalHomAdjunction C m).homEquiv X n (g + g') =
      (internalHomAdjunction C m).homEquiv X n g +
        (internalHomAdjunction C m).homEquiv X n g' := by
  have key : ((internalHomAdjunction C m).homEquiv X n).symm
      ((internalHomAdjunction C m).homEquiv X n g +
        (internalHomAdjunction C m).homEquiv X n g') = g + g' := by
    rw [Adjunction.homEquiv_counit, Functor.map_add, Preadditive.add_comp,
      ← Adjunction.homEquiv_counit, ← Adjunction.homEquiv_counit]
    exact congrArg₂ (· + ·) (((internalHomAdjunction C m).homEquiv X n).symm_apply_apply g)
      (((internalHomAdjunction C m).homEquiv X n).symm_apply_apply g')
  exact ((Equiv.symm_apply_eq _).mp key).symm

/-- When `C` and `M` are `k`-linear and `X ↦ X ⊙ₗ m` is a `k`-linear functor, the transpose
`(X ⊙ₗ m ⟶ n) ≃ (X ⟶ Hom(m, n))` of the defining adjunction is a `k`-linear map: it preserves
sums and scalar multiples.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 7.9.2.
Catalogue: qt-def-internal-hom-of-a-module-category. -/
theorem internalHomAdjunction_homEquiv_isLinearMap {k : Type*} [Semiring k] [Preadditive C]
    [Preadditive M] [Linear k C] [Linear k M] (m : M) [(actionRight C m).Additive]
    [(actionRight C m).Linear k] (X : C) (n : M) :
    IsLinearMap k ((internalHomAdjunction C m).homEquiv X n) := by
  refine ⟨internalHomAdjunction_homEquiv_add C m X n, fun r g => ?_⟩
  have key : ((internalHomAdjunction C m).homEquiv X n).symm
      (r • (internalHomAdjunction C m).homEquiv X n g) = r • g := by
    rw [Adjunction.homEquiv_counit, Functor.map_smul, Linear.smul_comp,
      ← Adjunction.homEquiv_counit]
    exact congrArg (r • ·) (((internalHomAdjunction C m).homEquiv X n).symm_apply_apply g)
  exact ((Equiv.symm_apply_eq _).mp key).symm

/-- When `C` and `M` are `k`-linear and `X ↦ X ⊙ₗ m` is a `k`-linear functor, the transpose
`(X ⊙ₗ m ⟶ n) ≃ (X ⟶ Hom(m, n))` of the defining adjunction underlies a `k`-linear
isomorphism: the bijection of the definition is an isomorphism of `k`-modules.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 7.9.2.
Catalogue: qt-def-internal-hom-of-a-module-category. -/
theorem internalHomAdjunction_exists_linearEquiv {k : Type*} [Semiring k] [Preadditive C]
    [Preadditive M] [Linear k C] [Linear k M] (m : M) [(actionRight C m).Additive]
    [(actionRight C m).Linear k] (X : C) (n : M) :
    ∃ e : (X ⊙ₗ m ⟶ n) ≃ₗ[k] (X ⟶ (internalHomFunctor C m).obj n),
      ⇑e = (internalHomAdjunction C m).homEquiv X n :=
  ⟨{ (internalHomAdjunction_homEquiv_isLinearMap C m X n).mk' _ with
      invFun := ((internalHomAdjunction C m).homEquiv X n).symm
      left_inv := ((internalHomAdjunction C m).homEquiv X n).symm_apply_apply
      right_inv := ((internalHomAdjunction C m).homEquiv X n).apply_symm_apply }, rfl⟩

end MonoidalCategory.MonoidalLeftAction

end CategoryTheory
