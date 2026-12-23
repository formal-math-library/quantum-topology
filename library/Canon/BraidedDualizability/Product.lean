/-
Associativity and unit constraints of products of monoidal categories, as relations between
monoidal functors of two variables.
-/
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Coherent presentations of triple products and of products with a unit

In the Morita categories of tensor categories and of braided tensor categories the monoidal
product is the Deligne–Kelly product, which is given by presentations: monoidal functors of
two variables `(c, d) ↦ c ⊠ d` with a universal property. The following relations between
such functors are those that the statements of dualizability use.

* `BraidedDualizability.IsAssociatedProduct T₁₂ T₂₃ T T'`: `T` and `T'` present one category
  as `C₁ ⊠ (C₂ ⊠ C₃)` and as `(C₁ ⊠ C₂) ⊠ C₃`, identified by the associativity constraint.
* `BraidedDualizability.IsRightUnitProduct U`, `BraidedDualizability.IsLeftUnitProduct U`:
  `U` presents `C` as `C ⊠ V`, or as `V ⊠ C`, through a unit constraint.

Only the monoidal functors enter, so that tensor categories and braided tensor categories
share these relations.
-/

namespace BraidedDualizability

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

variable {C₁ C₂ C₃ E₁₂ E₂₃ W : Type*} [Category C₁] [Category C₂] [Category C₃] [Category E₁₂]
  [Category E₂₃] [Category W] [MonoidalCategory C₁] [MonoidalCategory C₂] [MonoidalCategory C₃]
  [MonoidalCategory E₁₂] [MonoidalCategory E₂₃] [MonoidalCategory W]

/-- The monoidal functors `T₁₂ : C₁ × C₂ ⥤ E₁₂`, `T' : E₁₂ × C₃ ⥤ W` and
`T₂₃ : C₂ × C₃ ⥤ E₂₃`, `T : C₁ × E₂₃ ⥤ W` bracket one product of three factors in the two
ways: there are isomorphisms `c₁ ⊠ (c₂ ⊠ c₃) ≅ (c₁ ⊠ c₂) ⊠ c₃` in `W`, natural in the three
variables, that respect the tensorators and the units of the four functors. -/
def IsAssociatedProduct (T₁₂ : C₁ × C₂ ⥤ E₁₂) (T₂₃ : C₂ × C₃ ⥤ E₂₃) (T : C₁ × E₂₃ ⥤ W)
    (T' : E₁₂ × C₃ ⥤ W) [T₁₂.Monoidal] [T₂₃.Monoidal] [T.Monoidal] [T'.Monoidal] : Prop :=
  ∃ φ : ∀ (c₁ : C₁) (c₂ : C₂) (c₃ : C₃),
      T.obj (c₁, T₂₃.obj (c₂, c₃)) ≅ T'.obj (T₁₂.obj (c₁, c₂), c₃),
    (∀ {c₁ c₁' : C₁} {c₂ c₂' : C₂} {c₃ c₃' : C₃} (f₁ : c₁ ⟶ c₁') (f₂ : c₂ ⟶ c₂')
        (f₃ : c₃ ⟶ c₃'),
        T.map (Prod.mkHom f₁ (T₂₃.map (Prod.mkHom f₂ f₃))) ≫ (φ c₁' c₂' c₃').hom =
          (φ c₁ c₂ c₃).hom ≫ T'.map (Prod.mkHom (T₁₂.map (Prod.mkHom f₁ f₂)) f₃)) ∧
    (∀ (c₁ c₁' : C₁) (c₂ c₂' : C₂) (c₃ c₃' : C₃),
        μ T (c₁, T₂₃.obj (c₂, c₃)) (c₁', T₂₃.obj (c₂', c₃')) ≫
            T.map (Prod.mkHom (𝟙 (c₁ ⊗ c₁')) (μ T₂₃ (c₂, c₃) (c₂', c₃'))) ≫
              (φ (c₁ ⊗ c₁') (c₂ ⊗ c₂') (c₃ ⊗ c₃')).hom =
          ((φ c₁ c₂ c₃).hom ⊗ₘ (φ c₁' c₂' c₃').hom) ≫
            μ T' (T₁₂.obj (c₁, c₂), c₃) (T₁₂.obj (c₁', c₂'), c₃') ≫
              T'.map (Prod.mkHom (μ T₁₂ (c₁, c₂) (c₁', c₂')) (𝟙 (c₃ ⊗ c₃')))) ∧
    ε T ≫ T.map (Prod.mkHom (𝟙 (𝟙_ C₁)) (ε T₂₃)) ≫ (φ (𝟙_ C₁) (𝟙_ C₂) (𝟙_ C₃)).hom =
      ε T' ≫ T'.map (Prod.mkHom (ε T₁₂) (𝟙 (𝟙_ C₃)))

variable {C V : Type*} [Category C] [Category V] [MonoidalCategory C] [MonoidalCategory V]

/-- The monoidal functor `U : C × V ⥤ C` is a right unit constraint: there are isomorphisms
`c ⊠ 𝟙 ≅ c`, natural in `c`, that respect the tensorator and the unit of `U`. In the cases
of use `V` is the category of vector spaces, the unit for the Deligne–Kelly product. -/
def IsRightUnitProduct (U : C × V ⥤ C) [U.Monoidal] : Prop :=
  ∃ ψ : ∀ c : C, U.obj (c, 𝟙_ V) ≅ c,
    (∀ {c c' : C} (f : c ⟶ c'),
        U.map (Prod.mkHom f (𝟙 (𝟙_ V))) ≫ (ψ c').hom = (ψ c).hom ≫ f) ∧
    (∀ c c' : C,
        μ U (c, 𝟙_ V) (c', 𝟙_ V) ≫ U.map (Prod.mkHom (𝟙 (c ⊗ c')) (λ_ (𝟙_ V)).hom) ≫
            (ψ (c ⊗ c')).hom =
          (ψ c).hom ⊗ₘ (ψ c').hom) ∧
    ε U ≫ (ψ (𝟙_ C)).hom = 𝟙 (𝟙_ C)

/-- The monoidal functor `U : V × C ⥤ C` is a left unit constraint: there are isomorphisms
`𝟙 ⊠ c ≅ c`, natural in `c`, that respect the tensorator and the unit of `U`. In the cases
of use `V` is the category of vector spaces, the unit for the Deligne–Kelly product. -/
def IsLeftUnitProduct (U : V × C ⥤ C) [U.Monoidal] : Prop :=
  ∃ ψ : ∀ c : C, U.obj (𝟙_ V, c) ≅ c,
    (∀ {c c' : C} (f : c ⟶ c'),
        U.map (Prod.mkHom (𝟙 (𝟙_ V)) f) ≫ (ψ c').hom = (ψ c).hom ≫ f) ∧
    (∀ c c' : C,
        μ U (𝟙_ V, c) (𝟙_ V, c') ≫ U.map (Prod.mkHom (λ_ (𝟙_ V)).hom (𝟙 (c ⊗ c'))) ≫
            (ψ (c ⊗ c')).hom =
          (ψ c).hom ⊗ₘ (ψ c').hom) ∧
    ε U ≫ (ψ (𝟙_ C)).hom = 𝟙 (𝟙_ C)

end BraidedDualizability
