/-
The composition map on multiplicity spaces of a linear monoidal category.
-/
import Canon.CategoryTheory.Monoidal.Fusion.Multiplicity
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# The composition map on multiplicity spaces

For objects `U₁, …, U_r` of a monoidal category that is linear over a field `k`, the multiplicity
space is `⟨U₁, …, U_r⟩ = Hom(𝟙, U₁ ⊗ ⋯ ⊗ U_r)`.  Two multiplicity spaces of which the first ends
in an object `X` and the second begins with its dual `X*` are composed along `X`: the two
morphisms are tensored and the adjacent factors `X ⊗ X*` are removed by the evaluation.

## Main definitions

* `CategoryTheory.MonoidalCategory.multiplicityComposition`: the linear map
  `⟨V₁, …, V_n, X⟩ ⊗ ⟨X*, W₁, …, W_m⟩ → ⟨V₁, …, V_n, W₁, …, W_m⟩`, `φ ⊗ ψ ↦ φ ∘_X ψ`.
-/

namespace CategoryTheory.MonoidalCategory

open TensorProduct

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The regrouping of the tensor product of a concatenated list of objects,
`U₁ ⊗ ⋯ ⊗ U_n ⊗ U'₁ ⊗ ⋯ ⊗ U'_m ≅ (U₁ ⊗ ⋯ ⊗ U_n) ⊗ (U'₁ ⊗ ⋯ ⊗ U'_m)`, made of associators and
unit isomorphisms only. -/
def tensorListConcat : (l l' : List C) → tensorList (l ++ l') ≅ tensorList l ⊗ tensorList l'
  | [], l' => (λ_ (tensorList l')).symm
  | [a], [] => (ρ_ a).symm
  | [_], _ :: _ => Iso.refl _
  | a :: b :: l, l' => whiskerLeftIso a (tensorListConcat (b :: l) l') ≪≫
      (α_ a (tensorList (b :: l)) (tensorList l')).symm

variable [Preadditive C] [MonoidalPreadditive C]

/-- The composite `φ ∘_X ψ : 𝟙 ⟶ V₁ ⊗ ⋯ ⊗ V_n ⊗ W₁ ⊗ ⋯ ⊗ W_m` of `φ : 𝟙 ⟶ V₁ ⊗ ⋯ ⊗ V_n ⊗ X` and
`ψ : 𝟙 ⟶ X* ⊗ W₁ ⊗ ⋯ ⊗ W_m`: the tensor product `φ ⊗ ψ`, read from `𝟙 ≅ 𝟙 ⊗ 𝟙`, followed by the
evaluation `X ⊗ X* ⟶ 𝟙` on the two adjacent middle factors, the identity on all the others, and
the unit isomorphism that removes the unit object left behind. -/
def multiplicityContract (V W : List C) (X : C) [HasLeftDual X]
    (φ : 𝟙_ C ⟶ tensorList (V ++ [X])) (ψ : 𝟙_ C ⟶ tensorList ((ᘁX : C) :: W)) :
    𝟙_ C ⟶ tensorList (V ++ W) :=
  (λ_ (𝟙_ C)).inv ≫ (φ ⊗ₘ ψ) ≫
    ((tensorListConcat V [X]).hom ⊗ₘ (tensorListConcat [(ᘁX : C)] W).hom) ≫
    (α_ (tensorList V) X ((ᘁX : C) ⊗ tensorList W)).hom ≫
    tensorList V ◁ (α_ X (ᘁX : C) (tensorList W)).inv ≫
    tensorList V ◁ (ε_ (ᘁX : C) X ▷ tensorList W) ≫
    tensorList V ◁ (λ_ (tensorList W)).hom ≫
    (tensorListConcat V W).inv

theorem multiplicityContract_add_left (V W : List C) (X : C) [HasLeftDual X]
    (φ φ' : 𝟙_ C ⟶ tensorList (V ++ [X])) (ψ : 𝟙_ C ⟶ tensorList ((ᘁX : C) :: W)) :
    multiplicityContract V W X (φ + φ') ψ =
      multiplicityContract V W X φ ψ + multiplicityContract V W X φ' ψ := by
  simp only [multiplicityContract, tensorHom_def, MonoidalPreadditive.add_whiskerRight,
    Preadditive.add_comp, Preadditive.comp_add, Category.assoc]

theorem multiplicityContract_add_right (V W : List C) (X : C) [HasLeftDual X]
    (φ : 𝟙_ C ⟶ tensorList (V ++ [X])) (ψ ψ' : 𝟙_ C ⟶ tensorList ((ᘁX : C) :: W)) :
    multiplicityContract V W X φ (ψ + ψ') =
      multiplicityContract V W X φ ψ + multiplicityContract V W X φ ψ' := by
  simp only [multiplicityContract, tensorHom_def, MonoidalPreadditive.whiskerLeft_add,
    Preadditive.add_comp, Preadditive.comp_add, Category.assoc]

variable (k : Type w) [Field k] [Linear k C] [MonoidalLinear k C]

theorem multiplicityContract_smul_left (V W : List C) (X : C) [HasLeftDual X] (c : k)
    (φ : 𝟙_ C ⟶ tensorList (V ++ [X])) (ψ : 𝟙_ C ⟶ tensorList ((ᘁX : C) :: W)) :
    multiplicityContract V W X (c • φ) ψ = c • multiplicityContract V W X φ ψ := by
  simp only [multiplicityContract, tensorHom_def, MonoidalLinear.smul_whiskerRight,
    Linear.smul_comp, Linear.comp_smul, Category.assoc]

theorem multiplicityContract_smul_right (V W : List C) (X : C) [HasLeftDual X] (c : k)
    (φ : 𝟙_ C ⟶ tensorList (V ++ [X])) (ψ : 𝟙_ C ⟶ tensorList ((ᘁX : C) :: W)) :
    multiplicityContract V W X φ (c • ψ) = c • multiplicityContract V W X φ ψ := by
  simp only [multiplicityContract, tensorHom_def, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, Category.assoc]

/-- The composition map on multiplicity spaces along an object `X` with dual `X*`: the
`k`-linear map
`⟨V₁, …, V_n, X⟩ ⊗_k ⟨X*, W₁, …, W_m⟩ → ⟨V₁, …, V_n, W₁, …, W_m⟩`, `φ ⊗ ψ ↦ φ ∘_X ψ`,
where `⟨U₁, …, U_r⟩ = Hom(𝟙, U₁ ⊗ ⋯ ⊗ U_r)` and `φ ∘_X ψ` is `φ ⊗ ψ : 𝟙 ≅ 𝟙 ⊗ 𝟙 ⟶
V₁ ⊗ ⋯ ⊗ V_n ⊗ X ⊗ X* ⊗ W₁ ⊗ ⋯ ⊗ W_m` followed by the evaluation `ev_X : X ⊗ X* ⟶ 𝟙` on the
adjacent factors `X ⊗ X*`, the identity on the other factors, and the unit isomorphism.  The
lists `V` and `W` may be empty.

See more: kirillov-balsam-turaev-viro-extended-tqft p.3
Convention: `X*` is Mathlib's left dual `ᘁX`, the dual whose evaluation `ε_ (ᘁX) X` goes from `X ⊗ ᘁX` to the unit as `ev_X` does in the source; iterated tensor products are bracketed to the right, the empty one being the unit object (`tensorList`); the category is any monoidal category linear over the field `k` and `X` any object with a left dual, no rigidity, pivotal structure or finiteness being used. -/
def multiplicityComposition (V W : List C) (X : C) [HasLeftDual X] :
    (𝟙_ C ⟶ tensorList (V ++ [X])) ⊗[k] (𝟙_ C ⟶ tensorList ((ᘁX : C) :: W)) →ₗ[k]
      (𝟙_ C ⟶ tensorList (V ++ W)) :=
  TensorProduct.lift
    (LinearMap.mk₂ k (multiplicityContract V W X)
      (multiplicityContract_add_left V W X) (multiplicityContract_smul_left k V W X)
      (multiplicityContract_add_right V W X) (multiplicityContract_smul_right k V W X))

end CategoryTheory.MonoidalCategory
