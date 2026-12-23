import Canon.CategoryTheory.Monoidal.Fusion.Multiplicity
import Mathlib.LinearAlgebra.TensorProduct.Basic

namespace CategoryTheory.MonoidalCategory

open scoped TensorProduct

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- The composition map of (1.4) read on the tensor product of the two multiplicity spaces:
`TensorProduct.lift (compositionMap k V W X)` sends `φ ⊗ ψ` to
`φ ∘_X ψ = ev_X ∘ (φ ⊗ ψ)`, with `ev_X = ε_ (ᘁX) X : X ⊗ ᘁX ⟶ 𝟙` contracting the adjacent
strands `X ⊗ ᘁX`, the tensor products rebracketed by `tensorListAppendIso` and the associators.
See more: kirillov-balsam-turaev-viro-extended-tqft, Equation (1.4).
Catalogue: qt-con-composition-map-on-multiplicity-spaces. -/
theorem compositionMap_lift_tmul (V W : List C) (X : C) [HasLeftDual X]
    (φ : MultiplicitySpace (V ++ [X])) (ψ : MultiplicitySpace ((ᘁX : C) :: W)) :
    TensorProduct.lift (compositionMap k V W X) (φ ⊗ₜ[k] ψ) = (λ_ (𝟙_ C)).inv ≫
      ((φ ≫ (tensorListAppendIso V [X]).hom) ⊗ₘ (ψ ≫ (tensorListAppendIso [(ᘁX : C)] W).hom)) ≫
      (α_ (tensorList V) X ((ᘁX : C) ⊗ tensorList W)).hom ≫
      tensorList V ◁ (α_ X (ᘁX : C) (tensorList W)).inv ≫
      tensorList V ◁ (ε_ (ᘁX : C) X ▷ tensorList W) ≫ tensorList V ◁ (λ_ (tensorList W)).hom ≫
      (tensorListAppendIso V W).inv := by
  rw [TensorProduct.lift.tmul]
  rfl

/-- `TensorProduct.lift (compositionMap k V W X)` is the printed linear map of (1.4) on the
tensor product `⟨V₁, …, Vₙ, X⟩ ⊗ ⟨X*, W₁, …, Wₘ⟩`: a `k`-linear map `f` on the tensor product
equals it exactly when `f (φ ⊗ ψ) = ev_X ∘ (φ ⊗ ψ)` for all `φ`, `ψ`, with
`ev_X = ε_ (ᘁX) X : X ⊗ ᘁX ⟶ 𝟙` and the rebracketing of `compositionMap_lift_tmul`.
See more: kirillov-balsam-turaev-viro-extended-tqft, Equation (1.4).
Catalogue: qt-con-composition-map-on-multiplicity-spaces. -/
theorem eq_lift_compositionMap_iff (V W : List C) (X : C) [HasLeftDual X]
    (f : MultiplicitySpace (V ++ [X]) ⊗[k] MultiplicitySpace ((ᘁX : C) :: W) →ₗ[k]
      MultiplicitySpace (V ++ W)) :
    f = TensorProduct.lift (compositionMap k V W X) ↔
      ∀ (φ : MultiplicitySpace (V ++ [X])) (ψ : MultiplicitySpace ((ᘁX : C) :: W)),
        f (φ ⊗ₜ[k] ψ) = (λ_ (𝟙_ C)).inv ≫
          ((φ ≫ (tensorListAppendIso V [X]).hom) ⊗ₘ
            (ψ ≫ (tensorListAppendIso [(ᘁX : C)] W).hom)) ≫
          (α_ (tensorList V) X ((ᘁX : C) ⊗ tensorList W)).hom ≫
          tensorList V ◁ (α_ X (ᘁX : C) (tensorList W)).inv ≫
          tensorList V ◁ (ε_ (ᘁX : C) X ▷ tensorList W) ≫
          tensorList V ◁ (λ_ (tensorList W)).hom ≫ (tensorListAppendIso V W).inv := by
  constructor
  · rintro rfl φ ψ
    exact compositionMap_lift_tmul k V W X φ ψ
  · intro h
    exact TensorProduct.ext' fun φ ψ => (h φ ψ).trans (compositionMap_lift_tmul k V W X φ ψ).symm

end CategoryTheory.MonoidalCategory
