import Canon.AlgebraicTopology.TQFT.ModularFunctor.PartitionFunction
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Slicing
import Mathlib.LinearAlgebra.PiTensorProduct.Basic


open ExtendedSurface ModularFunctor.LabelSet TensorProduct
open scoped DirectSum

noncomputable section

namespace ModularFunctor

variable {L : Type} [ModularFunctor.LabelSet L]

variable [Finite L]

abbrev _root_.PreModularFunctor.annulusStackSpace (V : PreModularFunctor L)
    (A : StandardSurface 2) {ι : Type} (l : ι → L) : Type :=
  ⨂[ℂ] i, ((V.space (A.labeled ![(l i), (dual (l i))])) : Type)

def _root_.PreModularFunctor.annulusStackElement (V : PreModularFunctor L)
    (A : StandardSurface 2) (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) {ι : Type} (l : ι → L) :
    V.annulusStackSpace A l :=
  ⨂ₜ[ℂ] i, β (l i)

def trivialSliceValue (V : ModularFunctor L) (A : StandardSurface 2)
    (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) {Y₀ Y₁ : ExtendedSurface}
    (f : ExtendedMorphism Y₀ Y₁) (σ : Y₀.boundaryIndex ≃ Y₁.boundaryIndex)
    (F : ∀ l : Y₀.boundaryIndex → L,
      {F : LabeledExtendedSurface.Hom (⟨Y₀, l⟩ : LabeledExtendedSurface L) ⟨Y₁, l ∘ σ.symm⟩ //
        F.toExtendedMorphism = f}) :
    (⨁ (l : Y₀.boundaryIndex → L), V.space ⟨Y₀, l⟩) →ₗ[ℂ]
      ⨁ (l : Y₀.boundaryIndex → L), V.annulusStackSpace A l ⊗[ℂ] V.space ⟨Y₁, l ∘ σ.symm⟩ :=
  DirectSum.lmap fun l =>
    TensorProduct.mk ℂ _ _ (V.annulusStackElement A β l) ∘ₗ (V.map (F l).1).toLinearMap

def zeroHandleSliceValue (V : ModularFunctor L) (A : StandardSurface 2)
    (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) (D : StandardSurface 1) (β₁ : (V.space (D.labeled (fun _ => one))))
    (Y : ExtendedSurface) :
    (⨁ (l : Y.boundaryIndex → L), V.space ⟨Y, l⟩) →ₗ[ℂ] ⨁ (l : Y.boundaryIndex → L),
      V.annulusStackSpace A l ⊗[ℂ] V.space ⟨Y, l⟩ ⊗[ℂ] (V.space (D.labeled (fun _ => one))) ⊗[ℂ] (V.space (D.labeled (fun _ => one))) :=
  DirectSum.lmap fun l => (TensorProduct.mk ℂ _ _).flip β₁ ∘ₗ (TensorProduct.mk ℂ _ _).flip β₁ ∘ₗ
    TensorProduct.mk ℂ _ _ (V.annulusStackElement A β l)

def oneHandleSliceValue (V : ModularFunctor L) (A : StandardSurface 2)
    (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) {ι : Type} (Y' : ExtendedSurface)
    (κ : Y'.boundaryIndex ≃ ι ⊕ Fin 2) :
    (⨁ (l : ι → L), V.space ⟨Y', Sum.elim l ![(one : L), one] ∘ κ⟩) →ₗ[ℂ] ⨁ (l : ι → L),
      V.annulusStackSpace A l ⊗[ℂ] V.space ⟨Y', Sum.elim l ![(one : L), one] ∘ κ⟩ ⊗[ℂ]
        (V.space (A.labeled ![one, (dual one)])) :=
  DirectSum.lmap fun l => (TensorProduct.mk ℂ _ _).flip (β one) ∘ₗ
    TensorProduct.mk ℂ _ _ (V.annulusStackElement A β l)

def twoHandleSliceValue (V : ModularFunctor.WithDuality L) (A : StandardSurface 2)
    (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) (D : StandardSurface 1) (β₁ : (V.space (D.labeled (fun _ => one))))
    {ι : Type} (Y' : ExtendedSurface) (κ : Y'.boundaryIndex ≃ ι ⊕ Fin 2) :
    (⨁ (l : ι → L), ⨁ (a : L), V.space ⟨Y', Sum.elim l ![a, dual a] ∘ κ⟩) →ₗ[ℂ]
      ⨁ (l : ι → L), V.annulusStackSpace A l ⊗[ℂ] V.space ⟨Y', Sum.elim l ![one, dual one] ∘ κ⟩
        ⊗[ℂ] (V.space (D.labeled (fun _ => one))) ⊗[ℂ] (V.space (D.labeled (fun _ => one))) :=
  DirectSum.lmap fun l => ((↑(V.duality.S one)⁻¹ : ℂ) • ((TensorProduct.mk ℂ _ _).flip β₁ ∘ₗ
    (TensorProduct.mk ℂ _ _).flip β₁ ∘ₗ TensorProduct.mk ℂ _ _ (V.annulusStackElement A β l))) ∘ₗ
      DirectSum.component ℂ L (fun a => V.space ⟨Y', Sum.elim l ![a, dual a] ∘ κ⟩) one

def threeHandleSliceValue (V : ModularFunctor.WithDuality L) (A : StandardSurface 2)
    (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) (Y' : ExtendedSurface) :
    (⨁ (l : Y'.boundaryIndex → L), V.space ⟨Y', l⟩) →ₗ[ℂ]
      ⨁ (l : Y'.boundaryIndex → L), V.annulusStackSpace A l ⊗[ℂ] V.space ⟨Y', l⟩ :=
  DirectSum.lmap fun l =>
    (V.duality.S one : ℂ) • TensorProduct.mk ℂ _ _ (V.annulusStackElement A β l)

end ModularFunctor
