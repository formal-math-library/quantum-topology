import Canon.AlgebraicTopology.TQFT.ModularFunctor.SliceValue
import Mathlib.LinearAlgebra.Coevaluation


open ExtendedSurface ModularFunctor.LabelSet TensorProduct
open scoped DirectSum

noncomputable section

namespace ModularFunctor

variable {L : Type} [ModularFunctor.LabelSet L] [Finite L]

def bottomZeroSliceValue (V : ModularFunctor L) (A : StandardSurface 2)
    (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) (D : StandardSurface 1) (β₁ : (V.space (D.labeled (fun _ => one))))
    (Y : ExtendedSurface) :
    (⨁ (l : Y.boundaryIndex → L), V.space ⟨Y, l⟩) →ₗ[ℂ] ⨁ (l : Y.boundaryIndex → L),
      (V.annulusStackSpace A l ⊗[ℂ] (V.space (D.labeled (fun _ => one)))) ⊗[ℂ] V.space ⟨Y, l⟩ ⊗[ℂ]
        (V.space (D.labeled (fun _ => one))) :=
  DirectSum.lmap fun l => (TensorProduct.mk ℂ _ _).flip β₁ ∘ₗ
    TensorProduct.mk ℂ _ _ (V.annulusStackElement A β l ⊗ₜ[ℂ] β₁)

def pantsCoevaluation (V : ModularFunctor.WithDuality L) (P : StandardSurface 3) {a b c : L}
    (ψ : (P.labeled ![dual a, dual c, dual b]).Hom (P.labeled ![a, b, c]).reverse) :
    (V.space (P.labeled ![a, b, c])) ⊗[ℂ] (V.space (P.labeled ![(dual a), (dual c), (dual b)])) :=
  haveI := V.finiteDimensional (P.labeled ![a, b, c]).reverse
  TensorProduct.map (LinearEquiv.ofBijective (V.duality.pairing (P.labeled ![a, b, c]))
      (V.duality.pairing_bijective _)).symm.toLinearMap (V.map ψ).symm.toLinearMap
    (TensorProduct.comm ℂ _ _ (coevaluation ℂ _ 1))

def bottomOneSliceValueOneCircle (V : ModularFunctor.WithDuality L) (A : StandardSurface 2)
    (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) (P : StandardSurface 3)
    (ψ : ∀ a b c : L, (P.labeled ![dual a, dual c, dual b]).Hom (P.labeled ![a, b, c]).reverse)
    {ι : Type} (Y' : ExtendedSurface) (κ : Y'.boundaryIndex ≃ ι ⊕ Fin 1) :
    (⨁ (l : ι → L), ⨁ (a : L), V.space ⟨Y', Sum.elim l ![a] ∘ κ⟩) →ₗ[ℂ]
      ⨁ (l : ι → L), ⨁ (a : L), (∀ bc : L × L,
        (V.annulusStackSpace A l ⊗[ℂ] (V.space (P.labeled ![a, bc.1, bc.2]))) ⊗[ℂ]
          (V.space (P.labeled ![(dual a), (dual bc.2), (dual bc.1)])) ⊗[ℂ] V.space ⟨Y', Sum.elim l ![a] ∘ κ⟩) :=
  DirectSum.lmap fun l => DirectSum.lmap fun a => LinearMap.pi fun bc =>
    (↑(V.duality.S a)⁻¹ : ℂ) • TensorProduct.mk ℂ _ _ ((TensorProduct.assoc ℂ _ _ _).symm
      (V.annulusStackElement A β l ⊗ₜ[ℂ] pantsCoevaluation V P (ψ a bc.1 bc.2)))

def bottomOneSliceValueTwoCircles (V : ModularFunctor.WithDuality L) (A : StandardSurface 2)
    (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) (P : StandardSurface 3)
    (ψ : ∀ a b c : L, (P.labeled ![dual a, dual c, dual b]).Hom (P.labeled ![a, b, c]).reverse)
    {ι : Type} (Y' : ExtendedSurface) (κ : Y'.boundaryIndex ≃ ι ⊕ Fin 2) :
    (⨁ (l : ι → L), ⨁ (bc : L × L), V.space ⟨Y', Sum.elim l ![bc.1, bc.2] ∘ κ⟩) →ₗ[ℂ]
      ⨁ (l : ι → L), ⨁ (bc : L × L), (∀ a : L,
        (V.annulusStackSpace A l ⊗[ℂ] (V.space (P.labeled ![a, bc.1, bc.2]))) ⊗[ℂ]
          (V.space (P.labeled ![(dual a), (dual bc.2), (dual bc.1)])) ⊗[ℂ]
            V.space ⟨Y', Sum.elim l ![bc.1, bc.2] ∘ κ⟩) :=
  DirectSum.lmap fun l => DirectSum.lmap fun bc => LinearMap.pi fun a =>
    (↑(V.duality.S bc.1)⁻¹ * ↑(V.duality.S bc.2)⁻¹ : ℂ) • TensorProduct.mk ℂ _ _
      ((TensorProduct.assoc ℂ _ _ _).symm
        (V.annulusStackElement A β l ⊗ₜ[ℂ] pantsCoevaluation V P (ψ a bc.1 bc.2)))

def bottomTwoSliceValue (V : ModularFunctor.WithDuality L) (A : StandardSurface 2)
    (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) (D : StandardSurface 1) (β₁ : (V.space (D.labeled (fun _ => one))))
    {ι : Type} (Y : ExtendedSurface) (κ : Y.boundaryIndex ≃ ι ⊕ Fin 1) :
    (⨁ (l : ι → L), V.space ⟨Y, Sum.elim l ![(one : L)] ∘ κ⟩) →ₗ[ℂ] ⨁ (l : ι → L),
      (V.annulusStackSpace A l ⊗[ℂ] (V.space (D.labeled (fun _ => one)))) ⊗[ℂ]
        V.space ⟨Y, Sum.elim l ![(one : L)] ∘ κ⟩ ⊗[ℂ] (V.space (D.labeled (fun _ => one))) :=
  DirectSum.lmap fun l => (↑(V.duality.S one)⁻¹ : ℂ) • ((TensorProduct.mk ℂ _ _).flip β₁ ∘ₗ
    TensorProduct.mk ℂ _ _ (V.annulusStackElement A β l ⊗ₜ[ℂ] β₁))

def topZeroSliceValue (V : ModularFunctor L) (A : StandardSurface 2)
    (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) (D : StandardSurface 1) (β₁ : (V.space (D.labeled (fun _ => one))))
    {ι : Type} (Y : ExtendedSurface) (κ : Y.boundaryIndex ≃ ι ⊕ Fin 1) :
    (⨁ (l : ι → L), V.space ⟨Y, Sum.elim l ![(one : L)] ∘ κ⟩) →ₗ[ℂ] ⨁ (l : ι → L),
      (V.annulusStackSpace A l ⊗[ℂ] (V.space (D.labeled (fun _ => one)))) ⊗[ℂ]
        V.space ⟨Y, Sum.elim l ![(one : L)] ∘ κ⟩ :=
  DirectSum.lmap fun l => TensorProduct.mk ℂ _ _ (V.annulusStackElement A β l ⊗ₜ[ℂ] β₁)

def topOneSliceValueOneCircle (V : ModularFunctor L) (A : StandardSurface 2)
    (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) (P : StandardSurface 3) {ι : Type}
    (Y' : ExtendedSurface) (κ : Y'.boundaryIndex ≃ ι ⊕ Fin 1) :
    (⨁ (l : ι → L), ⨁ (p : L × L × L), V.space ⟨Y', Sum.elim l ![dual p.1] ∘ κ⟩ ⊗[ℂ]
      (V.space (P.labeled ![p.1, p.2.1, p.2.2]))) →ₗ[ℂ] ⨁ (l : ι → L), ⨁ (p : L × L × L),
        (V.annulusStackSpace A l ⊗[ℂ] (V.space (P.labeled ![p.1, p.2.1, p.2.2]))) ⊗[ℂ]
          V.space ⟨Y', Sum.elim l ![dual p.1] ∘ κ⟩ :=
  DirectSum.lmap fun l => DirectSum.lmap fun _ =>
    LinearMap.rTensor _ (TensorProduct.mk ℂ _ _ (V.annulusStackElement A β l)) ∘ₗ
      (TensorProduct.comm ℂ _ _).toLinearMap

def topOneSliceValueTwoCircles (V : ModularFunctor L) (A : StandardSurface 2)
    (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) (P : StandardSurface 3) {ι : Type}
    (Y' : ExtendedSurface) (κ : Y'.boundaryIndex ≃ ι ⊕ Fin 2) :
    (⨁ (l : ι → L), ⨁ (p : L × L × L), V.space ⟨Y', Sum.elim l ![dual p.2.1, dual p.2.2] ∘ κ⟩
      ⊗[ℂ] (V.space (P.labeled ![p.1, p.2.1, p.2.2]))) →ₗ[ℂ] ⨁ (l : ι → L), ⨁ (p : L × L × L),
        (V.annulusStackSpace A l ⊗[ℂ] (V.space (P.labeled ![p.1, p.2.1, p.2.2]))) ⊗[ℂ]
          V.space ⟨Y', Sum.elim l ![dual p.2.1, dual p.2.2] ∘ κ⟩ :=
  DirectSum.lmap fun l => DirectSum.lmap fun _ =>
    LinearMap.rTensor _ (TensorProduct.mk ℂ _ _ (V.annulusStackElement A β l)) ∘ₗ
      (TensorProduct.comm ℂ _ _).toLinearMap

def topTwoSliceValue (V : ModularFunctor L) (A : StandardSurface 2)
    (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) (D : StandardSurface 1) (β₁ : (V.space (D.labeled (fun _ => one))))
    (Y : ExtendedSurface) :
    (⨁ (l : Y.boundaryIndex → L), V.space ⟨Y, l⟩) →ₗ[ℂ] ⨁ (l : Y.boundaryIndex → L),
      (V.annulusStackSpace A l ⊗[ℂ] (V.space (D.labeled (fun _ => one)))) ⊗[ℂ] V.space ⟨Y, l⟩ :=
  DirectSum.lmap fun l => TensorProduct.mk ℂ _ _ (V.annulusStackElement A β l ⊗ₜ[ℂ] β₁)

end ModularFunctor
