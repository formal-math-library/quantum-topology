import Canon.CategoryTheory.Linear.LinearTensor
import Canon.TensorCat.DeligneProduct
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.LinearAlgebra.TensorProduct.Free
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section

universe w v v' u u'

namespace CategoryTheory

open Limits
open scoped TensorProduct

section Deligne

variable (k : Type w) [Field k] (K : Type u) [Category.{v} K] [Preadditive K] [Linear k K]
  (L : Type u') [Category.{v'} L] [Preadditive L] [Linear k L]

variable {k K L} in
/-- Composition of pure tensors in `K ⊗_F L` is componentwise. -/
theorem LinearTensor.tmul_comp_tmul {X Y Z : LinearTensor k K L} (f : X.fst ⟶ Y.fst)
    (g : X.snd ⟶ Y.snd) (f' : Y.fst ⟶ Z.fst) (g' : Y.snd ⟶ Z.snd) :
    (f ⊗ₜ[k] g : X ⟶ Y) ≫ (f' ⊗ₜ[k] g' : Y ⟶ Z) =
      (show X ⟶ Z from (f ≫ f') ⊗ₜ[k] (g ≫ g')) := by
  change LinearTensor.compₗ X Y Z (f ⊗ₜ g) (f' ⊗ₜ g') = _
  simp [LinearTensor.compₗ]

/-- `dim Hom(K₁ ⊠ L₁, K₂ ⊠ L₂) = dim Hom(K₁, K₂) · dim Hom(L₁, L₂)`. -/
theorem LinearTensor.finrank_hom (X X' : K) (Y Y' : L) :
    Module.finrank k ((⟨X, Y⟩ : LinearTensor k K L) ⟶ ⟨X', Y'⟩) =
      Module.finrank k (X ⟶ X') * Module.finrank k (Y ⟶ Y') :=
  Module.finrank_tensorProduct

variable {k K L} in
/-- `Hom(X ⊠ Y, X' ⊠ Y') = 0` when `Hom(X, X') = 0`, so distinct
simple classes of `K` give orthogonal simples `X ⊠ Y`. -/
theorem LinearTensor.subsingleton_hom_of_fst {X X' : K} (Y Y' : L)
    (h : Subsingleton (X ⟶ X')) :
    Subsingleton ((⟨X, Y⟩ : LinearTensor k K L) ⟶ ⟨X', Y'⟩) :=
  inferInstanceAs (Subsingleton ((X ⟶ X') ⊗[k] (Y ⟶ Y')))

/-- Value: `K ⊗_F L` has exactly one object `K ⊠ L` for each pair: two objects of `K` and three
of `L` give six objects. -/
theorem LinearTensor.card_fin_two_fin_three :
    Nat.card (LinearTensor ℚ (Fin 2) (Fin 3)) = 6 := by
  have e : LinearTensor ℚ (Fin 2) (Fin 3) ≃ Fin 2 × Fin 3 :=
    ⟨fun X => (X.fst, X.snd), fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_fin, Nat.card_fin]

/-- An object of `K ⊗_F L` is determined by its two components, and every pair of an object of
`K` and an object of `L` occurs. -/
theorem LinearTensor.bijective_fst_snd (k : Type w) (K : Type u) (L : Type u') :
    Function.Bijective fun X : LinearTensor k K L => (X.fst, X.snd) :=
  ⟨fun X Y h => by
    cases X; cases Y
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl, fun p => ⟨⟨p.1, p.2⟩, rfl⟩⟩

variable {k K L} in
/-- The value of `compₗ` on pure tensors: `compₗ (f ⊗ g) (f' ⊗ g') = (f ≫ f') ⊗ (g ≫ g')`,
the factorwise composition (in diagrammatic order) that `compₗ` extends bilinearly. -/
theorem LinearTensor.compₗ_tmul_tmul (X Y Z : LinearTensor k K L) (f : X.fst ⟶ Y.fst)
    (g : X.snd ⟶ Y.snd) (f' : Y.fst ⟶ Z.fst) (g' : Y.snd ⟶ Z.snd) :
    LinearTensor.compₗ X Y Z (f ⊗ₜ[k] g) (f' ⊗ₜ[k] g') = (f ≫ f') ⊗ₜ[k] (g ≫ g') := by
  simp [LinearTensor.compₗ]

end Deligne

section DeligneLink

variable {k : Type w} [Field k] {K : Type u} [Category.{v} K] [Preadditive K] [Linear k K]
  {L : Type u'} [Category.{v} L] [Preadditive L] [Linear k L]

/-- The comparison of the two constructions of `K ⊗_F L` in this library: it sends `K ⊠ L` to
the pair `(K, L)` and is the identity on the spaces `Hom_K ⊗_F Hom_L`; that it respects
composition is the agreement of `compₗ` with the composition of `TensorCat.LinearProduct`. -/
def LinearTensor.toLinearProduct : LinearTensor k K L ⥤ TensorCat.LinearProduct k K L where
  obj X := (X.fst, X.snd)
  map f := f
  map_id _ := rfl
  map_comp {X Y Z} f g := by
    change LinearTensor.compₗ X Y Z f g =
      TensorProduct.map₂ (Linear.comp X.fst Y.fst Z.fst) (Linear.comp X.snd Y.snd Z.snd) f g
    refine TensorProduct.induction_on f ?_ (fun a b => ?_) fun f₁ f₂ h₁ h₂ => ?_
    · simp only [map_zero, LinearMap.zero_apply]
    · refine TensorProduct.induction_on g ?_ (fun c d => ?_) fun g₁ g₂ h₁ h₂ => ?_
      · simp only [map_zero]
      · simp [LinearTensor.compₗ]
      · simp only [map_add, h₁, h₂]
    · simp only [map_add, LinearMap.add_apply, h₁, h₂]

/-- The comparison functor is additive. -/
instance LinearTensor.toLinearProduct_additive :
    (LinearTensor.toLinearProduct (k := k) (K := K) (L := L)).Additive :=
  ⟨rfl⟩

/-- Link with `TensorCat.LinearProduct`: the comparison functor sends a pure tensor `f ⊗ g` to
`TensorCat.LinearProduct.homMk f g`, and it is bijective on objects and on every space of
morphisms, so that the two constructions of `K ⊗_F L` are isomorphic categories. -/
theorem LinearTensor.toLinearProduct_bijective :
    Function.Bijective (LinearTensor.toLinearProduct (k := k) (K := K) (L := L)).obj ∧
      (∀ X Y : LinearTensor k K L, Function.Bijective
        (LinearTensor.toLinearProduct.map : (X ⟶ Y) → _)) ∧
      ∀ (X Y : LinearTensor k K L) (f : X.fst ⟶ Y.fst) (g : X.snd ⟶ Y.snd),
        LinearTensor.toLinearProduct.map (X := X) (Y := Y) (f ⊗ₜ[k] g) =
          TensorCat.LinearProduct.homMk f g :=
  ⟨⟨fun X Y h => by
      cases X; cases Y
      simp only [LinearTensor.toLinearProduct] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl, fun p => ⟨⟨p.1, p.2⟩, rfl⟩⟩,
    fun _ _ => Function.bijective_id, fun _ _ _ _ => rfl⟩

end DeligneLink

end CategoryTheory

namespace LinearTensorSanity

open CategoryTheory

/-- The object `ℚ² ⊠ ℚ³` of `Vec_ℚ ⊗_ℚ Vec_ℚ`: both components have dimension `≥ 2`
(`vecBoxVec_finrank_fst`, `vecBoxVec_finrank_snd`), so neither is a line. -/
def vecBoxVec : LinearTensor ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) :=
  ⟨FGModuleCat.of ℚ (Fin 2 → ℚ), FGModuleCat.of ℚ (Fin 3 → ℚ)⟩

/-- The first component of `ℚ² ⊠ ℚ³` has dimension 2. -/
theorem vecBoxVec_finrank_fst : Module.finrank ℚ vecBoxVec.fst = 2 := by
  show Module.finrank ℚ (Fin 2 → ℚ) = 2
  exact Module.finrank_fin_fun ℚ

/-- The second component of `ℚ² ⊠ ℚ³` has dimension 3. -/
theorem vecBoxVec_finrank_snd : Module.finrank ℚ vecBoxVec.snd = 3 := by
  show Module.finrank ℚ (Fin 3 → ℚ) = 3
  exact Module.finrank_fin_fun ℚ

/-- `dim Hom(ℚ² ⊠ ℚ³, ℚ² ⊠ ℚ³) = dim End(ℚ²) · dim End(ℚ³)` (the module's `finrank_hom` at the
model). -/
theorem vecBoxVec_finrank_end :
    Module.finrank ℚ (vecBoxVec ⟶ vecBoxVec) =
      Module.finrank ℚ (vecBoxVec.fst ⟶ vecBoxVec.fst) *
        Module.finrank ℚ (vecBoxVec.snd ⟶ vecBoxVec.snd) :=
  Module.finrank_tensorProduct

end LinearTensorSanity

end
