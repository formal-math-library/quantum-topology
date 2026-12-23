/-
Partial traces: a braided monoidal functor preserves them, and for modules they are given by
the sum over a basis.
-/
import Canon.Lemmas.CategoryTheory.ModuleCatDual
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Mathlib.LinearAlgebra.Dual.Basis

/-!
# Partial traces

Let `(X, Y)` be an exact pairing in a braided monoidal category.  The partial trace over `X` of
a morphism `W : A ⊗ X ⟶ B ⊗ X` is the morphism `A ⟶ B` which inserts the coevaluation of the
pairing beside `A`, applies `W` beside `Y`, and contracts `X` with `Y`, after their exchange,
by the evaluation.

## Main results

* `CategoryTheory.Functor.Braided.map_partialTrace`: a braided monoidal functor `F` carries the
  partial trace of `W` to the partial trace, for the image pairing, of `W` read between the
  tensor comparison isomorphisms of `F`.
* `ModuleCat.partialTrace_apply`: for modules, the partial trace of `G : A ⊗ V ⟶ B ⊗ V` over a
  module `V` with a basis `e` is `a ↦ ∑ i, (id ⊗ eᵢ*) (G (a ⊗ eᵢ))`, whatever the exact pairing.
-/

open CategoryTheory MonoidalCategory TensorProduct

universe v₁ v₂ u₁ u₂ u

namespace CategoryTheory.Functor.Braided

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  (F : C ⥤ D) [F.Braided]

/-- A braided monoidal functor preserves partial traces: the image of the partial trace of
`W : A ⊗ X ⟶ B ⊗ X` over `X`, formed with an exact pairing `(X, Y)`, is the partial trace over
`F.obj X` of `μ ≫ F.map W ≫ δ`, formed with the coevaluation and the evaluation of the image
pairing of `CategoryTheory.Functor.Monoidal.mapExactPairing`. -/
theorem map_partialTrace {A B X Y : C} [ExactPairing X Y] (W : A ⊗ X ⟶ B ⊗ X) :
    F.map ((ρ_ A).inv ≫ A ◁ η_ X Y ≫ (α_ A X Y).inv ≫ W ▷ Y ≫ (α_ B X Y).hom ≫
        B ◁ ((β_ X Y).hom ≫ ε_ X Y) ≫ (ρ_ B).hom) =
      (ρ_ (F.obj A)).inv ≫ F.obj A ◁ (ε F ≫ F.map (η_ X Y) ≫ δ F X Y) ≫
        (α_ (F.obj A) (F.obj X) (F.obj Y)).inv ≫ (μ F A X ≫ F.map W ≫ δ F B X) ▷ F.obj Y ≫
        (α_ (F.obj B) (F.obj X) (F.obj Y)).hom ≫
        F.obj B ◁ ((β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X ≫ F.map (ε_ X Y) ≫ η F) ≫
        (ρ_ (F.obj B)).hom := by
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_associator, Functor.Monoidal.map_associator_inv,
    Functor.Monoidal.map_rightUnitor, Functor.Monoidal.map_rightUnitor_inv, Functor.map_braiding,
    Category.assoc, Functor.Monoidal.μ_δ_assoc, MonoidalCategory.whiskerLeft_comp,
    comp_whiskerRight]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc (F.obj B) (μ F X Y) (δ F X Y),
    Functor.Monoidal.μ_δ, MonoidalCategory.whiskerLeft_id, Category.id_comp]

end CategoryTheory.Functor.Braided

namespace ModuleCat

variable {k : Type u} [CommRing k]

/-- Contracting the last two factors of `(B ⊗ V) ⊗ V'` through their exchange and the
evaluation of an exact pairing `(V, V')`: on `t ⊗ y` this applies to the second factor of `t`
the linear form of `y`. -/
theorem rightUnitor_whiskerLeft_braiding_evaluation_associator_apply (B V V' : ModuleCat.{u} k)
    [ExactPairing V V'] (t : B ⊗[k] V) (y : V') :
    ((α_ B V V').hom ≫ B ◁ ((β_ V V').hom ≫ ε_ V V') ≫ (ρ_ B).hom).hom (t ⊗ₜ[k] y) =
      TensorProduct.rid k B (LinearMap.lTensor B (exactPairingDualEquiv V V' y) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul b v =>
    simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, exactPairingDualEquiv_apply]
    rfl
  | add x y' hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]

/-- The partial trace over `V` of a linear map `G : A ⊗ V → B ⊗ V`, formed with the
coevaluation and the evaluation of any exact pairing `(V, V')`, is given on a basis `e` of `V`
by `a ↦ ∑ i, (id ⊗ eᵢ*) (G (a ⊗ eᵢ))`. -/
theorem partialTrace_apply (A B V V' : ModuleCat.{u} k) [ExactPairing V V']
    (G : A ⊗ V ⟶ B ⊗ V) {n : ℕ} (e : Module.Basis (Fin n) k V) (a : A) :
    ((ρ_ A).inv ≫ A ◁ η_ V V' ≫ (α_ A V V').inv ≫ G ▷ V' ≫ (α_ B V V').hom ≫
        B ◁ ((β_ V V').hom ≫ ε_ V V') ≫ (ρ_ B).hom).hom a =
      ∑ i, TensorProduct.rid k B (LinearMap.lTensor B (e.coord i) (G.hom (a ⊗ₜ[k] e i))) := by
  classical
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset ((η_ V V').hom (1 : k))
  have hL : ((ρ_ A).inv ≫ A ◁ η_ V V' ≫ (α_ A V V').inv ≫ G ▷ V').hom a =
      ∑ s ∈ S, G.hom (a ⊗ₜ[k] s.1) ⊗ₜ[k] s.2 := by
    change LinearMap.rTensor V' G.hom ((TensorProduct.assoc k A V V').symm
      (a ⊗ₜ[k] (η_ V V').hom (1 : k))) = _
    rw [hS, TensorProduct.tmul_sum, map_sum, map_sum]
    rfl
  have hR : ∀ i, G.hom (a ⊗ₜ[k] e i) =
      ∑ s ∈ S, exactPairingDualEquiv V V' s.2 (e i) • G.hom (a ⊗ₜ[k] s.1) := fun i => by
    conv_lhs => rw [← sum_evaluation_smul_eq V V' S hS (e i)]
    simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul, map_sum, map_smul,
      exactPairingDualEquiv_apply]
  have key : ∀ (φ : Module.Dual k V) (t : B ⊗[k] V),
      TensorProduct.rid k B (LinearMap.lTensor B φ t) =
        ∑ i, φ (e i) • TensorProduct.rid k B (LinearMap.lTensor B (e.coord i) t) := by
    intro φ t
    conv_lhs => rw [← e.sum_dual_apply_smul_coord φ]
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul b v =>
      simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, LinearMap.sum_apply,
        LinearMap.smul_apply, Finset.sum_smul, smul_smul, smul_eq_mul]
    | add x y hx hy => simp only [map_add, hx, hy, smul_add, Finset.sum_add_distrib]
  change ((α_ B V V').hom ≫ B ◁ ((β_ V V').hom ≫ ε_ V V') ≫ (ρ_ B).hom).hom
    (((ρ_ A).inv ≫ A ◁ η_ V V' ≫ (α_ A V V').inv ≫ G ▷ V').hom a) = _
  rw [hL, map_sum]
  simp only [rightUnitor_whiskerLeft_braiding_evaluation_associator_apply]
  rw [Finset.sum_congr rfl fun s _ => key (exactPairingDualEquiv V V' s.2) (G.hom (a ⊗ₜ[k] s.1)),
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hR i]
  simp only [map_sum, map_smul]

end ModuleCat
