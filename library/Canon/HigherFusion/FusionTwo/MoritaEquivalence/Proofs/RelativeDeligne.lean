import Canon.HigherFusion.FusionTwo.MoritaEquivalence.Proofs
import Canon.Lemmas.FurtherTheory.FusionTwo.SuspensionProduct
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.FusionTransfer

/-!
# Morita reduction to module categories with the relative Deligne product

The suspension `ΣB` of a braided fusion category `B` is known up to monoidal equivalence. A fusion
2-category that is Morita equivalent to it is Morita equivalent to the 2-category of finite
semisimple `B`-module categories itself, with the relative Deligne product over `B`.

## Main results

* `ComplementaryLemmas.exists_relativeDeligneTensor_of_isSuspension`
* `ComplementaryLemmas.exists_areMoritaEquivalent_relativeDeligneTensor`
-/

universe w w₁ w' v v₁ v' u u₁ u'

open CategoryTheory MonoidalCategory Bicategory HigherFusion

attribute [local instance] TensorCat.mopPreadditive TensorCat.mopLinear
  TensorCat.mopMonoidalPreadditive TensorCat.mopMonoidalLinear TensorCat.mopIsMultifusion

namespace ComplementaryLemmas

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u₁} [Bicategory.{w₁, v₁} C]
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] {MC : MonoidalBicategory C}

/-- If a fusion 2-category is Morita equivalent to a suspension `ΣB`, then it is so to the
2-category of finite semisimple `B`-module categories with the relative Deligne product over `B`. -/
theorem exists_relativeDeligneTensor_of_isSuspension {B : Type (max u v)} [Category.{v} B]
    [Preadditive B] [Linear k B] [MonoidalCategory B] [BraidedCategory B] [MonoidalPreadditive B]
    [MonoidalLinear k B] [TensorCat.IsFusion k B] {D : Type u'} [Bicategory.{w', v'} D]
    [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)] {MD : MonoidalBicategory D}
    (hB : IsSuspension k B MD) (hD : IsFusionTwoCategory k MD) (h : AreMoritaEquivalent k MC MD) :
    ∃ M : MonoidalBicategory (SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ),
      Nonempty (DeloopingExtension M) ∧ Nonempty (TensorCat.RelativeDeligneTensor M) ∧
        IsFusionTwoCategory k M ∧ AreMoritaEquivalent k MC M := by
  obtain ⟨M, -, d, hM, hDM, -⟩ := hB
  have := SemisimpleModuleCat.locallyLinear.{v, max u v} (k := k) (A := Bᴹᵒᵖ)
  have hMD := areMonoidallyEquivalent_symm k hDM
  have hL : M.IsLinear k := by
    let _ := reverseBraiding B
    obtain ⟨P⟩ := TensorCat.Suspension.nonempty_products.{w, v, u} k B
    obtain ⟨e⟩ := FurtherTheory.nonempty_equivalence_tensor.{w, v, u} k P d
    exact FurtherTheory.isLinear_of_equivalence (Suspension.isLinear_monoidalBicategory P) e
  obtain ⟨hC, N, i₁, i₂, i₃, i₄, A, hA, hN, hi, hE⟩ := h
  exact ⟨M, ⟨d⟩, hM, isFusionTwoCategory_of_areMonoidallyEquivalent hMD hL hD,
    hC, N, i₁, i₂, i₃, i₄, A, hA, hN, hi, FurtherTheory.areMonoidallyEquivalent_trans hMD hE⟩

/-- **Morita reduction in terms of module categories.** For every fusion 2-category `C` there is a
braided fusion category `B` such that `C` is Morita equivalent to the 2-category of finite
semisimple `B`-module categories with the relative Deligne product over `B`. -/
theorem exists_areMoritaEquivalent_relativeDeligneTensor (hC : IsFusionTwoCategory k MC) :
    ∃ (B : Type w) (_ : Category.{w} B) (_ : Preadditive B) (_ : Linear k B)
      (_ : MonoidalCategory B) (_ : MonoidalPreadditive B) (_ : MonoidalLinear k B)
      (_ : BraidedCategory B) (_ : TensorCat.IsFusion k B)
      (M : MonoidalBicategory (SemisimpleModuleCat.{w, w} k Bᴹᵒᵖ)),
      Nonempty (DeloopingExtension M) ∧ Nonempty (TensorCat.RelativeDeligneTensor M) ∧
        IsFusionTwoCategory k M ∧ AreMoritaEquivalent k MC M := by
  obtain ⟨B, _, _, _, _, _, _, _, _, D, _, _, _, MD, hB, hD, h⟩ :=
    exists_areMoritaEquivalent_suspension_proved k MC hC
  exact ⟨B, _, _, _, _, _, _, _, _, exists_relativeDeligneTensor_of_isSuspension.{w, w₁, w, w} k
    hB hD h⟩

end ComplementaryLemmas
