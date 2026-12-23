import Canon.Lemmas.DefectTQFT.AGS.Enclosure
import Canon.Lemmas.TensorCat.ModularRep

/-!
# Conjugation of loops by twist elements

The twist element of a loop, as an automorphism of the module, acts by conjugation on the
operators of loops: a loop linked once becomes the product corrected by the twist, a loop apart
is fixed, and a loop inside the twisted one, such as a factor of a product of two loops apart,
is conjugated by it.

## Main definitions

* `DefectTQFT.twistAut`: the twist element as an automorphism.

## Main results

* `DefectTQFT.twistAut_linked_first`, `DefectTQFT.twistAut_linked_second`: linked loops.
* `DefectTQFT.twistAut_enclosed`: enclosed loops.
* `DefectTQFT.twistAut_product_first`, `DefectTQFT.twistAut_product_second`: the factors of a
  product.
-/

open CategoryTheory Limits MonoidalCategory CategoryTheory.BraidedCategory TensorCat AGS

universe w v u

namespace DefectTQFT

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [Fintype (TensorCat.SimpleClass C)]
  [HasFiniteBiproducts C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsModular k θ) (F : CoendAlgebra C)
  [∀ X : C, (tensorLeft X).IsLeftAdjoint] {W : C} {φ ψ : ∀ V : C, V ⊗ W ⟶ V ⊗ W}

/-- The twist element of a loop as an automorphism of the module. -/
noncomputable def twistAut (hφ : IsActionFamily φ) : Aut W where
  hom := twistElement k θ φ
  inv := (premodularDim k θ)⁻¹ • twistElementInv k θ φ
  hom_inv_id := by
    rw [Linear.comp_smul, (twistElement_comp_inverse hθ F hφ).1, smul_smul,
      inv_mul_cancel₀ (by classical exact (hθ.isUnit_premodularDim k).ne_zero), one_smul]
  inv_hom_id := by
    rw [Linear.smul_comp, (twistElement_comp_inverse hθ F hφ).2, smul_smul,
      inv_mul_cancel₀ (by classical exact (hθ.isUnit_premodularDim k).ne_zero), one_smul]

include hθ F in
/-- A loop that crosses the twisted one once, later at the base point. -/
theorem twistAut_linked_first (hφ : IsActionFamily φ) (hψ : IsActionFamily ψ)
    (h : OperatorExchange (fun U V => (β_ U V).hom ≫ (β_ V U).hom) φ ψ) :
    operatorLift W (twistAut hθ F hφ) * familyAut hψ =
      strandTwist θ W * (familyAut hφ * familyAut hψ) * operatorLift W (twistAut hθ F hφ) := by
  refine funext fun V => Iso.ext ?_
  show ψ V ≫ V ◁ twistElement k θ φ =
    V ◁ twistElement k θ φ ≫ (ψ V ≫ φ V) ≫ θ.hom.app V ▷ W
  obtain ⟨t, ht⟩ : ∃ t : V ⟶ V, t = θ.hom.app V := ⟨θ.hom.app V, rfl⟩
  suffices key : ψ V ≫ V ◁ twistElement k θ φ = V ◁ twistElement k θ φ ≫ (ψ V ≫ φ V) ≫ t ▷ W by
    subst ht; exact key
  have e := linked_first_twistElement hθ F hφ hψ h V
  rw [show twistAt θ V = t from ht.symm] at e
  rw [← e, ← whisker_exchange_assoc]
  simp only [Category.assoc, ← hφ.natural t, reassoc_of% hψ.natural t]

include hθ F in
/-- A loop that crosses the twisted one once, earlier at the base point. -/
theorem twistAut_linked_second (hφ : IsActionFamily φ) (hψ : IsActionFamily ψ)
    (h : OperatorExchange (fun U V => (β_ U V).hom ≫ (β_ V U).hom) φ ψ) :
    operatorLift W (twistAut hθ F hψ) * (strandTwist θ W * (familyAut hφ * familyAut hψ)) =
      familyAut hφ * operatorLift W (twistAut hθ F hψ) := by
  refine funext fun V => Iso.ext ?_
  show ((ψ V ≫ φ V) ≫ θ.hom.app V ▷ W) ≫ V ◁ twistElement k θ ψ =
    V ◁ twistElement k θ ψ ≫ φ V
  obtain ⟨t, ht⟩ : ∃ t : V ⟶ V, t = θ.hom.app V := ⟨θ.hom.app V, rfl⟩
  suffices key : ((ψ V ≫ φ V) ≫ t ▷ W) ≫ V ◁ twistElement k θ ψ =
      V ◁ twistElement k θ ψ ≫ φ V by
    subst ht; exact key
  have e := linked_second_twistElement hθ F hψ h V
  rw [show twistAt θ V = t from ht.symm] at e
  rw [← e]
  simp only [Category.assoc, ← reassoc_of% hφ.natural t, ← reassoc_of% hψ.natural t]

include hθ F in
/-- A loop apart from the twisted one, later at the base point, is fixed. -/
theorem twistAut_unlinked_first (hφ : IsActionFamily φ) (hψ : IsActionFamily ψ)
    (h : OperatorExchange (fun U V => 𝟙 (U ⊗ V)) φ ψ) :
    Commute (operatorLift W (twistAut hθ F hφ)) (familyAut hψ) :=
  funext fun V => Iso.ext (unlinked_first_twistElement (θ := θ) h V).symm

include hθ F in
/-- A loop apart from the twisted one, earlier at the base point, is fixed. -/
theorem twistAut_unlinked_second (hφ : IsActionFamily φ) (hψ : IsActionFamily ψ)
    (h : OperatorExchange (fun U V => 𝟙 (U ⊗ V)) φ ψ) :
    Commute (operatorLift W (twistAut hθ F hψ)) (familyAut hφ) :=
  funext fun V => Iso.ext (unlinked_second_twistElement (θ := θ) h V)

include hθ F in
/-- The twisted loop is fixed. -/
theorem twistAut_self (hφ : IsActionFamily φ) :
    Commute (operatorLift W (twistAut hθ F hφ)) (familyAut hφ) :=
  funext fun V => Iso.ext (self_twistElement hθ F hφ V).symm

omit [IsAlgClosed k] [IsFusion k C] [HasFiniteBiproducts C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- The closed twisted loop commutes with a loop that it encloses. -/
theorem twist_sum_commute {χ : ∀ V : C, V ⊗ W ⟶ V ⊗ W} (h : IsEnclosed χ φ) (U : C) :
    φ U ≫ ∑ a : TensorCat.SimpleClass C, ribbonScalarDim k θ a.out •
        closeInner θ a.out ((α_ U a.out W).inv ≫
          ((β_ U a.out).hom ≫ (β_ a.out U).hom) ▷ W ≫ (α_ U a.out W).hom ≫
            U ◁ twistFamily θ χ a.out) =
      (∑ a : TensorCat.SimpleClass C, ribbonScalarDim k θ a.out •
        closeInner θ a.out ((α_ U a.out W).inv ≫
          ((β_ U a.out).hom ≫ (β_ a.out U).hom) ▷ W ≫ (α_ U a.out W).hom ≫
            U ◁ twistFamily θ χ a.out)) ≫ φ U := by
  simp only [Preadditive.comp_sum, Preadditive.sum_comp, Linear.comp_smul, Linear.smul_comp,
    ← closeInner_conjLeft_comp, ← closeInner_comp_conjLeft]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 2
  generalize a.out = V
  have hθq : (α_ U V W).inv ≫ ((β_ U V).hom ≫ (β_ V U).hom) ▷ W ≫
      (α_ U V W).hom ≫ U ◁ twistAt θ V ▷ W = U ◁ twistAt θ V ▷ W ≫ (α_ U V W).inv ≫
        ((β_ U V).hom ≫ (β_ V U).hom) ▷ W ≫ (α_ U V W).hom := by
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
      braiding_naturality_right_assoc, braiding_naturality_left]
    simp only [comp_whiskerRight, Category.assoc, associator_naturality_middle]
  simp only [twistFamily, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  simp only [reassoc_of% hθq]
  rw [← conjLeft_naturality_assoc, h U V]

include hθ F in
/-- **An enclosed loop is conjugated by the loop around it.** -/
theorem twistAut_enclosed {χ : ∀ V : C, V ⊗ W ⟶ V ⊗ W} (hχ : IsActionFamily χ)
    (hφ : IsActionFamily φ) (h : IsEnclosed χ φ) :
    operatorLift W (twistAut hθ F hχ) * familyAut hφ =
      familyAut hχ * familyAut hφ * (familyAut hχ)⁻¹ * operatorLift W (twistAut hθ F hχ) := by
  refine funext fun U => Iso.ext ?_
  show φ U ≫ U ◁ twistElement k θ χ =
    U ◁ twistElement k θ χ ≫ ((familyAut hχ U).inv ≫ φ U ≫ χ U)
  have hc := twist_sum_commute (k := k) (θ := θ) h U
  have e := twist_sum_closeInner hθ F hχ U
  generalize hS : (∑ a : TensorCat.SimpleClass C, ribbonScalarDim k θ a.out •
    closeInner θ a.out ((α_ U a.out W).inv ≫
      ((β_ U a.out).hom ≫ (β_ a.out U).hom) ▷ W ≫ (α_ U a.out W).hom ≫
        U ◁ twistFamily θ χ a.out)) = S at hc e
  have hi : χ U ≫ (familyAut hχ U).inv = 𝟙 _ := (familyAut hχ U).hom_inv_id
  rw [← e]
  simp only [Category.assoc, reassoc_of% hi, ← reassoc_of% hc,
    reassoc_of% hφ.natural (twistAt θ U)]

include hθ F in
/-- The first factor of a twisted product is conjugated by the product. -/
theorem twistAut_product_first (hφ : IsActionFamily φ) (hψ : IsActionFamily ψ)
    (h : OperatorExchange (fun U V => 𝟙 (U ⊗ V)) φ ψ) :
    operatorLift W (twistAut hθ F (isActionFamily_productFamily hφ hψ h)) * familyAut hφ =
      familyAut (isActionFamily_productFamily hφ hψ h) * familyAut hφ *
        (familyAut (isActionFamily_productFamily hφ hψ h))⁻¹ *
        operatorLift W (twistAut hθ F (isActionFamily_productFamily hφ hψ h)) :=
  twistAut_enclosed hθ F _ hφ ((isEnclosed_self hφ).productFamily_left hφ hφ hψ h h)

include hθ F in
/-- The second factor of a twisted product is conjugated by the product. -/
theorem twistAut_product_second (hφ : IsActionFamily φ) (hψ : IsActionFamily ψ)
    (h : OperatorExchange (fun U V => 𝟙 (U ⊗ V)) φ ψ) :
    operatorLift W (twistAut hθ F (isActionFamily_productFamily hφ hψ h)) * familyAut hψ =
      familyAut (isActionFamily_productFamily hφ hψ h) * familyAut hψ *
        (familyAut (isActionFamily_productFamily hφ hψ h))⁻¹ *
        operatorLift W (twistAut hθ F (isActionFamily_productFamily hφ hψ h)) :=
  twistAut_enclosed hθ F _ hψ ((isEnclosed_self hψ).productFamily_right hψ hφ hψ h h)

end DefectTQFT
