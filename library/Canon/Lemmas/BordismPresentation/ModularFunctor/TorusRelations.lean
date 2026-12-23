/-
The relations of the S-move and the twist on the torus with one hole.
-/
import Canon.Lemmas.BordismPresentation.ModularFunctor.KillingLoop
import Canon.Lemmas.BordismPresentation.ModularFunctor.LinkedArcs
import Canon.TensorCat.TensorWord

/-!
# The relations between the loop maps of the S-move

The S-move of a modular category is given by the morphisms `TensorCat.loopMap θ X Y`.  Their sums
over the middle colour give the relations of the torus with one hole:

* `BordismPresentation.sum_dim_inv_twist_smul_loopMap_comp_out`: with weights `d(a) θ(a)⁻¹` the
  composite is `τ⁻ θ(i) θ(j)` times the loop map, the braid relation of the two Dehn twists;
* `BordismPresentation.sum_dim_twist_smul_loopMap_comp`: with weights `d(a) θ(a)` it is `τ⁺`
  times the arcs linked through the inverse twist of the product;
* `BordismPresentation.sum_dim_smul_loopMap_comp_out_eq_zero`,
  `BordismPresentation.sum_dim_smul_loopMap_comp_dual`: with weights `d(a)` it vanishes unless
  the outer colours are dual, when it is `dim C / d` times a rotation.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open TensorCat

universe w v u

namespace BordismPresentation

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The loop map is a cap and a cup linked through the double braiding. -/
theorem loopMap_eq_linkedArcs (θ : 𝟭 C ≅ 𝟭 C) (X Y : C) :
    loopMap θ X Y = linkedArcs (rightEval θ X) (η_ Y Yᘁ) (Pivotal.monodromy X Y) := by
  simp [loopMap, linkedArcs, Pivotal.monodromy]

/-- The loop of a colour with the cap given by the twist is the loop of the twisted pairing. -/
theorem arcLoop_rightEval_eq_loopAround (θ : 𝟭 C ≅ 𝟭 C) (X V : C) :
    arcLoop (η_ X Xᘁ) (rightEval θ X) V = loopAround θ X V :=
  rfl

/-- Two loop maps compose to the outer arcs linked through the middle loop. -/
theorem loopMap_comp_loopMap (θ : 𝟭 C ≅ 𝟭 C) (X Y Z : C) :
    loopMap θ X Y ≫ loopMap θ Y Z =
      linkedArcs (rightEval θ X) (η_ Z Zᘁ) (loopAround θ Y (X ⊗ Z)) := by
  rw [loopMap_eq_linkedArcs, loopMap_eq_linkedArcs, linkedArcs_monodromy_comp,
    arcLoop_rightEval_eq_loopAround]

/-- The coevaluation followed by the evaluation on the other side is the dimension. -/
theorem coevaluation_comp_rightEval (θ : 𝟭 C ≅ 𝟭 C) (X : C) :
    η_ X Xᘁ ≫ rightEval θ X = ribbonDim θ X := by
  rw [ribbonDim, ribbonTrace_eq_braiding_comp_evaluation, rightEval, Category.id_comp]

section Linear

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

omit [RightRigidCategory C] in
/-- Linked arcs are linear in the endomorphism through which they are linked. -/
theorem linkedArcs_smul {X X' Y Y' : C} (e : X ⊗ X' ⟶ 𝟙_ C) (n : 𝟙_ C ⟶ Y ⊗ Y') (c : k)
    (h : X ⊗ Y ⟶ X ⊗ Y) : linkedArcs e n (c • h) = c • linkedArcs e n h := by
  simp [linkedArcs, tensorHom_def, MonoidalLinear.smul_whiskerRight]

omit [RightRigidCategory C] in
/-- Linked arcs are additive in the endomorphism through which they are linked. -/
theorem linkedArcs_sum {X X' Y Y' : C} (e : X ⊗ X' ⟶ 𝟙_ C) (n : 𝟙_ C ⟶ Y ⊗ Y') {ι : Type*}
    (s : Finset ι) (h : ι → (X ⊗ Y ⟶ X ⊗ Y)) :
    linkedArcs e n (∑ i ∈ s, h i) = ∑ i ∈ s, linkedArcs e n (h i) := by
  simp [linkedArcs, tensorHom_def, Preadditive.comp_sum, Preadditive.sum_comp, sum_whiskerRight]

omit [RightRigidCategory C] in
/-- Arcs linked through zero vanish. -/
theorem linkedArcs_zero {X X' Y Y' : C} (e : X ⊗ X' ⟶ 𝟙_ C) (n : 𝟙_ C ⟶ Y ⊗ Y') :
    linkedArcs e n (0 : X ⊗ Y ⟶ X ⊗ Y) = 0 := by
  simp [linkedArcs, tensorHom_def]

/-- Sums of composites of loop maps are arcs linked through a sum of loops. -/
theorem sum_smul_loopMap_comp {ι : Type*} [Fintype ι] (θ : 𝟭 C ≅ 𝟭 C) (c : ι → k) (m : ι → C)
    (X Z : C) :
    ∑ i, c i • (loopMap θ X (m i) ≫ loopMap θ (m i) Z) =
      linkedArcs (rightEval θ X) (η_ Z Zᘁ) (∑ i, c i • loopAround θ (m i) (X ⊗ Z)) := by
  rw [linkedArcs_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [linkedArcs_smul, loopMap_comp_loopMap]

variable [IsAlgClosed k] [IsFusion k C] [Fintype (SimpleClass C)] {θ : 𝟭 C ≅ 𝟭 C}

variable (k) in
/-- The composite of loop maps with weights `d θ` is given by the inverse twist of the product. -/
theorem sum_dim_twist_smul_loopMap_comp (h : IsPremodular k θ) (X Z : C) :
    ∑ a : SimpleClass C, (ribbonScalarDim k θ a.out * twistScalar k θ a.out) •
        (loopMap θ X a.out ≫ loopMap θ a.out Z) =
      gaussSum k θ 1 • linkedArcs (rightEval θ X) (η_ Z Zᘁ) (θ.inv.app (X ⊗ Z)) := by
  rw [sum_smul_loopMap_comp, sum_dim_twist_smul_loopAround k h, linkedArcs_smul]

variable [DecidableEq (SimpleClass C)]

variable (k) in
/-- **The braid relation.**  On simple colours the composite of loop maps with weights `d θ⁻¹` is
`τ⁻ θ(i) θ(j)` times the loop map. -/
theorem sum_dim_inv_twist_smul_loopMap_comp_out (h : IsModular k θ) (i j : SimpleClass C) :
    ∑ a : SimpleClass C, (ribbonScalarDim k θ a.out * (twistScalar k θ a.out)⁻¹) •
        (loopMap θ i.out a.out ≫ loopMap θ a.out j.out) =
      (gaussSum k θ (-1) * (twistScalar k θ i.out * twistScalar k θ j.out)) •
        loopMap θ i.out j.out := by
  have hs : ∀ a : SimpleClass C, θ.hom.app a.out = twistScalar k θ a.out • 𝟙 a.out := fun a =>
    (twistScalar_smul_id k θ (IsLocallyFinite.bijective_algebraMap_end k a.out)).symm
  have hm : θ.hom.app (i.out ⊗ j.out) =
      (twistScalar k θ i.out * twistScalar k θ j.out) • Pivotal.monodromy i.out j.out := by
    rw [h.1.2.1, hs, hs, tensorHom_def]
    simp [Pivotal.monodromy, MonoidalLinear.smul_whiskerRight, smul_smul, mul_comm]
  rw [sum_smul_loopMap_comp, sum_dim_inv_twist_smul_loopAround k h, linkedArcs_smul, hm,
    linkedArcs_smul, smul_smul, loopMap_eq_linkedArcs]

omit [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)] [BraidedCategory C]
  [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsAlgClosed k] in
/-- The product of two simple objects that are not dual has no invariants. -/
theorem hom_unit_tensor_out_eq_zero {i j : SimpleClass C} (hij : j ≠ SimpleClass.dual k i)
    (g : 𝟙_ C ⟶ i.out ⊗ j.out) : g = 0 := by
  obtain ⟨p⟩ := SimpleClass.nonempty_exactPairing_out_dual k i
  let E := @tensorLeftHomEquiv C _ _ (𝟙_ C) i.out (SimpleClass.dual k i).out j.out p
  have h : ∀ f f' : (SimpleClass.dual k i).out ⊗ 𝟙_ C ⟶ j.out, f = f' := fun f f' => by
    rw [← cancel_epi (ρ_ (SimpleClass.dual k i).out).inv,
      hom_eq_zero_of_ne k hij.symm ((ρ_ _).inv ≫ f), hom_eq_zero_of_ne k hij.symm ((ρ_ _).inv ≫ f')]
  exact E.symm.injective (h _ _)

variable (k) in
/-- The composite of loop maps with weights `d` vanishes unless the outer colours are dual. -/
theorem sum_dim_smul_loopMap_comp_out_eq_zero (h : IsModular k θ) {i j : SimpleClass C}
    (hij : j ≠ SimpleClass.dual k i) :
    ∑ a : SimpleClass C, ribbonScalarDim k θ a.out •
        (loopMap θ i.out a.out ≫ loopMap θ a.out j.out) = 0 := by
  rw [sum_smul_loopMap_comp,
    sum_dim_smul_loopAround_eq_zero k h (hom_unit_tensor_out_eq_zero hij), linkedArcs_zero]

variable (k) in
/-- The composite of loop maps with weights `d` between a simple colour `X` and a dual `Z` of it
is `dim C / d(X)` times the arcs linked through the projection on the unit. -/
theorem sum_dim_smul_loopMap_comp_dual (h : IsModular k θ) (X Z : C) [Simple X]
    (e : (Xᘁ : C) ≅ Z) :
    ∑ a : SimpleClass C, ribbonScalarDim k θ a.out • (loopMap θ X a.out ≫ loopMap θ a.out Z) =
      (premodularDim k θ / ribbonScalarDim k θ X) •
        linkedArcs (rightEval θ X) (η_ Z Zᘁ)
          (X ◁ e.inv ≫ rightEval θ X ≫ η_ X Xᘁ ≫ X ◁ e.hom) := by
  have hd : ribbonScalarDim k θ X ≠ 0 := ribbonScalarDim_ne_zero k θ X
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) := IsFusion.unit_end
  have hdim : η_ X Xᘁ ≫ rightEval θ X = ribbonScalarDim k θ X • 𝟙 (𝟙_ C) :=
    (coevaluation_comp_rightEval θ X).trans (endScalar_smul_id_eq hunit _).symm
  have hι : (η_ X Xᘁ ≫ X ◁ e.hom) ≫
      ((ribbonScalarDim k θ X)⁻¹ • (X ◁ e.inv ≫ rightEval θ X)) = 𝟙 _ := by
    rw [Linear.comp_smul, Category.assoc, whiskerLeft_hom_inv_assoc, hdim, smul_smul,
      inv_mul_cancel₀ hd, one_smul]
  have hX : Simple Z := by
    have := IsMultitensor.simple_of_exactPairing k X Xᘁ
    exact Simple.of_iso e.symm
  have hV : ∀ g : 𝟙_ C ⟶ X ⊗ Z, ∃ c : k, g = c • (η_ X Xᘁ ≫ X ◁ e.hom) := by
    intro g
    let E := tensorLeftHomEquiv (𝟙_ C) X (Xᘁ : C) Z
    obtain ⟨c, hc⟩ := exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end k Z)
      (e.inv ≫ (ρ_ (Xᘁ : C)).inv ≫ E.symm g)
    refine ⟨c, ?_⟩
    have hf : E.symm g = c • ((ρ_ (Xᘁ : C)).hom ≫ e.hom) := by
      rw [← cancel_epi (ρ_ (Xᘁ : C)).inv, ← cancel_epi e.inv, ← hc]
      simp
    rw [← E.apply_symm_apply g, hf]
    dsimp only [E, tensorLeftHomEquiv, Equiv.coe_fn_mk]
    simp [MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, ← unitors_equal]
  rw [sum_smul_loopMap_comp, sum_dim_smul_loopAround_eq_smul k h _ _ hι hV, Linear.smul_comp,
    smul_smul, linkedArcs_smul, div_eq_mul_inv, Category.assoc]

end Linear

end BordismPresentation
