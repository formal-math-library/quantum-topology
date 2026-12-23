/-
The moment maps of the reduction are quantum moment maps.
-/
import Canon.Bridge.Proofs.FactorizationHomology.GluingAlgebra.CoendDictionary
import Canon.CategoryTheory.Monoidal.AlgebraObject.QuantumMomentMap
import Canon.CategoryTheory.Monoidal.Module.MomentMap
import Canon.Other.Proofs.Lemmas.Category.LoopedAction.MomentMap

/-!
# Centrality of the moment maps

The moment map of a looped action and the moment map of an object of a braided module category
commute with every element through the field goal: they are quantum moment maps.

* `FactorizationHomology.Bridge.isQuantumMomentMap_loopedMomentMap`: the looped action.
* `FactorizationHomology.Bridge.isQuantumMomentMap_comp_iso`: transport along isomorphisms of
  algebras.
* `FactorizationHomology.Bridge.isQuantumMomentMap_of_isMomentMap`: the braided module category.
* `FactorizationHomology.Bridge.isQuantumMomentMap_trivial`: the algebra maps to the unit.
-/

open CategoryTheory MonoidalCategory MonObj
open BraidedCategory (fieldGoal)

noncomputable section

namespace FactorizationHomology.Bridge

universe v u v' u'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- Being central through the field goal passes along an isomorphism of algebras. -/
theorem central_comp_iso {B B' : Mon C} (φ : B ≅ B') (X : C) [HasRightDual X]
    (f : Xᘁ ⊗ X ⟶ B.X) (hc : B.X ◁ f ≫ μ[B.X] = fieldGoal B.X X ≫ f ▷ B.X ≫ μ[B.X]) :
    B'.X ◁ (f ≫ φ.hom.hom) ≫ μ[B'.X] =
      fieldGoal B'.X X ≫ (f ≫ φ.hom.hom) ▷ B'.X ≫ μ[B'.X] := by
  have hφ : μ[B.X] ≫ φ.hom.hom = (φ.hom.hom ⊗ₘ φ.hom.hom) ≫ μ[B'.X] :=
    IsMonHom.mul_hom φ.hom.hom
  have hi : φ.inv.hom ≫ φ.hom.hom = 𝟙 B'.X := congrArg Mon.Hom.hom φ.inv_hom_id
  have hn : fieldGoal B'.X X ≫ (Xᘁ ⊗ X) ◁ φ.inv.hom = φ.inv.hom ▷ _ ≫ fieldGoal B.X X := by
    simp only [fieldGoal, Category.assoc]
    rw [← associator_inv_naturality_right, ← whiskerLeft_comp_assoc,
      ← BraidedCategory.braiding_inv_naturality_left, whiskerLeft_comp_assoc,
      ← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc,
      ← BraidedCategory.braiding_naturality_left, comp_whiskerRight_assoc,
      ← associator_inv_naturality_left_assoc]
  calc _ = φ.inv.hom ▷ _ ≫ (B.X ◁ f ≫ μ[B.X]) ≫ φ.hom.hom := by
        rw [Category.assoc, hφ, MonoidalCategory.tensorHom_def', whiskerLeft_comp]
        simp only [Category.assoc]
        rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, ← comp_whiskerRight_assoc, hi,
          id_whiskerRight, Category.id_comp]
    _ = φ.inv.hom ▷ _ ≫ (fieldGoal B.X X ≫ f ▷ B.X ≫ μ[B.X]) ≫ φ.hom.hom := by rw [hc]
    _ = _ := by
        simp only [Category.assoc]
        rw [← reassoc_of% hn, hφ, MonoidalCategory.tensorHom_def, comp_whiskerRight]
        simp only [Category.assoc]
        rw [whisker_exchange_assoc, whisker_exchange_assoc, ← whiskerLeft_comp_assoc, hi,
          whiskerLeft_id, Category.id_comp]

/-- A quantum moment map followed by an isomorphism of algebras is a quantum moment map. -/
theorem isQuantumMomentMap_comp_iso (F : BraidedCategory.CoendAlgebra C) {B B' : Mon C}
    {μB : F.toMon ⟶ B} (h : F.IsQuantumMomentMap μB.hom) (φ : B ≅ B') :
    F.IsQuantumMomentMap (μB ≫ φ.hom).hom :=
  ⟨IsMonHom.one_hom (μB ≫ φ.hom).hom, IsMonHom.mul_hom (μB ≫ φ.hom).hom, fun X _ =>
    (congrArg (fun t => B'.X ◁ t ≫ μ[B'.X]) (Category.assoc _ _ _).symm).trans
      ((central_comp_iso φ X _ (h.2.2 X)).trans
        (congrArg (fun t => fieldGoal B'.X X ≫ t ▷ B'.X ≫ μ[B'.X]) (Category.assoc _ _ _)))⟩

/-- Every map to the unit algebra is central through the field goal. -/
theorem central_unit (X : C) [HasRightDual X] (f : Xᘁ ⊗ X ⟶ 𝟙_ C) :
    𝟙_ C ◁ f ≫ (λ_ (𝟙_ C)).hom = fieldGoal (𝟙_ C) X ≫ f ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom := by
  rw [leftUnitor_naturality, unitors_equal, rightUnitor_naturality, fieldGoal,
    braiding_tensorUnit_left, braiding_inv_tensorUnit_right]
  monoidal

/-- An algebra map to the unit algebra is a quantum moment map. -/
theorem isQuantumMomentMap_trivial (F : BraidedCategory.CoendAlgebra C)
    (c : F.toMon ⟶ Mon.trivial C) : F.IsQuantumMomentMap c.hom :=
  ⟨IsMonHom.one_hom c.hom, IsMonHom.mul_hom c.hom, fun X _ => central_unit X _⟩

section Looped

attribute [local instance] endofunctorMonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal Canon Canon.RightActionEnd

variable {E : Type u'} [Category.{v'} E] {act : C ⥤ E ⥤ E} [act.Monoidal]
  [∀ X : C, (tensorLeft X).IsLeftAdjoint] {O : E} {G : E ⥤ C}

omit [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- A map which evaluates to the contraction is central in the internal endomorphisms: the
contraction on an object acted on by an element is the contraction, linked with it. -/
theorem central_of_ev_eq_contraction (L : Canon.LoopedAction act) (adj : act.flip.obj O ⊣ G)
    (X : C) [HasRightDual X] (f : Xᘁ ⊗ X ⟶ G.obj O)
    (hf : (act.map f).app O ≫ ev adj O = L.contraction O X) :
    G.obj O ◁ f ≫ actOn adj O = fieldGoal (G.obj O) X ≫ f ▷ G.obj O ≫ actOn adj O := by
  refine hom_ext adj ?_
  change (act.map (G.obj O ◁ f ≫ actOn adj O)).app O ≫ ev adj O =
    (act.map (LoopedAction.linkPair (G.obj O) X ≫ f ▷ G.obj O ≫ actOn adj O)).app O ≫ ev adj O
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc, actOn_ev]
  rw [← δ_naturalityᵣ_assoc, ← δ_naturalityₗ_assoc, ← NatTrans.naturality_assoc,
    ← Functor.map_comp_assoc, hf]
  rw [L.contraction_natural, reassoc_of% (L.contraction_act (P := O))]

/-- The moment map of a looped action is a quantum moment map. -/
theorem isQuantumMomentMap_loopedMomentMap (F : BraidedCategory.CoendAlgebra C)
    (L : Canon.LoopedAction act) (adj : act.flip.obj O ⊣ G) :
    F.IsQuantumMomentMap (A := (algebra adj).X) (L.momentMap adj (coendToOther F)).hom :=
  letI : MonObj (coendToOther F).pt := (coendToOther F).monObj
  have h := (L.momentMap adj (coendToOther F)).isMonHom_hom
  ⟨h.one_hom, h.mul_hom, fun X _ =>
    central_of_ev_eq_contraction L adj X _ (L.momentMap_ι_ev adj (coendToOther F) X)⟩

end Looped

section Module

open MonoidalRightAction

variable {M : Type u'} [Category.{v} M] [MonoidalRightAction C M]

/-- An automorphism of `N ⊙ᵣ W`, applied beside `Y`, as an automorphism of `N ⊙ᵣ (W ⊗ Y)`. -/
def besideAut {N : M} {W : C} (e : N ⊙ᵣ W ≅ N ⊙ᵣ W) (Y : C) : N ⊙ᵣ (W ⊗ Y) ⟶ N ⊙ᵣ (W ⊗ Y) :=
  (αᵣ N W Y).hom ≫ e.hom ⊵ᵣ Y ≫ (αᵣ N W Y).inv

omit [BraidedCategory C] in
/-- It commutes with the maps of what stands beside. -/
theorem besideAut_natural {N : M} {W : C} (e : N ⊙ᵣ W ≅ N ⊙ᵣ W) {Y Y' : C} (g : Y ⟶ Y') :
    N ⊴ᵣ (W ◁ g) ≫ besideAut e Y' = besideAut e Y ≫ N ⊴ᵣ (W ◁ g) := by
  simp only [besideAut, whiskerRight_actionHomLeft, Category.assoc, Iso.inv_hom_id_assoc]
  rw [action_exchange_assoc]

omit [BraidedCategory C] in
/-- Two objects beside, one after the other, are their product beside. -/
theorem besideAut_whiskerRight {N : M} {W : C} (e : N ⊙ᵣ W ≅ N ⊙ᵣ W) (Y Z : C) :
    (αᵣ N (W ⊗ Y) Z).hom ≫ besideAut e Y ⊵ᵣ Z =
      N ⊴ᵣ (α_ W Y Z).hom ≫ besideAut e (Y ⊗ Z) ≫ N ⊴ᵣ (α_ W Y Z).inv ≫
        (αᵣ N (W ⊗ Y) Z).hom := by
  simp only [besideAut, comp_actionHomLeft, actionHomLeft_tensor, Category.assoc]
  rw [← actionHom_associator_assoc]
  congr 2
  rw [← cancel_mono ((αᵣ N W Y).hom ⊵ᵣ Z)]
  simp [← actionHom_associator]

/-- The contraction of `V* ⊗ V` with the loop of `V*` at an object. -/
def autContraction (E : TensorCat.BraidedModuleCategory C M) (P : M) (V : C) [HasRightDual V] :
    P ⊙ᵣ ((Vᘁ : C) ⊗ V) ⟶ P :=
  besideAut (E.aut P (Vᘁ : C)) V ≫ P ⊴ᵣ ε_ V (Vᘁ : C) ≫ (ρᵣ P).hom

/-- The contraction is natural in the object. -/
theorem autContraction_natural (E : TensorCat.BraidedModuleCategory C M) {P Q : M} (g : P ⟶ Q)
    (V : C) [HasRightDual V] :
    g ⊵ᵣ ((Vᘁ : C) ⊗ V) ≫ autContraction E Q V = autContraction E P V ≫ g := by
  have h := E.aut_naturality g (𝟙 (Vᘁ : C))
  rw [actionHom_id] at h
  simp only [autContraction, besideAut, actionHomLeft_tensor, Category.assoc,
    Iso.inv_hom_id_assoc]
  rw [← comp_actionHomLeft_assoc, h, comp_actionHomLeft_assoc,
    actionUnitIso_hom_naturality, action_exchange_assoc, actionHomLeft_tensor]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The contraction at an object acted on is the contraction at the object, braided with it. -/
theorem autContraction_act (E : TensorCat.BraidedModuleCategory C M) (N : M) (Z V : C)
    [HasRightDual V] :
    N ⊴ᵣ (β_ Z ((Vᘁ : C) ⊗ V)).hom ≫ (αᵣ N ((Vᘁ : C) ⊗ V) Z).hom ≫
        autContraction E N V ⊵ᵣ Z =
      N ⊴ᵣ (fieldGoal Z V ≫ (β_ ((Vᘁ : C) ⊗ V) Z).hom) ≫ (αᵣ N Z ((Vᘁ : C) ⊗ V)).hom ≫
        autContraction E (N ⊙ᵣ Z) V := by
  have hL : (αᵣ N ((Vᘁ : C) ⊗ V) Z).hom ≫ autContraction E N V ⊵ᵣ Z =
      N ⊴ᵣ (α_ (Vᘁ : C) V Z).hom ≫ besideAut (E.aut N (Vᘁ : C)) (V ⊗ Z) ≫
        N ⊴ᵣ ((α_ (Vᘁ : C) V Z).inv ≫ ε_ V (Vᘁ : C) ▷ Z ≫ (λ_ Z).hom) := by
    rw [autContraction, comp_actionHomLeft, comp_actionHomLeft,
      reassoc_of% besideAut_whiskerRight (E.aut N (Vᘁ : C)) V Z]
    simp [actionHom_leftUnitor]
  have hmove : ∀ {P P' : C} (g : P ⟶ P'), (αᵣ N P V).hom ≫ (N ⊴ᵣ g) ⊵ᵣ V =
      N ⊴ᵣ (g ▷ V) ≫ (αᵣ N P' V).hom := fun g => by
    simp [actionHomRight_whiskerRight]
  have hend : (αᵣ N (Z ⊗ (Vᘁ : C)) V).hom ≫ (αᵣ N Z (Vᘁ : C)).hom ⊵ᵣ V ≫
      (αᵣ (N ⊙ᵣ Z) (Vᘁ : C) V).inv ≫ (N ⊙ᵣ Z) ⊴ᵣ ε_ V (Vᘁ : C) ≫ (ρᵣ (N ⊙ᵣ Z)).hom =
      N ⊴ᵣ ((α_ Z (Vᘁ : C) V).hom ≫ Z ◁ ε_ V (Vᘁ : C) ≫ (ρ_ Z).hom) := by
    rw [← actionHom_associator_assoc, actionHomRight_comp, actionHomRight_comp,
      whiskerRight_actionHomLeft, actionHom_rightUnitor]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
  have hstart : (αᵣ N Z ((Vᘁ : C) ⊗ V)).hom ≫ (αᵣ (N ⊙ᵣ Z) (Vᘁ : C) V).hom ≫
      (αᵣ N Z (Vᘁ : C)).inv ⊵ᵣ V = N ⊴ᵣ (α_ Z (Vᘁ : C) V).inv ≫ (αᵣ N (Z ⊗ (Vᘁ : C)) V).hom := by
    rw [← cancel_epi (N ⊴ᵣ (α_ Z (Vᘁ : C) V).hom), actionHom_associator_assoc,
      hom_inv_actionHomLeft, Category.comp_id, actionHomRight_hom_inv_assoc]
  have hR : (αᵣ N Z ((Vᘁ : C) ⊗ V)).hom ≫ autContraction E (N ⊙ᵣ Z) V =
      N ⊴ᵣ ((α_ Z (Vᘁ : C) V).inv ≫ (β_ (Vᘁ : C) Z).inv ▷ V ≫ (α_ (Vᘁ : C) Z V).hom) ≫
        besideAut (E.aut N (Vᘁ : C)) (Z ⊗ V) ≫
        N ⊴ᵣ ((α_ (Vᘁ : C) Z V).inv ≫ (β_ Z (Vᘁ : C)).inv ▷ V ≫ (α_ Z (Vᘁ : C) V).hom ≫
          Z ◁ ε_ V (Vᘁ : C) ≫ (ρ_ Z).hom) := by
    have ha : (E.aut (N ⊙ᵣ Z) (Vᘁ : C)).hom = (αᵣ N Z (Vᘁ : C)).inv ≫
        N ⊴ᵣ (β_ (Vᘁ : C) Z).inv ≫ besideAut (E.aut N (Vᘁ : C)) Z ≫
          N ⊴ᵣ (β_ Z (Vᘁ : C)).inv ≫ (αᵣ N Z (Vᘁ : C)).hom := by
      simp only [E.aut_action, besideAut, Category.assoc]
    rw [autContraction, besideAut, ha]
    simp only [comp_actionHomLeft, Category.assoc]
    rw [reassoc_of% hstart, reassoc_of% hmove,
      reassoc_of% besideAut_whiskerRight (E.aut N (Vᘁ : C)) Z V, reassoc_of% hmove, hend]
    simp only [actionHomRight_comp, Category.assoc]
  have hp : (β_ Z ((Vᘁ : C) ⊗ V)).hom ≫ (α_ (Vᘁ : C) V Z).hom =
      fieldGoal Z V ≫ (β_ ((Vᘁ : C) ⊗ V) Z).hom ≫ (α_ Z (Vᘁ : C) V).inv ≫
        (β_ (Vᘁ : C) Z).inv ▷ V ≫ (α_ (Vᘁ : C) Z V).hom ≫ (Vᘁ : C) ◁ (β_ Z V).hom := by
    rw [fieldGoal, BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_left_hom]
    simp
  have hq : (α_ (Vᘁ : C) Z V).inv ≫ (β_ Z (Vᘁ : C)).inv ▷ V ≫ (α_ Z (Vᘁ : C) V).hom ≫
      Z ◁ ε_ V (Vᘁ : C) ≫ (ρ_ Z).hom =
      (Vᘁ : C) ◁ (β_ Z V).hom ≫ (α_ (Vᘁ : C) V Z).inv ≫ ε_ V (Vᘁ : C) ▷ Z ≫ (λ_ Z).hom := by
    have hn := BraidedCategory.braiding_naturality_right Z (ε_ V (Vᘁ : C))
    rw [BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_right] at hn
    rw [← cancel_epi ((β_ Z (Vᘁ : C)).hom ▷ V ≫ (α_ (Vᘁ : C) Z V).hom),
      ← cancel_epi (α_ Z (Vᘁ : C) V).inv]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
      hom_inv_whiskerRight_assoc] at hn ⊢
    rw [← reassoc_of% hn]
    simp
  rw [hL, hR, hq, ← actionHomRight_comp_assoc, hp]
  simp only [actionHomRight_comp, Category.assoc]
  rw [reassoc_of% besideAut_natural (E.aut N (Vᘁ : C)) (β_ Z V).hom]

/-- In a product which evaluates one factor after the other, taken in the braided opposite
order, a map which evaluates to the contraction is central. -/
theorem central_evaluated (E : TensorCat.BraidedModuleCategory C M) {N : M} {Z : C}
    (ev : N ⊙ᵣ Z ⟶ N) (m : Z ⊗ Z ⟶ Z) (hm : N ⊴ᵣ m ≫ ev = (αᵣ N Z Z).hom ≫ ev ⊵ᵣ Z ≫ ev)
    (V : C) [HasRightDual V] (f : (Vᘁ : C) ⊗ V ⟶ Z) (hf : N ⊴ᵣ f ≫ ev = autContraction E N V) :
    N ⊴ᵣ (Z ◁ f ≫ (β_ Z Z).hom ≫ m) ≫ ev =
      N ⊴ᵣ (fieldGoal Z V ≫ f ▷ Z ≫ (β_ Z Z).hom ≫ m) ≫ ev := by
  rw [BraidedCategory.braiding_naturality_right_assoc,
    BraidedCategory.braiding_naturality_left_assoc, ← Category.assoc (fieldGoal _ _)]
  simp only [actionHomRight_comp, Category.assoc, hm]
  rw [actionHomRight_whiskerRight_assoc, whiskerRight_actionHomLeft]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [action_exchange_assoc, ← comp_actionHomLeft_assoc, hf, autContraction_natural,
    reassoc_of% autContraction_act E N Z V]
  simp only [actionHomRight_comp, Category.assoc]

variable {N : M} [(actionLeft C N).IsLeftAdjoint]

omit [BraidedCategory C] in
/-- Maps into the internal endomorphisms are determined by their evaluations. -/
theorem hom_ext_internalHomEv {c : C} {f g : c ⟶ (internalEnd N).X}
    (h : N ⊴ᵣ f ≫ internalHomEv N N = N ⊴ᵣ g ≫ internalHomEv N N) : f = g :=
  ((Adjunction.ofIsLeftAdjoint (actionLeft C N)).homEquiv c N).symm.injective
    (((Adjunction.ofIsLeftAdjoint (actionLeft C N)).homEquiv_counit _ _ _).trans
      (h.trans ((Adjunction.ofIsLeftAdjoint (actionLeft C N)).homEquiv_counit _ _ _).symm))

omit [BraidedCategory C] in
/-- The product of the internal endomorphisms evaluates one factor after the other. -/
theorem mul_internalHomEv :
    N ⊴ᵣ μ[(internalEnd (A := C) N).X] ≫ internalHomEv N N =
      (αᵣ N (internalEnd N).X (internalEnd N).X).hom ≫
        internalHomEv N N ⊵ᵣ (internalEnd N).X ≫ internalHomEv N N :=
  ((Adjunction.ofIsLeftAdjoint (actionLeft C N)).homEquiv_counit _ _ _).symm.trans
    (((Adjunction.ofIsLeftAdjoint (actionLeft C N)).homEquiv _ _).symm_apply_apply _)

/-- The moment map of an object of a braided module category, into the braided opposite of its
internal endomorphisms, is a quantum moment map. -/
theorem isQuantumMomentMap_of_isMomentMap (E : TensorCat.BraidedModuleCategory C M)
    (F : BraidedCategory.CoendAlgebra C) (ρ : F.toMon ⟶ Mon.braidedOpposite (internalEnd N))
    (h : IsMomentMap F N E.aut ρ.hom) : F.IsQuantumMomentMap ρ.hom :=
  ⟨IsMonHom.one_hom ρ.hom, IsMonHom.mul_hom ρ.hom, fun V _ =>
    hom_ext_internalHomEv (central_evaluated E (internalHomEv N N) _ mul_internalHomEv V _
      ((h.2 V).trans (by simp only [autContraction, besideAut, Category.assoc])))⟩

end Module

end FactorizationHomology.Bridge
