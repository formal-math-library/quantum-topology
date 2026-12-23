/-
An automorphism of the action functor that realises a monodromy.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.LoopTwistBack
import Canon.CategoryTheory.Monoidal.Module.MomentMap

/-!
# A monodromy realised by an automorphism of the action functor

An automorphism of an action is carried by an equivalence to one of the action functor of a module
category, and where it contracts as the loops of the action do, the carried one has the
contractions of the monodromy.

* `FactorizationHomology.Bridge.exists_realisation_of_equivalence`
-/

universe v u u' uE

open CategoryTheory MonoidalCategory MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace FactorizationHomology.Bridge

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] {E : Type uE} [Category.{v} E]
  {M : Type u'} [Category.{v} M] [MonoidalRightAction A M]

attribute [local instance] endofunctorMonoidalCategory

section Carry

variable {act : A ⥤ E ⥤ E} (Φ : E ⥤ M) [Φ.IsEquivalence]
  (ψ : ∀ (a : A) (P : E), Φ.obj ((act.obj a).obj P) ≅ Φ.obj P ⊙ᵣ a)
  (hψ : ∀ (a : A) {P P' : E} (g : P ⟶ P'),
    Φ.map ((act.obj a).map g) ≫ (ψ a P').hom = (ψ a P).hom ≫ Φ.map g ⊵ᵣ a)
  (hψ' : ∀ {a b : A} (f : a ⟶ b) (P : E),
    Φ.map ((act.map f).app P) ≫ (ψ b P).hom = (ψ a P).hom ≫ Φ.obj P ⊴ᵣ f)

/-- An automorphism of an action carried along an equivalence to the action functor. -/
def carriedAutomorphism (G : act ≅ act) (m : M) (a : A) : m ⊙ᵣ a ≅ m ⊙ᵣ a :=
  (actionRight M a).mapIso (Φ.objObjPreimageIso m).symm ≪≫ (ψ a (Φ.objPreimage m)).symm ≪≫
    Φ.mapIso ((G.app a).app (Φ.objPreimage m)) ≪≫ ψ a (Φ.objPreimage m) ≪≫
      (actionRight M a).mapIso (Φ.objObjPreimageIso m)

include hψ in
/-- The carried automorphism at a map from the image of an object. -/
theorem comp_carriedAutomorphism (G : act ≅ act) {m : M} {P : E} (g : Φ.obj P ⟶ m) (a : A) :
    (ψ a P).hom ≫ g ⊵ᵣ a ≫ (carriedAutomorphism Φ ψ G m a).hom =
      Φ.map ((G.hom.app a).app P) ≫ (ψ a P).hom ≫ g ⊵ᵣ a := by
  let h := Φ.preimage (g ≫ (Φ.objObjPreimageIso m).inv)
  have hg : Φ.map h ≫ (Φ.objObjPreimageIso m).hom = g := by simp [h]
  rw [← hg]
  simp only [carriedAutomorphism, Iso.trans_hom, Functor.mapIso_hom, comp_actionHomLeft,
    Category.assoc, Iso.app_hom, Iso.symm_hom]
  change (ψ a P).hom ≫ Φ.map h ⊵ᵣ a ≫ (Φ.objObjPreimageIso m).hom ⊵ᵣ a ≫
      (Φ.objObjPreimageIso m).inv ⊵ᵣ a ≫ (ψ a _).inv ≫ Φ.map ((G.hom.app a).app _) ≫
        (ψ a _).hom ≫ (Φ.objObjPreimageIso m).hom ⊵ᵣ a =
    Φ.map ((G.hom.app a).app P) ≫ (ψ a P).hom ≫ Φ.map h ⊵ᵣ a ≫
      (Φ.objObjPreimageIso m).hom ⊵ᵣ a
  rw [hom_inv_actionHomLeft_assoc, ← reassoc_of% (hψ a h), Iso.hom_inv_id_assoc,
    ← reassoc_of% (hψ a h), ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  exact congrArg (fun t => Φ.map t ≫ _) ((G.hom.app a).naturality h)

include hψ hψ' in
/-- The carried automorphism is natural in both variables. -/
theorem carriedAutomorphism_natural (G : act ≅ act) {m m' : M} {a a' : A} (f : m ⟶ m')
    (g : a ⟶ a') :
    (f ⊙ᵣₘ g) ≫ (carriedAutomorphism Φ ψ G m' a').hom =
      (carriedAutomorphism Φ ψ G m a).hom ≫ (f ⊙ᵣₘ g) := by
  let e := Φ.objObjPreimageIso m
  let P := Φ.objPreimage m
  rw [← cancel_epi (e.hom ⊵ᵣ a), ← cancel_epi (ψ a P).hom]
  have hn : Φ.map ((act.map g).app P) ≫ Φ.map ((G.hom.app a').app P) =
      Φ.map ((G.hom.app a).app P) ≫ Φ.map ((act.map g).app P) := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← NatTrans.comp_app, ← NatTrans.comp_app,
      G.hom.naturality]
  rw [reassoc_of% (comp_carriedAutomorphism Φ ψ hψ G e.hom a), actionHom_def', Category.assoc,
    ← action_exchange_assoc, ← reassoc_of% (hψ' g P), ← comp_actionHomLeft_assoc,
    comp_carriedAutomorphism Φ ψ hψ G (e.hom ≫ f) a', reassoc_of% hn, reassoc_of% (hψ' g P),
    comp_actionHomLeft, action_exchange_assoc]

end Carry

variable [BraidedCategory A] {act : A ⥤ E ⥤ E} [act.Monoidal] {O' : E}
  (L : Canon.LoopedAction act) {O : M} (Ll : ∀ a b : A, (O ⊙ᵣ a) ⊙ᵣ b ≅ (O ⊙ᵣ a) ⊙ᵣ b)
  (Φ : E ⥤ M) [Φ.IsEquivalence] (ω : Φ.obj O' ≅ O)
  (ψ : ∀ (a : A) (P : E), Φ.obj ((act.obj a).obj P) ≅ Φ.obj P ⊙ᵣ a)
  (hψ : ∀ (a : A) {P P' : E} (g : P ⟶ P'),
    Φ.map ((act.obj a).map g) ≫ (ψ a P').hom = (ψ a P).hom ≫ Φ.map g ⊵ᵣ a)
  (hψ' : ∀ {a b : A} (f : a ⟶ b) (P : E),
    Φ.map ((act.map f).app P) ≫ (ψ b P).hom = (ψ a P).hom ≫ Φ.obj P ⊴ᵣ f)
  (P : ∀ a : A, O ⊙ᵣ a ⟶ O ⊙ᵣ a) (R : 𝟭 A ≅ 𝟭 A)
  (hassoc : ∀ a b : A, Φ.map ((μ act a b).app O') ≫ (ψ (a ⊗ b) O').hom ≫ ω.hom ⊵ᵣ (a ⊗ b) ≫
      (αᵣ O a b).hom ≫ P a ⊵ᵣ b ≫ (O ⊙ᵣ a) ⊴ᵣ R.hom.app b =
    (ψ b ((act.obj a).obj O')).hom ≫ ((ψ a O').hom ≫ ω.hom ⊵ᵣ a) ⊵ᵣ b)
  (hloop : ∀ a b : A, Φ.map ((L.loop b).hom.app ((act.obj a).obj O')) ≫
      Φ.map ((μ act a b).app O') ≫ (ψ (a ⊗ b) O').hom ≫ ω.hom ⊵ᵣ (a ⊗ b) ≫ (αᵣ O a b).hom =
    Φ.map ((μ act a b).app O') ≫ (ψ (a ⊗ b) O').hom ≫ ω.hom ⊵ᵣ (a ⊗ b) ≫ (αᵣ O a b).hom ≫
      (Ll a b).hom)

include hψ hψ' hassoc hloop in
/-- An automorphism of a looped action with the contractions of the loops gives an automorphism of
the action functor with the contractions of the monodromy. -/
theorem exists_realisation_of_equivalence
    (hG : ∃ G : act ≅ act, ∀ (Q : E) (V : A) [HasRightDual V],
      (δ act (Vᘁ : A) V).app Q ≫ (act.obj V).map ((G.hom.app (Vᘁ : A)).app Q) ≫
        (μ act (Vᘁ : A) V).app Q ≫ (act.map (ε_ V (Vᘁ : A))).app Q ≫ (η act).app Q =
        L.contraction Q V) :
    ∃ Γ : ∀ (m : M) (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a,
      (∀ {m m' : M} {a a' : A} (f : m ⟶ m') (g : a ⟶ a'),
        (f ⊙ᵣₘ g) ≫ (Γ m' a').hom = (Γ m a).hom ≫ (f ⊙ᵣₘ g)) ∧
      ∀ (V : A) [HasRightDual V],
        (Γ O (Vᘁ : A)).hom ⊵ᵣ V ≫ (αᵣ O (Vᘁ : A) V).inv ≫
            O ⊴ᵣ ε_ V (Vᘁ : A) ≫ (ρᵣ O).hom =
          (Ll (Vᘁ : A) V).hom ≫ (αᵣ O (Vᘁ : A) V).inv ≫ O ⊴ᵣ ε_ V (Vᘁ : A) ≫ (ρᵣ O).hom := by
  obtain ⟨G, hG⟩ := hG
  let Γ := carriedAutomorphism Φ ψ G
  refine ⟨Γ, fun f g => carriedAutomorphism_natural Φ ψ hψ hψ' G f g, fun V _ => ?_⟩
  let χ : ∀ a, Φ.obj ((act.obj a).obj O') ≅ O ⊙ᵣ a := fun a =>
    ψ a O' ≪≫ (actionRight M a).mapIso ω
  let C : ∀ a b, Φ.obj ((act.obj b).obj ((act.obj a).obj O')) ≅ (O ⊙ᵣ a) ⊙ᵣ b := fun a b =>
    Φ.mapIso ((Functor.Monoidal.μIso act a b).app O') ≪≫ χ (a ⊗ b) ≪≫ αᵣ O a b
  have hC : ∀ a b, (C a b).hom =
      Φ.map ((μ act a b).app O') ≫ (ψ (a ⊗ b) O').hom ≫ ω.hom ⊵ᵣ (a ⊗ b) ≫ (αᵣ O a b).hom :=
    fun a b => by
      change Φ.map _ ≫ ((ψ (a ⊗ b) O').hom ≫ ω.hom ⊵ᵣ (a ⊗ b)) ≫ _ = _
      rw [Category.assoc]
      rfl
  have hκ : ∀ a b, (C a b).hom ≫ P a ⊵ᵣ b ≫ (O ⊙ᵣ a) ⊴ᵣ R.hom.app b =
      (ψ b ((act.obj a).obj O')).hom ≫ (χ a).hom ⊵ᵣ b := fun a b => by
    rw [hC]
    simp only [Category.assoc]
    exact hassoc a b
  have hΓ : ∀ a, (χ a).hom ≫ (Γ O a).hom = Φ.map ((G.hom.app a).app O') ≫ (χ a).hom := fun a => by
    exact (Category.assoc _ _ _).trans (comp_carriedAutomorphism Φ ψ hψ G ω.hom a)
  have hn : ∀ {a b : A} (f : a ⟶ b), O ⊴ᵣ f ≫ (Γ O b).hom = (Γ O a).hom ≫ O ⊴ᵣ f := fun f => by
    simpa only [id_actionHom] using
      carriedAutomorphism_natural Φ ψ hψ hψ' G (𝟙 O) f
  -- beside the unit the automorphism goes through the associativity as it is
  have hone : ∀ a, Φ.map ((act.obj (𝟙_ A)).map ((G.hom.app a).app O')) ≫ (C a (𝟙_ A)).hom =
      (C a (𝟙_ A)).hom ≫ (Γ O a).hom ⊵ᵣ 𝟙_ A := fun a => by
    have hG₁ : (act.obj (𝟙_ A)).map ((G.hom.app a).app O') ≫ (μ act a (𝟙_ A)).app O' =
        (μ act a (𝟙_ A)).app O' ≫ (G.hom.app (a ⊗ 𝟙_ A)).app O' := by
      have h₁ := obj_zero_map_μ_app act ((G.hom.app a).app O')
      have h₂ := obj_zero_map_μ_app act (𝟙 ((act.obj a).obj O'))
      simp only [CategoryTheory.Functor.map_id, Category.id_comp] at h₂
      rw [h₁, h₂, Category.assoc]
      refine congrArg ((η act).app _ ≫ ·) ?_
      erw [Category.id_comp]
      exact (NatTrans.congr_app (G.hom.naturality (ρ_ a).inv) O').symm
    have hα : (Γ O (a ⊗ 𝟙_ A)).hom ≫ (αᵣ O a (𝟙_ A)).hom =
        (αᵣ O a (𝟙_ A)).hom ≫ (Γ O a).hom ⊵ᵣ 𝟙_ A := by
      have hu : (αᵣ O a (𝟙_ A)).hom ≫ (ρᵣ (O ⊙ᵣ a)).hom = O ⊴ᵣ (ρ_ a).hom :=
        (actionHom_rightUnitor a O).symm
      rw [← cancel_mono (ρᵣ (O ⊙ᵣ a)).hom, Category.assoc, Category.assoc,
        ← actionUnitIso_hom_naturality, hu, reassoc_of% hu, ← hn]
    simp only [C, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
    change Φ.map _ ≫ Φ.map ((μ act a (𝟙_ A)).app O') ≫ (χ (a ⊗ 𝟙_ A)).hom ≫ _ =
      Φ.map ((μ act a (𝟙_ A)).app O') ≫ (χ (a ⊗ 𝟙_ A)).hom ≫ _
    rw [← Functor.map_comp_assoc, hG₁, Functor.map_comp_assoc, ← reassoc_of% hΓ, hα]
  -- so the twist of the first disc commutes with it
  have hP : ∀ a, (Γ O a).hom ≫ P a = P a ≫ (Γ O a).hom := fun a => by
    have h : ((Γ O a).hom ⊵ᵣ 𝟙_ A ≫ P a ⊵ᵣ 𝟙_ A) ≫ (O ⊙ᵣ a) ⊴ᵣ R.hom.app (𝟙_ A) =
        (P a ⊵ᵣ 𝟙_ A ≫ (Γ O a).hom ⊵ᵣ 𝟙_ A) ≫ (O ⊙ᵣ a) ⊴ᵣ R.hom.app (𝟙_ A) := by
      rw [← cancel_epi (C a (𝟙_ A)).hom]
      simp only [Category.assoc]
      dsimp only [Functor.id_obj] at hκ ⊢
      rw [← reassoc_of% (hone a), hκ, ← action_exchange, reassoc_of% (hκ a (𝟙_ A)),
        reassoc_of% (hψ _ _), ← comp_actionHomLeft, ← comp_actionHomLeft, hΓ]
    have h' := (cancel_mono _).1 h
    rw [← comp_actionHomLeft, ← comp_actionHomLeft] at h'
    rw [unit_actionHomRight, unit_actionHomRight, cancel_epi, cancel_mono] at h'
    exact h'
  let a : A := (Vᘁ : A)
  have hτ : (Γ O a).hom ⊵ᵣ V ≫ P a ⊵ᵣ V ≫ (O ⊙ᵣ a) ⊴ᵣ R.hom.app V =
      P a ⊵ᵣ V ≫ (O ⊙ᵣ a) ⊴ᵣ R.hom.app V ≫ (Γ O a).hom ⊵ᵣ V := by
    rw [← comp_actionHomLeft_assoc, hP, comp_actionHomLeft_assoc]
    exact congrArg (P a ⊵ᵣ V ≫ ·) (action_exchange _ _).symm
  have : IsIso (P a ⊵ᵣ V ≫ (O ⊙ᵣ a) ⊴ᵣ R.hom.app V) := by
    rw [show P a ⊵ᵣ V ≫ (O ⊙ᵣ a) ⊴ᵣ R.hom.app V = (C a V).inv ≫
      (ψ V ((act.obj a).obj O')).hom ≫ (χ a).hom ⊵ᵣ V by rw [← hκ, Iso.inv_hom_id_assoc]]
    have : IsIso ((χ a).hom ⊵ᵣ V) := ((actionRight M V).mapIso (χ a)).isIso_hom
    infer_instance
  have hbeside : Φ.map ((act.obj V).map ((G.hom.app a).app O')) ≫ (C a V).hom =
      (C a V).hom ≫ (Γ O a).hom ⊵ᵣ V := by
    rw [← cancel_mono (P a ⊵ᵣ V ≫ (O ⊙ᵣ a) ⊴ᵣ R.hom.app V)]
    simp only [Category.assoc]
    rw [hτ, hκ, reassoc_of% (hκ a V), reassoc_of% (hψ _ _), ← comp_actionHomLeft,
      ← comp_actionHomLeft, hΓ]
  have hcontr : (L.loop V).hom.app ((act.obj a).obj O') ≫ (μ act a V).app O' ≫
      (act.map (ε_ V a)).app O' = (act.obj V).map ((G.hom.app a).app O') ≫ (μ act a V).app O' ≫
        (act.map (ε_ V a)).app O' := by
    rw [← cancel_epi ((δ act a V).app O'), ← cancel_mono ((η act).app O')]
    simp only [Category.assoc]
    exact (hG O' V).symm
  have he : (χ (a ⊗ V)).hom ≫ O ⊴ᵣ ε_ V a =
      Φ.map ((act.map (ε_ V a)).app O') ≫ (χ (𝟙_ A)).hom := by
    change ((ψ _ O').hom ≫ ω.hom ⊵ᵣ _) ≫ _ = _ ≫ (ψ _ O').hom ≫ ω.hom ⊵ᵣ _
    rw [Category.assoc, ← action_exchange, reassoc_of% (hψ' (ε_ V a) O')]
  have hC' : ∀ {Y : M} (f : O ⊙ᵣ (a ⊗ V) ⟶ Y), (C a V).hom ≫ (αᵣ O a V).inv ≫ f =
      Φ.map ((μ act a V).app O') ≫ (χ (a ⊗ V)).hom ≫ f := fun f => by
    simp [C]
  rw [← cancel_epi (C a V).hom, ← reassoc_of% hbeside]
  have hl : (C a V).hom ≫ (Ll a V).hom =
      Φ.map ((L.loop V).hom.app ((act.obj a).obj O')) ≫ (C a V).hom := by
    rw [hC]
    simp only [Category.assoc]
    exact (hloop a V).symm
  rw [reassoc_of% hl, hC', reassoc_of% he, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  simp only [Category.assoc, hcontr]

end FactorizationHomology.Bridge

end
