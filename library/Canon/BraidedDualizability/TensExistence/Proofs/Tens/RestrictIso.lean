/-
Functoriality of restricted bimodule categories.
-/
import Canon.BraidedDualizability.Base.Proofs.Bimodule
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.Reverse
import Canon.Lemmas.PrTensor.EquivalenceEnoughProjectives
import Canon.Lemmas.PrTensor.UnitFunctor
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Functoriality of restricted bimodule categories

Restriction of bimodule categories along monoidal functors takes monoidal isomorphisms and
equivalences to equivalences, composites to iterated restrictions and identities to identities.

## Main definitions

* `BraidedDualizability.TensBridge.restrictLeftHom`: a bimodule functor restricted along
  monoidally isomorphic functors.

## Main results

* `BraidedDualizability.TensBridge.nonempty_equivalence_restrictLeft`,
  `nonempty_equivalence_restrictLeft_restrictLeft`, `nonempty_equivalence_restrictLeft_id`, and
  their right-hand forms, which follow by reversal.
* `BraidedDualizability.TensBridge.exists_iso_isMonoidal_of_vect`: monoidal cocontinuous linear
  functors from vector spaces to a tensor category are monoidally isomorphic.
-/

universe u

open CategoryTheory MonoidalCategory PrTensor
open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.LaxLeftLinear Functor.OplaxLeftLinear
  Functor.LaxRightLinear Functor.OplaxRightLinear

namespace BraidedDualizability.TensBridge

variable {k : Type u} [Field k] {A B A' B' A'' B'' : TensCat k} {M N : BimodCatB A B}

section Left

variable {F F' : A'.carrier ⥤ A.carrier} [F.Monoidal] [F'.Monoidal]
  {hF : IsCocontinuousLinear k F} {hF' : IsCocontinuousLinear k F'}

/-- A bimodule functor between the restrictions along monoidally isomorphic functors. -/
def restrictLeftHom (φ : F ≅ F') [NatTrans.IsMonoidal φ.hom] (G : M ⟶ N) :
    restrictLeft F hF M ⟶ restrictLeft F' hF' N where
  toBimoduleFunctor :=
    letI := Canon.restrictLeftAction F M.carrier
    letI := Canon.restrictLeftAction F' N.carrier
    { toFunctor := G.toBimoduleFunctor.toFunctor
      leftLinear := TensorCat.leftLinearOfLineator _
        (fun (a : A'.carrier) m =>
          (Functor.LeftLinear.μₗIso G.toBimoduleFunctor.toFunctor (F.obj a) m).symm ≪≫
            ((MonoidalLeftAction.curriedAction A.carrier N.carrier).mapIso (φ.app a)).app _)
        (fun {a a'} f m => by
          change G.toBimoduleFunctor.toFunctor.map (F.map f ⊵ₗ m) ≫ δₗ _ _ _ ≫ φ.hom.app a' ⊵ₗ _ =
            (δₗ _ _ _ ≫ φ.hom.app a ⊵ₗ _) ≫ F'.map f ⊵ₗ _
          rw [δₗ_naturality_left_assoc, Category.assoc, ← MonoidalLeftAction.comp_actionHomLeft,
            ← MonoidalLeftAction.comp_actionHomLeft, φ.hom.naturality])
        (fun a _ _ g => by
          change G.toBimoduleFunctor.toFunctor.map (F.obj a ⊴ₗ g) ≫ δₗ _ _ _ ≫ φ.hom.app a ⊵ₗ _ =
            (δₗ _ _ _ ≫ φ.hom.app a ⊵ₗ _) ≫ F'.obj a ⊴ₗ _
          rw [δₗ_naturality_right_assoc, Category.assoc, MonoidalLeftAction.action_exchange])
        (fun a a' (m : M.carrier) => by
          change (δₗ _ _ _ ≫ φ.hom.app (a ⊗ a') ⊵ₗ _) ≫ δ F' a a' ⊵ₗ _ ≫ (αₗ _ _ _).hom =
            G.toBimoduleFunctor.toFunctor.map (δ F a a' ⊵ₗ m ≫ (αₗ _ _ m).hom) ≫
              (δₗ _ _ _ ≫ φ.hom.app a ⊵ₗ _) ≫
                F'.obj a ⊴ₗ (δₗ _ _ _ ≫ φ.hom.app a' ⊵ₗ _)
          have h : φ.hom.app (a ⊗ a') ≫ δ F' a a' =
              δ F a a' ≫ (φ.hom.app a ⊗ₘ φ.hom.app a') := by
            rw [← cancel_epi (μ F a a'), NatTrans.IsMonoidal.tensor_assoc]
            simp
          rw [Category.assoc, ← MonoidalLeftAction.comp_actionHomLeft_assoc, h,
            MonoidalLeftAction.comp_actionHomLeft_assoc, Functor.map_comp, Category.assoc,
            ← δₗ_naturality_left_assoc]
          congr 1
          have h₂ := MonoidalLeftAction.actionAssocIso_hom_naturality (φ.hom.app a) (φ.hom.app a')
            (𝟙 (G.toBimoduleFunctor.toFunctor.obj m))
          rw [MonoidalLeftAction.actionHom_id, MonoidalLeftAction.actionHom_id,
            MonoidalLeftAction.actionHom_def] at h₂
          rw [h₂, δₗ_associativity_assoc, MonoidalLeftAction.actionHomRight_comp,
            Category.assoc, ← MonoidalLeftAction.action_exchange_assoc])
        (fun (m : M.carrier) => by
          change (δₗ _ _ _ ≫ φ.hom.app (𝟙_ A'.carrier) ⊵ₗ _) ≫ η F' ⊵ₗ _ ≫ (λₗ _).hom =
            G.toBimoduleFunctor.toFunctor.map (η F ⊵ₗ m ≫ (λₗ m).hom)
          have h : φ.hom.app (𝟙_ A'.carrier) ≫ η F' = η F := by
            rw [← cancel_epi (ε F), NatTrans.IsMonoidal.unit_assoc]
            simp
          rw [Category.assoc, ← MonoidalLeftAction.comp_actionHomLeft_assoc, h,
            Functor.map_comp, ← δₗ_naturality_left_assoc, δₗ_unitality_hom])
      rightLinear := G.toBimoduleFunctor.rightLinear
      isRightExactLinear := G.toBimoduleFunctor.isRightExactLinear
      middle := fun a (m : M.carrier) b => by
        change G.toBimoduleFunctor.toFunctor.map
            (TensorCat.BimoduleCategory.middleAssocIso (F.obj a) m b).hom ≫
            (δₗ _ _ _ ≫ φ.hom.app a ⊵ₗ _) ≫ F'.obj a ⊴ₗ δᵣ _ m b =
          δᵣ _ _ b ≫ (δₗ _ _ _ ≫ φ.hom.app a ⊵ₗ _) ⊵ᵣ b ≫
            (TensorCat.BimoduleCategory.middleAssocIso (F'.obj a) _ b).hom
        have h := TensorCat.BimoduleCategory.middleAssocIso_hom_naturality (φ.hom.app a)
          (𝟙 (G.toBimoduleFunctor.toFunctor.obj m)) (𝟙 b)
        simp only [MonoidalRightAction.actionHom_id, MonoidalLeftAction.actionHom_id,
          MonoidalRightAction.id_actionHomLeft] at h
        rw [MonoidalRightAction.comp_actionHomLeft, Category.assoc, Category.assoc,
          ← MonoidalLeftAction.action_exchange,
          reassoc_of% (G.toBimoduleFunctor.middle (F.obj a) m b), ← h] }
  preservesColimits := G.preservesColimits

/-- Monoidal isomorphisms and equivalences give equivalent left restrictions. -/
theorem nonempty_equivalence_restrictLeft (φ : F ≅ F') [NatTrans.IsMonoidal φ.hom]
    (h : Nonempty (Bicategory.Equivalence M N)) :
    Nonempty (Bicategory.Equivalence (restrictLeft F hF M) (restrictLeft F' hF' N)) := by
  obtain ⟨e⟩ := h
  have : (restrictLeftHom (hF := hF) (hF' := hF') φ
      e.hom).toBimoduleFunctor.toFunctor.IsEquivalence := PrTensorLemmas.isEquivalence_bimodCatB e
  exact nonempty_equivalence_of_isEquivalence (restrictLeftHom (hF := hF) (hF' := hF') φ e.hom)

/-- Left restriction along a composite is iterated restriction. -/
theorem nonempty_equivalence_restrictLeft_restrictLeft {G : A''.carrier ⥤ A'.carrier} [G.Monoidal]
    {hG : IsCocontinuousLinear k G} {hGF : IsCocontinuousLinear k (G ⋙ F)} :
    Nonempty (Bicategory.Equivalence (restrictLeft (G ⋙ F) hGF M)
      (restrictLeft G hG (restrictLeft F hF M))) := by
  let X := restrictLeft (G ⋙ F) hGF M
  let Y := restrictLeft G hG (restrictLeft F hF M)
  let H : X ⟶ Y :=
    { toBimoduleFunctor :=
        { toFunctor := (𝟭 M.carrier : _ ⥤ _)
          leftLinear := TensorCat.leftLinearOfLineator _ (fun _ _ => Iso.refl _)
            (fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
            (fun _ _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
            (fun a a' (m : M.carrier) => by
              change 𝟙 _ ≫ F.map (δ G a a') ⊵ₗ m ≫ δ F _ _ ⊵ₗ m ≫ (αₗ _ _ m).hom =
                (δ (G ⋙ F) a a' ⊵ₗ m ≫ (αₗ _ _ m).hom) ≫ 𝟙 _ ≫ F.obj (G.obj a) ⊴ₗ 𝟙 _
              simp)
            (fun (m : M.carrier) => by
              change 𝟙 _ ≫ F.map (η G) ⊵ₗ m ≫ η F ⊵ₗ m ≫ (λₗ m).hom =
                η (G ⋙ F) ⊵ₗ m ≫ (λₗ m).hom
              simp)
          rightLinear := TensorCat.rightLinearOfLineator _ (fun _ _ => Iso.refl _)
            (fun _ _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
            (fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
            (fun (m : M.carrier) b b' => by
              change 𝟙 _ ≫ (αᵣ m b b').hom = (αᵣ m b b').hom ≫ 𝟙 _ ≫ 𝟙 _ ⊵ᵣ b'
              simp)
            (fun _ => Category.id_comp _)
          isRightExactLinear :=
            IsCocontinuousLinear.isRightExactLinear k (isCocontinuousLinear_id k)
          middle := fun a (m : M.carrier) b => by
            change (TensorCat.BimoduleCategory.middleAssocIso (F.obj (G.obj a)) m b).hom ≫ 𝟙 _ ≫
                F.obj (G.obj a) ⊴ₗ 𝟙 _ =
              𝟙 _ ≫ 𝟙 _ ⊵ᵣ b ≫
                (TensorCat.BimoduleCategory.middleAssocIso (F.obj (G.obj a)) m b).hom
            simp }
      preservesColimits := (inferInstance : Limits.PreservesColimitsOfSize.{u, u} (𝟭 M.carrier)) }
  have : H.toBimoduleFunctor.toFunctor.IsEquivalence :=
    inferInstanceAs (𝟭 M.carrier).IsEquivalence
  exact nonempty_equivalence_of_isEquivalence H

/-- Left restriction along the identity changes nothing. -/
theorem nonempty_equivalence_restrictLeft_id {h : IsCocontinuousLinear k (𝟭 A.carrier)} :
    Nonempty (Bicategory.Equivalence (restrictLeft (𝟭 A.carrier) h M) M) := by
  let H : restrictLeft (𝟭 A.carrier) h M ⟶ M :=
    { toBimoduleFunctor :=
        { toFunctor := (𝟭 M.carrier : _ ⥤ _)
          leftLinear := TensorCat.leftLinearOfLineator _ (fun _ _ => Iso.refl _)
            (fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
            (fun _ _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
            (fun a a' (m : M.carrier) => by
              change 𝟙 _ ≫ (αₗ a a' m).hom =
                (δ (𝟭 A.carrier) a a' ⊵ₗ m ≫ (αₗ a a' m).hom) ≫ 𝟙 _ ≫ a ⊴ₗ 𝟙 _
              simp)
            (fun (m : M.carrier) => by
              change 𝟙 _ ≫ (λₗ m).hom = η (𝟭 A.carrier) ⊵ₗ m ≫ (λₗ m).hom
              simp)
          rightLinear := TensorCat.rightLinearOfLineator _ (fun _ _ => Iso.refl _)
            (fun _ _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
            (fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
            (fun (m : M.carrier) b b' => by
              change 𝟙 _ ≫ (αᵣ m b b').hom = (αᵣ m b b').hom ≫ 𝟙 _ ≫ 𝟙 _ ⊵ᵣ b'
              simp)
            (fun _ => Category.id_comp _)
          isRightExactLinear :=
            IsCocontinuousLinear.isRightExactLinear k (isCocontinuousLinear_id k)
          middle := fun a (m : M.carrier) b => by
            change (TensorCat.BimoduleCategory.middleAssocIso a m b).hom ≫ 𝟙 _ ≫ a ⊴ₗ 𝟙 _ =
              𝟙 _ ≫ 𝟙 _ ⊵ᵣ b ≫ (TensorCat.BimoduleCategory.middleAssocIso a m b).hom
            simp }
      preservesColimits := (inferInstance : Limits.PreservesColimitsOfSize.{u, u} (𝟭 M.carrier)) }
  have : H.toBimoduleFunctor.toFunctor.IsEquivalence :=
    inferInstanceAs (𝟭 M.carrier).IsEquivalence
  exact nonempty_equivalence_of_isEquivalence H

end Left

section Right

variable {F F' : B'.carrier ⥤ B.carrier} [F.Monoidal] [F'.Monoidal]
  {hF : IsCocontinuousLinear k F} {hF' : IsCocontinuousLinear k F'}

/-- A monoidal transformation is monoidal between the multiplication opposites. -/
theorem isMonoidal_reverse {C D : TensCat k} {F G : C.carrier ⥤ D.carrier} [F.Monoidal]
    [G.Monoidal] (φ : F ⟶ G) [NatTrans.IsMonoidal φ] :
    NatTrans.IsMonoidal (F₁ := reverseFunctor F) (F₂ := reverseFunctor G) φ where
  unit := NatTrans.IsMonoidal.unit (τ := φ)
  tensor := fun (x y : C.carrier) => NatTrans.IsMonoidal.tensor (τ := φ) y x

/-- Monoidal isomorphisms and equivalences give equivalent right restrictions. -/
theorem nonempty_equivalence_restrictRight (φ : F ≅ F') [NatTrans.IsMonoidal φ.hom]
    (h : Nonempty (Bicategory.Equivalence M N)) :
    Nonempty (Bicategory.Equivalence (restrictRight F hF M) (restrictRight F' hF' N)) :=
  haveI := isMonoidal_reverse φ.hom
  nonempty_equivalence_reverse (nonempty_equivalence_restrictLeft (hF := hF) (hF' := hF')
    (F := reverseFunctor F) (F' := reverseFunctor F') φ (nonempty_equivalence_reverse h))

/-- Right restriction along a composite is iterated restriction. -/
theorem nonempty_equivalence_restrictRight_restrictRight {G : B''.carrier ⥤ B'.carrier} [G.Monoidal]
    {hG : IsCocontinuousLinear k G} {hGF : IsCocontinuousLinear k (G ⋙ F)} :
    Nonempty (Bicategory.Equivalence (restrictRight (G ⋙ F) hGF M)
      (restrictRight G hG (restrictRight F hF M))) :=
  nonempty_equivalence_reverse (nonempty_equivalence_restrictLeft_restrictLeft
    (F := reverseFunctor F) (G := reverseFunctor G) (M := reverse M) (hF := hF) (hG := hG)
    (hGF := hGF))

/-- Right restriction along the identity changes nothing. -/
theorem nonempty_equivalence_restrictRight_id {h : IsCocontinuousLinear k (𝟭 B.carrier)} :
    Nonempty (Bicategory.Equivalence (restrictRight (𝟭 B.carrier) h M) M) :=
  nonempty_equivalence_reverse
    (nonempty_equivalence_restrictLeft_id (M := reverse M) (h := h))

end Right

/-- Two monoidal cocontinuous linear functors from vector spaces to a tensor category are
monoidally isomorphic. -/
theorem exists_iso_isMonoidal_of_vect (F F' : ModuleCat.{u} k ⥤ A.carrier) [F.Monoidal]
    [F'.Monoidal] (hF : IsCocontinuousLinear k F) (hF' : IsCocontinuousLinear k F') :
    ∃ φ : F ≅ F', NatTrans.IsMonoidal φ.hom := by
  obtain ⟨_, _, _⟩ := hF
  obtain ⟨_, _, _⟩ := hF'
  let e : F.obj (ModuleCat.of k k) ≅ F'.obj (ModuleCat.of k k) :=
    (Functor.Monoidal.εIso F).symm ≪≫ Functor.Monoidal.εIso F'
  obtain ⟨α, hα⟩ := PrTensorLemmas.exists_natTrans_app_unit F F' e.hom
  have : IsIso (α.app (ModuleCat.of k k)) := hα ▸ inferInstance
  have := PrTensorLemmas.isIso_of_isIso_app_unit k A.carrier F F' α
  have hunit : α.app (𝟙_ (ModuleCat.{u} k)) = η F ≫ ε F' := hα
  refine ⟨asIso α, ?_, fun V W => ?_⟩
  · change ε F ≫ α.app (𝟙_ (ModuleCat.{u} k)) = ε F'
    simp [hunit]
  · change μ F V W ≫ α.app (V ⊗ W) = (α.app V ⊗ₘ α.app W) ≫ μ F' V W
    have hW : Limits.PreservesColimitsOfSize.{u, u} (tensorRight (F.obj W)) :=
      A.isPrTensor.preservesColimits_tensorRight _
    let a : F ⋙ tensorRight (F.obj W) ⟶ tensorRight W ⋙ F' :=
      { app := fun V => μ F V W ≫ α.app (V ⊗ W)
        naturality := fun V V' f => by
          change F.map f ▷ F.obj W ≫ μ F V' W ≫ α.app (V' ⊗ W) =
            (μ F V W ≫ α.app (V ⊗ W)) ≫ F'.map (f ▷ W)
          rw [μ_natural_left_assoc, α.naturality, Category.assoc] }
    let b : F ⋙ tensorRight (F.obj W) ⟶ tensorRight W ⋙ F' :=
      { app := fun V => (α.app V ⊗ₘ α.app W) ≫ μ F' V W
        naturality := fun V V' f => by
          change F.map f ▷ F.obj W ≫ (α.app V' ⊗ₘ α.app W) ≫ μ F' V' W =
            ((α.app V ⊗ₘ α.app W) ≫ μ F' V W) ≫ F'.map (f ▷ W)
          rw [tensorHom_def, tensorHom_def, Category.assoc, Category.assoc, Category.assoc,
            ← comp_whiskerRight_assoc, α.naturality, comp_whiskerRight_assoc,
            ← whisker_exchange_assoc, μ_natural_left] }
    have hab : a = b := PrTensorLemmas.natTrans_ext_of_app_unit (by
      change μ F (𝟙_ _) W ≫ α.app (𝟙_ _ ⊗ W) = (α.app (𝟙_ _) ⊗ₘ α.app W) ≫ μ F' (𝟙_ _) W
      rw [← cancel_epi (ε F ▷ F.obj W), ← cancel_mono (F'.map (λ_ W).hom)]
      simp only [Category.assoc]
      rw [← α.naturality, ← Functor.LaxMonoidal.left_unitality_assoc, tensorHom_def,
        Category.assoc,
        ← comp_whiskerRight_assoc, hunit, Functor.Monoidal.ε_η_assoc,
        ← whisker_exchange_assoc, ← Functor.LaxMonoidal.left_unitality, leftUnitor_naturality])
    exact congrArg (fun t => t.app V) hab

end BraidedDualizability.TensBridge
