/-
External products of bimodule categories restricted along monoidal functors.
-/
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.ReverseProduct
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Restricting external products

* `BraidedDualizability.TensBridge.nonempty_externalProduct_restrictLeft`,
  `nonempty_externalProduct_restrictRight`: an external product restricts along monoidal
  functors, compatible on generators, to an external product of the restricted bimodule
  categories.
-/

universe u

open CategoryTheory MonoidalCategory PrTensor
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace BraidedDualizability.TensBridge

variable {k : Type u} [Field k] {A₁ A₂ A A₁' A₂' A' B₁ B₂ B B₁' B₂' B' : TensCat k}

/-- The inverse of a monoidal isomorphism carries the tensorator comparison. -/
theorem inv_app_tensor_comp_δ {C D : Type*} [Category C] [Category D] [MonoidalCategory C]
    [MonoidalCategory D] {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] (i : F ≅ G)
    [NatTrans.IsMonoidal i.hom] (x y : C) :
    i.inv.app (x ⊗ y) ≫ δ F x y = δ G x y ≫ (i.inv.app x ⊗ₘ i.inv.app y) := by
  rw [← cancel_epi (μ G x y), NatTrans.IsMonoidal.tensor_assoc (τ := i.inv),
    Functor.Monoidal.μ_δ, Category.comp_id, Functor.Monoidal.μ_δ_assoc]

/-- The inverse of a monoidal isomorphism carries the unit comparison. -/
theorem inv_app_unit_comp_η {C D : Type*} [Category C] [Category D] [MonoidalCategory C]
    [MonoidalCategory D] {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] (i : F ≅ G)
    [NatTrans.IsMonoidal i.hom] : i.inv.app (𝟙_ C) ≫ η F = η G := by
  rw [← cancel_epi (ε G), NatTrans.IsMonoidal.unit_assoc (τ := i.inv),
    Functor.Monoidal.ε_η, Functor.Monoidal.ε_η]

variable {M : BimodCatB A₁ B₁} {N : BimodCatB A₂ B₂} {TA : TensCat.Product A₁ A₂ A}
  {TB : TensCat.Product B₁ B₂ B} {P : BimodCatB A B}

/-- An external product with left actions restricted along monoidal functors, compatibly on
generators, is an external product of the restrictions. -/
theorem nonempty_externalProduct_restrictLeft (e : BimodCatB.ExternalProduct M N TA TB P)
    (TA' : TensCat.Product A₁' A₂' A')
    {F₁ : A₁'.carrier ⥤ A₁.carrier} [F₁.Monoidal] (h₁ : IsCocontinuousLinear k F₁)
    {F₂ : A₂'.carrier ⥤ A₂.carrier} [F₂.Monoidal] (h₂ : IsCocontinuousLinear k F₂)
    {G : A'.carrier ⥤ A.carrier} [G.Monoidal] (hG : IsCocontinuousLinear k G)
    (i : TA'.functor ⋙ G ≅ F₁.prod F₂ ⋙ TA.functor) [NatTrans.IsMonoidal i.hom] :
    Nonempty (BimodCatB.ExternalProduct (restrictLeft F₁ h₁ M) (restrictLeft F₂ h₂ N) TA' TB
      (restrictLeft G hG P)) := by
  let J := fun (a₁ : A₁'.carrier) (a₂ : A₂'.carrier) (x : P.carrier) =>
    (MonoidalLeftAction.actionRight A.carrier x).mapIso (i.app (a₁, a₂)).symm
  exact ⟨{
    functor := e.functor
    isDeligneKellyProduct := e.isDeligneKellyProduct
    leftIso := fun a₁ a₂ m n =>
      e.leftIso (F₁.obj a₁) (F₂.obj a₂) m n ≪≫ J a₁ a₂ ((e.functor.obj m).obj n)
    rightIso := e.rightIso
    leftIso_naturality := fun {a₁ a₁' a₂ a₂'} {m m' : M.carrier} {n n' : N.carrier}
        f₁ f₂ g h => by
      change (e.functor.map (F₁.map f₁ ⊙ₗₘ g)).app _ ≫
          (e.functor.obj _).map (F₂.map f₂ ⊙ₗₘ h) ≫
            (e.leftIso _ _ m' n').hom ≫ i.inv.app (a₁', a₂') ⊵ₗ (e.functor.obj m').obj n' =
        ((e.leftIso _ _ m n).hom ≫ i.inv.app (a₁, a₂) ⊵ₗ (e.functor.obj m).obj n) ≫
          (G.map (TA'.functor.map (Prod.mkHom f₁ f₂)) ⊙ₗₘ
            ((e.functor.map g).app n ≫ (e.functor.obj m').map h))
      rw [reassoc_of% e.leftIso_naturality (F₁.map f₁) (F₂.map f₂) g h, Category.assoc,
        ← MonoidalLeftAction.actionHom_id, ← MonoidalLeftAction.actionHom_id,
        ← MonoidalLeftAction.actionHom_comp, ← MonoidalLeftAction.actionHom_comp,
        Category.comp_id, Category.id_comp]
      exact congrArg (fun f => _ ≫ (f ⊙ₗₘ _)) (i.inv.naturality (Prod.mkHom f₁ f₂))
    rightIso_naturality := e.rightIso_naturality
    leftIso_associativity := fun a₁ a₁' a₂ a₂' (m : M.carrier) (n : N.carrier) => by
      let X := (e.functor.obj m).obj n
      change (e.functor.map (δ F₁ a₁ a₁' ⊵ₗ m ≫
            (αₗ (F₁.obj a₁) (F₁.obj a₁') m).hom)).app _ ≫
          (e.functor.obj _).map (δ F₂ a₂ a₂' ⊵ₗ n ≫ (αₗ (F₂.obj a₂) (F₂.obj a₂') n).hom) ≫
            ((e.leftIso _ _ _ _).hom ≫ i.inv.app (a₁, a₂) ⊵ₗ _) ≫
              G.obj (TA'.functor.obj (a₁, a₂)) ⊴ₗ
                ((e.leftIso _ _ m n).hom ≫ i.inv.app (a₁', a₂') ⊵ₗ X) =
        ((e.leftIso _ _ m n).hom ≫ i.inv.app (a₁ ⊗ a₁', a₂ ⊗ a₂') ⊵ₗ X) ≫
          G.map (δ TA'.functor (a₁, a₂) (a₁', a₂')) ⊵ₗ X ≫
            δ G _ _ ⊵ₗ X ≫ (αₗ _ _ X).hom
      simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc,
        MonoidalLeftAction.actionHomRight_comp]
      rw [← reassoc_of% MonoidalLeftAction.action_exchange (i.inv.app (a₁, a₂))
          (e.leftIso _ _ m n).hom, ← NatTrans.naturality_assoc]
      dsimp only [Functor.comp_obj, Functor.prod_obj]
      rw [reassoc_of% e.leftIso_associativity]
      have hn := e.leftIso_naturality (δ F₁ a₁ a₁') (δ F₂ a₂ a₂') (𝟙 m) (𝟙 n)
      simp only [MonoidalLeftAction.actionHom_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
        Category.comp_id] at hn
      rw [reassoc_of% hn]
      refine congrArg (_ ≫ ·) ?_
      have hx : ∀ {a a' b b' : A.carrier} (f : a ⟶ b) (g : a' ⟶ b'),
          (αₗ a a' X).hom ≫ f ⊵ₗ (a' ⊙ₗ X) ≫ b ⊴ₗ (g ⊵ₗ X) =
            (f ⊗ₘ g) ⊵ₗ X ≫ (αₗ b b' X).hom := fun f g => by
        rw [← MonoidalLeftAction.actionHom_def, ← MonoidalLeftAction.actionHom_id,
          ← MonoidalLeftAction.actionAssocIso_hom_naturality, MonoidalLeftAction.actionHom_id]
      erw [hx (i.inv.app (a₁, a₂)) (i.inv.app (a₁', a₂'))]
      simp only [← MonoidalLeftAction.comp_actionHomLeft_assoc]
      erw [← MonoidalLeftAction.comp_actionHomLeft_assoc]
      exact congrArg (fun f : TA.functor.obj (F₁.obj (a₁ ⊗ a₁'), F₂.obj (a₂ ⊗ a₂')) ⟶
          G.obj (TA'.functor.obj (a₁, a₂)) ⊗ G.obj (TA'.functor.obj (a₁', a₂')) =>
        f ⊵ₗ X ≫ (αₗ _ _ X).hom) (inv_app_tensor_comp_δ i (a₁, a₂) (a₁', a₂')).symm
    leftIso_unitality := fun (m : M.carrier) (n : N.carrier) => by
      let X := (e.functor.obj m).obj n
      change ((e.leftIso _ _ m n).hom ≫ i.inv.app (𝟙_ _, 𝟙_ _) ⊵ₗ X) ≫
          G.map (η TA'.functor) ⊵ₗ X ≫ η G ⊵ₗ X ≫ (λₗ X).hom =
        (e.functor.map (η F₁ ⊵ₗ m ≫ (λₗ m).hom)).app _ ≫
          (e.functor.obj m).map (η F₂ ⊵ₗ n ≫ (λₗ n).hom)
      simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
      rw [← NatTrans.naturality_assoc, ← e.leftIso_unitality]
      have hn := e.leftIso_naturality (η F₁) (η F₂) (𝟙 m) (𝟙 n)
      simp only [MonoidalLeftAction.actionHom_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
        Category.comp_id] at hn
      rw [reassoc_of% hn]
      simp only [← MonoidalLeftAction.comp_actionHomLeft_assoc]
      exact congrArg (fun f => _ ≫ f ⊵ₗ X ≫ (λₗ X).hom) (inv_app_unit_comp_η i)
    rightIso_associativity := e.rightIso_associativity
    rightIso_unitality := e.rightIso_unitality
    middle := fun a₁ a₂ (m : M.carrier) (n : N.carrier) b₁ b₂ => by
      change (e.functor.map _).app _ ≫ (e.functor.obj _).map _ ≫
          ((e.leftIso _ _ _ _).hom ≫ i.inv.app (a₁, a₂) ⊵ₗ _) ≫
            G.obj (TA'.functor.obj (a₁, a₂)) ⊴ₗ (e.rightIso m n b₁ b₂).hom =
        (e.rightIso _ _ b₁ b₂).hom ≫
          ((e.leftIso _ _ m n).hom ≫ i.inv.app (a₁, a₂) ⊵ₗ _) ⊵ᵣ TB.functor.obj (b₁, b₂) ≫
            (TensorCat.BimoduleCategory.middleAssocIso (G.obj _) _ _).hom
      have hm := TensorCat.BimoduleCategory.middleAssocIso_hom_naturality
        (i.inv.app (a₁, a₂)) (𝟙 ((e.functor.obj m).obj n)) (𝟙 (TB.functor.obj (b₁, b₂)))
      simp only [MonoidalLeftAction.actionHom_id, MonoidalRightAction.actionHom_id,
        MonoidalRightAction.id_actionHomLeft, Functor.comp_obj, Functor.prod_obj] at hm
      rw [MonoidalRightAction.comp_actionHomLeft, Category.assoc, Category.assoc, hm]
      erw [← MonoidalLeftAction.action_exchange]
      exact (reassoc_of% e.middle (F₁.obj a₁) (F₂.obj a₂) m n b₁ b₂) _ }⟩

/-- An external product with right actions restricted along monoidal functors, compatibly on
generators, is an external product of the restrictions. -/
theorem nonempty_externalProduct_restrictRight (e : BimodCatB.ExternalProduct M N TA TB P)
    (TB' : TensCat.Product B₁' B₂' B')
    {F₁ : B₁'.carrier ⥤ B₁.carrier} [F₁.Monoidal] (h₁ : IsCocontinuousLinear k F₁)
    {F₂ : B₂'.carrier ⥤ B₂.carrier} [F₂.Monoidal] (h₂ : IsCocontinuousLinear k F₂)
    {G : B'.carrier ⥤ B.carrier} [G.Monoidal] (hG : IsCocontinuousLinear k G)
    (i : TB'.functor ⋙ G ≅ F₁.prod F₂ ⋙ TB.functor) [NatTrans.IsMonoidal i.hom] :
    Nonempty (BimodCatB.ExternalProduct (restrictRight F₁ h₁ M) (restrictRight F₂ h₂ N) TA TB'
      (restrictRight G hG P)) := by
  obtain ⟨e'⟩ := nonempty_externalProduct_reverse e
  let i' : (reverseProduct TB').functor ⋙ reverseFunctor G ≅
      (reverseFunctor F₁).prod (reverseFunctor F₂) ⋙ (reverseProduct TB).functor := i
  have : NatTrans.IsMonoidal i'.hom :=
    ⟨NatTrans.IsMonoidal.unit (τ := i.hom), fun x y => NatTrans.IsMonoidal.tensor (τ := i.hom) y x⟩
  obtain ⟨r⟩ := nonempty_externalProduct_restrictLeft e' (reverseProduct TB')
    (F₁ := reverseFunctor F₁) h₁ (F₂ := reverseFunctor F₂) h₂ (G := reverseFunctor G) hG i'
  exact nonempty_externalProduct_reverse r

end BraidedDualizability.TensBridge
