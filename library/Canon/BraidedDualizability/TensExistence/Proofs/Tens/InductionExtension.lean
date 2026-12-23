/-
Linearity of a cocontinuous functor over a monoidal functor, from dense generators.
-/
import Canon.BraidedDualizability.TensDuality.Proofs.Dense
import Canon.Lemmas.TensorCat.Dual.LinearOverComp

/-!
# Linearity from generators

* `BraidedDualizability.TensBridge.exists_rightLinearOver_of_dense`: a cocontinuous functor
  that commutes with right actions through `U ⋙ G`, for dense generators `U`, commutes with them
  through `G`.
-/

open CategoryTheory MonoidalCategory TensorCat
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace BraidedDualizability.TensBridge

open TensDual

universe u

variable {k : Type u} [Field k]
  {X : Type (u + 1)} [Category.{u} X] [MonoidalCategory X]
  {W : Type (u + 1)} [Category.{u} W] [MonoidalCategory W] [Preadditive W] [Linear k W]
  {W' : Type (u + 1)} [Category.{u} W'] [MonoidalCategory W'] [Preadditive W'] [Linear k W']
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalRightAction W M]
  [MonoidalRightAction X M]
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L] [MonoidalRightAction W' L]
  [IsLocallyPresentable.{u} L]
  {U : X ⥤ W} [U.Monoidal] {G : W ⥤ W'} [G.Monoidal] {F : M ⥤ L}

/-- A cocontinuous linear functor that commutes with the actions of dense generators `U`
through `U ⋙ G` commutes with the actions through `G`, by isomorphisms that extend the given
ones. -/
theorem exists_rightLinearOver_of_dense
    (hM : PrTensor.IsCocontinuousBilinear k (MonoidalRightAction.curriedAction W M))
    (hL : PrTensor.IsCocontinuousBilinear k (MonoidalRightAction.curriedAction W' L))
    (hW : PrTensor.IsCocontinuousBilinear k (curriedTensor W))
    (hU : IsCocontDense k U) (hG : PrTensor.IsCocontinuousLinear k G)
    (hF : PrTensor.IsCocontinuousLinear k F) (r : RightLinearOver U (𝟭 M))
    (r₂ : RightLinearOver (U ⋙ G) F) :
    ∃ r' : RightLinearOver G F, ∀ m x,
      F.map (r.iso m x).hom ≫ (r'.iso m (U.obj x)).hom = (r₂.iso m x).hom := by
  obtain ⟨ρ, ρl, ρr, ρa, ρu, hρ⟩ : ∃ ρ : ∀ (m : M) (x : X), m ⊙ᵣ x ≅ m ⊙ᵣ U.obj x,
      (∀ {m m' : M} (g : m ⟶ m') (x : X),
        g ⊵ᵣ x ≫ (ρ m' x).hom = (ρ m x).hom ≫ g ⊵ᵣ U.obj x) ∧
      (∀ (m : M) {x x' : X} (f : x ⟶ x'),
        m ⊴ᵣ f ≫ (ρ m x').hom = (ρ m x).hom ≫ m ⊴ᵣ U.map f) ∧
      (∀ (m : M) (x x' : X),
        (ρ m (x ⊗ x')).hom ≫ m ⊴ᵣ δ U x x' ≫ (αᵣ m (U.obj x) (U.obj x')).hom =
          (αᵣ m x x').hom ≫ (ρ (m ⊙ᵣ x) x').hom ≫ (ρ m x).hom ⊵ᵣ U.obj x') ∧
      (∀ m : M, (ρ m (𝟙_ X)).hom ≫ m ⊴ᵣ η U ≫ (ρᵣ m).hom = (ρᵣ m).hom) ∧
      ∀ m x, r.iso m x = ρ m x :=
    ⟨r.iso, r.naturality_left, r.naturality_right, r.associativity, r.unitality, fun _ _ => rfl⟩
  obtain ⟨σ, σl, σr, σa, σu, hσ⟩ : ∃ σ : ∀ (m : M) (x : X),
      F.obj (m ⊙ᵣ x) ≅ F.obj m ⊙ᵣ G.obj (U.obj x),
      (∀ {m m' : M} (g : m ⟶ m') (x : X),
        F.map (g ⊵ᵣ x) ≫ (σ m' x).hom = (σ m x).hom ≫ F.map g ⊵ᵣ G.obj (U.obj x)) ∧
      (∀ (m : M) {x x' : X} (f : x ⟶ x'),
        F.map (m ⊴ᵣ f) ≫ (σ m x').hom = (σ m x).hom ≫ F.obj m ⊴ᵣ G.map (U.map f)) ∧
      (∀ (m : M) (x x' : X),
        (σ m (x ⊗ x')).hom ≫ F.obj m ⊴ᵣ (G.map (δ U x x') ≫ δ G (U.obj x) (U.obj x')) ≫
            (αᵣ (F.obj m) (G.obj (U.obj x)) (G.obj (U.obj x'))).hom =
          F.map (αᵣ m x x').hom ≫ (σ (m ⊙ᵣ x) x').hom ≫
            (σ m x).hom ⊵ᵣ G.obj (U.obj x')) ∧
      (∀ m : M, (σ m (𝟙_ X)).hom ≫ F.obj m ⊴ᵣ (G.map (η U) ≫ η G) ≫ (ρᵣ (F.obj m)).hom =
        F.map (ρᵣ m).hom) ∧
      ∀ m x, r₂.iso m x = σ m x :=
    ⟨r₂.iso, r₂.naturality_left, r₂.naturality_right,
      fun m x x' => r₂.associativity m x x',
      fun m => r₂.unitality m,
      fun _ _ => rfl⟩
  have h₁ : ∀ m : M, PrTensor.IsCocontinuousLinear k
      ((MonoidalRightAction.curriedAction W M).flip.obj m ⋙ F) := fun m => (hM.2 m).comp k hF
  have h₂ : ∀ m : M, PrTensor.IsCocontinuousLinear k
      (G ⋙ (MonoidalRightAction.curriedAction W' L).flip.obj (F.obj m)) := fun m =>
    hG.comp k (hL.2 _)
  have key : ∀ m : M, ∃ γ : ∀ w : W, F.obj (m ⊙ᵣ w) ≅ F.obj m ⊙ᵣ G.obj w,
      (∀ {w w' : W} (f : w ⟶ w'),
        F.map (m ⊴ᵣ f) ≫ (γ w').hom = (γ w).hom ≫ F.obj m ⊴ᵣ G.map f) ∧
      ∀ x, (γ (U.obj x)).hom = F.map (ρ m x).inv ≫ (σ m x).hom := by
    intro m
    obtain ⟨γ, hγ⟩ := hU.exists_natIso (h₁ m) (h₂ m)
      (fun x => F.mapIso (ρ m x).symm ≪≫ σ m x) (fun {x x'} f => by
        change F.map (m ⊴ᵣ U.map f) ≫ F.map (ρ m x').inv ≫ (σ m x').hom =
          (F.map (ρ m x).inv ≫ (σ m x).hom) ≫ F.obj m ⊴ᵣ G.map (U.map f)
        have n : m ⊴ᵣ U.map f ≫ (ρ m x').inv = (ρ m x).inv ≫ m ⊴ᵣ f := by
          rw [Iso.comp_inv_eq, Category.assoc, ρr, Iso.inv_hom_id_assoc]
        rw [← F.map_comp_assoc, n, F.map_comp_assoc, Category.assoc, σr])
    exact ⟨fun w => γ.app w, fun f => γ.hom.naturality f, hγ⟩
  choose γ nat₂ hγ using key
  have nat₁ : ∀ {m m' : M} (g : m ⟶ m') (w : W),
      F.map (g ⊵ᵣ w) ≫ (γ m' w).hom = (γ m w).hom ≫ F.map g ⊵ᵣ G.obj w := by
    intro m m' g w
    have e₁ : ∀ {w₁ w₂ : W} (f : w₁ ⟶ w₂),
        F.map (m ⊴ᵣ f) ≫ F.map (g ⊵ᵣ w₂) ≫ (γ m' w₂).hom =
          (F.map (g ⊵ᵣ w₁) ≫ (γ m' w₁).hom) ≫ F.obj m' ⊴ᵣ G.map f := fun f => by
      rw [← F.map_comp_assoc, MonoidalRightAction.action_exchange, F.map_comp_assoc, nat₂,
        Category.assoc]
    have e₂ : ∀ {w₁ w₂ : W} (f : w₁ ⟶ w₂),
        F.map (m ⊴ᵣ f) ≫ (γ m w₂).hom ≫ F.map g ⊵ᵣ G.obj w₂ =
          ((γ m w₁).hom ≫ F.map g ⊵ᵣ G.obj w₁) ≫ F.obj m' ⊴ᵣ G.map f := fun f => by
      rw [reassoc_of% (nat₂ m f), MonoidalRightAction.action_exchange, Category.assoc]
    let a : (MonoidalRightAction.curriedAction W M).flip.obj m ⋙ F ⟶
        G ⋙ (MonoidalRightAction.curriedAction W' L).flip.obj (F.obj m') :=
      { app := fun w => F.map (g ⊵ᵣ w) ≫ (γ m' w).hom
        naturality := fun _ _ f => e₁ f }
    let b : (MonoidalRightAction.curriedAction W M).flip.obj m ⋙ F ⟶
        G ⋙ (MonoidalRightAction.curriedAction W' L).flip.obj (F.obj m') :=
      { app := fun w => (γ m w).hom ≫ F.map g ⊵ᵣ G.obj w
        naturality := fun _ _ f => e₂ f }
    refine congr_app (hU.natTrans_ext (h₁ m) (h₂ m') (γ := a) (γ' := b) fun x => ?_) w
    change F.map (g ⊵ᵣ U.obj x) ≫ (γ m' (U.obj x)).hom =
      (γ m (U.obj x)).hom ≫ F.map g ⊵ᵣ G.obj (U.obj x)
    have n : g ⊵ᵣ U.obj x ≫ (ρ m' x).inv = (ρ m x).inv ≫ g ⊵ᵣ x := by
      rw [Iso.comp_inv_eq, Category.assoc, ρl, Iso.inv_hom_id_assoc]
    rw [hγ, hγ, ← F.map_comp_assoc, n, F.map_comp_assoc, Category.assoc, σl]
  have assoc : ∀ (m : M) (w w' : W),
      (γ m (w ⊗ w')).hom ≫ F.obj m ⊴ᵣ δ G w w' ≫
          (αᵣ (F.obj m) (G.obj w) (G.obj w')).hom =
        F.map (αᵣ m w w').hom ≫ (γ (m ⊙ᵣ w) w').hom ≫ (γ m w).hom ⊵ᵣ G.obj w' := by
    intro m
    have a₁ : ∀ (w : W) {w₁ w₂ : W} (f : w₁ ⟶ w₂),
        F.map (m ⊴ᵣ (w ◁ f)) ≫ (γ m (w ⊗ w₂)).hom ≫ F.obj m ⊴ᵣ δ G w w₂ ≫
            (αᵣ (F.obj m) (G.obj w) (G.obj w₂)).hom =
          ((γ m (w ⊗ w₁)).hom ≫ F.obj m ⊴ᵣ δ G w w₁ ≫
            (αᵣ (F.obj m) (G.obj w) (G.obj w₁)).hom) ≫
              (F.obj m ⊙ᵣ G.obj w) ⊴ᵣ G.map f := fun w w₁ w₂ f => by
      rw [reassoc_of% (nat₂ m (w ◁ f)), Category.assoc, Category.assoc,
        ← MonoidalRightAction.actionHomRight_comp_assoc, ← δ_natural_right,
        MonoidalRightAction.actionHomRight_comp_assoc,
        MonoidalRightAction.whiskerRight_actionHomLeft]
      simp
    have a₂ : ∀ {w₁ w₂ : W} (f : w₁ ⟶ w₂) (w' : W),
        F.map (m ⊴ᵣ (f ▷ w')) ≫ (γ m (w₂ ⊗ w')).hom ≫ F.obj m ⊴ᵣ δ G w₂ w' ≫
            (αᵣ (F.obj m) (G.obj w₂) (G.obj w')).hom =
          ((γ m (w₁ ⊗ w')).hom ≫ F.obj m ⊴ᵣ δ G w₁ w' ≫
            (αᵣ (F.obj m) (G.obj w₁) (G.obj w')).hom) ≫
              (F.obj m ⊴ᵣ G.map f) ⊵ᵣ G.obj w' := fun {w₁ w₂} f w' => by
      rw [reassoc_of% (nat₂ m (f ▷ w')), Category.assoc, Category.assoc,
        ← MonoidalRightAction.actionHomRight_comp_assoc, ← δ_natural_left,
        MonoidalRightAction.actionHomRight_comp_assoc]
      simp
    have b₁ : ∀ (w : W) {w₁ w₂ : W} (f : w₁ ⟶ w₂),
        F.map (m ⊴ᵣ (w ◁ f)) ≫ F.map (αᵣ m w w₂).hom ≫ (γ (m ⊙ᵣ w) w₂).hom ≫
            (γ m w).hom ⊵ᵣ G.obj w₂ =
          (F.map (αᵣ m w w₁).hom ≫ (γ (m ⊙ᵣ w) w₁).hom ≫ (γ m w).hom ⊵ᵣ G.obj w₁) ≫
              (F.obj m ⊙ᵣ G.obj w) ⊴ᵣ G.map f := fun w w₁ w₂ f => by
      have e : m ⊴ᵣ (w ◁ f) ≫ (αᵣ m w w₂).hom = (αᵣ m w w₁).hom ≫ (m ⊙ᵣ w) ⊴ᵣ f := by simp
      rw [← F.map_comp_assoc, e, F.map_comp_assoc, reassoc_of% (nat₂ (m ⊙ᵣ w) f),
        MonoidalRightAction.action_exchange]
      simp only [Category.assoc]
    have b₂ : ∀ {w₁ w₂ : W} (f : w₁ ⟶ w₂) (w' : W),
        F.map (m ⊴ᵣ (f ▷ w')) ≫ F.map (αᵣ m w₂ w').hom ≫ (γ (m ⊙ᵣ w₂) w').hom ≫
            (γ m w₂).hom ⊵ᵣ G.obj w' =
          (F.map (αᵣ m w₁ w').hom ≫ (γ (m ⊙ᵣ w₁) w').hom ≫ (γ m w₁).hom ⊵ᵣ G.obj w') ≫
              (F.obj m ⊴ᵣ G.map f) ⊵ᵣ G.obj w' := fun {w₁ w₂} f w' => by
      have e : m ⊴ᵣ (f ▷ w') ≫ (αᵣ m w₂ w').hom = (αᵣ m w₁ w').hom ≫ (m ⊴ᵣ f) ⊵ᵣ w' := by
        simp
      rw [← F.map_comp_assoc, e, F.map_comp_assoc, reassoc_of% (nat₁ (m ⊴ᵣ f) w'),
        ← MonoidalRightAction.comp_actionHomLeft, nat₂, MonoidalRightAction.comp_actionHomLeft]
      simp only [Category.assoc]
    let S : W ⥤ W ⥤ L := curriedTensor W ⋙ (Functor.whiskeringRight W W L).obj
      ((MonoidalRightAction.curriedAction W M).flip.obj m ⋙ F)
    let T : W ⥤ W ⥤ L := (G ⋙ (MonoidalRightAction.curriedAction W' L).flip.obj (F.obj m)) ⋙
      (MonoidalRightAction.curriedAction W' L).flip ⋙ (Functor.whiskeringLeft W W' L).obj G
    let a : S ⟶ T :=
      { app := fun w =>
          { app := fun w' => (γ m (w ⊗ w')).hom ≫ F.obj m ⊴ᵣ δ G w w' ≫
              (αᵣ (F.obj m) (G.obj w) (G.obj w')).hom
            naturality := fun _ _ f => a₁ w f }
        naturality := fun _ _ f => NatTrans.ext (funext fun w' => a₂ f w') }
    let b : S ⟶ T :=
      { app := fun w =>
          { app := fun w' =>
              F.map (αᵣ m w w').hom ≫ (γ (m ⊙ᵣ w) w').hom ≫ (γ m w).hom ⊵ᵣ G.obj w'
            naturality := fun _ _ f => b₁ w f }
        naturality := fun _ _ f => NatTrans.ext (funext fun w' => b₂ f w') }
    have hS : PrTensor.IsCocontinuousBilinear k S :=
      ⟨fun w => (hW.1 w).comp k (h₁ m), fun w => (hW.2 w).comp k (h₁ m)⟩
    have hT : PrTensor.IsCocontinuousBilinear k T :=
      ⟨fun w => hG.comp k (hL.2 _), fun w' => (h₂ m).comp k (hL.1 (G.obj w'))⟩
    intro w w'
    have hab : a = b := hU.natTrans_ext₂ hU hS hT fun x x' => by
      change (γ m (U.obj x ⊗ U.obj x')).hom ≫ F.obj m ⊴ᵣ δ G (U.obj x) (U.obj x') ≫
          (αᵣ (F.obj m) (G.obj (U.obj x)) (G.obj (U.obj x'))).hom =
        F.map (αᵣ m (U.obj x) (U.obj x')).hom ≫ (γ (m ⊙ᵣ U.obj x) (U.obj x')).hom ≫
          (γ m (U.obj x)).hom ⊵ᵣ G.obj (U.obj x')
      have N := nat₂ m (δ U x x')
      have P := nat₁ (ρ m x).inv (U.obj x')
      have A := σa m x x'
      rw [MonoidalRightAction.actionHomRight_comp, Category.assoc] at A
      have R := congrArg F.map (ρa m x x')
      simp only [Functor.map_comp] at R
      rw [← cancel_epi (F.map (m ⊴ᵣ δ U x x')), reassoc_of% N, hγ,
        ← cancel_epi (F.map (ρ m (x ⊗ x')).hom)]
      simp only [Category.assoc]
      rw [← F.map_comp_assoc, Iso.hom_inv_id, F.map_id, Category.id_comp, A, reassoc_of% R,
        hγ m x, MonoidalRightAction.comp_actionHomLeft, reassoc_of% (P.symm),
        ← F.map_comp_assoc ((ρ m x).hom ⊵ᵣ U.obj x'), ← MonoidalRightAction.comp_actionHomLeft,
        Iso.hom_inv_id, MonoidalRightAction.id_actionHomLeft, F.map_id, Category.id_comp, hγ,
        Category.assoc, ← F.map_comp_assoc (ρ (m ⊙ᵣ x) x').hom, Iso.hom_inv_id]
      simp
    exact congr_app (congr_app hab w) w'
  have unit : ∀ m : M, (γ m (𝟙_ W)).hom ≫ F.obj m ⊴ᵣ η G ≫ (ρᵣ (F.obj m)).hom =
      F.map (ρᵣ m).hom := by
    intro m
    have N := nat₂ m (η U)
    have A := σu m
    rw [MonoidalRightAction.actionHomRight_comp, Category.assoc] at A
    have R := congrArg F.map (ρu m)
    simp only [Functor.map_comp] at R
    rw [← cancel_epi (F.map (m ⊴ᵣ η U)), reassoc_of% N, hγ,
      ← cancel_epi (F.map (ρ m (𝟙_ X)).hom), R]
    simp only [Category.assoc]
    rw [← F.map_comp_assoc, Iso.hom_inv_id, F.map_id, Category.id_comp, A]
  refine ⟨{ iso := γ
            naturality_left := fun g w => nat₁ g w
            naturality_right := fun m _ _ f => nat₂ m f
            associativity := assoc
            unitality := unit }, fun m x => ?_⟩
  change F.map (r.iso m x).hom ≫ (γ m (U.obj x)).hom = _
  rw [hρ, hσ, hγ, ← F.map_comp_assoc, Iso.hom_inv_id, F.map_id, Category.id_comp]

end BraidedDualizability.TensBridge
