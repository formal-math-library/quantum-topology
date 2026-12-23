/-
Comparison of lifted bifunctors on resolutions.
-/
import Canon.Lemmas.Algebra.Homology.Map2CochainComplex

/-!
# Comparison of lifted bifunctors on resolutions

Two lifted bifunctors are isomorphic if they are on resolved objects.  In particular a lifted
functor `Ψ'` after a lifted bifunctor `E₀'` is a lifted bifunctor `E'` after lifted functors in
the two variables, if on resolved objects `Ψ` compares with a functor that carries the first
bifunctor to the second.

## Main definitions

* `CategoryTheory.Localization.lift₂NatIsoOfResolved`
* `CategoryTheory.Localization.lift₂ResolvedExchangeIso`
-/

open CategoryTheory

noncomputable section

namespace CategoryTheory.Localization

variable {C₁ C₂ D₁ D₂ : Type*} [Category* C₁] [Category* C₂] [Category* D₁] [Category* D₂]
  (L₁ : C₁ ⥤ D₁) (L₂ : C₂ ⥤ D₂) (W₁ : MorphismProperty C₁) (W₂ : MorphismProperty C₂)
  [W₁.ContainsIdentities] [W₂.ContainsIdentities]
  [L₁.IsLocalization W₁] [L₂.IsLocalization W₂]
  {R₁ : C₁ ⥤ C₁} (r₁ : R₁ ⟶ 𝟭 C₁) (hr₁ : ∀ X, W₁ (r₁.app X))
  {R₂ : C₂ ⥤ C₂} (r₂ : R₂ ⟶ 𝟭 C₂) (hr₂ : ∀ Y, W₂ (r₂.app Y))

section

variable {D : Type*} [Category* D] (F : C₁ ⥤ C₂ ⥤ D) (F' : D₁ ⥤ D₂ ⥤ D)
  [Lifting₂ L₁ L₂ W₁ W₂ F F']

/-- A bifunctor at resolved objects maps to the bifunctor. -/
def resolvedHom : R₁ ⋙ F ⋙ (Functor.whiskeringLeft _ _ _).obj R₂ ⟶ F where
  app X :=
    { app := fun Y => (F.map (r₁.app X)).app (R₂.obj Y) ≫ (F.obj X).map (r₂.app Y)
      naturality := fun Y Y' g => by
        dsimp
        have n := (F.map (r₁.app X)).naturality (R₂.map g)
        dsimp at n
        rw [Category.assoc, reassoc_of% n, ← Functor.map_comp, ← Functor.map_comp, r₂.naturality]
        rfl }
  naturality X X' f := NatTrans.ext <| funext fun Y => by
    have h₁ : F.map (R₁.map f) ≫ F.map (r₁.app X') = F.map (r₁.app X) ≫ F.map f :=
      ((F.map_comp _ _).symm.trans (congrArg F.map (r₁.naturality f))).trans (F.map_comp _ _)
    dsimp
    rw [← Category.assoc, ← NatTrans.comp_app, h₁, NatTrans.comp_app, Category.assoc,
      Category.assoc, (F.map f).naturality]

omit [W₁.ContainsIdentities] [W₂.ContainsIdentities] in
include L₁ L₂ W₁ W₂ hr₁ hr₂ F' in
theorem isIso_resolvedHom_app_app (X : C₁) (Y : C₂) :
    IsIso (((resolvedHom r₁ r₂ F).app X).app Y) := by
  let e := Lifting₂.iso L₁ L₂ W₁ W₂ F F'
  have h₁ : IsIso ((F.map (r₁.app X)).app (R₂.obj Y)) := by
    have : IsIso (L₁.map (r₁.app X)) := Localization.inverts L₁ W₁ _ (hr₁ X)
    refine (NatIso.isIso_map_iff (
      Functor.isoWhiskerRight e ((evaluation _ _).obj (R₂.obj Y))) (r₁.app X)).1 ?_
    exact inferInstanceAs (IsIso ((F'.map (L₁.map (r₁.app X))).app (L₂.obj (R₂.obj Y))))
  have h₂ : IsIso ((F.obj X).map (r₂.app Y)) := by
    have : IsIso (L₂.map (r₂.app Y)) := Localization.inverts L₂ W₂ _ (hr₂ Y)
    refine (NatIso.isIso_map_iff (e.app X) (r₂.app Y)).1 ?_
    exact inferInstanceAs (IsIso ((F'.obj (L₁.obj X)).map (L₂.map (r₂.app Y))))
  exact IsIso.comp_isIso' h₁ h₂

variable (G : C₁ ⥤ C₂ ⥤ D) (G' : D₁ ⥤ D₂ ⥤ D) [Lifting₂ L₁ L₂ W₁ W₂ G G']

/-- **Lifted bifunctors isomorphic on resolved objects are isomorphic.** -/
def lift₂NatIsoOfResolved (e : R₁ ⋙ F ⋙ (Functor.whiskeringLeft _ _ _).obj R₂ ≅ G) : F' ≅ G' :=
  have : ∀ X Y, IsIso (((resolvedHom r₁ r₂ F).app X).app Y) :=
    isIso_resolvedHom_app_app L₁ L₂ W₁ W₂ r₁ hr₁ r₂ hr₂ F F'
  have : ∀ X, IsIso ((resolvedHom r₁ r₂ F).app X) := fun _ => NatIso.isIso_of_isIso_app _
  have : IsIso (resolvedHom r₁ r₂ F) := NatIso.isIso_of_isIso_app _
  lift₂NatIso L₁ L₂ W₁ W₂ F G F' G' ((asIso (resolvedHom r₁ r₂ F)).symm ≪≫ e)

end

variable {A B B₁ B₂ DA DB DB₁ DB₂ : Type*} [Category* A] [Category* B] [Category* B₁]
  [Category* B₂] [Category* DA] [Category* DB] [Category* DB₁] [Category* DB₂]
  {LA : A ⥤ DA} {LB : B ⥤ DB} {LB₁ : B₁ ⥤ DB₁} {LB₂ : B₂ ⥤ DB₂}
  (W₁' : MorphismProperty B₁) (W₂' : MorphismProperty B₂)
  {E₀ : C₁ ⥤ C₂ ⥤ A} (E₀' : D₁ ⥤ D₂ ⥤ DA)
  [Lifting₂ L₁ L₂ W₁ W₂ (E₀ ⋙ (Functor.whiskeringRight _ _ _).obj LA) E₀']
  {E : B₁ ⥤ B₂ ⥤ B} (E' : DB₁ ⥤ DB₂ ⥤ DB)
  [Lifting₂ LB₁ LB₂ W₁' W₂' (E ⋙ (Functor.whiskeringRight _ _ _).obj LB) E']
  {Ψ T : A ⥤ B} {Ψ' : DA ⥤ DB} (sq : LA ⋙ Ψ' ≅ Ψ ⋙ LB) (μ : Ψ ⟶ T)
  (hμ : ∀ X Y, IsIso (LB.map (μ.app ((E₀.obj (R₁.obj X)).obj (R₂.obj Y)))))
  {Ψ₁ : C₁ ⥤ B₁} {Ψ₁' : D₁ ⥤ DB₁} (sq₁ : L₁ ⋙ Ψ₁' ≅ Ψ₁ ⋙ LB₁)
  {Ψ₂ : C₂ ⥤ B₂} {Ψ₂' : D₂ ⥤ DB₂} (sq₂ : L₂ ⋙ Ψ₂' ≅ Ψ₂ ⋙ LB₂)
  {T₁ : C₁ ⥤ B₁} {T₂ : C₂ ⥤ B₂}
  (θ : E₀ ⋙ (Functor.whiskeringRight _ _ _).obj T ≅
    T₁ ⋙ E ⋙ (Functor.whiskeringLeft _ _ _).obj T₂)
  (c₁ : R₁ ⋙ T₁ ≅ Ψ₁) (c₂ : R₂ ⋙ T₂ ≅ Ψ₂)

/-- The comparison on resolved objects. -/
def resolvedExchangeApp (X : C₁) (Y : C₂) :
    LB.obj (Ψ.obj ((E₀.obj (R₁.obj X)).obj (R₂.obj Y))) ≅
      LB.obj ((E.obj (Ψ₁.obj X)).obj (Ψ₂.obj Y)) :=
  have := hμ X Y
  asIso (LB.map (μ.app ((E₀.obj (R₁.obj X)).obj (R₂.obj Y)))) ≪≫
    LB.mapIso ((θ.app (R₁.obj X)).app (R₂.obj Y) ≪≫ (E.mapIso (c₁.app X)).app _ ≪≫
      (E.obj (Ψ₁.obj X)).mapIso (c₂.app Y))

omit [W₁.ContainsIdentities] [W₂.ContainsIdentities] [L₁.IsLocalization W₁]
  [L₂.IsLocalization W₂] in
theorem resolvedExchangeApp_naturality {X X' : C₁} (f : X ⟶ X') {Y Y' : C₂} (g : Y ⟶ Y') :
    LB.map (Ψ.map ((E₀.map (R₁.map f)).app (R₂.obj Y) ≫ (E₀.obj (R₁.obj X')).map (R₂.map g))) ≫
        (resolvedExchangeApp μ hμ θ c₁ c₂ X' Y').hom =
      (resolvedExchangeApp μ hμ θ c₁ c₂ X Y).hom ≫
        LB.map ((E.map (Ψ₁.map f)).app (Ψ₂.obj Y) ≫ (E.obj (Ψ₁.obj X')).map (Ψ₂.map g)) := by
  dsimp only [resolvedExchangeApp, Iso.trans_hom, asIso_hom, Functor.mapIso_hom]
  rw [← LB.map_comp, ← LB.map_comp, ← LB.map_comp, ← LB.map_comp]
  refine congrArg LB.map ?_
  rw [μ.naturality_assoc, Category.assoc]
  refine congrArg (μ.app _ ≫ ·) ?_
  have h₁ := NatTrans.naturality_app θ.hom (R₂.obj Y) (R₁.map f)
  have h₂ := (θ.hom.app (R₁.obj X')).naturality (R₂.map g)
  dsimp at h₁ h₂ ⊢
  rw [T.map_comp, Category.assoc, ← Category.assoc (T.map _) (((θ.hom.app _).app _)), h₂]
  simp only [Category.assoc]
  rw [reassoc_of% h₁]
  refine congrArg (((θ.hom.app (R₁.obj X)).app (R₂.obj Y)) ≫ ·) ?_
  have k₁ := congrArg (fun u => (E.map u)) (c₁.hom.naturality f)
  simp only [Functor.comp_map, Functor.map_comp] at k₁
  have k₂ := congrArg (fun u => (E.obj (Ψ₁.obj X')).map u) (c₂.hom.naturality g)
  simp only [Functor.comp_map, Functor.map_comp] at k₂
  have n₁ := (E.map (c₁.hom.app X')).naturality (T₂.map (R₂.map g))
  have n₂ := (E.map (Ψ₁.map f)).naturality (c₂.hom.app Y)
  dsimp at k₁ k₂ n₁ n₂ ⊢
  rw [reassoc_of% n₁, k₂, ← Category.assoc, ← NatTrans.comp_app, k₁,
    NatTrans.comp_app, Category.assoc, reassoc_of% n₂]

/-- The comparison on resolved objects, naturally. -/
def resolvedExchangeIso :
    R₁ ⋙ (E₀ ⋙ (Functor.whiskeringRight _ _ _).obj (Ψ ⋙ LB)) ⋙
        (Functor.whiskeringLeft _ _ _).obj R₂ ≅
      Ψ₁ ⋙ (E ⋙ (Functor.whiskeringRight _ _ _).obj LB) ⋙
        (Functor.whiskeringLeft _ _ _).obj Ψ₂ :=
  NatIso.ofComponents (fun X => NatIso.ofComponents
    (fun Y => resolvedExchangeApp μ hμ θ c₁ c₂ X Y)
    (fun {Y Y'} g => by
      simpa using resolvedExchangeApp_naturality μ hμ θ c₁ c₂ (𝟙 X) g))
    (fun {X X'} f => NatTrans.ext <| funext fun Y => by
      simpa using resolvedExchangeApp_naturality μ hμ θ c₁ c₂ f (𝟙 Y))

include hr₁ hr₂ in
/-- **A lifted functor after a lifted bifunctor is a lifted bifunctor after lifted functors**,
given the comparison on resolved objects. -/
def lift₂ResolvedExchangeIso :
    E₀' ⋙ (Functor.whiskeringRight _ _ _).obj Ψ' ≅
      Ψ₁' ⋙ E' ⋙ (Functor.whiskeringLeft _ _ _).obj Ψ₂' :=
  letI : Lifting₂ L₁ L₂ W₁ W₂ (E₀ ⋙ (Functor.whiskeringRight _ _ _).obj (Ψ ⋙ LB))
      (E₀' ⋙ (Functor.whiskeringRight _ _ _).obj Ψ') :=
    Lifting₂.compSquare (L₁ := L₁) (L₂ := L₂) W₁ W₂ sq E₀ E₀'
  letI : Lifting₂ L₁ L₂ W₁ W₂
      (Ψ₁ ⋙ (E ⋙ (Functor.whiskeringRight _ _ _).obj LB) ⋙
        (Functor.whiskeringLeft _ _ _).obj Ψ₂)
      (Ψ₁' ⋙ E' ⋙ (Functor.whiskeringLeft _ _ _).obj Ψ₂') :=
    ⟨NatIso.ofComponents (fun X => NatIso.ofComponents (fun Y =>
      (E'.mapIso (sq₁.app X)).app _ ≪≫ (E'.obj (LB₁.obj (Ψ₁.obj X))).mapIso (sq₂.app Y) ≪≫
        ((Lifting₂.iso LB₁ LB₂ W₁' W₂' (E ⋙ (Functor.whiskeringRight _ _ _).obj LB) E').app
          (Ψ₁.obj X)).app (Ψ₂.obj Y))
      (fun {Y Y'} g => by
        have h₂ := ((Lifting₂.iso LB₁ LB₂ W₁' W₂'
          (E ⋙ (Functor.whiskeringRight _ _ _).obj LB) E').hom.app (Ψ₁.obj X)).naturality
            (Ψ₂.map g)
        have k₂ := congrArg (E'.obj (LB₁.obj (Ψ₁.obj X))).map (sq₂.hom.naturality g)
        simp only [Functor.comp_map, Functor.map_comp] at k₂
        have n := (E'.map (sq₁.hom.app X)).naturality (Ψ₂'.map (L₂.map g))
        dsimp at h₂ k₂ n ⊢
        rw [reassoc_of% n, reassoc_of% k₂, h₂]
        simp only [Category.assoc]))
      (fun {X X'} f => NatTrans.ext <| funext fun Y => by
        have h₁ := NatTrans.naturality_app (Lifting₂.iso LB₁ LB₂ W₁' W₂'
          (E ⋙ (Functor.whiskeringRight _ _ _).obj LB) E').hom (Ψ₂.obj Y) (Ψ₁.map f)
        have k₁ := congrArg E'.map (sq₁.hom.naturality f)
        simp only [Functor.comp_map, Functor.map_comp] at k₁
        have n := (E'.map (LB₁.map (Ψ₁.map f))).naturality (sq₂.hom.app Y)
        dsimp at h₁ k₁ n ⊢
        rw [← Category.assoc, ← NatTrans.comp_app, k₁, NatTrans.comp_app, Category.assoc,
          ← reassoc_of% n, h₁]
        simp only [Category.assoc])⟩
  lift₂NatIsoOfResolved L₁ L₂ W₁ W₂ r₁ hr₁ r₂ hr₂
    (E₀ ⋙ (Functor.whiskeringRight _ _ _).obj (Ψ ⋙ LB)) _
    (Ψ₁ ⋙ (E ⋙ (Functor.whiskeringRight _ _ _).obj LB) ⋙
      (Functor.whiskeringLeft _ _ _).obj Ψ₂) _ (resolvedExchangeIso μ hμ θ c₁ c₂)

end CategoryTheory.Localization

end
