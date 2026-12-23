/-
The derived adjunction of a functor that is defined and homotopical on resolved objects only.
-/
import Mathlib.CategoryTheory.Localization.Predicate
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Derived adjunctions from functorial resolutions

Let `R : C₂ ⥤ C₁` be a functor that carries the class `W₂` into `W₁`. Let a functor `G` be
defined on a full subcategory `P` of `C₁`, carry `W₁` into `W₂`, and be left adjoint to `R`
relative to `P`. Let `Q : C₁ ⥤ P` be a functorial resolution with `ε : Q X ⟶ X` in `W₁`.

* `ChainFactorization.DerivedExtension.exists_derivedAdjunction`: the functor that `Q ⋙ G`
  induces on the localisations is left adjoint to the one that `R` induces, with unit the composite
  of the inverse of `ε` and the underived unit at `Q X`.
* `ChainFactorization.DerivedExtension.exists_bijective_unit_comp`: composing with that unit is a
  bijection from the morphisms out of `G (Q X)` to the morphisms out of `X`.

No closure property of the ambient category under `G` is used, so the lemmas apply equally to the
full subcategories of homotopically monoidal functors.
-/

open CategoryTheory

namespace ChainFactorization.DerivedExtension

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
  {D₁ : Type u₃} [Category.{v₃} D₁] {D₂ : Type u₄} [Category.{v₄} D₂]
  (W₁ : MorphismProperty C₁) (W₂ : MorphismProperty C₂)
  (L₁ : C₁ ⥤ D₁) (L₂ : C₂ ⥤ D₂) [L₁.IsLocalization W₁] [L₂.IsLocalization W₂]
  (P : ObjectProperty C₁) (Q : C₁ ⥤ P.FullSubcategory) (ε : Q ⋙ P.ι ⟶ 𝟭 C₁)
  (G : P.FullSubcategory ⥤ C₂) (R : C₂ ⥤ C₁)

/-- The unit of the derived adjunction at `X`: go back along the resolution, then apply the
underived unit at the resolved object. -/
noncomputable def derivedUnit (hε : ∀ X, W₁ (ε.app X))
    (e : ∀ Z Y, (G.obj Z ⟶ Y) ≃ (Z.obj ⟶ R.obj Y)) (X : C₁) :
    L₁.obj X ⟶ L₁.obj (R.obj (G.obj (Q.obj X))) :=
  (Localization.isoOfHom L₁ W₁ (ε.app X) (hε X)).inv ≫ L₁.map (e (Q.obj X) _ (𝟙 _))

variable {W₁ W₂ P Q ε G R}
  (hε : ∀ X, W₁ (ε.app X)) (e : ∀ Z Y, (G.obj Z ⟶ Y) ≃ (Z.obj ⟶ R.obj Y))

variable (hQ : ∀ ⦃X X' : C₁⦄ (f : X ⟶ X'), W₁ f → W₁ (P.ι.map (Q.map f)))
  (hG : ∀ ⦃Z Z' : P.FullSubcategory⦄ (f : Z ⟶ Z'), W₁ (P.ι.map f) → W₂ (G.map f))
  (hR : ∀ ⦃Y Y' : C₂⦄ (f : Y ⟶ Y'), W₂ f → W₁ (R.map f))
  (he_left : ∀ {Z Z' : P.FullSubcategory} {Y : C₂} (f : Z ⟶ Z') (g : G.obj Z' ⟶ Y),
    e Z Y (G.map f ≫ g) = P.ι.map f ≫ e Z' Y g)
  (he_right : ∀ {Z : P.FullSubcategory} {Y Y' : C₂} (g : G.obj Z ⟶ Y) (h : Y ⟶ Y'),
    e Z Y' (g ≫ h) = e Z Y g ≫ R.map h)

include hε hQ hG hR he_left he_right in
/-- **The derived adjunction.** The functor induced by `Q ⋙ G` on the localisations is left
adjoint to the functor induced by `R`, and the unit at an object is `derivedUnit`. -/
theorem exists_derivedAdjunction :
    ∃ (L' : D₁ ⥤ D₂) (R' : D₂ ⥤ D₁) (φ : L₁ ⋙ L' ≅ (Q ⋙ G) ⋙ L₂)
      (ψ : L₂ ⋙ R' ≅ R ⋙ L₁) (adj : L' ⊣ R'),
      ∀ X, adj.unit.app (L₁.obj X) = derivedUnit W₁ L₁ P Q ε G R hε e X ≫
        ψ.inv.app (G.obj (Q.obj X)) ≫ R'.map (φ.inv.app X) := by
  have hL₁ : W₁.IsInvertedBy ((Q ⋙ G) ⋙ L₂) := fun X X' f hf =>
    Localization.inverts L₂ W₂ _ (hG _ (hQ f hf))
  have hR₁ : W₂.IsInvertedBy (R ⋙ L₁) := fun Y Y' f hf =>
    Localization.inverts L₁ W₁ _ (hR f hf)
  let L' := Localization.lift _ hL₁ L₁
  let R' := Localization.lift _ hR₁ L₂
  let φ : L₁ ⋙ L' ≅ (Q ⋙ G) ⋙ L₂ := Localization.fac _ hL₁ L₁
  let ψ : L₂ ⋙ R' ≅ R ⋙ L₁ := Localization.fac _ hR₁ L₂
  have hν : ∀ {X X' : C₁} (f : X ⟶ X'),
      P.ι.map (Q.map f) ≫ e (Q.obj X') _ (𝟙 _) =
        e (Q.obj X) _ (𝟙 _) ≫ R.map (G.map (Q.map f)) := fun f => by
    rw [← he_left, ← he_right, Category.id_comp, Category.comp_id]
  have hεinv : ∀ {X X' : C₁} (f : X ⟶ X'),
      L₁.map f ≫ (Localization.isoOfHom L₁ W₁ (ε.app X') (hε X')).inv =
        (Localization.isoOfHom L₁ W₁ (ε.app X) (hε X)).inv ≫ L₁.map (P.ι.map (Q.map f)) :=
    fun f => by
      rw [Iso.comp_inv_eq, Category.assoc, Localization.isoOfHom_hom, ← L₁.map_comp,
        Iso.eq_inv_comp, Localization.isoOfHom_hom, ← L₁.map_comp]
      exact congrArg L₁.map (ε.naturality f).symm
  -- the unit
  let τ : L₁ ⟶ L₁ ⋙ L' ⋙ R' :=
    { app := fun X => derivedUnit W₁ L₁ P Q ε G R hε e X ≫
        ψ.inv.app (G.obj (Q.obj X)) ≫ R'.map (φ.inv.app X)
      naturality := fun X X' f => by
        have h₁ := ψ.inv.naturality (G.map (Q.map f))
        have h₂ := congrArg R'.map (φ.inv.naturality f)
        dsimp at h₁ h₂ ⊢
        simp only [Functor.map_comp] at h₂
        simp only [derivedUnit, Category.assoc]
        rw [reassoc_of% (hεinv f), ← L₁.map_comp_assoc, hν, L₁.map_comp_assoc,
          reassoc_of% h₁, h₂] }
  let _ : Localization.Lifting L₁ W₁ L₁ (𝟭 D₁) := ⟨L₁.rightUnitor⟩
  let _ : Localization.Lifting L₁ W₁ (L₁ ⋙ L' ⋙ R') (L' ⋙ R') := ⟨Iso.refl _⟩
  let η : 𝟭 D₁ ⟶ L' ⋙ R' := Localization.liftNatTrans L₁ W₁ L₁ (L₁ ⋙ L' ⋙ R') _ _ τ
  have hη : ∀ X, η.app (L₁.obj X) = τ.app X := fun X => by
    simp [η]
  -- the counit
  let σ : L₂ ⋙ R' ⋙ L' ⟶ L₂ :=
    { app := fun Y => L'.map (ψ.hom.app Y) ≫ φ.hom.app (R.obj Y) ≫
        L₂.map ((e (Q.obj (R.obj Y)) Y).symm (ε.app (R.obj Y)))
      naturality := fun Y Y' g => by
        have h₁ := congrArg L'.map (ψ.hom.naturality g)
        have h₂ := φ.hom.naturality (R.map g)
        have h₃ : G.map (Q.map (R.map g)) ≫
            (e (Q.obj (R.obj Y')) Y').symm (ε.app (R.obj Y')) =
              (e (Q.obj (R.obj Y)) Y).symm (ε.app (R.obj Y)) ≫ g := by
          refine (e _ _).injective ?_
          rw [he_left, he_right, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          exact ε.naturality (R.map g)
        dsimp at h₁ h₂ ⊢
        simp only [Functor.map_comp] at h₁
        rw [reassoc_of% h₁, reassoc_of% h₂, ← L₂.map_comp, h₃, L₂.map_comp]
        simp }
  let _ : Localization.Lifting L₂ W₂ L₂ (𝟭 D₂) := ⟨L₂.rightUnitor⟩
  let _ : Localization.Lifting L₂ W₂ (L₂ ⋙ R' ⋙ L') (R' ⋙ L') := ⟨Iso.refl _⟩
  let ξ : R' ⋙ L' ⟶ 𝟭 D₂ := Localization.liftNatTrans L₂ W₂ (L₂ ⋙ R' ⋙ L') L₂ _ _ σ
  have hξ : ∀ Y, ξ.app (L₂.obj Y) = σ.app Y := fun Y => by
    simp [ξ]
  have right : ∀ Y, η.app (R'.obj (L₂.obj Y)) ≫ R'.map (ξ.app (L₂.obj Y)) = 𝟙 _ := by
    intro Y
    have h₀ : η.app (R'.obj (L₂.obj Y)) =
        ψ.hom.app Y ≫ η.app (L₁.obj (R.obj Y)) ≫ R'.map (L'.map (ψ.inv.app Y)) := by
      have h := η.naturality (ψ.inv.app Y)
      dsimp at h ⊢
      rw [← h]
      exact (Iso.hom_inv_id_app_assoc ψ Y _).symm
    have h₁ := ψ.inv.naturality ((e (Q.obj (R.obj Y)) Y).symm (ε.app (R.obj Y)))
    have h₂ : e (Q.obj (R.obj Y)) _ (𝟙 _) ≫
        R.map ((e (Q.obj (R.obj Y)) Y).symm (ε.app (R.obj Y))) = ε.app (R.obj Y) := by
      rw [← he_right, Category.id_comp, Equiv.apply_symm_apply]
    dsimp at h₁
    rw [h₀, hη, hξ]
    simp only [τ, σ, derivedUnit, Category.assoc, ← Functor.map_comp]
    simp only [← Functor.map_comp_assoc, Iso.inv_hom_id_app]
    dsimp
    simp only [Functor.map_id, Category.id_comp, Iso.inv_hom_id_app_assoc]
    rw [← h₁, ← L₁.map_comp_assoc, h₂, Localization.isoOfHom_inv_hom_id_assoc]
    exact ψ.hom_inv_id_app Y
  have left : ∀ X, L'.map (η.app (L₁.obj X)) ≫ ξ.app (L'.obj (L₁.obj X)) = 𝟙 _ := by
    intro X
    -- two maps out of a twice resolved object agree after applying `L₂ ∘ G`
    have hab : ∀ {Z Z' : C₁} (a b : Z ⟶ Z'), L₁.map a = L₁.map b →
        L₂.map (G.map (Q.map a)) = L₂.map (G.map (Q.map b)) := fun {Z Z'} a b h => by
      have ha := φ.inv.naturality a
      have hb := φ.inv.naturality b
      dsimp at ha hb
      rw [← cancel_mono (φ.inv.app Z'), ha, hb, h]
    have hQε : L₂.map (G.map (Q.map (ε.app X))) =
        L₂.map (G.map (ObjectProperty.homMk (ε.app (Q.obj X).obj) :
          Q.obj (Q.obj X).obj ⟶ Q.obj X)) := by
      have hmono : L₁.map (P.ι.map (Q.map (ε.app X))) = L₁.map (ε.app (Q.obj X).obj) := by
        rw [← cancel_mono (Localization.isoOfHom L₁ W₁ (ε.app X) (hε X)).hom,
          Localization.isoOfHom_hom, ← L₁.map_comp, ← L₁.map_comp]
        exact congrArg L₁.map (ε.naturality (ε.app X))
      have key := hab _ _ hmono
      let s : Q.obj (Q.obj (Q.obj X).obj).obj ⟶ Q.obj (Q.obj X).obj :=
        ObjectProperty.homMk (ε.app _)
      have : IsIso (L₂.map (G.map s)) :=
        Localization.inverts L₂ W₂ _ (hG s (hε _))
      have hs : ∀ a : Q.obj (Q.obj X).obj ⟶ Q.obj X,
          s ≫ a = Q.map (P.ι.map a) ≫ ObjectProperty.homMk (ε.app (Q.obj X).obj) := fun a =>
        ObjectProperty.hom_ext _ (ε.naturality (P.ι.map a)).symm
      rw [← cancel_epi (L₂.map (G.map s)), ← L₂.map_comp, ← G.map_comp, hs,
        ← L₂.map_comp, ← G.map_comp, hs, G.map_comp, L₂.map_comp, G.map_comp, L₂.map_comp]
      exact congrArg (· ≫ _) key
    have : IsIso (L₂.map (G.map (Q.map (ε.app X)))) :=
      Localization.inverts L₂ W₂ _ (hG _ (hQ _ (hε X)))
    have h₀ : L'.map (η.app (L₁.obj X)) ≫ ξ.app (L'.obj (L₁.obj X)) =
        φ.hom.app X ≫ inv (L₂.map (G.map (Q.map (ε.app X)))) ≫ L₂.map (G.map (Q.map (e (Q.obj X) _ (𝟙 _))) ≫
            (e (Q.obj (R.obj (G.obj (Q.obj X)))) _).symm (ε.app _)) ≫ φ.inv.app X := by
      have h₁ := ξ.naturality (φ.inv.app X)
      have h₂ := φ.hom.naturality (e (Q.obj X) _ (𝟙 _))
      have h₃ : L'.map (Localization.isoOfHom L₁ W₁ (ε.app X) (hε X)).inv =
          φ.hom.app X ≫ inv (L₂.map (G.map (Q.map (ε.app X)))) ≫ φ.inv.app (Q.obj X).obj := by
        have hn := φ.inv.naturality (ε.app X)
        dsimp at hn ⊢
        rw [← cancel_mono (L'.map (Localization.isoOfHom L₁ W₁ (ε.app X) (hε X)).hom),
          ← L'.map_comp, Iso.inv_hom_id, L'.map_id, Localization.isoOfHom_hom, Category.assoc,
          Category.assoc, ← hn, IsIso.inv_hom_id_assoc]
        exact (φ.hom_inv_id_app X).symm
      dsimp at h₁ h₂ ⊢
      rw [hη]
      simp only [τ, derivedUnit, Functor.map_comp, Category.assoc, h₃]
      rw [h₁, hξ]
      simp only [σ, Category.assoc]
      rw [← L'.map_comp_assoc (ψ.inv.app _), Iso.inv_hom_id_app, L'.map_id, Category.id_comp,
        reassoc_of% h₂]
      simp
    have h₄ : G.map (Q.map (e (Q.obj X) _ (𝟙 _))) ≫
        (e (Q.obj (R.obj (G.obj (Q.obj X)))) _).symm (ε.app _) =
          G.map (ObjectProperty.homMk (ε.app (Q.obj X).obj) :
            Q.obj (Q.obj X).obj ⟶ Q.obj X) := by
      refine (e _ _).injective ?_
      rw [he_left, Equiv.apply_symm_apply, ← Category.comp_id (G.map (ObjectProperty.homMk _)),
        he_left]
      exact ε.naturality _
    rw [h₀, h₄]
    simp [← hQε]
  refine ⟨L', R', φ, ψ, Adjunction.mkOfUnitCounit ⟨η, ξ, ?_, ?_⟩, hη⟩
  · refine Localization.natTrans_ext L₁ W₁ fun X => ?_
    simpa using left X
  · refine Localization.natTrans_ext L₂ W₂ fun Y => ?_
    simpa using right Y

include hQ hG hR he_left he_right in
/-- Composing with the derived unit is a bijection from the morphisms out of the derived left
adjoint to those out of `X`, for any functor that `R` induces on the localisations. -/
theorem exists_bijective_unit_comp (R' : D₂ ⥤ D₁) (ψ : L₂ ⋙ R' ≅ R ⋙ L₁) (X : C₁) (Z : D₂) :
    Function.Bijective fun f : L₂.obj (G.obj (Q.obj X)) ⟶ Z =>
      derivedUnit W₁ L₁ P Q ε G R hε e X ≫ ψ.inv.app (G.obj (Q.obj X)) ≫ R'.map f := by
  obtain ⟨L', R'', φ, ψ', adj, hunit⟩ :=
    exists_derivedAdjunction L₁ L₂ hε e hQ hG hR he_left he_right
  let _ : Localization.Lifting L₂ W₂ (R ⋙ L₁) R'' := ⟨ψ'⟩
  let _ : Localization.Lifting L₂ W₂ (R ⋙ L₁) R' := ⟨ψ⟩
  let j : R'' ≅ R' := Localization.liftNatIso L₂ W₂ (R ⋙ L₁) (R ⋙ L₁) R'' R' (Iso.refl _)
  have hj : ∀ Y, j.hom.app (L₂.obj Y) = ψ'.hom.app Y ≫ ψ.inv.app Y := fun Y => by
    simp [j]; rfl
  have hbij : Function.Bijective fun f : L₂.obj (G.obj (Q.obj X)) ⟶ Z =>
      (adj.homEquiv (L₁.obj X) Z (φ.hom.app X ≫ f)) ≫ j.hom.app Z :=
    ((((Iso.app φ.symm X).homFromEquiv).trans (adj.homEquiv (L₁.obj X) Z)).trans
      (Iso.app j Z).homToEquiv).bijective
  convert hbij using 2 with f
  rw [adj.homEquiv_unit, hunit, Functor.map_comp, ← Category.assoc, ← Category.assoc]
  simp only [Category.assoc]
  rw [← R''.map_comp_assoc (φ.inv.app X), Iso.inv_hom_id_app, R''.map_id, Category.id_comp,
    j.hom.naturality f, hj]
  simp

end ChainFactorization.DerivedExtension
