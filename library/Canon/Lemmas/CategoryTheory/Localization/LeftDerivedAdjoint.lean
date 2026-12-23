import Canon.Lemmas.CategoryTheory.Localization.LeftDerivedOfResolution
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.CategoryTheory.Yoneda

/-!
# Left derived functors from adjunctions

An object `Y` is left orthogonal to `W` if composition with a morphism in `W` is a bijection on
morphisms out of `Y`; then morphisms out of `Y` are those out of its image in the localisation
(`CategoryTheory.MorphismProperty.bijective_map_of_leftOrthogonal`), and left adjoints of functors
that respect the classes preserve such objects
(`CategoryTheory.Adjunction.leftOrthogonal_obj`). If `S ⊣ T`, `T` descends to the
localisations as `T'` with left adjoint `S'`, and every object receives, functorially, a morphism
in `W` from an orthogonal one, then `S'` is a left derived functor of `S`
(`CategoryTheory.Adjunction.exists_isLeftDerivedFunctor`). With enough orthogonal objects every
functor has a left derived functor
(`CategoryTheory.MorphismProperty.exists_isLeftDerivedFunctor_of_leftOrthogonal`).
-/

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory

namespace MorphismProperty

variable {C : Type u₁} [Category.{v₁} C] {C' : Type u₃} [Category.{v₃} C']

/-- The object `Y` is left orthogonal to `W`. -/
def LeftOrthogonal (W : MorphismProperty C) (Y : C) : Prop :=
  ∀ ⦃M N : C⦄ (f : M ⟶ N), W f → Function.Bijective fun g : Y ⟶ M => g ≫ f

/-- Morphisms out of an orthogonal object are morphisms of the localisation. -/
theorem bijective_map_of_leftOrthogonal {W : MorphismProperty C} (L : C ⥤ C') [L.IsLocalization W]
    {Y : C} (hY : W.LeftOrthogonal Y) (M : C) :
    Function.Bijective fun g : Y ⟶ M => L.map g := by
  let H₀ : C ⥤ Type (max v₁ v₃) := coyoneda.obj (Opposite.op Y) ⋙ uliftFunctor.{v₃}
  have hinv : W.IsInvertedBy H₀ := fun M N f hf => by
    rw [isIso_iff_bijective]
    refine ⟨fun a b h => ?_, fun b => ?_⟩
    · exact ULift.ext _ _ ((hY f hf).1 (congrArg ULift.down h :))
    · obtain ⟨a, ha⟩ := (hY f hf).2 b.down
      exact ⟨ULift.up a, ULift.ext _ _ ha⟩
  let H : C' ⥤ Type (max v₁ v₃) := Localization.lift H₀ hinv L
  let i : L ⋙ H ≅ H₀ := Localization.fac H₀ hinv L
  let K : C' ⥤ Type (max v₁ v₃) := coyoneda.obj (Opposite.op (L.obj Y)) ⋙ uliftFunctor.{v₁}
  let τ : L ⋙ H ⟶ L ⋙ K := i.hom ≫
    { app := fun M => TypeCat.ofHom fun g : ULift.{v₃} (Y ⟶ M) => ULift.up (L.map g.down)
      naturality := fun M N f => by
        ext g
        exact congrArg ULift.up (L.map_comp g.down f) }
  let γ : H ⟶ K := Localization.liftNatTrans L W (L ⋙ H) (L ⋙ K) H K τ
  have hγ : ∀ N, γ.app (L.obj N) = τ.app N := fun N => by
    simp only [γ, Localization.liftNatTrans_app]
    dsimp [Localization.Lifting.iso]
    exact (Category.id_comp _).trans (Category.comp_id _)
  let e₀ : H.obj (L.obj Y) := i.inv.app Y (ULift.up (𝟙 Y))
  have hτ : ∀ (N : C) (g : Y ⟶ N),
      γ.app (L.obj N) (H.map (L.map g) e₀) = ULift.up.{v₁} (L.map g) := fun N g => by
    have h₁ : H.map (L.map g) e₀ = i.inv.app N (ULift.up g) := by
      have := congrArg (fun φ => φ (ULift.up (𝟙 Y))) (i.inv.naturality g)
      exact (this.symm.trans (congrArg (fun x => i.inv.app N (ULift.up x)) (Category.id_comp g)) :)
    rw [h₁, hγ]
    have h₂ := congrArg (fun φ => φ (ULift.up g)) (i.inv_hom_id_app N)
    exact congrArg (fun x : ULift.{v₃} (Y ⟶ N) => ULift.up.{v₁} (L.map x.down)) h₂
  refine ⟨fun a b h => ?_, fun φ => ?_⟩
  · have h₁ : ∀ g : Y ⟶ M, H.map (L.map g) e₀ = i.inv.app M (ULift.up g) := fun g => by
      have := congrArg (fun φ => φ (ULift.up (𝟙 Y))) (i.inv.naturality g)
      exact (this.symm.trans (congrArg (fun x => i.inv.app M (ULift.up x)) (Category.id_comp g)) :)
    have h₂ : i.inv.app M (ULift.up a) = i.inv.app M (ULift.up b) := by
      rw [← h₁, ← h₁]
      exact congrArg (fun φ => H.map φ e₀) h
    exact congrArg ULift.down (((isIso_iff_bijective _).1 (i.app M).isIso_inv).1 h₂)
  · refine ⟨(i.hom.app M (H.map φ e₀)).down, ?_⟩
    have h₁ := congrArg (fun ψ => ψ e₀) (γ.naturality φ)
    have h₀ : γ.app (L.obj Y) e₀ = ULift.up.{v₁} (L.map (𝟙 Y)) := by
      simpa using hτ Y (𝟙 Y)
    change γ.app (L.obj M) (H.map φ e₀) = K.map φ (γ.app (L.obj Y) e₀) at h₁
    rw [hγ, h₀, L.map_id] at h₁
    exact (congrArg ULift.down h₁).trans (Category.id_comp φ)

/-- A morphism of orthogonal objects that becomes an isomorphism in the localisation is one. -/
theorem isIso_of_leftOrthogonal {W : MorphismProperty C} (L : C ⥤ C') [L.IsLocalization W]
    {Y Y' : C} (hY : W.LeftOrthogonal Y) (hY' : W.LeftOrthogonal Y') (f : Y ⟶ Y')
    [IsIso (L.map f)] : IsIso f := by
  obtain ⟨g, hg⟩ := (bijective_map_of_leftOrthogonal L hY' Y).2 (inv (L.map f))
  dsimp only at hg
  refine ⟨g, (bijective_map_of_leftOrthogonal L hY Y).1 ?_,
    (bijective_map_of_leftOrthogonal L hY' Y').1 ?_⟩
  · simp [hg]
  · simp [hg]

/-- With enough orthogonal objects every functor has a left derived functor, which agrees with it
on orthogonal objects. -/
theorem exists_isLeftDerivedFunctor_of_leftOrthogonal {W : MorphismProperty C} (L : C ⥤ C')
    [L.IsLocalization W] {E : Type u₂} [Category.{v₂} E] (S : C ⥤ E) {R : C ⥤ C} (ε : R ⟶ 𝟭 C)
    (hε : ∀ X, W (ε.app X)) (hR : ∀ X, W.LeftOrthogonal (R.obj X)) :
    ∃ (F : C' ⥤ E) (θ : L ⋙ F ⟶ S), F.IsLeftDerivedFunctor θ W ∧
      ∀ Y, W.LeftOrthogonal Y → IsIso (θ.app Y) := by
  have hLε : ∀ X, IsIso (L.map (ε.app X)) := fun X => Localization.inverts L W _ (hε X)
  have hinv : W.IsInvertedBy (R ⋙ S) := fun X Y f hf => by
    have := Localization.inverts L W f hf
    have : IsIso (L.map (R.map f)) := by
      have h := congrArg L.map (ε.naturality f)
      rw [L.map_comp, L.map_comp] at h
      have : IsIso (L.map (R.map f) ≫ L.map (ε.app Y)) := by
        rw [h]
        exact IsIso.comp_isIso' (hLε X) (Localization.inverts L W _ hf)
      exact IsIso.of_isIso_comp_right _ (L.map (ε.app Y))
    have := isIso_of_leftOrthogonal L (hR X) (hR Y) (R.map f)
    exact inferInstanceAs (IsIso (S.map (R.map f)))
  let F := Localization.lift (R ⋙ S) hinv L
  let i : L ⋙ F ≅ R ⋙ S := Localization.fac (R ⋙ S) hinv L
  let θ : L ⋙ F ⟶ S := i.hom ≫ Functor.whiskerRight ε S ≫ (Functor.leftUnitor S).hom
  have hθ : ∀ Y, W.LeftOrthogonal Y → IsIso (θ.app Y) := fun Y hY => by
    have := isIso_of_leftOrthogonal L (hR Y) hY (ε.app Y)
    dsimp [θ]
    infer_instance
  exact ⟨F, θ, Functor.isLeftDerivedFunctor_of_isIso_app L W ε hε F θ fun X => hθ _ (hR X), hθ⟩

end MorphismProperty

namespace Adjunction

variable {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
  {D₁ : Type u₃} [Category.{v₃} D₁] {D₂ : Type u₄} [Category.{v₄} D₂]
  {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂} {S : C₁ ⥤ C₂} {T : C₂ ⥤ C₁}

/-- A left adjoint of a functor that respects the classes preserves orthogonal objects. -/
theorem leftOrthogonal_obj (adj : S ⊣ T)
    (hT : ∀ ⦃M N : C₂⦄ (f : M ⟶ N), W₂ f → W₁ (T.map f)) {Y : C₁}
    (hY : W₁.LeftOrthogonal Y) : W₂.LeftOrthogonal (S.obj Y) := fun M N f hf => by
  have h : (fun g : S.obj Y ⟶ M => g ≫ f) = (adj.homEquiv Y N).symm ∘
      (fun g => g ≫ T.map f) ∘ adj.homEquiv Y M := by
    funext g
    simp [adj.homEquiv_naturality_right_symm]
  rw [h]
  exact (Equiv.bijective _).comp ((hY _ (hT f hf)).comp (Equiv.bijective _))

variable (L₁ : C₁ ⥤ D₁) [L₁.IsLocalization W₁] (L₂ : C₂ ⥤ D₂) [L₂.IsLocalization W₂]
  {S' : D₁ ⥤ D₂} {T' : D₂ ⥤ D₁}

/-- If a right adjoint descends to the localisations and has a left adjoint there, and there are
enough orthogonal objects, that left adjoint is a left derived functor of the left adjoint. -/
theorem exists_isLeftDerivedFunctor (adj : S ⊣ T) (adj' : S' ⊣ T')
    (hT : ∀ ⦃M N : C₂⦄ (f : M ⟶ N), W₂ f → W₁ (T.map f)) (sq : T ⋙ L₁ ≅ L₂ ⋙ T')
    {R : C₁ ⥤ C₁} (ε : R ⟶ 𝟭 C₁) (hε : ∀ X, W₁ (ε.app X))
    (hR : ∀ X, W₁.LeftOrthogonal (R.obj X)) :
    ∃ θ : L₁ ⋙ S' ⟶ S ⋙ L₂, S'.IsLeftDerivedFunctor θ W₁ := by
  let ξ : ∀ X, L₁.obj X ⟶ T'.obj (L₂.obj (S.obj X)) := fun X =>
    L₁.map (adj.unit.app X) ≫ sq.hom.app (S.obj X)
  let θ : L₁ ⋙ S' ⟶ S ⋙ L₂ :=
    { app := fun X => (adj'.homEquiv _ _).symm (ξ X)
      naturality := fun X Y f => by
        change S'.map (L₁.map f) ≫ (adj'.homEquiv _ _).symm (ξ Y) =
          (adj'.homEquiv _ _).symm (ξ X) ≫ L₂.map (S.map f)
        rw [← homEquiv_naturality_left_symm, ← homEquiv_naturality_right_symm]
        congr 1
        simp only [ξ, Category.assoc]
        rw [← L₁.map_comp_assoc, ← unit_naturality, L₁.map_comp_assoc]
        exact congrArg (L₁.map (adj.unit.app X) ≫ ·) (sq.hom.naturality (S.map f)) }
  refine ⟨θ, Functor.isLeftDerivedFunctor_of_isIso_app L₁ W₁ ε hε S' θ fun X => ?_⟩
  set Y := R.obj X with hYdef
  have hY : W₁.LeftOrthogonal Y := hR X
  have hcomp : ∀ (M : C₂), Function.Bijective
      fun f : L₂.obj (S.obj Y) ⟶ L₂.obj M => θ.app Y ≫ f := by
    intro M
    have h1 := MorphismProperty.bijective_map_of_leftOrthogonal L₂
      (adj.leftOrthogonal_obj hT hY) M
    have h2 := MorphismProperty.bijective_map_of_leftOrthogonal L₁ hY (T.obj M)
    let c : (L₁.obj Y ⟶ L₁.obj (T.obj M)) ≃ (L₁.obj Y ⟶ T'.obj (L₂.obj M)) :=
      { toFun := fun g => g ≫ sq.hom.app M
        invFun := fun g => g ≫ sq.inv.app M
        left_inv := fun g => by simp
        right_inv := fun g => by simp }
    have key : ∀ g : S.obj Y ⟶ M, θ.app Y ≫ L₂.map g =
        (adj'.homEquiv _ _).symm (c (L₁.map (adj.homEquiv Y M g))) := fun g => by
      change (adj'.homEquiv _ _).symm (ξ Y) ≫ L₂.map g = _
      rw [← homEquiv_naturality_right_symm, homEquiv_unit]
      congr 1
      simp only [ξ, c, Equiv.coe_fn_mk, L₁.map_comp, Category.assoc]
      exact congrArg (L₁.map (adj.unit.app Y) ≫ ·) (sq.hom.naturality g).symm
    have h3 : Function.Bijective fun g : S.obj Y ⟶ M =>
        (adj'.homEquiv _ _).symm (c (L₁.map (adj.homEquiv Y M g))) :=
      (Equiv.bijective _).comp (c.bijective.comp (h2.comp (Equiv.bijective _)))
    refine ⟨fun a b hab => ?_, fun b => ?_⟩
    · obtain ⟨a', rfl⟩ := h1.2 a
      obtain ⟨b', rfl⟩ := h1.2 b
      dsimp only at hab
      rw [key, key] at hab
      exact congrArg _ (h3.1 hab)
    · obtain ⟨g, hg⟩ := h3.2 b
      exact ⟨L₂.map g, (key g).trans hg⟩
  have := Localization.essSurj L₂ W₂
  obtain ⟨g, hg⟩ := (hcomp (L₂.objPreimage (S'.obj (L₁.obj Y)))).2
    (L₂.objObjPreimageIso (S'.obj (L₁.obj Y))).inv
  refine ⟨g ≫ (L₂.objObjPreimageIso (S'.obj (L₁.obj Y))).hom, ?_, ?_⟩
  · rw [← Category.assoc]
    change θ.app Y ≫ g = _ at hg
    rw [hg, Iso.inv_hom_id]
  · refine (hcomp (S.obj Y)).1 ?_
    change θ.app Y ≫ _ = θ.app Y ≫ 𝟙 _
    change θ.app Y ≫ g = _ at hg
    rw [← Category.assoc, ← Category.assoc, hg, Category.comp_id]
    simp

end Adjunction

end CategoryTheory
