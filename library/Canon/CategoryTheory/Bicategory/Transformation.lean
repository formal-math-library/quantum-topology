import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.ConcreteCategory.Bundled
import Canon.CategoryTheory.Bicategory.Basic

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄ w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Pseudofunctor

open scoped Pseudofunctor.StrongTrans

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C] {D : Type u₄} [Bicategory.{w₄, v₄} D]

namespace StrongTrans

def IsStrict {F G : B ⥤ᵖ C} (σ : F ⟶ G) : Prop :=
  ∀ ⦃a b : B⦄ (f : a ⟶ b), ∃ h : F.map f ≫ σ.app b = σ.app a ≫ G.map f,
    σ.naturality f = eqToIso h

/-- The transformation `σF` obtained by restricting `σ : G ⟶ G'` along a homomorphism `F`: its
1-cell at `a` is the component `σ_{F a}` itself, with no identity 1-cell composed to it, and its
2-cell at `f` is `σ_{F f}`.

See more: schommer-pries-thesis-2d-extended-tqft p.280
See more: schommer-pries-thesis-2d-extended-tqft p.280 -/
def preWhisker (F : A ⥤ᵖ B) {G G' : B ⥤ᵖ C} (σ : G ⟶ G') :
    StrongTrans (F.comp G) (F.comp G') where
  app a := σ.app (F.obj a)
  naturality f := σ.naturality (F.map f)
  naturality_naturality η := σ.naturality_naturality (F.map₂ η)
  naturality_id a := by
    dsimp +instances only [Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp,
      Prefunctor.comp]; simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom,
      whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    rw [← σ.naturality_naturality_assoc, σ.naturality_id]
  naturality_comp f g := by
    dsimp +instances only [Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp,
      Prefunctor.comp]; simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom,
      whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    rw [← σ.naturality_naturality_assoc, σ.naturality_comp]

/-- The transformation `Hσ` obtained by applying a homomorphism `H` to `σ : G ⟶ G'`: its 1-cell
at `b` is `H(σ_b)` itself, with no identity 1-cell composed to it, and its 2-cell at `f` is
`H(σ_f)` between the composition constraints of `H`.

See more: schommer-pries-thesis-2d-extended-tqft p.280
See more: schommer-pries-thesis-2d-extended-tqft p.280 -/
def postWhisker {G G' : B ⥤ᵖ C} (σ : G ⟶ G') (H : C ⥤ᵖ D) :
    StrongTrans (G.comp H) (G'.comp H) where
  app b := H.map (σ.app b)
  naturality f := (H.mapComp _ _).symm ≪≫ H.map₂Iso (σ.naturality f) ≪≫ H.mapComp _ _
  naturality_naturality {a b f g} η := by
    have h := congrArg H.map₂ (σ.naturality_naturality η); simp only [PrelaxFunctor.map₂_comp,
      H.map₂_whisker_left, H.map₂_whisker_right, Category.assoc] at h
    dsimp +instances only [Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp,
      Prefunctor.comp]; simp only [Iso.trans_hom, Iso.symm_hom,
      PrelaxFunctor.map₂Iso_hom, Category.assoc]
    rw [← cancel_epi (H.mapComp (G.map f) (σ.app b)).hom]
    simpa only [Iso.hom_inv_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id] using
      h =≫ (H.mapComp (σ.app a) (G'.map g)).hom
  naturality_id a := by
    have hN := congrArg H.map₂ (σ.naturality_id a); simp only [PrelaxFunctor.map₂_comp] at hN
    have e1 : (H.mapComp (σ.app a) (G'.map (𝟙 a))).hom ≫ H.map (σ.app a) ◁
        H.map₂ (G'.mapId a).hom = H.map₂ (σ.app a ◁ (G'.mapId a).hom) ≫
          (H.mapComp (σ.app a) (𝟙 (G'.obj a))).hom := by
      simp only [map₂_whisker_left, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have e3 : (H.mapComp (G.map (𝟙 a)) (σ.app a)).inv ≫ H.map₂ ((G.mapId a).hom ▷ σ.app a) =
        H.map₂ (G.mapId a).hom ▷ H.map (σ.app a) ≫
          (H.mapComp (𝟙 (G.obj a)) (σ.app a)).inv := by
      simp only [map₂_whisker_right, Iso.inv_hom_id_assoc]
    have hρ : H.map₂ (ρ_ (σ.app a)).inv = (ρ_ _).inv ≫ H.map (σ.app a) ◁
        (H.mapId (G'.obj a)).inv ≫ (H.mapComp (σ.app a) (𝟙 _)).inv := by
      rw [mapComp_id_right_inv]; simp only [whiskerLeft_inv_hom_assoc, Iso.inv_hom_id_assoc]
    dsimp +instances only [Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp,
      Prefunctor.comp]; simp only [Iso.trans_hom, Iso.symm_hom,
      PrelaxFunctor.map₂Iso_hom, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    rw [reassoc_of% e1, reassoc_of% hN, reassoc_of% e3, hρ]
    simp only [map₂_left_unitor, Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom,
      Category.comp_id]
  naturality_comp {a b c} f g := by
    have hN := congrArg H.map₂ (σ.naturality_comp f g); simp only [PrelaxFunctor.map₂_comp] at hN
    have e1 : (H.mapComp (σ.app a) (G'.map (f ≫ g))).hom ≫ H.map (σ.app a) ◁
        H.map₂ (G'.mapComp f g).hom = H.map₂ (σ.app a ◁ (G'.mapComp f g).hom) ≫
          (H.mapComp (σ.app a) (G'.map f ≫ G'.map g)).hom := by
      simp only [map₂_whisker_left, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have e3 : (H.mapComp (G.map (f ≫ g)) (σ.app c)).inv ≫
        H.map₂ ((G.mapComp f g).hom ▷ σ.app c) = H.map₂ (G.mapComp f g).hom ▷ H.map (σ.app c) ≫
          (H.mapComp (G.map f ≫ G.map g) (σ.app c)).inv := by
      simp only [map₂_whisker_right, Iso.inv_hom_id_assoc]
    have hα : H.map₂ (α_ (G.map f) (σ.app b) (G'.map g)).inv =
        (H.mapComp (G.map f) (σ.app b ≫ G'.map g)).hom ≫
          H.map (G.map f) ◁ (H.mapComp (σ.app b) (G'.map g)).hom ≫ (α_ _ _ _).inv ≫
          (H.mapComp (G.map f) (σ.app b)).inv ▷ H.map (G'.map g) ≫
          (H.mapComp (G.map f ≫ σ.app b) (G'.map g)).inv := by
      rw [← cancel_epi (H.map₂ (α_ (G.map f) (σ.app b) (G'.map g)).hom),
        ← PrelaxFunctor.map₂_comp, Iso.hom_inv_id, PrelaxFunctor.map₂_id]
      simp only [map₂_associator, Category.assoc, Iso.inv_hom_id_assoc,
        whiskerLeft_inv_hom_assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc,
        Iso.hom_inv_id]
    dsimp +instances only [Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp,
      Prefunctor.comp]; simp only [Iso.trans_hom, Iso.symm_hom,
      PrelaxFunctor.map₂Iso_hom, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    rw [reassoc_of% e1, reassoc_of% hN, reassoc_of% e3, hα]
    simp only [map₂_associator, map₂_whisker_left, map₂_whisker_right, Category.assoc,
      Iso.inv_hom_id_assoc, whiskerLeft_inv_hom, Category.comp_id]

/-- The composite of transformations `σ : F ⟶ F'` and `τ : G ⟶ G'` under composition of
homomorphisms: `Gσ` followed by `τF'`.

See more: schommer-pries-thesis-2d-extended-tqft p.279
See more: schommer-pries-thesis-2d-extended-tqft p.280
See more: schommer-pries-thesis-2d-extended-tqft p.280
Convention: `Gσ` comes first; the other order, `τF` then `G'σ`, is isomorphic but not equal. -/
def hcomp {F F' : A ⥤ᵖ B} {G G' : B ⥤ᵖ C} (σ : F ⟶ F') (τ : G ⟶ G') :
    F.comp G ⟶ F'.comp G' :=
  postWhisker σ G ≫ preWhisker F' τ

def Modification.hcomp {F G H : B ⥤ᵖ C} {σ σ' : F ⟶ G} {θ θ' : G ⟶ H}
    (Γ : Modification σ σ') (Δ : Modification θ θ') : Modification (σ ≫ θ) (σ' ≫ θ') :=
  ((⟨Γ⟩ : σ ⟶ σ') ▷ θ ≫ σ' ◁ (⟨Δ⟩ : θ ⟶ θ')).as

/-- The modification `ΓF` from `σF` to `θF`, with component `Γ_{F a}` at `a`.

See more: schommer-pries-thesis-2d-extended-tqft p.280
See more: schommer-pries-thesis-2d-extended-tqft p.280 -/
def Modification.preWhisker (F : A ⥤ᵖ B) {G G' : B ⥤ᵖ C} {σ θ : G ⟶ G'}
    (Γ : Modification σ θ) : Modification (preWhisker F σ) (preWhisker F θ) where
  app a := Γ.app (F.obj a)
  naturality f := Γ.naturality (F.map f)

/-- The modification `HΓ` from `Hσ` to `Hθ`, with component `H(Γ_b)` at `b`.

See more: schommer-pries-thesis-2d-extended-tqft p.280
See more: schommer-pries-thesis-2d-extended-tqft p.280 -/
def Modification.postWhisker {G G' : B ⥤ᵖ C} {σ θ : G ⟶ G'} (Γ : Modification σ θ)
    (H : C ⥤ᵖ D) : Modification (postWhisker σ H) (postWhisker θ H) where
  app b := H.map₂ (Γ.app b)
  naturality {a b} f := by
    have h := congrArg H.map₂ (Γ.naturality f); simp only [PrelaxFunctor.map₂_comp,
      H.map₂_whisker_left, H.map₂_whisker_right, Category.assoc] at h
    dsimp +instances only [StrongTrans.postWhisker, Iso.trans_hom, Iso.symm_hom,
      Functor.mapIso_hom, Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp,
      Prefunctor.comp, PrelaxFunctor.mapFunctor]
    rw [← cancel_epi (H.mapComp (G.map f) (σ.app b)).hom]
    simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id] using
      h =≫ (H.mapComp (θ.app a) (G'.map f)).hom

end StrongTrans

def IsEquivalence (F : A ⥤ᵖ B) : Prop :=
  ∃ G : B ⥤ᵖ A, Bicategory.Equivalent (B ⥤ᵖ B) (Pseudofunctor.id B) (G.comp F) ∧
    Bicategory.Equivalent (A ⥤ᵖ A) (Pseudofunctor.id A) (F.comp G)

end CategoryTheory.Pseudofunctor

namespace CategoryTheory

def Bicat := Bundled Bicategory.{w, v, u}

namespace Bicat

theorem pseudofunctor_ext {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂}
    [Bicategory.{w₂, v₂} B] {F G : A ⥤ᵖ B} (h₀ : F.obj = G.obj)
    (h₁ : @Prefunctor.map _ _ _ _ F.toPrefunctor ≍ @Prefunctor.map _ _ _ _ G.toPrefunctor)
    (h₂ : @PrelaxFunctorStruct.map₂ _ _ _ _ _ _ F.toPrelaxFunctorStruct ≍
      @PrelaxFunctorStruct.map₂ _ _ _ _ _ _ G.toPrelaxFunctorStruct)
    (h₃ : F.mapId ≍ G.mapId)
    (h₄ : @Pseudofunctor.mapComp _ _ _ _ F ≍ @Pseudofunctor.mapComp _ _ _ _ G) : F = G := by
  rcases F with ⟨⟨⟨⟨_, _⟩, _⟩, _, _⟩, _, _⟩
  rcases G with ⟨⟨⟨⟨_, _⟩, _⟩, _, _⟩, _, _⟩
  cases h₀; cases h₁; cases h₂; cases h₃; cases h₄; rfl

instance : CoeSort Bicat.{w, v, u} (Type u) := ⟨Bundled.α⟩

instance (A : Bicat.{w, v, u}) : Bicategory.{w, v} A := A.str

def of (A : Type u) [Bicategory.{w, v} A] : Bicat.{w, v, u} := Bundled.of A

instance category : LargeCategory.{max w v u} Bicat.{w, v, u} where
  Hom A B := Pseudofunctor A B
  id A := Pseudofunctor.id A
  comp F G := F.comp G
  id_comp F := by
    apply pseudofunctor_ext <;> first
    | rfl
    | (apply heq_of_eq; ext; exact (F.map₂_id _ =≫ _).trans (Category.id_comp _))
  comp_id F := by
    apply pseudofunctor_ext <;> first
    | rfl
    | (apply heq_of_eq; ext; exact Category.comp_id _)
  assoc F G H := by
    apply pseudofunctor_ext <;> first
    | rfl
    | (apply heq_of_eq; ext; exact (H.map₂_comp _ _ =≫ _).trans (Category.assoc _ _ _))

end Bicat

end CategoryTheory
