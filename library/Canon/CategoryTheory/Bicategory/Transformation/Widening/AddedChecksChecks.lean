import Canon.CategoryTheory.Bicategory.Transformation
import Mathlib.CategoryTheory.Bicategory.Strict.Basic

open CategoryTheory CategoryTheory.Pseudofunctor

namespace AddedChecks

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄ w v u

open CategoryTheory Bicategory

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.Pseudofunctor.Sanity

open scoped Pseudofunctor.StrongTrans

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C] {D : Type u₄} [Bicategory.{w₄, v₄} D]

theorem modification_id_vcomp {F G : B ⥤ᵖ C} {η θ : F ⟶ G} (Γ : StrongTrans.Modification η θ) :
    (StrongTrans.Modification.id η).vcomp Γ = Γ ∧
      ∀ a, (StrongTrans.Modification.id η).app a = 𝟙 (η.app a) := by
  refine ⟨?_, fun _ => rfl⟩
  ext a
  simp [StrongTrans.Modification.vcomp, StrongTrans.Modification.id]

theorem isStrict_id_of_strict [Bicategory.Strict C] (F : B ⥤ᵖ C) :
    StrongTrans.IsStrict (𝟙 F : F ⟶ F) := by
  intro a b f
  refine ⟨by change F.map f ≫ 𝟙 _ = 𝟙 _ ≫ F.map f; rw [Strict.comp_id, Strict.id_comp], ?_⟩
  ext
  simp [Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso]

theorem IsStrict.comp [Bicategory.Strict C] {F G H : B ⥤ᵖ C} {σ : F ⟶ G} {θ : G ⟶ H}
    (hσ : StrongTrans.IsStrict σ) (hθ : StrongTrans.IsStrict θ) :
    StrongTrans.IsStrict (σ ≫ θ) := by
  intro a b f
  obtain ⟨h₁, e₁⟩ := hσ f
  obtain ⟨h₂, e₂⟩ := hθ f
  refine ⟨?_, ?_⟩
  · change F.map f ≫ σ.app b ≫ θ.app b = (σ.app a ≫ θ.app a) ≫ H.map f
    rw [← Strict.assoc, h₁, Strict.assoc, h₂, Strict.assoc]
  · ext
    simp [Oplax.OplaxTrans.vcomp, e₁, e₂, Strict.associator_eqToIso]

theorem hcomp_id_id (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) :
    Nonempty (StrongTrans.hcomp (𝟙 F) (𝟙 G) ≅ 𝟙 (F.comp G)) :=
  ⟨StrongTrans.isoMk (fun a => (ρ_ _) ≪≫ G.mapId (F.obj a)) (by
    intro a b f
    simp [StrongTrans.hcomp, StrongTrans.postWhisker, StrongTrans.preWhisker]
    rw [mapComp_id_left_hom]
    simp [-map₂_left_unitor, ← PrelaxFunctor.map₂_comp_assoc])⟩

theorem hcomp_exchange {F F' : A ⥤ᵖ B} {G G' : B ⥤ᵖ C} (σ : F ⟶ F') (τ : G ⟶ G') :
    Nonempty (StrongTrans.hcomp σ τ ≅
      StrongTrans.preWhisker F τ ≫ StrongTrans.postWhisker σ G') :=
  ⟨StrongTrans.isoMk (fun a => τ.naturality (σ.app a)) (by
    intro a b f
    have h : G.map₂ (σ.naturality f).hom ▷ τ.app (F'.obj b) =
        (τ.naturality _).hom ≫ τ.app _ ◁ G'.map₂ (σ.naturality f).hom ≫
          (τ.naturality _).inv := by
      rw [← τ.naturality_naturality_assoc]; simp
    simp [StrongTrans.hcomp, StrongTrans.postWhisker, StrongTrans.preWhisker, h,
      StrongTrans.naturality_comp_hom, StrongTrans.naturality_comp_inv])⟩

theorem hcomp_app_exchange {F G H : B ⥤ᵖ C} {σ σ' : F ⟶ G} {θ θ' : G ⟶ H}
    (Γ : StrongTrans.Modification σ σ') (Δ : StrongTrans.Modification θ θ') (a : B) :
    (Γ.hcomp Δ).app a = σ.app a ◁ Δ.app a ≫ Γ.app a ▷ θ'.app a :=
  (whisker_exchange _ _).symm

theorem hcomp_id {F G H : B ⥤ᵖ C} (σ : F ⟶ G) (θ : G ⟶ H) :
    (StrongTrans.Modification.id σ).hcomp (StrongTrans.Modification.id θ) =
      StrongTrans.Modification.id (σ ≫ θ) := by
  ext a
  change 𝟙 (σ.app a) ▷ θ.app a ≫ σ.app a ◁ 𝟙 (θ.app a) = 𝟙 _
  simp

theorem postWhisker_id_naturality {G G' : B ⥤ᵖ C} (σ : G ⟶ G') {a b : B} (f : a ⟶ b) :
    ((StrongTrans.postWhisker σ (Pseudofunctor.id C)).naturality f).hom =
      (σ.naturality f).hom := by
  simp [StrongTrans.postWhisker]

theorem postWhisker_modification_id {G G' : B ⥤ᵖ C} (σ : G ⟶ G') (H : C ⥤ᵖ D) :
    (StrongTrans.Modification.id σ).postWhisker H =
      StrongTrans.Modification.id (StrongTrans.postWhisker σ H) := by
  ext b
  simp [StrongTrans.Modification.postWhisker, StrongTrans.Modification.id,
    StrongTrans.postWhisker]

theorem postWhisker_modification_vcomp {G G' : B ⥤ᵖ C} {σ θ τ : G ⟶ G'}
    (Γ : StrongTrans.Modification σ θ) (Δ : StrongTrans.Modification θ τ) (H : C ⥤ᵖ D) :
    (Γ.vcomp Δ).postWhisker H = (Γ.postWhisker H).vcomp (Δ.postWhisker H) := by
  ext b
  simp only [StrongTrans.Modification.postWhisker, StrongTrans.Modification.vcomp,
    PrelaxFunctor.map₂_comp]

section SameUniverse

variable {A' B' C' D' : Type u} [Bicategory.{w, v} A'] [Bicategory.{w, v} B']
  [Bicategory.{w, v} C'] [Bicategory.{w, v} D']

theorem comp_assoc (F : A' ⥤ᵖ B') (G : B' ⥤ᵖ C') (H : C' ⥤ᵖ D') :
    (F.comp G).comp H = F.comp (G.comp H) :=
  @Category.assoc Bicat.{w, v, u} _ (Bicat.of A') (Bicat.of B') (Bicat.of C') (Bicat.of D') F G H

theorem id_comp (F : A' ⥤ᵖ B') : (Pseudofunctor.id A').comp F = F :=
  @Category.id_comp Bicat.{w, v, u} _ (Bicat.of A') (Bicat.of B') F

theorem isEquivalence_id : (Pseudofunctor.id B').IsEquivalence := by
  have h : (Pseudofunctor.id B').comp (Pseudofunctor.id B') = Pseudofunctor.id B' :=
    id_comp (Pseudofunctor.id B')
  exact ⟨Pseudofunctor.id B', by rw [h]; exact ⟨𝟙 _, 𝟙 _, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩,
    by rw [h]; exact ⟨𝟙 _, 𝟙 _, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩⟩

end SameUniverse

theorem not_isEquivalence_of_isEmpty [IsEmpty A] (b : B) (F : A ⥤ᵖ B) : ¬ F.IsEquivalence :=
  fun ⟨G, _⟩ => IsEmpty.elim inferInstance (G.obj b)

end CategoryTheory.Pseudofunctor.Sanity

end AddedChecks
