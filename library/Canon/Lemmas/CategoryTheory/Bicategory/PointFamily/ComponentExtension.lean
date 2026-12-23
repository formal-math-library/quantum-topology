/-
2-isomorphisms of the components of transformations at a retract of an object.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.PointFamily.Transformation

/-!
# Components of transformations at a retract

Let `X` be a retract of `R`. A 2-morphism between the components of two transformations at `R` that
commutes with the endomorphism of the retraction induces one between their components at `X`.

* `CategoryTheory.Pseudofunctor.StrongTrans.exists_appIso_of_point`: the same for 2-isomorphisms.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {F F' : M ⥤ᵖ D} {R X : M} {θ θ' : F ⟶ F'}

/-- A 2-morphism of the components at `R` gives one of the components at a retract of `R`. -/
theorem exists_appHom_of_point (r : PointRetraction R X) (Γ : θ.app R ⟶ θ'.app R)
    (hΓ : F.map (r.point ≫ r.back) ◁ Γ ≫ (θ'.naturality (r.point ≫ r.back)).hom =
      (θ.naturality (r.point ≫ r.back)).hom ≫ Γ ▷ F'.map (r.point ≫ r.back)) :
    ∃ γ : θ.app X ⟶ θ'.app X, F.map r.point ◁ γ ≫ (θ'.naturality r.point).hom =
      (θ.naturality r.point).hom ≫ Γ ▷ F'.map r.point := by
  obtain ⟨P, B, s, e, hse⟩ := r
  dsimp only at hΓ ⊢
  let Ψ (x : R ⟶ X) : F.map x ≫ θ.app X ⟶ F.map x ≫ θ'.app X :=
    (θ.naturality x).hom ≫ Γ ▷ F'.map x ≫ (θ'.naturality x).inv
  have hnat {x y : R ⟶ X} (η : x ⟶ y) :
      F.map₂ η ▷ θ.app X ≫ Ψ y = Ψ x ≫ F.map₂ η ▷ θ'.app X := by
    rw [← cancel_mono (θ'.naturality y).hom]
    simp only [Ψ, Category.assoc, Iso.inv_hom_id, Category.comp_id, θ'.naturality_naturality,
      Iso.inv_hom_id_assoc, θ.naturality_naturality_assoc, whisker_exchange]
  have hcomm (x : R ⟶ X) : F.map (P ≫ B) ◁ Ψ x ≫ (α_ _ _ _).inv ≫
      (F.mapComp (P ≫ B) x).inv ▷ θ'.app X =
        (α_ _ _ _).inv ≫ (F.mapComp (P ≫ B) x).inv ▷ θ.app X ≫ Ψ ((P ≫ B) ≫ x) := by
    have h := congrArg (fun z => z ≫ θ.app R ◁ (F'.mapComp (P ≫ B) x).inv)
      (θ.naturality_comp (P ≫ B) x)
    have h' := congrArg (fun z => z ≫ θ'.app R ◁ (F'.mapComp (P ≫ B) x).inv)
      (θ'.naturality_comp (P ≫ B) x)
    simp only [Category.assoc, whiskerLeft_hom_inv, Category.comp_id] at h h'
    rw [← cancel_mono (θ'.naturality ((P ≫ B) ≫ x)).hom]
    simp only [Ψ, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [h, h']
    simp only [inv_hom_whiskerRight_assoc, Bicategory.whiskerLeft_comp, Category.assoc,
      Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, hΓ,
      whisker_exchange]
    simp
  refine ⟨(λ_ _).inv ≫ ((F.mapId X).inv ≫ F.map₂ s ≫ (F.mapComp B P).hom) ▷ θ.app X ≫
    (α_ _ _ _).hom ≫ F.map B ◁ Ψ P ≫ (α_ _ _ _).inv ≫
      ((F.mapComp B P).inv ≫ F.map₂ e ≫ (F.mapId X).hom) ▷ θ'.app X ≫ (λ_ _).hom, ?_⟩
  have hη : F.map₂ ((α_ P B P).hom ≫ P ◁ e ≫ (ρ_ P).hom) = (F.mapComp (P ≫ B) P).hom ≫
      (F.mapComp P B).hom ▷ F.map P ≫ (α_ _ _ _).hom ≫
        F.map P ◁ ((F.mapComp B P).inv ≫ F.map₂ e ≫ (F.mapId X).hom) ≫ (ρ_ _).hom := by
    simp
  have hι : F.map₂ ((ρ_ P).inv ≫ P ◁ s ≫ (α_ P B P).inv) = (ρ_ _).inv ≫
      F.map P ◁ ((F.mapId X).inv ≫ F.map₂ s ≫ (F.mapComp B P).hom) ≫ (α_ _ _ _).inv ≫
        (F.mapComp P B).inv ▷ F.map P ≫ (F.mapComp (P ≫ B) P).inv := by
    have h₁ : F.map₂ (ρ_ P).inv = (ρ_ _).inv ≫ F.map P ◁ (F.mapId X).inv ≫
        (F.mapComp P (𝟙 X)).inv := by
      rw [← cancel_mono (F.map₂ (ρ_ P).hom), ← F.map₂_comp, Iso.inv_hom_id, F.map₂_id]
      simp
    rw [F.map₂_comp, F.map₂_comp, h₁, F.map₂_whisker_left, F.mapComp_assoc_left_inv]
    simp
  have hιη : ((ρ_ P).inv ≫ P ◁ s ≫ (α_ P B P).inv) ≫ (α_ P B P).hom ≫ P ◁ e ≫ (ρ_ P).hom =
      𝟙 P := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Bicategory.whiskerLeft_comp_assoc, hse]
    simp
  have hΨ : Ψ ((P ≫ B) ≫ P) = (F.mapComp (P ≫ B) P).hom ▷ θ.app X ≫ (α_ _ _ _).hom ≫
      F.map (P ≫ B) ◁ Ψ P ≫ (α_ _ _ _).inv ≫ (F.mapComp (P ≫ B) P).inv ▷ θ'.app X := by
    rw [hcomm]
    simp
  rw [← cancel_mono (θ'.naturality P).inv]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  symm
  calc Ψ P = F.map₂ ((ρ_ P).inv ≫ P ◁ s ≫ (α_ P B P).inv) ▷ θ.app X ≫ Ψ ((P ≫ B) ≫ P) ≫
        F.map₂ ((α_ P B P).hom ≫ P ◁ e ≫ (ρ_ P).hom) ▷ θ'.app X := by
        rw [← hnat, ← comp_whiskerRight_assoc, ← F.map₂_comp, hιη]
        simp
    _ = _ := by
        rw [hι, hη, hΨ]
        generalize Ψ P = z
        generalize (F.mapId X).inv ≫ F.map₂ s ≫ (F.mapComp B P).hom = A
        generalize (F.mapComp B P).inv ≫ F.map₂ e ≫ (F.mapId X).hom = E
        generalize F.mapComp P B = m
        simp only [comp_whiskerRight, Category.assoc, inv_hom_whiskerRight_assoc]
        calc _ = 𝟙 _ ⊗≫ F.map P ◁ A ▷ θ.app X ⊗≫
              (m.inv ▷ (F.map P ≫ θ.app X) ≫ F.map (P ≫ B) ◁ z) ⊗≫ m.hom ▷ F.map P ▷ θ'.app X ⊗≫
                F.map P ◁ E ▷ θ'.app X ⊗≫ 𝟙 _ := by bicategory
          _ = 𝟙 _ ⊗≫ F.map P ◁ A ▷ θ.app X ⊗≫ (F.map P ≫ F.map B) ◁ z ⊗≫
              (m.inv ≫ m.hom) ▷ F.map P ▷ θ'.app X ⊗≫ F.map P ◁ E ▷ θ'.app X ⊗≫ 𝟙 _ := by
            rw [← whisker_exchange]
            bicategory
          _ = _ := by
            rw [Iso.inv_hom_id]
            bicategory

/-- **A 2-isomorphism of the components at `R` gives one at a retract of `R`** when it commutes with
the endomorphism of the retraction. -/
theorem exists_appIso_of_point (r : PointRetraction R X) (Γ : θ.app R ≅ θ'.app R)
    (hΓ : F.map (r.point ≫ r.back) ◁ Γ.hom ≫ (θ'.naturality (r.point ≫ r.back)).hom =
      (θ.naturality (r.point ≫ r.back)).hom ≫ Γ.hom ▷ F'.map (r.point ≫ r.back)) :
    ∃ γ : θ.app X ≅ θ'.app X, F.map r.point ◁ γ.hom ≫ (θ'.naturality r.point).hom =
      (θ.naturality r.point).hom ≫ Γ.hom ▷ F'.map r.point := by
  obtain ⟨γ, hγ⟩ := exists_appHom_of_point r Γ.hom hΓ
  obtain ⟨δ, hδ⟩ := exists_appHom_of_point r Γ.inv (by
    rw [← cancel_mono (Γ.hom ▷ F'.map (r.point ≫ r.back))]
    simp only [Category.assoc, ← hΓ, inv_hom_whiskerRight, Category.comp_id,
      whiskerLeft_inv_hom_assoc])
  refine ⟨⟨γ, δ, ?_, ?_⟩, hγ⟩ <;> apply PointTrans.hom_ext_point r
  · rw [← cancel_mono (θ.naturality r.point).hom, Bicategory.whiskerLeft_comp, Category.assoc, hδ,
      reassoc_of% hγ, hom_inv_whiskerRight]
    simp
  · rw [← cancel_mono (θ'.naturality r.point).hom, Bicategory.whiskerLeft_comp, Category.assoc, hγ,
      reassoc_of% hδ, inv_hom_whiskerRight]
    simp

end CategoryTheory.Pseudofunctor.StrongTrans
