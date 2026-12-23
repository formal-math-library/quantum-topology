/-
A criterion for indecomposability of a multifusion category.
-/
import Canon.TensorCat.IndecomposableMultifusion
import Canon.Lemmas.CategoryTheory.Monoidal.TransitiveIndecomposable
import Canon.Lemmas.TensorCat.LocallyFinite

/-!
# Multifusion categories without central idempotents are indecomposable

* `DefectTQFT.Walls.isIndecomposableMultifusion_of_central`: a multifusion category with non-zero
  unit in which an idempotent of the unit that acts in the same way from the left and from the
  right on every object is trivial, is indecomposable.
-/

universe w v u

open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal
open TensorCat

noncomputable section

namespace DefectTQFT.Walls

variable {C : Type u} [Category.{v} C]

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- A multifusion category with non-zero unit without non-trivial central idempotents of the unit
is indecomposable. -/
theorem isIndecomposableMultifusion_of_central (hM : IsMultifusion k C)
    (hne : 𝟙 (𝟙_ C) ≠ 0)
    (hcen : ∀ f : 𝟙_ C ⟶ 𝟙_ C, f ≫ f = f →
      (∀ X : C, (λ_ X).inv ≫ f ▷ X ≫ (λ_ X).hom = (ρ_ X).inv ≫ X ◁ f ≫ (ρ_ X).hom) →
      f = 0 ∨ f = 𝟙 _) :
    IsIndecomposableMultifusion k C := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  have hmp : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB (k := k)
  refine ⟨hM, ⟨𝟙_ C, fun h => hne (h.eq_of_src _ _)⟩, ?_⟩
  intro C₁ C₂ _ _ _ _ F _ _
  have : HasZeroObject C := Abelian.hasZeroObject
  obtain ⟨z, hz⟩ : ∃ z : C, IsZero z := HasZeroObject.zero
  have hmap {Y : C} (h : IsZero Y) : IsZero (F.obj Y) := isZero_map_of_isEquivalence F h
  have hz₁ := isZero_fst (hmap hz)
  have hz₂ := isZero_snd (hmap hz)
  have hann (X : C₂) (Y : C) (e : F.obj Y ≅ (𝟙_ C₁, X)) :
      IsZero ((F.obj z).2 ⊗ X) ∧ IsZero (X ⊗ (F.obj z).2) :=
    ⟨(isZero_snd ((hmap ((tensorRight Y).map_isZero hz)).of_iso
        (Functor.Monoidal.μIso F z Y))).of_iso
        ((Iso.refl _ ⊗ᵢ (CategoryTheory.Prod.snd C₁ C₂).mapIso e).symm),
      (isZero_snd ((hmap ((tensorLeft Y).map_isZero hz)).of_iso
        (Functor.Monoidal.μIso F Y z))).of_iso
        (((CategoryTheory.Prod.snd C₁ C₂).mapIso e ⊗ᵢ Iso.refl _).symm)⟩
  let e : F.obj (𝟙_ C) ≅ 𝟙_ (C₁ × C₂) := (Functor.Monoidal.εIso F).symm
  let p : 𝟙_ (C₁ × C₂) ⟶ 𝟙_ (C₁ × C₂) := Prod.mkHom (𝟙 _) (hz₂.from_ _ ≫ hz₂.to_ _)
  obtain ⟨t, ht⟩ := F.map_surjective (e.hom ≫ p ≫ e.inv)
  have hpp : p ≫ p = p := by
    apply Prod.ext
    · exact Category.id_comp _
    · change (hz₂.from_ _ ≫ hz₂.to_ _) ≫ hz₂.from_ _ ≫ hz₂.to_ _ = hz₂.from_ _ ≫ hz₂.to_ _
      rw [Category.assoc]
      exact congrArg _ (hz₂.eq_of_src _ _)
  have htt : t ≫ t = t := by
    apply F.map_injective
    rw [F.map_comp, ht]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% hpp]
  have hpc : ∀ q : C₁ × C₂,
      (λ_ q).inv ≫ p ▷ q ≫ (λ_ q).hom = (ρ_ q).inv ≫ q ◁ p ≫ (ρ_ q).hom := by
    intro q
    obtain ⟨h₁, h₂⟩ := hann q.2 (F.objPreimage (𝟙_ C₁, q.2)) (F.objObjPreimageIso _)
    apply Prod.ext
    · change (λ_ q.1).inv ≫ 𝟙 (𝟙_ C₁) ▷ q.1 ≫ (λ_ q.1).hom =
        (ρ_ q.1).inv ≫ q.1 ◁ 𝟙 (𝟙_ C₁) ≫ (ρ_ q.1).hom
      simp
    · change (λ_ q.2).inv ≫ (hz₂.from_ _ ≫ hz₂.to_ _) ▷ q.2 ≫ (λ_ q.2).hom =
        (ρ_ q.2).inv ≫ q.2 ◁ (hz₂.from_ _ ≫ hz₂.to_ _) ≫ (ρ_ q.2).hom
      simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      have ha : (λ_ q.2).inv ≫ hz₂.from_ (𝟙_ C₂) ▷ q.2 =
          (ρ_ q.2).inv ≫ q.2 ◁ hz₂.from_ (𝟙_ C₂) ≫ h₂.to_ _ := h₁.eq_of_tgt _ _
      rw [reassoc_of% ha]
      exact congrArg (fun s => (ρ_ q.2).inv ≫ q.2 ◁ hz₂.from_ (𝟙_ C₂) ≫ s) (h₂.eq_of_src _ _)
  have htc : ∀ X : C, (λ_ X).inv ≫ t ▷ X ≫ (λ_ X).hom = (ρ_ X).inv ≫ X ◁ t ≫ (ρ_ X).hom := by
    intro X
    apply F.map_injective
    have hε : ε F ≫ F.map t = p ≫ ε F := by
      rw [ht]
      exact Functor.Monoidal.ε_η_assoc F _
    refine Eq.trans ?_ ((hpc (F.obj X)).trans ?_)
    · rw [F.map_comp, F.map_comp, ← left_unitality_inv F X, Category.assoc, Category.assoc,
        ← μ_natural_left_assoc, ← comp_whiskerRight_assoc, hε, comp_whiskerRight_assoc,
        ← left_unitality]
    · rw [F.map_comp, F.map_comp, ← right_unitality_inv F X, Category.assoc, Category.assoc,
        ← μ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hε,
        MonoidalCategory.whiskerLeft_comp_assoc, ← right_unitality]
  rcases hcen t htt htc with h | h
  · left
    intro X
    have hfac : t = hz.from_ _ ≫ hz.to_ _ := by
      rw [h]
      simp [hz.eq_of_src (hz.to_ (𝟙_ C)) 0]
    have h1 : IsZero (𝟙_ C₁) := by
      refine isZero_of_comp_eq_id hz₁ (e.inv.1 ≫ (F.map (hz.from_ _)).1)
        ((F.map (hz.to_ _)).1 ≫ e.hom.1) ?_
      have h' := congrArg (fun f => (e.inv ≫ f ≫ e.hom).1) ((congrArg F.map hfac).symm.trans ht)
      rw [F.map_comp] at h'
      simp only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id] at h'
      simpa [p] using h'
    have hz' := isZero_fst ((hmap ((tensorRight
      (F.objPreimage (X, 𝟙_ C₂))).map_isZero hz)).of_iso (Functor.Monoidal.μIso F z _))
    refine hz'.of_iso ?_
    exact (λ_ X).symm ≪≫ (h1.iso hz₁ ⊗ᵢ
      ((CategoryTheory.Prod.fst C₁ C₂).mapIso (F.objObjPreimageIso (X, 𝟙_ C₂))).symm)
  · right
    intro X
    have h' := congrArg (fun f => (e.inv ≫ f ≫ e.hom).2) ((congrArg F.map h).symm.trans ht)
    simp only [F.map_id, Category.id_comp, Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc,
      Category.comp_id] at h'
    have hid : 𝟙 (𝟙_ C₂) = hz₂.from_ _ ≫ hz₂.to_ _ := by simpa [p] using h'
    have h1 : IsZero (𝟙_ C₂) := isZero_of_comp_eq_id hz₂ _ _ hid.symm
    have hz' := (hann X (F.objPreimage (𝟙_ C₁, X)) (F.objObjPreimageIso _)).1
    exact hz'.of_iso ((λ_ X).symm ≪≫ (h1.iso hz₂ ⊗ᵢ Iso.refl X))

end DefectTQFT.Walls
