/-
A pseudofunctor that is an equivalence on the endomorphisms of a generator is a local equivalence.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.PointFamily.Basic
import Canon.Lemmas.TensorCat.MoritaCentre.EquivalenceCriterion

/-!
# Local equivalences from a generator

Let every object of `M` be a retract of `R`, and let a pseudofunctor be an equivalence on the
endomorphisms of `R`. When the categories of 1-morphisms of `M` are idempotent complete, it is an
equivalence on all of them.

## Main results

* `CategoryTheory.Pseudofunctor.mapFunctor_isEquivalence_of_retraction`: the statement.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory

namespace CategoryTheory.Pseudofunctor

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  (F : M ⥤ᵖ D) {R X Y : M}

/-- A 2-morphism is determined by its whiskering with a retraction. -/
theorem _root_.CategoryTheory.Bicategory.PointRetraction.whiskerLeft_injective
    (r : PointRetraction R X) {f g : X ⟶ Y} {θ θ' : f ⟶ g} (h : r.point ◁ θ = r.point ◁ θ') :
    θ = θ' := by
  have spread (θ : f ⟶ g) : θ = (λ_ f).inv ≫ r.sec ▷ f ≫ (α_ _ _ _).hom ≫
      r.back ◁ (r.point ◁ θ) ≫ (α_ _ _ _).inv ≫ r.ret ▷ g ≫ (λ_ g).hom := by
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
    simp [← comp_whiskerRight_assoc, r.sec_ret]
  rw [spread θ, spread θ', h]

/-- A 2-morphism comes from the source when its whiskering with a retraction does. -/
theorem exists_map₂_eq_of_left (r : PointRetraction R X) {f g : X ⟶ Y} (η : F.map f ⟶ F.map g)
    {u : r.point ≫ f ⟶ r.point ≫ g} (hu : F.map₂ u = (F.mapComp r.point f).hom ≫
      F.map r.point ◁ η ≫ (F.mapComp r.point g).inv) : ∃ θ : f ⟶ g, F.map₂ θ = η := by
  refine ⟨(λ_ f).inv ≫ r.sec ▷ f ≫ (α_ _ _ _).hom ≫ r.back ◁ u ≫ (α_ _ _ _).inv ≫
    r.ret ▷ g ≫ (λ_ g).hom, ?_⟩
  have hl : F.map₂ (λ_ f).inv ≫ (F.mapComp (𝟙 X) f).hom =
      (λ_ (F.map f)).inv ≫ (F.mapId X).inv ▷ F.map f := by
    rw [← cancel_epi (F.map₂ (λ_ f).hom), ← F.map₂_comp_assoc, Iso.hom_inv_id]
    simp
  have ha : F.map₂ (α_ r.back r.point g).inv ≫ (F.mapComp (r.back ≫ r.point) g).hom =
      (F.mapComp r.back (r.point ≫ g)).hom ≫ F.map r.back ◁ (F.mapComp r.point g).hom ≫
        (α_ _ _ _).inv ≫ (F.mapComp r.back r.point).inv ▷ F.map g := by
    rw [← cancel_epi (F.map₂ (α_ r.back r.point g).hom), ← F.map₂_comp_assoc, Iso.hom_inv_id]
    simp
  simp [hu, reassoc_of% hl, reassoc_of% ha]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  simp only [Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc]
  rw [whisker_exchange_assoc, ← comp_whiskerRight_assoc (F.map₂ r.sec), ← F.map₂_comp, r.sec_ret]
  simp only [F.map₂_id, id_whiskerRight, Category.id_comp]
  rw [whisker_exchange_assoc]
  simp

/-- Being fully faithful on the 1-morphisms out of `R` passes to its retracts. -/
theorem mapFunctor_full_faithful_of_left (r : PointRetraction R X)
    [(F.mapFunctor R Y).Full] [(F.mapFunctor R Y).Faithful] :
    (F.mapFunctor X Y).Full ∧ (F.mapFunctor X Y).Faithful := by
  refine ⟨⟨fun {f g} η => ?_⟩, ⟨fun {f g θ θ'} h => r.whiskerLeft_injective
    ((F.mapFunctor R Y).map_injective ?_)⟩⟩
  · obtain ⟨u, hu⟩ := (F.mapFunctor R Y).map_surjective ((F.mapComp r.point f).hom ≫
      F.map r.point ◁ η ≫ (F.mapComp r.point g).inv)
    exact F.exists_map₂_eq_of_left r η hu
  · have h' : F.map₂ θ = F.map₂ θ' := h
    change F.map₂ _ = F.map₂ _
    rw [F.map₂_whisker_left, F.map₂_whisker_left, h']

/-- Being fully faithful on the 1-morphisms into `R` passes to its retracts. -/
theorem mapFunctor_full_faithful_of_right (r : PointRetraction R Y)
    [(F.mapFunctor X R).Full] [(F.mapFunctor X R).Faithful] :
    (F.mapFunctor X Y).Full ∧ (F.mapFunctor X Y).Faithful := by
  have spread : ∀ {f g : X ⟶ Y} (θ : f ⟶ g), θ = (ρ_ f).inv ≫ f ◁ r.sec ≫ (α_ _ _ _).inv ≫
      (θ ▷ r.back) ▷ r.point ≫ (α_ _ _ _).hom ≫ g ◁ r.ret ≫ (ρ_ g).hom := fun {f g} θ => by
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc]
    simp [← Bicategory.whiskerLeft_comp_assoc, r.sec_ret]
  suffices hfull : ∀ (f g : X ⟶ Y) (η : F.map f ⟶ F.map g), ∃ θ : f ⟶ g, F.map₂ θ = η by
    refine ⟨⟨fun {f g} η => hfull f g η⟩, ⟨fun {f g θ θ'} h => ?_⟩⟩
    have h' : F.map₂ θ = F.map₂ θ' := h
    rw [spread θ, spread θ', (F.mapFunctor X R).map_injective (a₁ := θ ▷ r.back)
      (a₂ := θ' ▷ r.back) (show F.map₂ _ = F.map₂ _ by
        rw [F.map₂_whisker_right, F.map₂_whisker_right, h'])]
  intro f g η
  have surj : ∀ v : F.map (f ≫ r.back) ⟶ F.map (g ≫ r.back),
      ∃ u : f ≫ r.back ⟶ g ≫ r.back, F.map₂ u = v := (F.mapFunctor X R).map_surjective
  obtain ⟨u, hu⟩ := surj ((F.mapComp f r.back).hom ≫
      η ▷ F.map r.back ≫ (F.mapComp g r.back).inv)
  refine ⟨(ρ_ f).inv ≫ f ◁ r.sec ≫ (α_ _ _ _).inv ≫ u ▷ r.point ≫ (α_ _ _ _).hom ≫
    g ◁ r.ret ≫ (ρ_ g).hom, ?_⟩
  have hl : F.map₂ (ρ_ f).inv ≫ (F.mapComp f (𝟙 Y)).hom =
      (ρ_ (F.map f)).inv ≫ F.map f ◁ (F.mapId Y).inv := by
    rw [← cancel_epi (F.map₂ (ρ_ f).hom), ← F.map₂_comp_assoc, Iso.hom_inv_id]
    simp
  have ha : F.map₂ (α_ f r.back r.point).inv ≫ (F.mapComp (f ≫ r.back) r.point).hom =
      (F.mapComp f (r.back ≫ r.point)).hom ≫ F.map f ◁ (F.mapComp r.back r.point).hom ≫
        (α_ _ _ _).inv ≫ (F.mapComp f r.back).inv ▷ F.map r.point := by
    rw [← cancel_epi (F.map₂ (α_ f r.back r.point).hom), ← F.map₂_comp_assoc, Iso.hom_inv_id]
    simp
  simp [hu, reassoc_of% hl, reassoc_of% ha]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc]
  simp only [Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc]
  rw [← whisker_exchange_assoc, ← Bicategory.whiskerLeft_comp_assoc (F.map f) (F.map₂ r.sec),
    ← F.map₂_comp, r.sec_ret]
  simp only [F.map₂_id, Bicategory.whiskerLeft_id, Category.id_comp]
  rw [← whisker_exchange_assoc]
  simp

/-- **A pseudofunctor that is an equivalence on the endomorphisms of a generator is an equivalence
on all categories of 1-morphisms**, when these are idempotent complete in the source. -/
theorem mapFunctor_isEquivalence_of_retraction (r : ∀ X, PointRetraction R X)
    [(F.mapFunctor R R).IsEquivalence] (hM : ∀ a b : M, IsIdempotentComplete (a ⟶ b)) (X Y : M) :
    (F.mapFunctor X Y).IsEquivalence := by
  obtain ⟨_, _⟩ := F.mapFunctor_full_faithful_of_left (Y := R) (r X)
  obtain ⟨_, _⟩ := F.mapFunctor_full_faithful_of_right (X := X) (r Y)
  have := hM X Y
  have : (F.mapFunctor X Y).EssSurj := TensorCat.MoritaCentre.essSurj_of_retract _ fun h => by
    let c := (F.mapFunctor R R).objPreimage (F.map (r X).point ≫ h ≫ F.map (r Y).back)
    have e : F.map c ≅ F.map (r X).point ≫ h ≫ F.map (r Y).back :=
      (F.mapFunctor R R).objObjPreimageIso _
    let ret (Z : M) : Retract (𝟙 (F.obj Z)) (F.map (r Z).back ≫ F.map (r Z).point) :=
      { i := (F.mapId Z).inv ≫ F.map₂ (r Z).sec ≫ (F.mapComp _ _).hom
        r := (F.mapComp _ _).inv ≫ F.map₂ (r Z).ret ≫ (F.mapId Z).hom
        retract := by simp [← F.map₂_comp_assoc, (r Z).sec_ret] }
    let R₁ := (ret X).map (postcomp (F.obj X) h)
    let R₂ := (ret Y).map (precomp (F.obj Y) ((F.map (r X).back ≫ F.map (r X).point) ≫ h))
    let Rh := (Retract.ofIso (λ_ h).symm).trans (R₁.trans ((Retract.ofIso (ρ_ _).symm).trans
      (R₂.trans (Retract.ofIso ((α_ _ _ _).symm ≪≫ whiskerRightIso
        ((α_ _ h _) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ e.symm ≪≫ (F.mapComp _ c).symm) _ ≪≫
        (F.mapComp _ _).symm)))))
    exact ⟨((r X).back ≫ c) ≫ (r Y).point, Rh.i, Rh.r, Rh.retract⟩
  exact { }

end CategoryTheory.Pseudofunctor
