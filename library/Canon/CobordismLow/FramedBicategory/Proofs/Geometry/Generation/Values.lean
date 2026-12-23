import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.ListValue

/-!
# Rotations, births and deaths as values between lists

Let circles be composites of states with an elbow in the source of a pseudofunctor. Slides of an
endomorphism along the elbow and along a state give an image between the values of one circle; a
unit and a counit moved to a state give values between its list and the empty one.

## Main definitions

* `CobordismLow.Generation.circleIso`: the value of a circle.

## Main results

* `CobordismLow.Generation.exists_slides_isValue`.
* `CobordismLow.Generation.exists_birth_isListValue`,
  `CobordismLow.Generation.exists_death_isListValue`.
-/

open CategoryTheory Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

noncomputable section

namespace CobordismLow.Generation

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  [Bicategory.Strict C] {F : Pseudofunctor B C} {u : B} {ι : Type*}

section Lists

variable {σ : ι → (u ⟶ u)} {c : ι → (F.obj u ⟶ F.obj u)} {e : ∀ x, F.map (σ x) ≅ c x}

/-- The value of the list of one member is that of the member, up to the right unitor. -/
theorem listIso_singleton (n : ι) :
    (F.mapComp (σ n) (𝟙 u) ≪≫ whiskerRightIso (e n) _ ≪≫ whiskerLeftIso (c n) (F.mapId u)) ≪≫
        eqToIso (Bicategory.Strict.comp_id (c n)) = F.map₂Iso (ρ_ (σ n)) ≪≫ e n := by
  ext
  simp [F.map₂_right_unitor, Strict.rightUnitor_eqToIso]
  rw [← whisker_exchange_assoc]
  simp [Strict.rightUnitor_eqToIso]

/-- An image between two members is a value between their lists. -/
theorem isListValue_singleton {m n : ι} {x : c m ⟶ c n}
    (h : IsValue F ((e m).hom ≫ x ≫ (e n).inv)) : IsListValue F σ e x := by
  obtain ⟨y, hy⟩ := h
  refine ⟨[m], [n], (Bicategory.Strict.comp_id (c m)).symm,
    (Bicategory.Strict.comp_id (c n)).symm, (ρ_ (σ m)).hom ≫ y ≫ (ρ_ (σ n)).inv, ?_⟩
  refine ((F.map₂_comp _ _).trans (congrArg (F.map₂ (ρ_ (σ m)).hom ≫ ·)
    ((F.map₂_comp _ _).trans (congrArg (· ≫ F.map₂ (ρ_ (σ n)).inv) hy)))).trans ?_
  have h₁ := congrArg Iso.hom (listIso_singleton (e := e) m)
  have h₂ := congrArg Iso.inv (listIso_singleton (e := e) n)
  exact Eq.trans (by simp) ((congrArg₂ (fun a b ↦ a ≫ x ≫ b) h₁ h₂).symm.trans
    (Category.assoc _ _ _))

/-- An image out of the identity into a member is a value between lists. -/
theorem isListValue_nil_singleton {n : ι} {x : 𝟙 (F.obj u) ⟶ c n}
    (h : IsValue F ((F.mapId u).hom ≫ x ≫ (e n).inv)) : IsListValue F σ e x := by
  obtain ⟨y, hy⟩ := h
  refine ⟨[], [n], rfl, (Bicategory.Strict.comp_id (c n)).symm, y ≫ (ρ_ (σ n)).inv, ?_⟩
  refine ((F.map₂_comp _ _).trans (congrArg (· ≫ F.map₂ (ρ_ (σ n)).inv) hy)).trans ?_
  have h₂ := congrArg Iso.inv (listIso_singleton (e := e) n)
  exact Eq.trans (by simp) ((congrArg (fun b ↦ (F.mapId u).hom ≫ x ≫ b) h₂).symm.trans
    (congrArg (fun z ↦ (F.mapId u).hom ≫ z) (Category.id_comp _).symm))

/-- An image out of a member into the identity is a value between lists. -/
theorem isListValue_singleton_nil {n : ι} {x : c n ⟶ 𝟙 (F.obj u)}
    (h : IsValue F ((e n).hom ≫ x ≫ (F.mapId u).inv)) : IsListValue F σ e x := by
  obtain ⟨y, hy⟩ := h
  refine ⟨[n], [], (Bicategory.Strict.comp_id (c n)).symm, rfl, (ρ_ (σ n)).hom ≫ y, ?_⟩
  refine ((F.map₂_comp _ _).trans (congrArg (F.map₂ (ρ_ (σ n)).hom ≫ ·) hy)).trans ?_
  have h₁ := congrArg Iso.hom (listIso_singleton (e := e) n)
  exact Eq.trans (by simp) ((congrArg (fun a ↦ a ≫ x ≫ (F.mapId u).inv) h₁).symm.trans
    ((Category.assoc _ _ _).trans (congrArg
      (fun z ↦ _ ≫ eqToHom _ ≫ x ≫ z) (Category.id_comp _).symm)))

end Lists

section Circles

variable {p : B} {s : ι → (u ⟶ p)} {e₀ : p ⟶ u} {S : ι → (F.obj u ⟶ F.obj p)}
  {E : F.obj p ⟶ F.obj u} (es : ∀ n, F.map (s n) ≅ S n) (ee : F.map e₀ ≅ E)

/-- The value of a circle made of a state and an elbow. -/
def circleIso (n : ι) : F.map (s n ≫ e₀) ≅ S n ≫ E :=
  F.mapComp (s n) e₀ ≪≫ whiskerRightIso (es n) _ ≪≫ whiskerLeftIso (S n) ee

omit [Bicategory.Strict C] in
/-- Slides of an endomorphism along the elbow and along a state give an image, read through the
value of one circle. -/
theorem exists_slides_isValue (n : ι) {t : p ⟶ p} {Q : F.obj p ⟶ F.obj p} (q : F.map t ≅ Q)
    (σ₁ : e₀ ≅ t ≫ e₀) (σ₂ : s n ≫ t ≅ s n) :
    ∃ (I : E ≅ Q ≫ E) (J : S n ≫ Q ≅ S n),
      IsValue F ((circleIso es ee n).hom ≫
        (S n ◁ I.hom ≫ (α_ (S n) Q E).inv ≫ J.hom ▷ E) ≫ (circleIso es ee n).inv) := by
  refine ⟨ee.symm ≪≫ F.map₂Iso σ₁ ≪≫ F.mapComp t e₀ ≪≫ whiskerRightIso q _ ≪≫
      whiskerLeftIso Q ee,
    whiskerLeftIso (S n) q.symm ≪≫ whiskerRightIso (es n).symm _ ≪≫ (F.mapComp (s n) t).symm ≪≫
      F.map₂Iso σ₂ ≪≫ es n,
    ⟨s n ◁ σ₁.hom ≫ (α_ (s n) t e₀).inv ≫ σ₂.hom ▷ e₀, ?_⟩⟩
  simp [circleIso, F.map₂_whisker_left, F.map₂_whisker_right, F.map₂_iso_inv, F.map₂_associator]
  simp only [← whisker_exchange_assoc]
  simp
  rw [← Bicategory.whiskerLeft_comp_assoc (F.map (s n)) (Q ◁ ee.hom), whisker_exchange]
  simp
  rw [← associator_inv_naturality_left_assoc, Iso.inv_hom_id_assoc, ← whisker_exchange_assoc]
  simp

/-- A unit moved to a state gives a value from the empty list to one circle. -/
theorem exists_birth_isListValue {n : ι} {l : u ⟶ p} {L : F.obj u ⟶ F.obj p} (el : F.map l ≅ L)
    (σ₀ : l ≅ s n) (η : 𝟙 u ⟶ l ≫ e₀) (U : 𝟙 (F.obj u) ⟶ L ≫ E)
    (hU : F.map₂ η ≫ (F.mapComp l e₀).hom ≫ el.hom ▷ _ ≫ L ◁ ee.hom = (F.mapId u).hom ≫ U) :
    ∃ j : L ≅ S n,
      IsListValue F (fun n ↦ s n ≫ e₀) (circleIso es ee) (U ≫ j.hom ▷ E) := by
  refine ⟨el.symm ≪≫ F.map₂Iso σ₀ ≪≫ es n, isListValue_nil_singleton ⟨η ≫ σ₀.hom ▷ e₀, ?_⟩⟩
  simp only [Category.assoc]
  rw [← reassoc_of% hU]
  simp [circleIso, F.map₂_whisker_right, whisker_exchange_assoc]

/-- A counit moved to a state gives a value from one circle to the empty list. -/
theorem exists_death_isListValue {n : ι} {r : u ⟶ p} {R : F.obj u ⟶ F.obj p} (er : F.map r ≅ R)
    (σ₀ : r ≅ s n) (ε : r ≫ e₀ ⟶ 𝟙 u) (U : R ≫ E ⟶ 𝟙 (F.obj u))
    (hU : (F.mapComp r e₀).hom ≫ er.hom ▷ _ ≫ R ◁ ee.hom ≫ U = F.map₂ ε ≫ (F.mapId u).hom) :
    ∃ j : R ≅ S n,
      IsListValue F (fun n ↦ s n ≫ e₀) (circleIso es ee) (j.inv ▷ E ≫ U) := by
  refine ⟨er.symm ≪≫ F.map₂Iso σ₀ ≪≫ es n, isListValue_singleton_nil ⟨σ₀.inv ▷ e₀ ≫ ε, ?_⟩⟩
  rw [← cancel_mono (F.mapId u).hom]
  simp [circleIso, F.map₂_whisker_right, ← hU, whisker_exchange_assoc]

end Circles

end CobordismLow.Generation
