import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Transfer of adjunctions along locally fully faithful pseudofunctors

A pseudofunctor that is fully faithful on every category of morphisms reflects adjunctions, and
adjunctions are invariant under isomorphisms of the two 1-morphisms. So if it is moreover
essentially surjective on the morphisms between two objects, a 1-morphism between them has a
left or a right adjoint exactly when its image has one.

## Main results

* `CobordismLurie.HomotopyBicategory.nonempty_adjunction_congr`
* `CobordismLurie.HomotopyBicategory.nonempty_adjunction_map_iff`
* `CobordismLurie.HomotopyBicategory.exists_leftAdjoint_map_iff`
* `CobordismLurie.HomotopyBicategory.exists_rightAdjoint_map_iff`
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory

namespace CobordismLurie.HomotopyBicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {a b : B} {f f' : a ⟶ b} {g g' : b ⟶ a}

/-- An adjunction may be moved along isomorphisms of its two 1-morphisms. -/
theorem nonempty_adjunction_congr (e : f ≅ f') (d : g ≅ g') (h : Nonempty (f ⊣ g)) :
    Nonempty (f' ⊣ g') := by
  obtain ⟨adj⟩ := h
  refine ⟨⟨adj.unit ≫ e.hom ▷ g ≫ f' ◁ d.hom, d.inv ▷ f' ≫ g ◁ e.inv ≫ adj.counit, ?_, ?_⟩⟩
  · calc
      _ = 𝟙 _ ⊗≫ adj.unit ▷ f' ⊗≫ e.hom ▷ (g ≫ f') ⊗≫
            f' ◁ (d.hom ≫ d.inv) ▷ f' ⊗≫ f' ◁ g ◁ e.inv ⊗≫ f' ◁ adj.counit ⊗≫ 𝟙 _ := by
        simp only [leftZigzag, Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp]
        bicategory
      _ = 𝟙 _ ⊗≫ (adj.unit ▷ f' ≫ (f ≫ g) ◁ e.inv) ⊗≫ (e.hom ▷ (g ≫ f) ≫ f' ◁ adj.counit)
            ⊗≫ 𝟙 _ := by
        rw [d.hom_inv_id]
        calc
          _ = 𝟙 _ ⊗≫ adj.unit ▷ f' ⊗≫ (e.hom ▷ (g ≫ f') ≫ f' ◁ (g ◁ e.inv)) ⊗≫
                f' ◁ adj.counit ⊗≫ 𝟙 _ := by bicategory
          _ = _ := by rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ (𝟙 a ◁ e.inv) ⊗≫ leftZigzag adj.unit adj.counit ⊗≫ e.hom ▷ 𝟙 b ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, ← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ (e.inv ≫ e.hom) ⊗≫ 𝟙 _ := by
        rw [adj.left_triangle]; bicategory
      _ = _ := by rw [e.inv_hom_id]; bicategory
  · calc
      _ = 𝟙 _ ⊗≫ g' ◁ adj.unit ⊗≫ g' ◁ e.hom ▷ g ⊗≫ (g' ≫ f') ◁ d.hom ⊗≫
            (d.inv ▷ f') ▷ g' ⊗≫ g ◁ e.inv ▷ g' ⊗≫ adj.counit ▷ g' ⊗≫ 𝟙 _ := by
        simp only [rightZigzag, Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp]
        bicategory
      _ = 𝟙 _ ⊗≫ g' ◁ adj.unit ⊗≫ g' ◁ e.hom ▷ g ⊗≫ d.inv ▷ (f' ≫ g) ⊗≫
            (g ◁ e.inv) ▷ g ⊗≫ (g ≫ f) ◁ d.hom ⊗≫ adj.counit ▷ g' ⊗≫ 𝟙 _ := by
        calc
          _ = 𝟙 _ ⊗≫ g' ◁ adj.unit ⊗≫ g' ◁ e.hom ▷ g ⊗≫
                ((g' ◁ (f' ◁ d.hom)) ≫ d.inv ▷ (f' ≫ g')) ⊗≫
                g ◁ e.inv ▷ g' ⊗≫ adj.counit ▷ g' ⊗≫ 𝟙 _ := by bicategory
          _ = 𝟙 _ ⊗≫ g' ◁ adj.unit ⊗≫ g' ◁ e.hom ▷ g ⊗≫ d.inv ▷ (f' ≫ g) ⊗≫
                ((g ≫ f') ◁ d.hom ≫ (g ◁ e.inv) ▷ g') ⊗≫ adj.counit ▷ g' ⊗≫ 𝟙 _ := by
            rw [whisker_exchange]; bicategory
          _ = _ := by rw [whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ (g' ◁ adj.unit ≫ d.inv ▷ (f ≫ g)) ⊗≫ g ◁ (e.hom ≫ e.inv) ▷ g ⊗≫
            ((g ≫ f) ◁ d.hom ≫ adj.counit ▷ g') ⊗≫ 𝟙 _ := by
        calc
          _ = 𝟙 _ ⊗≫ g' ◁ adj.unit ⊗≫ (g' ◁ (e.hom ▷ g) ≫ d.inv ▷ (f' ≫ g)) ⊗≫
                (g ◁ e.inv) ▷ g ⊗≫ (g ≫ f) ◁ d.hom ⊗≫ adj.counit ▷ g' ⊗≫ 𝟙 _ := by bicategory
          _ = _ := by rw [whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ d.inv ▷ 𝟙 a ⊗≫ rightZigzag adj.unit adj.counit ⊗≫ (𝟙 b ◁ d.hom) ⊗≫ 𝟙 _ := by
        rw [e.hom_inv_id, whisker_exchange, whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ (d.inv ≫ d.hom) ⊗≫ 𝟙 _ := by
        rw [adj.right_triangle]; bicategory
      _ = _ := by rw [d.inv_hom_id]; bicategory

variable (F : Pseudofunctor B C)

/-- The left zigzag of the images of two cells is the image of their left zigzag. -/
theorem leftZigzag_map (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) :
    leftZigzag ((F.mapId a).inv ≫ F.map₂ η ≫ (F.mapComp f g).hom)
      ((F.mapComp g f).inv ≫ F.map₂ ε ≫ (F.mapId b).hom) =
    (F.mapId a).inv ▷ F.map f ≫ (F.mapComp (𝟙 a) f).inv ≫ F.map₂ (leftZigzag η ε) ≫
      (F.mapComp f (𝟙 b)).hom ≫ F.map f ◁ (F.mapId b).hom := by
  simp [leftZigzag, bicategoricalComp]

/-- The right zigzag of the images of two cells is the image of their right zigzag. -/
theorem rightZigzag_map (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) :
    rightZigzag ((F.mapId a).inv ≫ F.map₂ η ≫ (F.mapComp f g).hom)
      ((F.mapComp g f).inv ≫ F.map₂ ε ≫ (F.mapId b).hom) =
    F.map g ◁ (F.mapId a).inv ≫ (F.mapComp g (𝟙 a)).inv ≫ F.map₂ (rightZigzag η ε) ≫
      (F.mapComp (𝟙 b) g).hom ≫ (F.mapId b).hom ▷ F.map g := by
  simp [rightZigzag, bicategoricalComp, F.map₂_iso_inv]

variable [∀ a b : B, (F.mapFunctor a b).Full] [∀ a b : B, (F.mapFunctor a b).Faithful]

/-- A locally fully faithful pseudofunctor reflects adjunctions. -/
theorem nonempty_adjunction_of_map (h : Nonempty (F.map f ⊣ F.map g)) : Nonempty (f ⊣ g) := by
  obtain ⟨adj⟩ := h
  obtain ⟨η, hη⟩ : ∃ η : 𝟙 a ⟶ f ≫ g,
      F.map₂ η = (F.mapId a).hom ≫ adj.unit ≫ (F.mapComp f g).inv :=
    (F.mapFunctor a a).map_surjective _
  obtain ⟨ε, hε⟩ : ∃ ε : g ≫ f ⟶ 𝟙 b,
      F.map₂ ε = (F.mapComp g f).hom ≫ adj.counit ≫ (F.mapId b).inv :=
    (F.mapFunctor b b).map_surjective _
  have e₁ : (F.mapId a).inv ≫ F.map₂ η ≫ (F.mapComp f g).hom = adj.unit := by
    simp [hη]
  have e₂ : (F.mapComp g f).inv ≫ F.map₂ ε ≫ (F.mapId b).hom = adj.counit := by
    simp [hε]
  refine ⟨⟨η, ε, (F.mapFunctor a b).map_injective ?_, (F.mapFunctor b a).map_injective ?_⟩⟩
  · have hl := leftZigzag_map F η ε
    rw [e₁, e₂, adj.left_triangle] at hl
    change F.map₂ (leftZigzag η ε) = F.map₂ ((λ_ f).hom ≫ (ρ_ f).inv)
    rw [← cancel_epi ((F.mapId a).inv ▷ F.map f ≫ (F.mapComp (𝟙 a) f).inv),
      ← cancel_mono ((F.mapComp f (𝟙 b)).hom ≫ F.map f ◁ (F.mapId b).hom)]
    simp only [Category.assoc]
    rw [← hl]
    simp [F.map₂_iso_inv]
  · have hr := rightZigzag_map F η ε
    rw [e₁, e₂, adj.right_triangle] at hr
    change F.map₂ (rightZigzag η ε) = F.map₂ ((ρ_ g).hom ≫ (λ_ g).inv)
    rw [← cancel_epi (F.map g ◁ (F.mapId a).inv ≫ (F.mapComp g (𝟙 a)).inv),
      ← cancel_mono ((F.mapComp (𝟙 b) g).hom ≫ (F.mapId b).hom ▷ F.map g)]
    simp only [Category.assoc]
    rw [← hr]
    simp [F.map₂_iso_inv]

/-- Adjunctions correspond under a locally fully faithful pseudofunctor. -/
theorem nonempty_adjunction_map_iff : Nonempty (F.map f ⊣ F.map g) ↔ Nonempty (f ⊣ g) :=
  ⟨nonempty_adjunction_of_map F, fun ⟨adj⟩ => ⟨F.mapAdjunction adj⟩⟩

/-- Right adjoints correspond under a locally fully faithful and locally essentially surjective
pseudofunctor. -/
theorem exists_rightAdjoint_map_iff [(F.mapFunctor b a).EssSurj] :
    (∃ r : F.obj b ⟶ F.obj a, Nonempty (F.map f ⊣ r)) ↔ ∃ r : b ⟶ a, Nonempty (f ⊣ r) := by
  refine ⟨fun ⟨r, h⟩ => ?_, fun ⟨r, h⟩ => ⟨F.map r, (nonempty_adjunction_map_iff F).2 h⟩⟩
  exact ⟨(F.mapFunctor b a).objPreimage r, nonempty_adjunction_of_map F
    (nonempty_adjunction_congr (Iso.refl _) ((F.mapFunctor b a).objObjPreimageIso r).symm h)⟩

/-- Left adjoints correspond under a locally fully faithful and locally essentially surjective
pseudofunctor. -/
theorem exists_leftAdjoint_map_iff [(F.mapFunctor a b).EssSurj] :
    (∃ l : F.obj a ⟶ F.obj b, Nonempty (l ⊣ F.map g)) ↔ ∃ l : a ⟶ b, Nonempty (l ⊣ g) := by
  refine ⟨fun ⟨l, h⟩ => ?_, fun ⟨l, h⟩ => ⟨F.map l, (nonempty_adjunction_map_iff F).2 h⟩⟩
  exact ⟨(F.mapFunctor a b).objPreimage l, nonempty_adjunction_of_map F
    (nonempty_adjunction_congr ((F.mapFunctor a b).objObjPreimageIso l).symm (Iso.refl _) h)⟩

end CobordismLurie.HomotopyBicategory
