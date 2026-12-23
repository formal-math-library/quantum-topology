import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.ListValue
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EndUnit.Evaluation

/-!
# Braidings of pairs as values between lists

A cell between composites of two members which, read through their values, is an image is a value
between lists of two. Evaluation carries the braiding of endomorphisms of the unit to the
braiding, so the braiding of two values is a value between lists.

## Main results

* `CobordismLow.Generation.isListValue_pair`: images between pairs.
* `CobordismLow.Generation.isListValue_endUnitBraiding`: the braiding.
-/

open CategoryTheory Bicategory

noncomputable section

namespace CobordismLow.Generation

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  [Bicategory.Strict C] {F : Pseudofunctor B C} {u : B} {ι : Type*}
  {σ : ι → (u ⟶ u)} {c : ι → (F.obj u ⟶ F.obj u)} {e : ∀ x, F.map (σ x) ≅ c x}

/-- The value of a list of two members is that of their composite, up to the right unitor. -/
theorem listIso_pair (x y : ι) :
    (listIso F σ e [x, y]).hom ≫ eqToHom (by simp [listHom] : listHom c [x, y] = c x ≫ c y) =
      F.map₂ (σ x ◁ (ρ_ (σ y)).hom) ≫ (F.mapComp (σ x) (σ y)).hom ≫
        (e x).hom ▷ F.map (σ y) ≫ c x ◁ (e y).hom := by
  have h₁ : eqToHom (by simp [listHom] : listHom c [x, y] = c x ≫ c y) =
      c x ◁ (ρ_ (c y)).hom := by
    rw [Strict.rightUnitor_eqToIso, eqToIso.hom, whiskerLeft_eqToHom]
    rfl
  have key : (e y).hom ▷ F.map (𝟙 u) ≫ c y ◁ (F.mapId u).hom ≫ (ρ_ (c y)).hom =
      F.map (σ y) ◁ (F.mapId u).hom ≫ (ρ_ (F.map (σ y))).hom ≫ (e y).hom := by
    rw [← whisker_exchange_assoc, rightUnitor_naturality]
  rw [h₁, F.map₂_whisker_left]
  simp only [listIso, listHom, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc, Iso.inv_hom_id_assoc]
  rw [whisker_exchange_assoc]
  simp only [← Bicategory.whiskerLeft_comp, F.map₂_right_unitor, Category.assoc, key]

/-- A cell between composites of two members which, read through the values of the members, is an
image is a value between lists. -/
theorem isListValue_pair {x y z w : ι} (g : σ x ≫ σ y ⟶ σ z ≫ σ w)
    {θ : c x ≫ c y ⟶ c z ≫ c w}
    (h : F.map₂ g ≫ (F.mapComp (σ z) (σ w)).hom ≫ (e z).hom ▷ F.map (σ w) ≫ c z ◁ (e w).hom =
      (F.mapComp (σ x) (σ y)).hom ≫ (e x).hom ▷ F.map (σ y) ≫ c x ◁ (e y).hom ≫ θ) :
    IsListValue F σ e θ := by
  have hw : ∀ {P Q R S : u ⟶ u} (A : P ⟶ Q) (g : Q ⟶ R) (B : S ≅ R),
      F.map₂ (A ≫ g ≫ B.inv) ≫ F.map₂ B.hom = F.map₂ A ≫ F.map₂ g := fun A g B ↦ by
    rw [← F.map₂_comp, ← F.map₂_comp]
    simp
  refine ⟨[x, y], [z, w], by simp [listHom], by simp [listHom],
    σ x ◁ (ρ_ (σ y)).hom ≫ g ≫ (whiskerLeftIso (σ z) (ρ_ (σ w))).inv, ?_⟩
  rw [← cancel_mono ((listIso F σ e [z, w]).hom ≫
    eqToHom (by simp [listHom] : listHom c [z, w] = c z ≫ c w))]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [listIso_pair z w, reassoc_of% (listIso_pair (F := F) (σ := σ) (e := e) x y)]
  refine ((reassoc_of% (hw (σ x ◁ (ρ_ (σ y)).hom) g (whiskerLeftIso (σ z) (ρ_ (σ w))))) _).trans
    ((congrArg (F.map₂ (σ x ◁ (ρ_ (σ y)).hom) ≫ ·) h).trans ?_)
  exact ((Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans
    (congrArg _ (Category.assoc _ _ _))))).symm

section Model

open Canon Canon.SymmetricMonoidalBicategoryData Canon.SymmetricMonoidalPresentation.Free
  Canon.SymmetricMonoidalBicategory

universe t t' v w

variable {P : SymmetricMonoidalPresentation.{t}} {M : Type t'} [Bicategory.{w, v} M]
  [Bicategory.Strict M] [Canon.SymmetricMonoidalBicategory M] (I : P.Model M) {ι : Type*}
  (σ : ι → ((unit : P.Free) ⟶ unit)) {c : ι → ((unit : M) ⟶ unit)}
  (e : ∀ x, I.evalHom (σ x) ≅ c x)

omit [Bicategory.Strict M] in
/-- The braiding commutes with isomorphisms of the two factors. -/
theorem endUnitBraiding_conj {a a' b b' : (unit : M) ⟶ unit} (p : a ≅ a') (q : b ≅ b') :
    (endUnitBraiding a b).hom ≫ 𝟙 (b ≫ a) ≫ q.hom ▷ a ≫ b' ◁ p.hom =
      p.hom ▷ b ≫ a' ◁ q.hom ≫ (endUnitBraiding a' b').hom := by
  rw [Category.id_comp, endUnitBraiding_naturality_right a' q.hom,
    reassoc_of% (endUnitBraiding_naturality_left p.hom b), whisker_exchange]

/-- The braiding of the values of two members is a value between lists. -/
theorem isListValue_endUnitBraiding (x y : ι) :
    IsListValue (evalPseudofunctor I) σ e (endUnitBraiding (B := M) (c x) (c y)).hom := by
  refine isListValue_pair (F := evalPseudofunctor I) (e := e)
    (endUnitBraiding (σ x) (σ y)).hom ?_
  change evalCell I (endUnitBraiding (σ x) (σ y)).hom ≫ 𝟙 (I.evalHom (σ y) ≫ I.evalHom (σ x)) ≫
      (e y).hom ▷ I.evalHom (σ x) ≫ c y ◁ (e x).hom =
    𝟙 (I.evalHom (σ x) ≫ I.evalHom (σ y)) ≫ (e x).hom ▷ I.evalHom (σ y) ≫ c x ◁ (e y).hom ≫
      (endUnitBraiding (B := M) (c x) (c y)).hom
  exact ((congrArg (· ≫ _) (evalCell_endUnitBraiding I (σ x) (σ y))).trans
    (endUnitBraiding_conj (e x) (e y))).trans (Category.id_comp _).symm

end Model

end CobordismLow.Generation
