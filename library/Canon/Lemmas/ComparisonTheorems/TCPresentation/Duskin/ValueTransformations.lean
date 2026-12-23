import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.Cells
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.ValueDiagrams

/-!
# Transformations of diagrams of values of a functor of two variables

Let `Φ` be a normal pseudofunctor of two variables, an object of a bicategory `B` and an object of a
category `C`.  Over a simplicial set with a map to the nerve of `C`, every object of `B` gives a
diagram of values, every 1-cell of `B` a transformation and every 2-cell of `B` a modification.

## Main definitions

* `ComparisonTheorems.TCPresentation.valuesAt`: the diagram of values.
* `ComparisonTheorems.TCPresentation.valueTrans`: the transformation of a 1-cell, as a functor.
-/

universe u w₁ v₁ u₁ w₂ v₂ u₂

noncomputable section

open CategoryTheory Bicategory Simplicial SSet Published2.DuskinNerve

namespace ComparisonTheorems.TCPresentation

variable {K : SSet.{u}} {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u} [Category.{0} C]
  {D : Type u₂} [Bicategory.{w₂, v₂} D]
  (Φ : StrictlyUnitaryPseudofunctor (B × LocallyDiscrete C) D)

section

variable {E : Type*} [Bicategory E] (F : StrictlyUnitaryPseudofunctor E D) {x y z : E}
  {h h' : x ⟶ z}

/-- The 2-cells between images of composites are natural in the second 1-cell. -/
theorem map_whiskerLeft_comp {f : x ⟶ y} {g g' : y ⟶ z} {c : f ≫ g ⟶ h} {c' : f ≫ g' ⟶ h'}
    {β : g ⟶ g'} {γ : h ⟶ h'} (hc : f ◁ β ≫ c' = c ≫ γ) :
    F.map f ◁ F.map₂ β ≫ (F.mapComp f g').inv ≫ F.map₂ c' =
      ((F.mapComp f g).inv ≫ F.map₂ c) ≫ F.map₂ γ := by
  have h := congrArg F.map₂ hc
  rw [F.map₂_comp, F.map₂_comp, F.map₂_whisker_left] at h
  simp [← h]

/-- The 2-cells between images of composites are natural in the first 1-cell. -/
theorem map_whiskerRight_comp {f f' : x ⟶ y} {g : y ⟶ z} {c : f ≫ g ⟶ h} {c' : f' ≫ g ⟶ h'}
    {α : f ⟶ f'} {γ : h ⟶ h'} (hc : α ▷ g ≫ c' = c ≫ γ) :
    F.map₂ α ▷ F.map g ≫ (F.mapComp f' g).inv ≫ F.map₂ c' =
      ((F.mapComp f g).inv ≫ F.map₂ c) ≫ F.map₂ γ := by
  have h := congrArg F.map₂ hc
  rw [F.map₂_comp, F.map₂_comp, F.map₂_whisker_right] at h
  simp [← h]

end

section

variable {x y z t : B} {p q r s : C} {f : x ⟶ y} {g : y ⟶ z} {h : z ⟶ t} {fg : x ⟶ z} {gh : y ⟶ t}
  {fgh : x ⟶ t} {u : p ⟶ q} {v : q ⟶ r} {w : r ⟶ s} {uv : p ⟶ r} {vw : q ⟶ s} {uvw : p ⟶ s}

/-- The 2-cells between values of composites are associative. -/
theorem valueComp_assoc {c₁ : f ≫ g ≅ fg} {c₂ : fg ≫ h ≅ fgh} {c₃ : g ≫ h ≅ gh} {c₄ : f ≫ gh ≅ fgh}
    (hc : c₁.hom ▷ h ≫ c₂.hom = (α_ f g h).hom ≫ f ◁ c₃.hom ≫ c₄.hom) (h₁ : u ≫ v = uv)
    (h₂ : uv ≫ w = uvw) (h₃ : v ≫ w = vw) (h₄ : u ≫ vw = uvw) :
    (valueComp Φ c₁ h₁).hom ▷ (valueMap Φ z t w).obj h ≫ (valueComp Φ c₂ h₂).hom =
      (α_ _ _ _).hom ≫ (valueMap Φ x y u).obj f ◁ (valueComp Φ c₃ h₃).hom ≫
        (valueComp Φ c₄ h₄).hom :=
  map_tetrahedron Φ (Prod.ext hc (Subsingleton.elim _ _))

/-- The 2-cells between values of composites are natural in the second 1-cell. -/
theorem valueComp_whiskerLeft {g' : y ⟶ z} {fg' : x ⟶ z} {c : f ≫ g ≅ fg} {c' : f ≫ g' ≅ fg'}
    {β : g ⟶ g'} {γ : fg ⟶ fg'} (hc : f ◁ β ≫ c'.hom = c.hom ≫ γ) (e : u ≫ v = uv) :
    (valueMap Φ x y u).obj f ◁ (valueMap Φ y z v).map β ≫ (valueComp Φ c' e).hom =
      (valueComp Φ c e).hom ≫ (valueMap Φ x z uv).map γ :=
  map_whiskerLeft_comp Φ (Prod.ext hc (Subsingleton.elim _ _))

/-- The 2-cells between values of composites are natural in the first 1-cell. -/
theorem valueComp_whiskerRight {f' : x ⟶ y} {fg' : x ⟶ z} {c : f ≫ g ≅ fg} {c' : f' ≫ g ≅ fg'}
    {α : f ⟶ f'} {γ : fg ⟶ fg'} (hc : α ▷ g ≫ c'.hom = c.hom ≫ γ) (e : u ≫ v = uv) :
    (valueMap Φ x y u).map α ▷ (valueMap Φ y z v).obj g ≫ (valueComp Φ c' e).hom =
      (valueComp Φ c e).hom ≫ (valueMap Φ x z uv).map γ :=
  map_whiskerRight_comp Φ (Prod.ext hc (Subsingleton.elim _ _))

end

/-- The image of a diagram under a composite. -/
theorem mapDiagram_mapDiagram {E E' : Type*} [Bicategory E] [Bicategory E']
    (F : StrictlyUnitaryPseudofunctor E E') (G : StrictlyUnitaryPseudofunctor E' D)
    (X : Diagram K E) : mapDiagram G (mapDiagram F X) = mapDiagram (F.comp G) X :=
  Diagram.ext_heq (fun _ => rfl) (fun _ => HEq.rfl) fun _ => heq_of_eq (Iso.ext
    ((congrArg (_ ≫ ·) (G.map₂_comp _ _)).trans (Category.assoc _ _ _).symm))

variable (P : K ⟶ nerve C)

/-- The diagram of the values at an object of the bicategory. -/
def valuesAt (x : B) : Diagrams K D where
  as := mapDiagram Φ (pairDiagram (Diagrams.const K x).as P)

/-- The 2-cell of a 1-cell of the bicategory and a morphism of the category. -/
def valueSquare {x y : B} (f : x ⟶ y) {p q : C} (u : p ⟶ q) :
    (valueMap Φ x x u).obj (𝟙 x) ≫ (valueMap Φ x y (𝟙 q)).obj f ≅
      (valueMap Φ x y (𝟙 p)).obj f ≫ (valueMap Φ y y u).obj (𝟙 y) :=
  valueComp Φ (λ_ f) (Category.comp_id u) ≪≫ (valueComp Φ (ρ_ f) (Category.id_comp u)).symm

/-- The 2-cells are natural in the 1-cell. -/
theorem valueSquare_naturality {x y : B} {f g : x ⟶ y} (η : f ⟶ g) {p q : C} (u : p ⟶ q) :
    (valueMap Φ x x u).obj (𝟙 x) ◁ (valueMap Φ x y (𝟙 q)).map η ≫ (valueSquare Φ g u).hom =
      (valueSquare Φ f u).hom ≫ (valueMap Φ x y (𝟙 p)).map η ▷ (valueMap Φ y y u).obj (𝟙 y) := by
  have h₁ := valueComp_whiskerLeft Φ (leftUnitor_naturality η) (Category.comp_id u)
  have h₂ := valueComp_whiskerRight Φ (rightUnitor_naturality η) (Category.id_comp u)
  rw [valueSquare, valueSquare, Iso.trans_hom, Iso.trans_hom, reassoc_of% h₁, Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, h₂, Iso.inv_hom_id_assoc]

/-- The transformation of diagrams of values of a 1-cell, as a functor. -/
def valueTrans (x y : B) : (x ⟶ y) ⥤ (valuesAt Φ P x ⟶ valuesAt Φ P y) where
  obj f := Diagrams.Trans.mk (fun s => (valueMap Φ x y (𝟙 (nerveEquiv (P.app _ s)))).obj f)
    (fun e => valueSquare Φ f (nerve.homEquiv (e.map P))) fun t => by
      have e := nerve.homEquiv_comp (t.map P)
      have h₁ : (λ_ (𝟙 x)).hom ▷ f ≫ (λ_ f).hom =
          (α_ (𝟙 x) (𝟙 x) f).hom ≫ 𝟙 x ◁ (λ_ f).hom ≫ (λ_ f).hom := by bicategory
      have h₂ : (λ_ f).hom ▷ 𝟙 y ≫ (ρ_ f).hom =
          (α_ (𝟙 x) f (𝟙 y)).hom ≫ 𝟙 x ◁ (ρ_ f).hom ≫ (λ_ f).hom := by simp
      have h₃ : (ρ_ f).hom ▷ 𝟙 y ≫ (ρ_ f).hom =
          (α_ f (𝟙 y) (𝟙 y)).hom ≫ f ◁ (λ_ (𝟙 y)).hom ≫ (ρ_ f).hom := by simp
      exact naturality_comp_of_faces (valueComp_assoc Φ h₁ e _ _ e)
        (valueComp_assoc Φ h₂ _ e _ e) (valueComp_assoc Φ h₃ _ e e _)
  map η := Diagrams.Modification.mk (fun s => (valueMap Φ x y (𝟙 _)).map η)
    fun e => valueSquare_naturality Φ η (nerve.homEquiv (e.map P))
  map_id f := Diagrams.modification_ext fun s => (valueMap Φ x y (𝟙 _)).map_id f
  map_comp η θ := Diagrams.modification_ext fun s => (valueMap Φ x y (𝟙 _)).map_comp η θ

end ComparisonTheorems.TCPresentation
