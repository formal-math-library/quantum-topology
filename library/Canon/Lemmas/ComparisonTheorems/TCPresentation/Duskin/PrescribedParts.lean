/-
Transformations of diagrams with prescribed restrictions.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.Currying
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.Relative

/-!
# Transformations of diagrams with prescribed restrictions

The 1-cells of a transformation of diagrams in a bicategory can be replaced by isomorphic ones.  So
a transformation whose restrictions to parts of the shape are isomorphic to given ones is isomorphic
to a transformation with these restrictions, if the isomorphisms agree where the parts overlap.

* `ComparisonTheorems.TCPresentation.Diagrams.changeCells`: the transformation with other 1-cells.
* `ComparisonTheorems.TCPresentation.Diagrams.exists_restrictMap_eq_of_agree`: prescribed restrictions.
* `ComparisonTheorems.TCPresentation.Diagrams.exists_restrictMap_eq`: the case of disjoint parts.
-/

universe u v w w'

open CategoryTheory Simplicial SSet Bicategory Published2.DuskinNerve

namespace ComparisonTheorems.TCPresentation.Diagrams

variable {K : SSet.{u}} {B : Type v} [Bicategory.{w, w'} B] {X Y : Diagrams K B}

/-- The transformation with other 1-cells, which are isomorphic to the given ones. -/
def changeCells (σ : X ⟶ Y) {m : ∀ x, X.as.obj x ⟶ Y.as.obj x} (γ : ∀ x, σ.app x ≅ m x) : X ⟶ Y :=
  Trans.mk m (fun {x y} e => whiskerLeftIso (X.as.map e) (γ y).symm ≪≫ σ.naturality e ≪≫
    whiskerRightIso (γ x) (Y.as.map e)) fun {x y z e f g} t => by
      have h := σ.naturality_comp t
      simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
      calc
        _ = ((X.as.comp t).hom ▷ m z ≫ X.as.map g ◁ (γ z).inv) ≫ (σ.naturality g).hom ≫
              (γ x).hom ▷ Y.as.map g := by
          simp
        _ = (X.as.map e ≫ X.as.map f) ◁ (γ z).inv ≫ ((X.as.comp t).hom ▷ σ.app z ≫
              (σ.naturality g).hom) ≫ (γ x).hom ▷ Y.as.map g := by
          rw [← whisker_exchange]
          simp
        _ = 𝟙 _ ⊗≫ X.as.map e ◁ (X.as.map f ◁ (γ z).inv ≫ (σ.naturality f).hom) ⊗≫
              (σ.naturality e).hom ▷ Y.as.map f ⊗≫ (σ.app x ◁ (Y.as.comp t).hom ≫
                (γ x).hom ▷ Y.as.map g) := by
          rw [h]
          bicategory
        _ = 𝟙 _ ⊗≫ X.as.map e ◁ (X.as.map f ◁ (γ z).inv ≫ (σ.naturality f).hom) ⊗≫
              X.as.map e ◁ ((γ y).hom ≫ (γ y).inv) ▷ Y.as.map f ⊗≫
              (σ.naturality e).hom ▷ Y.as.map f ⊗≫ ((γ x).hom ▷ (Y.as.map e ≫ Y.as.map f) ≫
                m x ◁ (Y.as.comp t).hom) := by
          rw [whisker_exchange, Iso.hom_inv_id]
          bicategory
        _ = _ := by
          bicategory

/-- The transformation with other 1-cells is isomorphic to the given one. -/
def changeCellsIso (σ : X ⟶ Y) {m : ∀ x, X.as.obj x ⟶ Y.as.obj x} (γ : ∀ x, σ.app x ≅ m x) :
    σ ≅ changeCells σ γ :=
  isoMk γ fun {x y} e => by
    have h : X.as.map e ◁ (γ y).hom ≫ X.as.map e ◁ (γ y).inv ≫ (σ.naturality e).hom ≫
        (γ x).hom ▷ Y.as.map e = (σ.naturality e).hom ≫ (γ x).hom ▷ Y.as.map e := by
      simp
    exact h

/-- **Prescribed restrictions.** A transformation whose restrictions to some parts of the shape are
isomorphic to given ones, by isomorphisms that agree where the parts overlap, is isomorphic to one
with these restrictions. -/
theorem exists_restrictMap_eq_of_agree {I : Type*} {A : I → SSet.{u}} (g : ∀ i, A i ⟶ K)
    (σ : X ⟶ Y) (τ : ∀ i, restrictObj (g i) X ⟶ restrictObj (g i) Y)
    (α : ∀ i, restrictMap (g i) σ ≅ τ i)
    (h : ∀ i j (x : (A i) _⦋0⦌) (y : (A j) _⦋0⦌), (g i).app _ x = (g j).app _ y →
      (τ i).app x ≍ (τ j).app y ∧ isoApp (α i) x ≍ isoApp (α j) y) :
    ∃ (σ' : X ⟶ Y) (_ : σ ≅ σ'), ∀ i, restrictMap (g i) σ' = τ i := by
  have key : ∀ x, ∃ c : (m : X.as.obj x ⟶ Y.as.obj x) × (σ.app x ≅ m),
      ∀ i (y : (A i) _⦋0⦌), (g i).app _ y = x → c.1 ≍ (τ i).app y ∧ c.2 ≍ isoApp (α i) y := by
    intro x
    by_cases hx : ∃ i, ∃ y : (A i) _⦋0⦌, (g i).app _ y = x
    · obtain ⟨i, y, rfl⟩ := hx
      exact ⟨⟨(τ i).app y, isoApp (α i) y⟩, fun j z hz => h i j y z hz.symm⟩
    · exact ⟨⟨_, Iso.refl _⟩, fun i y hy => absurd ⟨i, y, hy⟩ hx⟩
  choose c hc using key
  have hc' (i) (y : (A i) _⦋0⦌) : c ((g i).app _ y) = ⟨(τ i).app y, isoApp (α i) y⟩ :=
    Sigma.ext (eq_of_heq (hc _ i y rfl).1) (hc _ i y rfl).2
  refine ⟨changeCells σ fun x => (c x).2, changeCellsIso σ _, fun i => eq_of_heq (trans_heq rfl rfl
    (fun x => heq_of_eq (congrArg Sigma.fst (hc' i x))) fun {x y} e => ?_)⟩
  have key {c : (m : X.as.obj _ ⟶ Y.as.obj _) × (σ.app ((g i).app _ x) ≅ m)}
      {d : (m : X.as.obj _ ⟶ Y.as.obj _) × (σ.app ((g i).app _ y) ≅ m)}
      (hc : c = ⟨(τ i).app x, isoApp (α i) x⟩) (hd : d = ⟨(τ i).app y, isoApp (α i) y⟩) :
      whiskerLeftIso (X.as.map (e.map (g i))) d.2.symm ≪≫ σ.naturality (e.map (g i)) ≪≫
        whiskerRightIso c.2 (Y.as.map (e.map (g i))) ≍ (τ i).naturality e := by
    subst hc hd
    exact heq_of_eq (Iso.ext ((Iso.inv_comp_eq (whiskerLeftIso _ (isoApp (α i) y))).2
      ((α i).hom.naturality e).symm))
  exact key (hc' i x) (hc' i y)

/-- A transformation whose restrictions to disjoint parts of the shape are isomorphic to given
transformations is isomorphic to one with these restrictions. -/
theorem exists_restrictMap_eq {I : Type*} {A : I → SSet.{u}} (g : ∀ i, A i ⟶ K)
    (hg : Function.Injective fun p : Σ i, (A i) _⦋0⦌ => (g p.1).app _ p.2) (σ : X ⟶ Y)
    (τ : ∀ i, restrictObj (g i) X ⟶ restrictObj (g i) Y) (α : ∀ i, restrictMap (g i) σ ≅ τ i) :
    ∃ (σ' : X ⟶ Y) (_ : σ ≅ σ'), ∀ i, restrictMap (g i) σ' = τ i :=
  exists_restrictMap_eq_of_agree g σ τ α fun i j x y hxy => by
    obtain ⟨rfl, h⟩ := Sigma.mk.inj (hg (a₁ := ⟨i, x⟩) (a₂ := ⟨j, y⟩) hxy)
    obtain rfl := eq_of_heq h
    exact ⟨HEq.rfl, HEq.rfl⟩

end ComparisonTheorems.TCPresentation.Diagrams
