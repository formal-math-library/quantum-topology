import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Squares between endomorphisms

A square over a 1-morphism `u : a ⟶ b` from an endomorphism `f` of `a` to an endomorphism `g` of
`b` is a 2-morphism `f ≫ u ⟶ u ≫ g`.  Squares over the same 1-morphism are composed by pasting
along the endomorphisms, squares over composable 1-morphisms along those; a pseudofunctor takes
squares to squares.

## Main definitions and results

* `CategoryTheory.Bicategory.EndSquare.vcomp`, `EndSquare.hcomp`: the two pastings.
* `CategoryTheory.Bicategory.EndSquare.hcomp_vcomp`: they commute.
* `CategoryTheory.Bicategory.EndSquare.image`: the value of a pseudofunctor, with its behaviour
  under both pastings.
* `CategoryTheory.Bicategory.EndSquare.trans_square`: a transformation carries the values of a
  square under its source to those under its target.
-/

universe w₁ v₁ u₁ w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory.EndSquare

variable {B : Type u} [Bicategory.{w, v} B] {a b c d : B}

/-- The pasting of two squares over the same 1-morphism. -/
def vcomp {u : a ⟶ b} {f g : a ⟶ a} {f' g' : b ⟶ b} (σ : f ≫ u ⟶ u ≫ f')
    (τ : g ≫ u ⟶ u ≫ g') : (f ≫ g) ≫ u ⟶ u ≫ f' ≫ g' :=
  (α_ _ _ _).hom ≫ f ◁ τ ≫ (α_ _ _ _).inv ≫ σ ▷ g' ≫ (α_ _ _ _).hom

/-- The pasting of two squares over composable 1-morphisms. -/
def hcomp {u : a ⟶ b} {v : b ⟶ c} {f : a ⟶ a} {g : b ⟶ b} {h : c ⟶ c} (σ : f ≫ u ⟶ u ≫ g)
    (ρ : g ≫ v ⟶ v ≫ h) : f ≫ u ≫ v ⟶ (u ≫ v) ≫ h :=
  (α_ _ _ _).inv ≫ σ ▷ v ≫ (α_ _ _ _).hom ≫ u ◁ ρ ≫ (α_ _ _ _).inv

/-- The two pastings commute. -/
theorem hcomp_vcomp {u : a ⟶ b} {v : b ⟶ c} {f g : a ⟶ a} {f' g' : b ⟶ b} {f'' g'' : c ⟶ c}
    (σ : f ≫ u ⟶ u ≫ f') (τ : g ≫ u ⟶ u ≫ g') (σ' : f' ≫ v ⟶ v ≫ f'')
    (τ' : g' ≫ v ⟶ v ≫ g'') :
    hcomp (vcomp σ τ) (vcomp σ' τ') = vcomp (hcomp σ σ') (hcomp τ τ') := by
  simp only [hcomp, vcomp]
  calc _ = 𝟙 _ ⊗≫ f ◁ τ ▷ v ⊗≫ (σ ▷ (g' ≫ v) ≫ (u ≫ f') ◁ τ') ⊗≫ u ◁ σ' ▷ g'' ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ f ◁ τ ▷ v ⊗≫ ((f ≫ u) ◁ τ' ≫ σ ▷ (v ≫ g'')) ⊗≫ u ◁ σ' ▷ g'' ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by bicategory

/-- Pasting is associative. -/
theorem hcomp_assoc {u : a ⟶ b} {v : b ⟶ c} {r : c ⟶ d} {f : a ⟶ a} {g : b ⟶ b} {h : c ⟶ c}
    {l : d ⟶ d} (σ : f ≫ u ⟶ u ≫ g) (ρ : g ≫ v ⟶ v ≫ h) (π : h ≫ r ⟶ r ≫ l) :
    f ◁ (α_ u v r).hom ≫ hcomp σ (hcomp ρ π) = hcomp (hcomp σ ρ) π ≫ (α_ u v r).hom ▷ l := by
  simp only [hcomp]
  bicategory

/-- A 2-morphism of the source before a pasting. -/
theorem whiskerRight_hcomp {u : a ⟶ b} {v : b ⟶ c} {f f₁ : a ⟶ a} {g : b ⟶ b} {h : c ⟶ c}
    (p : f₁ ⟶ f) (σ : f ≫ u ⟶ u ≫ g) (ρ : g ≫ v ⟶ v ≫ h) :
    hcomp (p ▷ u ≫ σ) ρ = p ▷ (u ≫ v) ≫ hcomp σ ρ := by
  simp only [hcomp]
  bicategory

/-- A 2-morphism of the target after a pasting. -/
theorem hcomp_whiskerLeft {u : a ⟶ b} {v : b ⟶ c} {f : a ⟶ a} {g : b ⟶ b} {h h₁ : c ⟶ c}
    (σ : f ≫ u ⟶ u ≫ g) (ρ : g ≫ v ⟶ v ≫ h) (q : h ⟶ h₁) :
    hcomp σ (ρ ≫ v ◁ q) = hcomp σ ρ ≫ (u ≫ v) ◁ q := by
  simp only [hcomp]
  bicategory

/-- A 2-morphism in the middle of a pasting moves from one factor to the other. -/
theorem hcomp_middle {u : a ⟶ b} {v : b ⟶ c} {f : a ⟶ a} {g g₁ : b ⟶ b} {h : c ⟶ c}
    (σ : f ≫ u ⟶ u ≫ g) (p : g ⟶ g₁) (ρ : g₁ ≫ v ⟶ v ≫ h) :
    hcomp (σ ≫ u ◁ p) ρ = hcomp σ (p ▷ v ≫ ρ) := by
  simp only [hcomp]
  bicategory

/-- Squares compatible with a change of the first 1-morphism stay so when pasted. -/
theorem reindex_hcomp_right {u u₁ : a ⟶ b} {v : b ⟶ c} {f : a ⟶ a} {g : b ⟶ b} {h : c ⟶ c}
    {ε : u ⟶ u₁} {σ : f ≫ u ⟶ u ≫ g} {σ₁ : f ≫ u₁ ⟶ u₁ ≫ g}
    (h₁ : f ◁ ε ≫ σ₁ = σ ≫ ε ▷ g) (ρ : g ≫ v ⟶ v ≫ h) :
    f ◁ (ε ▷ v) ≫ hcomp σ₁ ρ = hcomp σ ρ ≫ (ε ▷ v) ▷ h := by
  simp only [hcomp]
  calc _ = 𝟙 _ ⊗≫ (f ◁ ε ≫ σ₁) ▷ v ⊗≫ u₁ ◁ ρ ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ σ ▷ v ⊗≫ (ε ▷ (g ≫ v) ≫ u₁ ◁ ρ) ⊗≫ 𝟙 _ := by rw [h₁]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- Squares compatible with a change of the second 1-morphism stay so when pasted. -/
theorem reindex_hcomp_left {u : a ⟶ b} {v v₁ : b ⟶ c} {f : a ⟶ a} {g : b ⟶ b} {h : c ⟶ c}
    {ε : v ⟶ v₁} {ρ : g ≫ v ⟶ v ≫ h} {ρ₁ : g ≫ v₁ ⟶ v₁ ≫ h} (σ : f ≫ u ⟶ u ≫ g)
    (h₁ : g ◁ ε ≫ ρ₁ = ρ ≫ ε ▷ h) :
    f ◁ (u ◁ ε) ≫ hcomp σ ρ₁ = hcomp σ ρ ≫ (u ◁ ε) ▷ h := by
  simp only [hcomp]
  calc _ = 𝟙 _ ⊗≫ ((f ≫ u) ◁ ε ≫ σ ▷ v₁) ⊗≫ u ◁ ρ₁ ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ σ ▷ v ⊗≫ u ◁ (g ◁ ε ≫ ρ₁) ⊗≫ 𝟙 _ := by rw [whisker_exchange]; bicategory
    _ = _ := by rw [h₁]; bicategory

/-- Squares compatible with a change of the 1-morphism stay so when pasted along it. -/
theorem reindex_vcomp {u u₁ : a ⟶ b} {f g : a ⟶ a} {f' g' : b ⟶ b} {ε : u ⟶ u₁}
    {σ : f ≫ u ⟶ u ≫ f'} {σ₁ : f ≫ u₁ ⟶ u₁ ≫ f'} (hσ : f ◁ ε ≫ σ₁ = σ ≫ ε ▷ f')
    {τ : g ≫ u ⟶ u ≫ g'} {τ₁ : g ≫ u₁ ⟶ u₁ ≫ g'} (hτ : g ◁ ε ≫ τ₁ = τ ≫ ε ▷ g') :
    (f ≫ g) ◁ ε ≫ vcomp σ₁ τ₁ = vcomp σ τ ≫ ε ▷ (f' ≫ g') := by
  simp only [vcomp]
  calc _ = 𝟙 _ ⊗≫ f ◁ (g ◁ ε ≫ τ₁) ⊗≫ σ₁ ▷ g' ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ f ◁ τ ⊗≫ (f ◁ ε ≫ σ₁) ▷ g' ⊗≫ 𝟙 _ := by rw [hτ]; bicategory
    _ = _ := by rw [hσ]; bicategory

/-- Changes of the 1-morphism under a square compose. -/
theorem reindex_trans {u u₁ u₂ : a ⟶ b} {f : a ⟶ a} {g : b ⟶ b} {ε : u ⟶ u₁} {ε' : u₁ ⟶ u₂}
    {σ : f ≫ u ⟶ u ≫ g} {σ₁ : f ≫ u₁ ⟶ u₁ ≫ g} {σ₂ : f ≫ u₂ ⟶ u₂ ≫ g}
    (h : f ◁ ε ≫ σ₁ = σ ≫ ε ▷ g) (h' : f ◁ ε' ≫ σ₂ = σ₁ ≫ ε' ▷ g) :
    f ◁ (ε ≫ ε') ≫ σ₂ = σ ≫ (ε ≫ ε') ▷ g := by
  rw [Bicategory.whiskerLeft_comp, Category.assoc, h', reassoc_of% h, Bicategory.comp_whiskerRight]

/-- An invertible change of the 1-morphism under a square can be undone. -/
theorem reindex_symm {u u₁ : a ⟶ b} {f : a ⟶ a} {g : b ⟶ b} {ε : u ≅ u₁}
    {σ : f ≫ u ⟶ u ≫ g} {σ₁ : f ≫ u₁ ⟶ u₁ ≫ g} (h : f ◁ ε.hom ≫ σ₁ = σ ≫ ε.hom ▷ g) :
    f ◁ ε.inv ≫ σ = σ₁ ≫ ε.inv ▷ g := by
  rw [← cancel_epi (f ◁ ε.hom), reassoc_of% h]
  simp

section Image

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] (F : B ⥤ᵖ C)

/-- The inverse associator under a pseudofunctor, between the composition constraints. -/
@[reassoc]
theorem mapComp_inv_map₂_associator_inv {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (F.mapComp f (g ≫ h)).inv ≫ F.map₂ (α_ f g h).inv ≫ (F.mapComp (f ≫ g) h).hom =
      F.map f ◁ (F.mapComp g h).hom ≫ (α_ _ _ _).inv ≫ (F.mapComp f g).inv ▷ F.map h := by
  rw [Iso.inv_comp_eq, F.mapComp_assoc_right_hom_assoc]
  simp

/-- The value of a pseudofunctor at a square. -/
def image {u : a ⟶ b} {f : a ⟶ a} {g : b ⟶ b} (σ : f ≫ u ⟶ u ≫ g) :
    F.map f ≫ F.map u ⟶ F.map u ≫ F.map g :=
  (F.mapComp f u).inv ≫ F.map₂ σ ≫ (F.mapComp u g).hom

/-- The value at a square with a 2-morphism of its source before it. -/
theorem image_whiskerRight {u : a ⟶ b} {f f₁ : a ⟶ a} {g : b ⟶ b} (p : f₁ ⟶ f)
    (σ : f ≫ u ⟶ u ≫ g) : image F (p ▷ u ≫ σ) = F.map₂ p ▷ F.map u ≫ image F σ := by
  simp [image, F.map₂_whisker_right]

/-- The value at a square with a 2-morphism of its target after it. -/
theorem image_whiskerLeft {u : a ⟶ b} {f : a ⟶ a} {g g₁ : b ⟶ b} (σ : f ≫ u ⟶ u ≫ g)
    (q : g ⟶ g₁) : image F (σ ≫ u ◁ q) = image F σ ≫ F.map u ◁ F.map₂ q := by
  simp [image, F.map₂_whisker_left]

/-- The value at a square on a changed 1-morphism. -/
theorem reindex_image {u u₁ : a ⟶ b} {f : a ⟶ a} {g : b ⟶ b} {ε : u ⟶ u₁}
    {σ : f ≫ u ⟶ u ≫ g} {σ₁ : f ≫ u₁ ⟶ u₁ ≫ g} (h : f ◁ ε ≫ σ₁ = σ ≫ ε ▷ g) :
    F.map f ◁ F.map₂ ε ≫ image F σ₁ = image F σ ≫ F.map₂ ε ▷ F.map g := by
  have h' : F.map₂ (f ◁ ε) ≫ F.map₂ σ₁ = F.map₂ σ ≫ F.map₂ (ε ▷ g) := by
    rw [← F.map₂_comp, ← F.map₂_comp, h]
  rw [F.map₂_whisker_left, F.map₂_whisker_right] at h'
  simp only [image, ← cancel_epi (F.mapComp f u).hom, ← cancel_mono (F.mapComp u₁ g).inv]
  simpa using h'

/-- The value at a pasting along endomorphisms. -/
theorem image_vcomp {u : a ⟶ b} {f g : a ⟶ a} {f' g' : b ⟶ b} (σ : f ≫ u ⟶ u ≫ f')
    (τ : g ≫ u ⟶ u ≫ g') :
    image F (vcomp σ τ) ≫ F.map u ◁ (F.mapComp f' g').hom =
      (F.mapComp f g).hom ▷ F.map u ≫ vcomp (image F σ) (image F τ) := by
  simp only [image, vcomp, F.map₂_comp, F.map₂_whisker_left, F.map₂_whisker_right,
    F.map₂_associator, Category.assoc, Iso.inv_hom_id_assoc,
    Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight]
  simp [mapComp_inv_map₂_associator_inv_assoc]

/-- The value at a pasting along 1-morphisms. -/
theorem image_hcomp {u : a ⟶ b} {v : b ⟶ c} {f : a ⟶ a} {g : b ⟶ b} {h : c ⟶ c}
    (σ : f ≫ u ⟶ u ≫ g) (ρ : g ≫ v ⟶ v ≫ h) :
    image F (hcomp σ ρ) ≫ (F.mapComp u v).hom ▷ F.map h =
      F.map f ◁ (F.mapComp u v).hom ≫ hcomp (image F σ) (image F ρ) := by
  simp [image, hcomp, mapComp_inv_map₂_associator_inv_assoc]

/-- The value of the identity pseudofunctor. -/
theorem image_id {u : a ⟶ b} {f : a ⟶ a} {g : b ⟶ b} (σ : f ≫ u ⟶ u ≫ g) :
    image (Pseudofunctor.id B) σ = σ :=
  (Category.id_comp _).trans (Category.comp_id _)

/-- The value of a composite. -/
theorem image_comp {D : Type*} [Bicategory D] (G : C ⥤ᵖ D) {u : a ⟶ b} {f : a ⟶ a} {g : b ⟶ b}
    (σ : f ≫ u ⟶ u ≫ g) : image (F.comp G) σ = image G (image F σ) := by
  change ((G.mapComp _ _).inv ≫ G.map₂ (F.mapComp f u).inv) ≫ G.map₂ (F.map₂ σ) ≫
    G.map₂ (F.mapComp u g).hom ≫ (G.mapComp _ _).hom = _
  simp [image]

/-- A change of 1-morphism from `x` to a composite `u ≫ v`, carried along a pseudofunctor. -/
theorem reindex_image_hcomp {x : a ⟶ c} {u : a ⟶ b} {v : b ⟶ c} {f : a ⟶ a} {g : b ⟶ b}
    {h : c ⟶ c} {p : x ⟶ u ≫ v} {σ : f ≫ x ⟶ x ≫ h} {A : f ≫ u ⟶ u ≫ g} {A' : g ≫ v ⟶ v ≫ h}
    (hp : f ◁ p ≫ hcomp A A' = σ ≫ p ▷ h) :
    F.map f ◁ (F.map₂ p ≫ (F.mapComp u v).hom) ≫ hcomp (image F A) (image F A') =
      image F σ ≫ (F.map₂ p ≫ (F.mapComp u v).hom) ▷ F.map h :=
  reindex_trans (reindex_image F hp) (image_hcomp F A A').symm

end Image

section Trans

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {P Q : B ⥤ᵖ C} (t : P ⟶ Q)

/-- A transformation carries the value of a square under its source to that under its target. -/
theorem trans_square {u : a ⟶ b} {f : a ⟶ a} {g : b ⟶ b} (σ : f ≫ u ⟶ u ≫ g) :
    P.map f ◁ (t.naturality u).hom ≫ hcomp (t.naturality f).hom (image Q σ) =
      hcomp (image P σ) (t.naturality g).hom ≫ (t.naturality u).hom ▷ Q.map g := by
  have key : (P.mapComp f u).hom ▷ t.app b ≫ ((α_ _ _ _).hom ≫
        P.map f ◁ (t.naturality u).hom ≫ (α_ _ _ _).inv ≫
          (t.naturality f).hom ▷ Q.map u ≫ (α_ _ _ _).hom) ≫
            t.app a ◁ ((Q.mapComp f u).inv ≫ Q.map₂ σ) =
      P.map₂ σ ▷ t.app b ≫ (P.mapComp u g).hom ▷ t.app b ≫ ((α_ _ _ _).hom ≫
        P.map u ◁ (t.naturality g).hom ≫ (α_ _ _ _).inv ≫
          (t.naturality u).hom ▷ Q.map g ≫ (α_ _ _ _).hom) ≫
            t.app a ◁ (Q.mapComp u g).inv := by
    simp only [Category.assoc]
    rw [← reassoc_of% (t.naturality_comp f u), ← reassoc_of% (t.naturality_comp u g)]
    simp
  rw [← cancel_epi ((P.mapComp f u).hom ▷ t.app b ≫ (α_ _ _ _).hom),
    ← cancel_mono ((α_ _ _ _).hom ≫ t.app a ◁ (Q.mapComp u g).inv)]
  simp only [hcomp, image, Bicategory.comp_whiskerRight, Category.assoc] at key ⊢
  simp only [Bicategory.whiskerLeft_comp, Iso.inv_hom_id_assoc, Category.assoc,
    whiskerLeft_hom_inv, Category.comp_id, Iso.hom_inv_id_assoc,
    hom_inv_whiskerRight_assoc] at key ⊢
  exact key

end Trans

end CategoryTheory.Bicategory.EndSquare
