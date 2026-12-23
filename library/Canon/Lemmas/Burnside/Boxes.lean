/-
Collections of little boxes labelled by correspondences of the Burnside category.
-/
import Canon.Burnside.Bicategory
import Canon.Lemmas.BoxMap.Comp
import Canon.Lemmas.Burnside.CarrierFinite

/-!
# Little boxes and the Burnside category

The operations on collections of little boxes are restated here for the 1-morphisms and the
2-morphisms of the Burnside category: a collection labelled by `A` is relabelled along a
2-morphism `A ⟶ B`, collections labelled by `A` and by `B` compose to a collection labelled
by `A ≫ B`, and these operations are compatible with whiskering and with the associator.

## Main definitions

* `Burnside.relabel η e`: the collection `e` relabelled along the 2-morphism `η`.
* `Burnside.boxComp e₂ e₁`: the composite of two collections.
* `Burnside.unitBox k X`: the collection of full unit boxes for the identity correspondence.

## Main results

* `Burnside.induced_relabel`, `Burnside.induced_boxComp`, `Burnside.induced_unitBox`: the
  disjoint box maps of these collections.
* `Burnside.relabel_whiskerLeft`, `Burnside.relabel_whiskerRight`,
  `Burnside.relabel_associator_hom`: relabelling a composite.
-/

universe u

open CategoryTheory Bicategory BoxMap

namespace Burnside

variable {k : ℕ} {W X Y Z : FiniteSet.{u}}

/-- The collection of little boxes `e`, labelled by the correspondence `A`, relabelled along
a 2-morphism `η : A ⟶ B`: the box of `η a` is the box of `a`. -/
def relabel {A B : X ⟶ Y} (η : A ⟶ B) (e : Config k A.source) : Config k B.source :=
  e.reindex η.toEquiv.symm η.toEquiv.symm.injective B.source fun a b h => by
    have ha := η.source_comm (η.toEquiv.symm a)
    have hb := η.source_comm (η.toEquiv.symm b)
    rw [Equiv.apply_symm_apply] at ha hb
    rw [← ha, ← hb, h]

theorem relabel_lower {A B : X ⟶ Y} (η : A ⟶ B) (e : Config k A.source) (a : A.carrier) :
    (relabel η e).lower (η.toEquiv a) = e.lower a :=
  congrArg e.lower (η.toEquiv.symm_apply_apply a)

theorem relabel_upper {A B : X ⟶ Y} (η : A ⟶ B) (e : Config k A.source) (a : A.carrier) :
    (relabel η e).upper (η.toEquiv a) = e.upper a :=
  congrArg e.upper (η.toEquiv.symm_apply_apply a)

/-- Two collections of little boxes labelled by `B` are equal when their boxes at the labels
`η a` are equal, for a 2-morphism `η : A ⟶ B`. -/
theorem config_ext_of_hom {A B : X ⟶ Y} (η : A ⟶ B) {e e' : Config k B.source}
    (hl : ∀ a, e.lower (η.toEquiv a) = e'.lower (η.toEquiv a))
    (hu : ∀ a, e.upper (η.toEquiv a) = e'.upper (η.toEquiv a)) : e = e' := by
  refine Config.ext' (funext fun b => ?_) (funext fun b => ?_)
  · obtain ⟨a, rfl⟩ := η.toEquiv.surjective b
    exact hl a
  · obtain ⟨a, rfl⟩ := η.toEquiv.surjective b
    exact hu a

@[simp]
theorem relabel_id {A : X ⟶ Y} (e : Config k A.source) : relabel (𝟙 A) e = e :=
  rfl

theorem relabel_comp {A B C : X ⟶ Y} (η : A ⟶ B) (θ : B ⟶ C) (e : Config k A.source) :
    relabel (η ≫ θ) e = relabel θ (relabel η e) :=
  rfl

theorem continuous_relabel {A B : X ⟶ Y} (η : A ⟶ B) :
    Continuous (relabel (k := k) η) := by
  unfold relabel
  exact Config.continuous_reindex _ _ _ _

/-- The disjoint box map does not change when the boxes are relabelled along a
2-morphism. -/
theorem induced_relabel {A B : X ⟶ Y} (η : A ⟶ B) (e : Config k A.source)
    (z : Wedge X.carrier k) :
    induced B.source B.target (relabel η e) z = induced A.source A.target e z := by
  have hs : ∀ b, B.source b = A.source (η.toEquiv.symm b) := fun b => by
    have h := η.source_comm (η.toEquiv.symm b)
    rw [Equiv.apply_symm_apply] at h
    exact h
  have ht : ∀ b, B.target b = A.target (η.toEquiv.symm b) := fun b => by
    have h := η.target_comm (η.toEquiv.symm b)
    rw [Equiv.apply_symm_apply] at h
    exact h
  exact induced_reindex A.source A.target e η.toEquiv.symm B.source B.target hs ht z

/-- The composite of a collection of little boxes labelled by `A : X ⟶ Y` and a collection
labelled by `B : Y ⟶ Z`, labelled by the composite `A ≫ B`: the box of `(b, a)` is the box of
`b`, shrunk into the box of `a`. -/
def boxComp {A : X ⟶ Y} {B : Y ⟶ Z} (e₂ : Config k B.source) (e₁ : Config k A.source) :
    Config k (A ≫ B).source :=
  Config.comp A.target e₂ e₁

theorem continuous_boxComp {A : X ⟶ Y} {B : Y ⟶ Z} :
    Continuous fun q : Config k B.source × Config k A.source => boxComp q.1 q.2 :=
  Config.continuous_comp A.target

/-- The disjoint box map of a composite collection of little boxes is the composite of the
disjoint box maps. -/
theorem induced_boxComp {A : X ⟶ Y} {B : Y ⟶ Z} (e₂ : Config k B.source)
    (e₁ : Config k A.source) (z : Wedge X.carrier k) :
    induced (A ≫ B).source (A ≫ B).target (boxComp e₂ e₁) z =
      induced B.source B.target e₂ (induced A.source A.target e₁ z) :=
  induced_comp A.source A.target B.source B.target e₂ e₁ z

/-- Relabelling the second collection of a composite along `θ` relabels the composite along
the whiskered 2-morphism `A ◁ θ`. -/
theorem relabel_whiskerLeft (A : X ⟶ Y) {B B' : Y ⟶ Z} (θ : B ⟶ B') (e₂ : Config k B.source)
    (e₁ : Config k A.source) :
    relabel (A ◁ θ) (boxComp e₂ e₁) = boxComp (relabel θ e₂) e₁ := by
  refine config_ext_of_hom (A ◁ θ) (fun p => ?_) (fun p => ?_)
  · rw [relabel_lower]
    funext j
    change _ = e₁.lower p.1.2 j + (e₁.upper p.1.2 j - e₁.lower p.1.2 j) *
      (relabel θ e₂).lower (θ.toEquiv p.1.1) j
    rw [relabel_lower]
    rfl
  · rw [relabel_upper]
    funext j
    change _ = e₁.lower p.1.2 j + (e₁.upper p.1.2 j - e₁.lower p.1.2 j) *
      (relabel θ e₂).upper (θ.toEquiv p.1.1) j
    rw [relabel_upper]
    rfl

/-- Relabelling the first collection of a composite along `η` relabels the composite along
the whiskered 2-morphism `η ▷ B`. -/
theorem relabel_whiskerRight {A A' : X ⟶ Y} (η : A ⟶ A') (B : Y ⟶ Z) (e₂ : Config k B.source)
    (e₁ : Config k A.source) :
    relabel (η ▷ B) (boxComp e₂ e₁) = boxComp e₂ (relabel η e₁) := by
  refine config_ext_of_hom (η ▷ B) (fun p => ?_) (fun p => ?_)
  · rw [relabel_lower]
    funext j
    change _ = (relabel η e₁).lower (η.toEquiv p.1.2) j +
      ((relabel η e₁).upper (η.toEquiv p.1.2) j - (relabel η e₁).lower (η.toEquiv p.1.2) j) *
        e₂.lower p.1.1 j
    rw [relabel_lower, relabel_upper]
    rfl
  · rw [relabel_upper]
    funext j
    change _ = (relabel η e₁).lower (η.toEquiv p.1.2) j +
      ((relabel η e₁).upper (η.toEquiv p.1.2) j - (relabel η e₁).lower (η.toEquiv p.1.2) j) *
        e₂.upper p.1.1 j
    rw [relabel_lower, relabel_upper]
    rfl

/-- The composition of collections of little boxes is associative, up to relabelling along
the associator. -/
theorem relabel_associator_hom {A : W ⟶ X} {B : X ⟶ Y} {C : Y ⟶ Z} (e₃ : Config k C.source)
    (e₂ : Config k B.source) (e₁ : Config k A.source) :
    relabel (α_ A B C).hom (boxComp e₃ (boxComp e₂ e₁)) = boxComp (boxComp e₃ e₂) e₁ := by
  refine config_ext_of_hom (α_ A B C).hom (fun p => ?_) (fun p => ?_)
  · rw [relabel_lower]
    funext j
    change e₁.lower p.1.2.1.2 j + (e₁.upper p.1.2.1.2 j - e₁.lower p.1.2.1.2 j) *
        e₂.lower p.1.2.1.1 j +
      (e₁.lower p.1.2.1.2 j + (e₁.upper p.1.2.1.2 j - e₁.lower p.1.2.1.2 j) *
        e₂.upper p.1.2.1.1 j -
        (e₁.lower p.1.2.1.2 j + (e₁.upper p.1.2.1.2 j - e₁.lower p.1.2.1.2 j) *
          e₂.lower p.1.2.1.1 j)) * e₃.lower p.1.1 j =
      e₁.lower p.1.2.1.2 j + (e₁.upper p.1.2.1.2 j - e₁.lower p.1.2.1.2 j) *
        (e₂.lower p.1.2.1.1 j + (e₂.upper p.1.2.1.1 j - e₂.lower p.1.2.1.1 j) * e₃.lower p.1.1 j)
    ring
  · rw [relabel_upper]
    funext j
    change e₁.lower p.1.2.1.2 j + (e₁.upper p.1.2.1.2 j - e₁.lower p.1.2.1.2 j) *
        e₂.lower p.1.2.1.1 j +
      (e₁.lower p.1.2.1.2 j + (e₁.upper p.1.2.1.2 j - e₁.lower p.1.2.1.2 j) *
        e₂.upper p.1.2.1.1 j -
        (e₁.lower p.1.2.1.2 j + (e₁.upper p.1.2.1.2 j - e₁.lower p.1.2.1.2 j) *
          e₂.lower p.1.2.1.1 j)) * e₃.upper p.1.1 j =
      e₁.lower p.1.2.1.2 j + (e₁.upper p.1.2.1.2 j - e₁.lower p.1.2.1.2 j) *
        (e₂.lower p.1.2.1.1 j + (e₂.upper p.1.2.1.1 j - e₂.lower p.1.2.1.1 j) * e₃.upper p.1.1 j)
    ring

/-- The collection of full unit boxes, labelled by the identity correspondence of `X`. -/
def unitBox (k : ℕ) (X : FiniteSet.{u}) : Config k (𝟙 X : X ⟶ X).source :=
  Config.unit k _ fun _ _ h => h

/-- The disjoint box map of the collection of full unit boxes is the identity. -/
theorem induced_unitBox (X : FiniteSet.{u}) (z : Wedge X.carrier k) :
    induced (𝟙 X : X ⟶ X).source (𝟙 X : X ⟶ X).target (unitBox k X) z = z := by
  induction z using Wedge.ind with
  | hbase => rfl
  | hmk x p => exact induced_unit (𝟙 X : X ⟶ X).source (fun _ _ h => h) (𝟙 X : X ⟶ X).target x p

end Burnside
