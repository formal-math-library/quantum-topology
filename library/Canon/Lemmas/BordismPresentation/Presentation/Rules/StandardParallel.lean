/-
Handles along two circles which together separate.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Rules.StandardExchange
import Canon.Lemmas.BordismPresentation.Presentation.Rules.StandardLower
import Canon.Lemmas.BordismPresentation.Presentation.Rules.StandardStabiliser

/-!
# Parallel handles

A join followed by a handle at the neck changed inside, and such a handle followed by a split,
depend only on that change next to the neck, where the two tubes of the torus agree; a handle
inserted and removed there is a split and a join when on the handle alone it is a tube cut open.

## Main definitions

* `BordismPresentation.StandardHandle.middleHom`: automorphisms of a torus inside a component.

## Main results

* `BordismPresentation.StandardHandle.join_genusAt_middle`, `middle_lowerAt_split`: a handle
  changed inside next to a join or a split.
* `BordismPresentation.StandardHandle.mu_epsilonDagger_leftTube`, `leftTube_epsilon_muDagger`:
  next to a neck the tubes agree.
* `BordismPresentation.StandardHandle.genusAt_lowerAt`: one handle of each index.
-/

universe w v u₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.StandardHandle

open Planar MappingClass

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- An automorphism of the torus after the first `a` tori and before the last `b`. -/
def middleHom (a b : ℕ) : Aut (torus D) →* Aut (surface D (b + 1 + a)) :=
  (surfaceHom D (b + 1 + a)).comp ((backHom D a (b + 1)).comp (torusAt D (b + 1) 1))

/-- It is the automorphism of the torus `a + 1`. -/
theorem middleHom_apply (a b : ℕ) (x : Aut (torus D)) :
    middleHom D a b x = surfaceHom D (b + 1 + a) (torusAt D (b + 1 + a) (a + 1) x) := by
  rw [middleHom]
  simp only [MonoidHom.coe_comp, Function.comp_apply]
  rw [backHom_torusAt D (b + 1) x (i := 0) a, show 0 + 1 + a = a + 1 by omega]

/-- A join, a handle inserted at the neck and changed inside. -/
theorem join_genusAt_middle (a b : ℕ) (x : Aut (torus D)) :
    join D a b ≫ genusAt D a b ≫ (middleHom D a b x).hom =
      𝟙 _ ⊗≫ (D.unit ≫ tower D a) ◁ (D.mu ≫ D.epsilonDagger ≫ x.hom) ▷
        (tower D b ≫ D.counit) ⊗≫
        (D.unit ◁ (towerAdd D a (b + 1)).hom ▷ D.counit :
          D.unit ≫ (tower D a ≫ torus D ≫ tower D b) ≫ D.counit ⟶ _) := by
  show join D a b ≫ genusAt D a b ≫ D.unit ◁ ((towerAdd D a (b + 1)).inv ≫
    tower D a ◁ (x.hom ▷ tower D b) ≫ (towerAdd D a (b + 1)).hom) ▷ D.counit = _
  dsimp only [genusAt, join, surfaceAdd, surface, tower]
  generalize x.hom = x'
  calc _ = 𝟙 _ ⊗≫ (D.unit ≫ tower D a) ◁ D.mu ▷ (tower D b ≫ D.counit) ⊗≫
        D.unit ◁ ((towerAdd D a b).hom ≫ (towerAdd D a b).inv) ▷ D.counit ⊗≫
        (D.unit ≫ tower D a) ◁ D.epsilonDagger ▷ (tower D b ≫ D.counit) ⊗≫
        D.unit ◁ ((towerAdd D a (b + 1)).hom ≫ (towerAdd D a (b + 1)).inv :
          tower D a ≫ torus D ≫ tower D b ⟶ tower D a ≫ torus D ≫ tower D b) ▷ D.counit ⊗≫
        (D.unit ≫ tower D a) ◁ x' ▷ (tower D b ≫ D.counit) ⊗≫
        (D.unit ◁ (towerAdd D a (b + 1)).hom ▷ D.counit :
          D.unit ≫ (tower D a ≫ torus D ≫ tower D b) ≫ D.counit ⟶ _) := by bicategory
    _ = _ := by
        erw [Iso.hom_inv_id, Iso.hom_inv_id]
        bicategory

/-- A handle changed inside, removed at the neck, and the component split there. -/
theorem middle_lowerAt_split (a b : ℕ) (x : Aut (torus D)) :
    (middleHom D a b x).hom ≫ lowerAt D a b ≫ split D a b =
      (D.unit ◁ (towerAdd D a (b + 1)).inv ▷ D.counit :
          _ ⟶ D.unit ≫ (tower D a ≫ torus D ≫ tower D b) ≫ D.counit) ⊗≫
        (D.unit ≫ tower D a) ◁ (x.hom ≫ D.epsilon ≫ D.muDagger) ▷
          (tower D b ≫ D.counit) ⊗≫ 𝟙 _ := by
  show D.unit ◁ ((towerAdd D a (b + 1)).inv ≫ tower D a ◁ (x.hom ▷ tower D b) ≫
    (towerAdd D a (b + 1)).hom) ▷ D.counit ≫ lowerAt D a b ≫ split D a b = _
  dsimp only [lowerAt, split, surfaceAdd, surface, tower]
  generalize x.hom = x'
  calc _ = (D.unit ◁ (towerAdd D a (b + 1)).inv ▷ D.counit :
          _ ⟶ D.unit ≫ (tower D a ≫ torus D ≫ tower D b) ≫ D.counit) ⊗≫
        (D.unit ≫ tower D a) ◁ x' ▷ (tower D b ≫ D.counit) ⊗≫
        D.unit ◁ ((towerAdd D a (b + 1)).hom ≫ (towerAdd D a (b + 1)).inv :
          tower D a ≫ torus D ≫ tower D b ⟶ tower D a ≫ torus D ≫ tower D b) ▷ D.counit ⊗≫
        (D.unit ≫ tower D a) ◁ D.epsilon ▷ (tower D b ≫ D.counit) ⊗≫
        D.unit ◁ ((towerAdd D a b).hom ≫ (towerAdd D a b).inv) ▷ D.counit ⊗≫
        (D.unit ≫ tower D a) ◁ D.muDagger ▷ (tower D b ≫ D.counit) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by
        erw [Iso.hom_inv_id, Iso.hom_inv_id]
        bicategory

/-- **A handle inserted and removed in the middle of a component**, when on the handle alone it
is a tube cut open and joined again, is the component split and joined again. -/
theorem genusAt_lowerAt {x : Aut (torus D)}
    (hx : D.epsilonDagger ≫ x.hom ≫ D.epsilon = D.muDagger ≫ D.mu) (a b : ℕ) :
    genusAt D a b ≫ (middleHom D a b x).hom ≫ lowerAt D a b = split D a b ≫ join D a b := by
  show genusAt D a b ≫ D.unit ◁ ((towerAdd D a (b + 1)).inv ≫ tower D a ◁ (x.hom ▷ tower D b) ≫
    (towerAdd D a (b + 1)).hom) ▷ D.counit ≫ lowerAt D a b = _
  dsimp only [genusAt, lowerAt, join, split, surfaceAdd, surface, tower]
  revert hx
  generalize x.hom = x'
  intro hx
  calc _ = D.unit ◁ (towerAdd D a b).inv ▷ D.counit ⊗≫
        (D.unit ≫ tower D a) ◁ D.epsilonDagger ▷ (tower D b ≫ D.counit) ⊗≫
        D.unit ◁ ((towerAdd D a (b + 1)).hom ≫ (towerAdd D a (b + 1)).inv :
          tower D a ≫ torus D ≫ tower D b ⟶ tower D a ≫ torus D ≫ tower D b) ▷ D.counit ⊗≫
        (D.unit ≫ tower D a) ◁ x' ▷ (tower D b ≫ D.counit) ⊗≫
        D.unit ◁ ((towerAdd D a (b + 1)).hom ≫ (towerAdd D a (b + 1)).inv :
          tower D a ≫ torus D ≫ tower D b ⟶ tower D a ≫ torus D ≫ tower D b) ▷ D.counit ⊗≫
        (D.unit ≫ tower D a) ◁ D.epsilon ▷ (tower D b ≫ D.counit) ⊗≫
        D.unit ◁ (towerAdd D a b).hom ▷ D.counit := by bicategory
    _ = D.unit ◁ (towerAdd D a b).inv ▷ D.counit ⊗≫
        (D.unit ≫ tower D a) ◁ (D.epsilonDagger ≫ x' ≫ D.epsilon) ▷ (tower D b ≫ D.counit) ⊗≫
        D.unit ◁ (towerAdd D a b).hom ▷ D.counit := by
        erw [Iso.hom_inv_id]
        bicategory
    _ = _ := by
        rw [hx]
        bicategory

/-- Before a handle at a neck the left tube is the right one. -/
theorem mu_epsilonDagger_leftTube (hL : D.RibbonLaw) (hB : D.BiadjointLaw) :
    D.mu ≫ D.epsilonDagger ≫ (leftTube D).hom = D.mu ≫ D.epsilonDagger ≫ (rightTube D).hom := by
  have e : ∀ z : torus D ⟶ torus D, D.mu ≫ D.epsilonDagger ≫ z =
      𝟙 _ ⊗≫ (D.counit ≫ D.unit) ◁ D.epsilonDagger ⊗≫ D.counit ◁ (D.unit ◁ z) ⊗≫
        D.mu ▷ torus D ⊗≫ 𝟙 _ := fun z => by
    calc _ = 𝟙 _ ⊗≫ (D.mu ▷ 𝟙 D.obj ≫ 𝟙 D.obj ◁ (D.epsilonDagger ≫ z)) ⊗≫ 𝟙 _ := by
          bicategory
      _ = _ := by rw [← whisker_exchange]; bicategory
  rw [e, e]
  exact congrArg (fun z => 𝟙 _ ⊗≫ (D.counit ≫ D.unit) ◁ D.epsilonDagger ⊗≫ D.counit ◁ z ⊗≫
    D.mu ▷ torus D ⊗≫ 𝟙 _) (congrArg Iso.hom (beforeHom_unit_leftTube D hL hB))

/-- After a handle at a neck the left tube is the right one. -/
theorem leftTube_epsilon_muDagger (hL : D.RibbonLaw) (hB : D.BiadjointLaw) :
    (leftTube D).hom ≫ D.epsilon ≫ D.muDagger = (rightTube D).hom ≫ D.epsilon ≫ D.muDagger := by
  have e : ∀ z : torus D ⟶ torus D, z ≫ D.epsilon ≫ D.muDagger =
      𝟙 _ ⊗≫ D.muDagger ▷ torus D ⊗≫ D.counit ◁ (D.unit ◁ z) ⊗≫
        (D.counit ≫ D.unit) ◁ D.epsilon ⊗≫ 𝟙 _ := fun z => by
    calc _ = 𝟙 _ ⊗≫ (𝟙 D.obj ◁ (z ≫ D.epsilon) ≫ D.muDagger ▷ 𝟙 D.obj) ⊗≫ 𝟙 _ := by
          bicategory
      _ = _ := by rw [whisker_exchange]; bicategory
  rw [e, e]
  exact congrArg (fun z => 𝟙 _ ⊗≫ D.muDagger ▷ torus D ⊗≫ D.counit ◁ z ⊗≫
    (D.counit ≫ D.unit) ◁ D.epsilon ⊗≫ 𝟙 _) (congrArg Iso.hom (beforeHom_unit_leftTube D hL hB))

end BordismPresentation.StandardHandle
