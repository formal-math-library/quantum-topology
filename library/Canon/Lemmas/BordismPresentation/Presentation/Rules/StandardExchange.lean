/-
The standard handles commute when their circles are apart.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Rules.StandardReverse

/-!
# Exchanging standard handles

Two standard handles at places of the standard composites which do not meet may be taken in
either order: a join and a split, two splits, a handle inserted or removed and a join or split.
This is interchange, with the associativity of the rows of tori.

## Main definitions

* `BordismPresentation.StandardHandle.lowerAt`: a handle removed inside a component.

## Main results

* `BordismPresentation.StandardHandle.join_split`, `join_split'`, `split_assoc`: joins and splits.
* `genus_split_first`, `lower_join_first`, `lower_split_first`: handles inserted or removed.
-/

open CategoryTheory Bicategory
open BordismPresentation.MappingClass

universe w v u₁

noncomputable section

namespace BordismPresentation.StandardHandle

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- A handle removed in a component after `a` handles and before `b`. -/
def lowerAt (a b : ℕ) : surface D (b + 1 + a) ⟶ surface D (b + a) :=
  (D.unit ◁ (towerAdd D a (b + 1)).inv ▷ D.counit :
      _ ⟶ D.unit ≫ (tower D a ≫ torus D ≫ tower D b) ≫ D.counit) ≫
    (D.unit ◁ (tower D a ◁ (D.epsilon ▷ tower D b ≫ (λ_ (tower D b)).hom)) ▷ D.counit ≫
      surfaceAdd D a b)

/-- A handle removed before all handles is one removed at the start. -/
theorem lowerAt_zero (b : ℕ) : lowerAt D 0 b = lower D b := by
  dsimp only [lowerAt, lower, surfaceAdd, surface, tower, towerAdd, Nat.add_zero]
  bicategory

/-- Three rows joined the other way round and taken apart. -/
theorem towerAdd_exchange (a b c : ℕ) :
    (towerAdd D a (c + b)).hom ≫ eqToHom (tower_congr D (Nat.add_assoc c b a)) ≫
        (towerAdd D (b + a) c).inv =
      tower D a ◁ (towerAdd D b c).inv ≫ (α_ _ _ _).inv ≫ (towerAdd D a b).hom ▷ tower D c := by
  rw [← cancel_mono (towerAdd D (b + a) c).hom, ← cancel_epi (tower D a ◁ (towerAdd D b c).hom),
    ← cancel_epi (α_ (tower D a) (tower D b) (tower D c)).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← towerAdd_assoc D a b c]
  simp

/-- **A join and a split of the second component.** -/
theorem join_split (a b c : ℕ) :
    join D a (c + b) ≫ eqToHom (surface_congr D (Nat.add_assoc c b a)) ≫ split D (b + a) c =
      surface D a ◁ split D b c ≫ (α_ _ _ _).inv ≫ join D a b ▷ surface D c := by
  have e := congrArg (fun x => D.unit ◁ x ▷ D.counit) (towerAdd_exchange D a b c)
  simp only [whiskerLeft_comp, comp_whiskerRight] at e
  rw [unit_eqToHom_tower D (Nat.add_assoc c b a)] at e
  dsimp only [join, split, surfaceAdd]
  calc _ = 𝟙 _ ⊗≫ (D.unit ≫ tower D a) ◁ D.mu ▷ (tower D (c + b) ≫ D.counit) ⊗≫
        (D.unit ◁ (towerAdd D a (c + b)).hom ▷ D.counit ≫
          eqToHom (surface_congr D (Nat.add_assoc c b a)) ≫
            D.unit ◁ (towerAdd D (b + a) c).inv ▷ D.counit) ⊗≫
        (D.unit ≫ tower D (b + a)) ◁ D.muDagger ▷ (tower D c ≫ D.counit) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (D.unit ≫ tower D a) ◁ (D.mu ▷ tower D (c + b) ≫
          𝟙 D.obj ◁ (towerAdd D b c).inv) ▷ D.counit ⊗≫
        D.unit ◁ ((towerAdd D a b).hom ▷ 𝟙 D.obj ≫ tower D (b + a) ◁ D.muDagger) ▷
          (tower D c ≫ D.counit) ⊗≫ 𝟙 _ := by
        rw [e]
        bicategory
    _ = 𝟙 _ ⊗≫ (D.unit ≫ tower D a ≫ D.counit ≫ D.unit) ◁ (towerAdd D b c).inv ▷ D.counit ⊗≫
        (D.unit ≫ tower D a) ◁ (D.mu ▷ (tower D b ≫ 𝟙 D.obj) ≫
          𝟙 D.obj ◁ (tower D b ◁ D.muDagger)) ▷ (tower D c ≫ D.counit) ⊗≫
        D.unit ◁ (towerAdd D a b).hom ▷ (D.counit ≫ D.unit ≫ tower D c ≫ D.counit) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, ← whisker_exchange]
        bicategory
    _ = _ := by
        rw [← whisker_exchange]
        dsimp only [surface]
        bicategory

/-- **A join and a split of the first component.** -/
theorem join_split' (a b c : ℕ) :
    join D (b + a) c ≫ eqToHom (surface_congr D (Nat.add_assoc c b a).symm) ≫ split D a (c + b) =
      split D a b ▷ surface D c ≫ (α_ _ _ _).hom ≫ surface D a ◁ join D b c := by
  have e' : (towerAdd D (b + a) c).hom ≫ eqToHom (tower_congr D (Nat.add_assoc c b a).symm) ≫
      (towerAdd D a (c + b)).inv =
      (towerAdd D a b).inv ▷ tower D c ≫ (α_ _ _ _).hom ≫ tower D a ◁ (towerAdd D b c).hom := by
    rw [← cancel_mono (towerAdd D a (c + b)).hom,
      ← cancel_mono (eqToHom (tower_congr D (Nat.add_assoc c b a))),
      ← cancel_epi ((towerAdd D a b).hom ▷ tower D c)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id, ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight,
      Category.id_comp]
    rw [towerAdd_assoc D a b c]
  have e := congrArg (fun x => D.unit ◁ x ▷ D.counit) e'
  simp only [whiskerLeft_comp, comp_whiskerRight] at e
  rw [unit_eqToHom_tower D (Nat.add_assoc c b a).symm] at e
  dsimp only [join, split, surfaceAdd]
  calc _ = 𝟙 _ ⊗≫ (D.unit ≫ tower D (b + a)) ◁ D.mu ▷ (tower D c ≫ D.counit) ⊗≫
        (D.unit ◁ (towerAdd D (b + a) c).hom ▷ D.counit ≫
          eqToHom (surface_congr D (Nat.add_assoc c b a).symm) ≫
            D.unit ◁ (towerAdd D a (c + b)).inv ▷ D.counit) ⊗≫
        (D.unit ≫ tower D a) ◁ D.muDagger ▷ (tower D (c + b) ≫ D.counit) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ D.unit ◁ (tower D (b + a) ◁ D.mu ≫ (towerAdd D a b).inv ▷ 𝟙 D.obj) ▷
          (tower D c ≫ D.counit) ⊗≫
        (D.unit ≫ tower D a) ◁ (𝟙 D.obj ◁ (towerAdd D b c).hom ≫
          D.muDagger ▷ tower D (c + b)) ▷ D.counit ⊗≫ 𝟙 _ := by
        rw [e]
        bicategory
    _ = 𝟙 _ ⊗≫ D.unit ◁ (towerAdd D a b).inv ▷ (D.counit ≫ D.unit ≫ tower D c ≫ D.counit) ⊗≫
        (D.unit ≫ tower D a) ◁ (𝟙 D.obj ◁ (tower D b ◁ D.mu) ≫
          D.muDagger ▷ (tower D b ≫ 𝟙 D.obj)) ▷ (tower D c ≫ D.counit) ⊗≫
        (D.unit ≫ tower D a ≫ D.counit ≫ D.unit) ◁ (towerAdd D b c).hom ▷ D.counit ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, whisker_exchange]
        bicategory
    _ = _ := by
        rw [whisker_exchange]
        dsimp only [surface]
        bicategory

/-- **Two splits in either order.** -/
theorem split_assoc (a b c : ℕ) :
    split D (b + a) c ≫ split D a b ▷ surface D c =
      eqToHom (surface_congr D (Nat.add_assoc c b a).symm) ≫ split D a (c + b) ≫
        surface D a ◁ split D b c ≫ (α_ _ _ _).inv := by
  have e' : (towerAdd D (b + a) c).inv ≫ (towerAdd D a b).inv ▷ tower D c =
      eqToHom (tower_congr D (Nat.add_assoc c b a).symm) ≫ (towerAdd D a (c + b)).inv ≫
        tower D a ◁ (towerAdd D b c).inv ≫ (α_ _ _ _).inv := by
    have h := congrArg (fun x => (towerAdd D (b + a) c).inv ≫ (towerAdd D a b).inv ▷ tower D c ≫ x ≫
      eqToHom (tower_congr D (Nat.add_assoc c b a).symm) ≫ (towerAdd D a (c + b)).inv ≫
        tower D a ◁ (towerAdd D b c).inv ≫ (α_ _ _ _).inv) (towerAdd_assoc D a b c)
    simpa using h.symm
  have e := congrArg (fun x => D.unit ◁ x ▷ D.counit) e'
  simp only [whiskerLeft_comp, comp_whiskerRight] at e
  rw [unit_eqToHom_tower D (Nat.add_assoc c b a).symm] at e
  dsimp only [split]
  calc _ = D.unit ◁ (towerAdd D (b + a) c).inv ▷ D.counit ⊗≫
        D.unit ◁ (tower D (b + a) ◁ D.muDagger ≫ (towerAdd D a b).inv ▷ (D.counit ≫ D.unit)) ▷
          (tower D c ≫ D.counit) ⊗≫
        (D.unit ≫ tower D a) ◁ D.muDagger ▷ (tower D b ≫ D.counit ≫ D.unit ≫ tower D c ≫ D.counit)
          ⊗≫ 𝟙 _ := by
        dsimp only [surface]
        bicategory
    _ = (D.unit ◁ (towerAdd D (b + a) c).inv ▷ D.counit ≫
          D.unit ◁ (towerAdd D a b).inv ▷ tower D c ▷ D.counit) ⊗≫
        (D.unit ≫ tower D a) ◁ (𝟙 D.obj ◁ (tower D b ◁ D.muDagger) ≫
          D.muDagger ▷ (tower D b ≫ D.counit ≫ D.unit)) ▷ (tower D c ≫ D.counit) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        bicategory
    _ = eqToHom (surface_congr D (Nat.add_assoc c b a).symm) ⊗≫
        D.unit ◁ (towerAdd D a (c + b)).inv ▷ D.counit ⊗≫
        (D.unit ≫ tower D a) ◁ (𝟙 D.obj ◁ (towerAdd D b c).inv ≫
          D.muDagger ▷ (tower D b ≫ tower D c)) ▷ D.counit ⊗≫
        (D.unit ≫ tower D a ≫ D.counit ≫ D.unit ≫ tower D b) ◁ D.muDagger ▷
          (tower D c ≫ D.counit) ⊗≫ 𝟙 _ := by
        rw [e, whisker_exchange]
        bicategory
    _ = _ := by
        rw [whisker_exchange]
        dsimp only [surface]
        bicategory

/-- **A handle inserted in a component which is split, first part.** -/
theorem genus_split_first (a b : ℕ) :
    genus D (b + a) ≫ split D (a + 1) b = split D a b ≫ genus D a ▷ surface D b := by
  dsimp only [genus, split, surface, tower, towerAdd, Iso.trans_inv, whiskerLeftIso_inv]
  calc _ = 𝟙 _ ⊗≫ D.unit ◁ (D.epsilonDagger ▷ tower D (b + a) ≫
          torus D ◁ (towerAdd D a b).inv) ▷ D.counit ⊗≫
        (D.unit ≫ torus D ≫ tower D a) ◁ D.muDagger ▷ (tower D b ≫ D.counit) ⊗≫ 𝟙 _ := by
        rw [whiskerLeftIso_inv]
        bicategory
    _ = D.unit ◁ (towerAdd D a b).inv ▷ D.counit ⊗≫
        D.unit ◁ (D.epsilonDagger ▷ (tower D a ≫ 𝟙 D.obj) ≫
          torus D ◁ (tower D a ◁ D.muDagger)) ▷ (tower D b ≫ D.counit) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        bicategory
    _ = _ := by
        rw [← whisker_exchange]
        bicategory

/-- **A handle removed in the first of two components which are joined.** -/
theorem lower_join_first (a b : ℕ) :
    lower D a ▷ surface D b ≫ join D a b = join D (a + 1) b ≫ lower D (b + a) := by
  dsimp only [lower, join, surfaceAdd, surface, tower, towerAdd, Iso.trans_hom,
    whiskerLeftIso_hom]
  calc _ = 𝟙 _ ⊗≫ D.unit ◁ (D.epsilon ▷ (tower D a ≫ D.counit ≫ D.unit) ≫
          𝟙 D.obj ◁ (tower D a ◁ D.mu)) ▷ (tower D b ≫ D.counit) ⊗≫
        D.unit ◁ (towerAdd D a b).hom ▷ D.counit := by
        bicategory
    _ = 𝟙 _ ⊗≫ (D.unit ≫ torus D ≫ tower D a) ◁ D.mu ▷ (tower D b ≫ D.counit) ⊗≫
        D.unit ◁ (D.epsilon ▷ (tower D a ≫ tower D b) ≫ 𝟙 D.obj ◁ (towerAdd D a b).hom) ▷
          D.counit ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        bicategory
    _ = _ := by
        rw [← whisker_exchange]
        rw [whiskerLeftIso_hom]
        bicategory

/-- **A handle removed in a component which is split, first part.** -/
theorem lower_split_first (a b : ℕ) :
    lower D (b + a) ≫ split D a b = split D (a + 1) b ≫ lower D a ▷ surface D b := by
  dsimp only [lower, split, surface, tower, towerAdd, Iso.trans_inv, whiskerLeftIso_inv]
  calc _ = 𝟙 _ ⊗≫ D.unit ◁ (D.epsilon ▷ tower D (b + a) ≫
          𝟙 D.obj ◁ (towerAdd D a b).inv) ▷ D.counit ⊗≫
        (D.unit ≫ tower D a) ◁ D.muDagger ▷ (tower D b ≫ D.counit) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (D.unit ≫ torus D) ◁ (towerAdd D a b).inv ▷ D.counit ⊗≫
        D.unit ◁ (D.epsilon ▷ (tower D a ≫ 𝟙 D.obj) ≫
          𝟙 D.obj ◁ (tower D a ◁ D.muDagger)) ▷ (tower D b ≫ D.counit) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        bicategory
    _ = _ := by
        rw [← whisker_exchange]
        rw [whiskerLeftIso_inv]
        bicategory

end BordismPresentation.StandardHandle
