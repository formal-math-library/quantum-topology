/-
Automorphisms of rows of tori passing the standard handles.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Rules.StandardReverse

/-!
# Passing the standard handles

An automorphism of the first tori of a row acts on the joined row, and so does one of the last
tori; the twists of a torus, of a tube joining two tori and of a neck go to those with the same
numbers, the numbers of the last ones being moved.  Joins, splits and handles inserted or removed
at the start of a component commute with the automorphisms of the tori which they do not meet.

## Main definitions

* `BordismPresentation.StandardHandle.frontHom`, `BordismPresentation.StandardHandle.backHom`:
  automorphisms of the first and of the last tori, on the joined row.

## Main results

* `frontHom_torusAt`, `frontHom_joinAt`, `frontHom_neckAt` and their companions for `backHom`.
* `join_frontHom`, `join_backHom`, `split_frontHom`, `split_backHom`: joins and splits.
* `genus_beforeHom`, `lower_beforeHom`: handles inserted and removed at the start.
-/

open CategoryTheory Bicategory
open BordismPresentation.MappingClass

universe w v u₁

noncomputable section

namespace BordismPresentation.StandardHandle

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- An automorphism of the first `a` tori, on a row of `b + a`. -/
def frontHom (a b : ℕ) : Aut (tower D a) →* Aut (tower D (b + a)) :=
  (carryHom (towerAdd D a b)).comp (afterHom (tower D a) (tower D b))

/-- An automorphism of the last `b` tori, on a row of `b + a`. -/
def backHom (a b : ℕ) : Aut (tower D b) →* Aut (tower D (b + a)) :=
  (carryHom (towerAdd D a b)).comp (beforeHom (tower D a) (tower D b))

theorem frontHom_hom (a b : ℕ) (z : Aut (tower D a)) :
    (frontHom D a b z).hom =
      (towerAdd D a b).inv ≫ z.hom ▷ tower D b ≫ (towerAdd D a b).hom :=
  rfl

theorem backHom_hom (a b : ℕ) (y : Aut (tower D b)) :
    (backHom D a b y).hom =
      (towerAdd D a b).inv ≫ tower D a ◁ y.hom ≫ (towerAdd D a b).hom :=
  rfl

/-- Nothing before a row. -/
theorem backHom_zero (b : ℕ) (y : Aut (tower D b)) : backHom D 0 b y = y := by
  refine Iso.ext ?_
  show (λ_ (tower D b)).inv ≫ 𝟙 D.obj ◁ y.hom ≫ (λ_ (tower D b)).hom = y.hom
  simp

/-- One torus more before the last tori. -/
theorem backHom_succ (a b : ℕ) (y : Aut (tower D b)) :
    backHom D (a + 1) b y = beforeHom (torus D) (tower D (b + a)) (backHom D a b y) := by
  refine Iso.ext ?_
  show ((torus D) ◁ (towerAdd D a b).inv ≫ (α_ (torus D) (tower D a) (tower D b)).inv) ≫
      (torus D ≫ tower D a) ◁ y.hom ≫
        (α_ (torus D) (tower D a) (tower D b)).hom ≫ (torus D) ◁ (towerAdd D a b).hom =
    (torus D) ◁ ((towerAdd D a b).inv ≫ tower D a ◁ y.hom ≫ (towerAdd D a b).hom)
  generalize y.hom = y₀
  bicategory

/-- One torus more before the first tori. -/
theorem frontHom_succ (a b : ℕ) (z : Aut (tower D a)) :
    frontHom D (a + 1) b (beforeHom (torus D) (tower D a) z) =
      beforeHom (torus D) (tower D (b + a)) (frontHom D a b z) := by
  refine Iso.ext ?_
  show ((torus D) ◁ (towerAdd D a b).inv ≫ (α_ (torus D) (tower D a) (tower D b)).inv) ≫
      ((torus D) ◁ z.hom) ▷ tower D b ≫
        (α_ (torus D) (tower D a) (tower D b)).hom ≫ (torus D) ◁ (towerAdd D a b).hom =
    (torus D) ◁ ((towerAdd D a b).inv ≫ z.hom ▷ tower D b ≫ (towerAdd D a b).hom)
  generalize z.hom = z₀
  bicategory

/-- An automorphism of the first torus of the first row. -/
theorem frontHom_afterHom (a b : ℕ) (x : Aut (torus D)) :
    frontHom D (a + 1) b (afterHom (torus D) (tower D a) x) =
      afterHom (torus D) (tower D (b + a)) x := by
  refine Iso.ext ?_
  show ((torus D) ◁ (towerAdd D a b).inv ≫ (α_ (torus D) (tower D a) (tower D b)).inv) ≫
      (x.hom ▷ tower D a) ▷ tower D b ≫
        (α_ (torus D) (tower D a) (tower D b)).hom ≫ (torus D) ◁ (towerAdd D a b).hom =
    x.hom ▷ tower D (b + a)
  generalize x.hom = x₀
  calc _ = (torus D) ◁ (towerAdd D a b).inv ≫
        (x₀ ▷ (tower D a ≫ tower D b) ≫ (torus D) ◁ (towerAdd D a b).hom) := by bicategory
    _ = _ := by
        rw [← whisker_exchange, ← Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id,
          whiskerLeft_id, Category.id_comp]

/-- An automorphism of the first neck of the first row. -/
theorem frontHom_neckAt_zero (a b : ℕ) (x : Aut (𝟙 D.obj)) :
    frontHom D a b (neckAt D a 0 x) = neckAt D (b + a) 0 x := by
  have h : ∀ g, (neckAt D g 0 x).hom =
      (λ_ (tower D g)).inv ≫ x.hom ▷ tower D g ≫ (λ_ (tower D g)).hom := fun g => by
    cases g <;> rfl
  refine Iso.ext ?_
  rw [frontHom_hom, h, h]
  generalize x.hom = x₀
  calc _ = (towerAdd D a b).inv ≫ (λ_ _).inv ≫
        (x₀ ▷ (tower D a ≫ tower D b) ≫ 𝟙 D.obj ◁ (towerAdd D a b).hom) ≫ (λ_ _).hom := by
        bicategory
    _ = (towerAdd D a b).inv ≫ (λ_ _).inv ≫
        (𝟙 D.obj ◁ (towerAdd D a b).hom ≫ x₀ ▷ tower D (b + a)) ≫ (λ_ _).hom := by
        rw [← whisker_exchange]
    _ = _ := by simp

/-- The tori of the first row keep their numbers. -/
theorem frontHom_torusAt (b : ℕ) (x : Aut (torus D)) :
    ∀ a i : ℕ, i ≤ a → frontHom D a b (torusAt D a i x) = torusAt D (b + a) i x
  | 0, 0, _ => by
    show frontHom D 0 b 1 = torusAt D b 0 x
    rw [map_one]
    cases b <;> rfl
  | _ + 1, 0, _ => map_one _
  | a + 1, 1, _ => frontHom_afterHom D a b x
  | a + 1, i + 2, h =>
    (frontHom_succ D a b _).trans
      (congrArg _ (frontHom_torusAt b x a (i + 1) (Nat.le_of_succ_le_succ h)))

/-- The tubes joining two tori of the first row keep their numbers. -/
theorem frontHom_joinAt (b : ℕ) (x : Aut (torus D ≫ torus D)) :
    ∀ a i : ℕ, i < a → frontHom D a b (joinAt D a i x) = joinAt D (b + a) i x
  | _ + 1, 0, _ => map_one _
  | 1, _ + 1, h => absurd h (by omega)
  | a + 2, i + 2, h =>
    (frontHom_succ D (a + 1) b _).trans
      (congrArg _ (frontHom_joinAt b x (a + 1) (i + 1) (Nat.lt_of_succ_lt_succ h)))
  | a + 2, 1, _ => by
    refine Iso.ext ?_
    show ((torus D) ◁ ((torus D) ◁ (towerAdd D a b).inv ≫
          (α_ (torus D) (tower D a) (tower D b)).inv) ≫
          (α_ (torus D) (torus D ≫ tower D a) (tower D b)).inv) ≫
        ((α_ (torus D) (torus D) (tower D a)).inv ≫ x.hom ▷ tower D a ≫
          (α_ (torus D) (torus D) (tower D a)).hom) ▷ tower D b ≫
        (α_ (torus D) (torus D ≫ tower D a) (tower D b)).hom ≫
          (torus D) ◁ ((α_ (torus D) (tower D a) (tower D b)).hom ≫
            (torus D) ◁ (towerAdd D a b).hom) =
      (α_ (torus D) (torus D) (tower D (b + a))).inv ≫ x.hom ▷ tower D (b + a) ≫
        (α_ (torus D) (torus D) (tower D (b + a))).hom
    generalize x.hom = x₀
    calc _ = (α_ (torus D) (torus D) (tower D (b + a))).inv ≫
          (torus D ≫ torus D) ◁ (towerAdd D a b).inv ≫
            (x₀ ▷ (tower D a ≫ tower D b) ≫
              (torus D ≫ torus D) ◁ (towerAdd D a b).hom) ≫
              (α_ (torus D) (torus D) (tower D (b + a))).hom := by bicategory
      _ = _ := by
          rw [← whisker_exchange]
          simp only [← whiskerLeft_comp_assoc, Category.assoc, Iso.inv_hom_id,
            whiskerLeft_id, Category.id_comp]

/-- The necks of the first row keep their numbers. -/
theorem frontHom_neckAt (b : ℕ) (x : Aut (𝟙 D.obj)) :
    ∀ a i : ℕ, i ≤ a → frontHom D a b (neckAt D a i x) = neckAt D (b + a) i x
  | a, 0, _ => frontHom_neckAt_zero D a b x
  | a + 1, i + 1, h =>
    (frontHom_succ D a b _).trans
      (congrArg _ (frontHom_neckAt b x a i (Nat.le_of_succ_le_succ h)))

/-- The tori of the last row are moved by the first. -/
theorem backHom_torusAt (b : ℕ) (x : Aut (torus D)) {i : ℕ} :
    ∀ a : ℕ, backHom D a b (torusAt D b (i + 1) x) = torusAt D (b + a) (i + 1 + a) x
  | 0 => backHom_zero D b _
  | a + 1 => (backHom_succ D a b _).trans (by
    rw [backHom_torusAt b x a, show i + 1 + (a + 1) = (i + a) + 2 by omega,
      show i + 1 + a = i + a + 1 by omega]
    rfl)

/-- One torus more before two neighbouring tori. -/
theorem joinAt_succ (g k : ℕ) : joinAt D (g + 1) (k + 2) =
    (beforeHom (torus D) (tower D g)).comp (joinAt D g (k + 1)) := by
  cases g <;> rfl

/-- The tubes joining two tori of the last row are moved by the first. -/
theorem backHom_joinAt (b : ℕ) (x : Aut (torus D ≫ torus D)) {i : ℕ} :
    ∀ a : ℕ, backHom D a b (joinAt D b (i + 1) x) = joinAt D (b + a) (i + 1 + a) x
  | 0 => backHom_zero D b _
  | a + 1 => (backHom_succ D a b _).trans (by
    rw [backHom_joinAt b x a, show i + 1 + (a + 1) = (i + a) + 2 by omega,
      show i + 1 + a = i + a + 1 by omega]
    exact (DFunLike.congr_fun (joinAt_succ D (b + a) (i + a)) x).symm)

/-- Automorphisms of the first component pass a join. -/
theorem join_frontHom (a b : ℕ) (z : Aut (tower D a)) :
    (surfaceHom D a z).hom ▷ surface D b ≫ join D a b =
      join D a b ≫ (surfaceHom D (b + a) (frontHom D a b z)).hom := by
  show (D.unit ◁ z.hom ▷ D.counit) ▷ surface D b ≫ join D a b =
    join D a b ≫ D.unit ◁ (frontHom D a b z).hom ▷ D.counit
  rw [frontHom_hom]
  dsimp only [join, surfaceAdd]
  generalize z.hom = z₀
  calc _ = 𝟙 _ ⊗≫ D.unit ◁ (z₀ ▷ (D.counit ≫ D.unit) ≫ tower D a ◁ D.mu) ▷
        (tower D b ≫ D.counit) ⊗≫ D.unit ◁ (towerAdd D a b).hom ▷ D.counit := by bicategory
    _ = 𝟙 _ ⊗≫ (D.unit ≫ tower D a) ◁ D.mu ▷ (tower D b ≫ D.counit) ⊗≫
        D.unit ◁ (z₀ ▷ tower D b ≫ (towerAdd D a b).hom) ▷ D.counit := by
        rw [← whisker_exchange]
        bicategory
    _ = 𝟙 _ ⊗≫ (D.unit ≫ tower D a) ◁ D.mu ▷ (tower D b ≫ D.counit) ⊗≫
        D.unit ◁ ((towerAdd D a b).hom ≫ (towerAdd D a b).inv ≫ z₀ ▷ tower D b ≫
          (towerAdd D a b).hom) ▷ D.counit := by
        rw [Iso.hom_inv_id_assoc]
    _ = _ := by bicategory

/-- Automorphisms of the second component pass a join. -/
theorem join_backHom (a b : ℕ) (y : Aut (tower D b)) :
    surface D a ◁ (surfaceHom D b y).hom ≫ join D a b =
      join D a b ≫ (surfaceHom D (b + a) (backHom D a b y)).hom := by
  show surface D a ◁ (D.unit ◁ y.hom ▷ D.counit) ≫ join D a b =
    join D a b ≫ D.unit ◁ (backHom D a b y).hom ▷ D.counit
  rw [backHom_hom]
  dsimp only [join, surfaceAdd]
  generalize y.hom = y₀
  calc _ = 𝟙 _ ⊗≫ (D.unit ≫ tower D a) ◁ ((D.counit ≫ D.unit) ◁ y₀ ≫ D.mu ▷ tower D b) ▷
        D.counit ⊗≫ D.unit ◁ (towerAdd D a b).hom ▷ D.counit := by bicategory
    _ = 𝟙 _ ⊗≫ (D.unit ≫ tower D a) ◁ D.mu ▷ (tower D b ≫ D.counit) ⊗≫
        D.unit ◁ (tower D a ◁ y₀ ≫ (towerAdd D a b).hom) ▷ D.counit := by
        rw [whisker_exchange]
        bicategory
    _ = 𝟙 _ ⊗≫ (D.unit ≫ tower D a) ◁ D.mu ▷ (tower D b ≫ D.counit) ⊗≫
        D.unit ◁ ((towerAdd D a b).hom ≫ (towerAdd D a b).inv ≫ tower D a ◁ y₀ ≫
          (towerAdd D a b).hom) ▷ D.counit := by
        rw [Iso.hom_inv_id_assoc]
    _ = _ := by bicategory

/-- Automorphisms of the first part of a component pass a split. -/
theorem split_frontHom (a b : ℕ) (z : Aut (tower D a)) :
    (surfaceHom D (b + a) (frontHom D a b z)).hom ≫ split D a b =
      split D a b ≫ (surfaceHom D a z).hom ▷ surface D b := by
  show D.unit ◁ (frontHom D a b z).hom ▷ D.counit ≫ split D a b =
    split D a b ≫ (D.unit ◁ z.hom ▷ D.counit) ▷ surface D b
  rw [frontHom_hom]
  dsimp only [split]
  generalize z.hom = z₀
  calc _ = D.unit ◁ ((towerAdd D a b).inv ≫ z₀ ▷ tower D b ≫ (towerAdd D a b).hom ≫
          (towerAdd D a b).inv) ▷ D.counit ⊗≫
        (D.unit ≫ tower D a) ◁ D.muDagger ▷ (tower D b ≫ D.counit) ⊗≫ 𝟙 _ := by bicategory
    _ = D.unit ◁ (towerAdd D a b).inv ▷ D.counit ⊗≫
        D.unit ◁ (z₀ ▷ 𝟙 D.obj ≫ tower D a ◁ D.muDagger) ▷ (tower D b ≫ D.counit) ⊗≫
          𝟙 _ := by
        rw [Iso.hom_inv_id, Category.comp_id]
        bicategory
    _ = _ := by
        rw [← whisker_exchange]
        bicategory

/-- Automorphisms of the second part of a component pass a split. -/
theorem split_backHom (a b : ℕ) (y : Aut (tower D b)) :
    (surfaceHom D (b + a) (backHom D a b y)).hom ≫ split D a b =
      split D a b ≫ surface D a ◁ (surfaceHom D b y).hom := by
  show D.unit ◁ (backHom D a b y).hom ▷ D.counit ≫ split D a b =
    split D a b ≫ surface D a ◁ (D.unit ◁ y.hom ▷ D.counit)
  rw [backHom_hom]
  dsimp only [split]
  generalize y.hom = y₀
  calc _ = D.unit ◁ ((towerAdd D a b).inv ≫ tower D a ◁ y₀ ≫ (towerAdd D a b).hom ≫
          (towerAdd D a b).inv) ▷ D.counit ⊗≫
        (D.unit ≫ tower D a) ◁ D.muDagger ▷ (tower D b ≫ D.counit) ⊗≫ 𝟙 _ := by bicategory
    _ = D.unit ◁ (towerAdd D a b).inv ▷ D.counit ⊗≫
        (D.unit ≫ tower D a) ◁ (𝟙 D.obj ◁ y₀ ≫ D.muDagger ▷ tower D b) ▷ D.counit ⊗≫
          𝟙 _ := by
        rw [Iso.hom_inv_id, Category.comp_id]
        bicategory
    _ = _ := by
        rw [whisker_exchange]
        bicategory

/-- Automorphisms of a component pass a handle inserted at its start. -/
theorem genus_beforeHom (a : ℕ) (z : Aut (tower D a)) :
    (surfaceHom D a z).hom ≫ genus D a =
      genus D a ≫ (surfaceHom D (a + 1) (beforeHom (torus D) (tower D a) z)).hom := by
  show D.unit ◁ z.hom ▷ D.counit ≫ genus D a =
    genus D a ≫ D.unit ◁ ((torus D) ◁ z.hom) ▷ D.counit
  dsimp only [genus, surface, tower]
  generalize z.hom = z₀
  calc _ = 𝟙 _ ⊗≫ D.unit ◁ (𝟙 D.obj ◁ z₀ ≫ D.epsilonDagger ▷ tower D a) ▷ D.counit ⊗≫
        𝟙 _ := by bicategory
    _ = _ := by
        rw [whisker_exchange]
        bicategory

/-- Automorphisms of a component pass a handle removed at its start. -/
theorem lower_beforeHom (a : ℕ) (z : Aut (tower D a)) :
    (surfaceHom D (a + 1) (beforeHom (torus D) (tower D a) z)).hom ≫ lower D a =
      lower D a ≫ (surfaceHom D a z).hom := by
  show D.unit ◁ ((torus D) ◁ z.hom) ▷ D.counit ≫ lower D a =
    lower D a ≫ D.unit ◁ z.hom ▷ D.counit
  dsimp only [lower, surface, tower]
  generalize z.hom = z₀
  calc _ = 𝟙 _ ⊗≫ D.unit ◁ ((torus D) ◁ z₀ ≫ D.epsilon ▷ tower D a) ▷ D.counit ⊗≫
        𝟙 _ := by bicategory
    _ = _ := by
        rw [whisker_exchange]
        bicategory

end BordismPresentation.StandardHandle
