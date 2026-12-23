/-
The standard handle cells between standard closed composites in a modular object.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Elements
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.Tactic.CategoryTheory.BicategoryCoherence

/-!
# Standard handle cells

For data of a modular object the standard closed composite of a list is the composite of the
closed surfaces `u ≫ T ^ g ≫ e` of its entries.  The cells `ν`, `μ` and `ε†`, whiskered, give the
three standard handles between them: a new component, two components joined, a handle inserted.

## Main definitions

* `BordismPresentation.StandardHandle.closed`: the standard closed composites.
* `BordismPresentation.StandardHandle.birth`, `BordismPresentation.StandardHandle.join`,
  `BordismPresentation.StandardHandle.genusAt`: the standard handles.

## Main results

* `BordismPresentation.StandardHandle.birth_join_first`: a new component joined to the next one is
  nothing.
* `BordismPresentation.StandardHandle.join_assoc`: two joins of three components in either order.
* `BordismPresentation.StandardHandle.genus_join_first`: a handle inserted and a join in either
  order.
-/

open CategoryTheory Bicategory
open BordismPresentation.MappingClass

universe w v u₁

noncomputable section

namespace BordismPresentation.StandardHandle

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The standard closed composite of a list, its first entry first. -/
def closed : List ℕ → (N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit)
  | [] => 𝟙 _
  | h :: hs => surface D h ≫ closed hs

/-- Two rows in succession are one row. -/
def towerAdd : ∀ a b : ℕ, tower D a ≫ tower D b ≅ tower D (b + a)
  | 0, _ => λ_ _
  | a + 1, b => α_ _ _ _ ≪≫ whiskerLeftIso (torus D) (towerAdd a b)

/-- Two rows joined, inside a component. -/
def surfaceAdd (a b : ℕ) : D.unit ≫ (tower D a ≫ tower D b) ≫ D.counit ⟶ surface D (b + a) :=
  D.unit ◁ (towerAdd D a b).hom ▷ D.counit

/-- A component without handles added in front. -/
def birth (hs : List ℕ) : closed D hs ⟶ closed D (0 :: hs) :=
  (λ_ _).inv ≫ D.nu ▷ closed D hs ≫ (D.unit ◁ (λ_ D.counit).inv) ▷ closed D hs

/-- The cup of one component and the cap of the next joined. -/
def join (a b : ℕ) : surface D a ≫ surface D b ⟶ surface D (b + a) :=
  𝟙 _ ⊗≫ (D.unit ≫ tower D a) ◁ D.mu ▷ (tower D b ≫ D.counit) ⊗≫ surfaceAdd D a b

/-- A handle inserted in a component after `a` handles and before `b`. -/
def genusAt (a b : ℕ) : surface D (b + a) ⟶ surface D (b + 1 + a) :=
  D.unit ◁ (towerAdd D a b).inv ▷ D.counit ⊗≫
    (D.unit ≫ tower D a) ◁ D.epsilonDagger ▷ (tower D b ≫ D.counit) ⊗≫
      (𝟙 _ : D.unit ≫ (tower D a ≫ (torus D) ≫ tower D b) ≫ D.counit ⟶ _) ≫ surfaceAdd D a (b + 1)

/-- Two joined cells in a standard composite. -/
abbrev joinFirst (a b : ℕ) (hs : List ℕ) : closed D (a :: b :: hs) ⟶ closed D ((b + a) :: hs) :=
  (α_ _ _ _).inv ≫ join D a b ▷ closed D hs

/-- Equal numbers of handles give equal components. -/
theorem surface_congr {a b : ℕ} (h : a = b) : surface D a = surface D b := by rw [h]

/-- Equal numbers of handles give equal rows. -/
theorem tower_congr {a b : ℕ} (h : a = b) : tower D a = tower D b := by rw [h]

/-- Whiskering an equality of rows by the handle. -/
theorem torus_eqToHom_tower {a b : ℕ} (h : a = b) :
    (torus D) ◁ eqToHom (tower_congr D h) =
      eqToHom (tower_congr D (congrArg (· + 1) h) : tower D (a + 1) = tower D (b + 1)) := by
  subst h; simp
  rfl

/-- An equality of rows inside a component. -/
theorem unit_eqToHom_tower {a b : ℕ} (h : a = b) :
    D.unit ◁ eqToHom (tower_congr D h) ▷ D.counit = eqToHom (surface_congr D h) := by
  subst h; simp

/-- The right unitor joins nothing to a row. -/
theorem towerAdd_zero_right : ∀ a : ℕ,
    (towerAdd D a 0).hom = (ρ_ (tower D a)).hom ≫ eqToHom (tower_congr D (Nat.zero_add a).symm)
  | 0 => by simp [towerAdd, tower, unitors_equal]
  | a + 1 => by
    have h := torus_eqToHom_tower D (Nat.zero_add a).symm
    show (α_ (torus D) (tower D a) (𝟙 D.obj)).hom ≫ (torus D) ◁ (towerAdd D a 0).hom = _
    rw [towerAdd_zero_right a, whiskerLeft_comp, h, whiskerLeft_rightUnitor]
    simp [tower]

/-- Joining three rows in either order. -/
theorem towerAdd_assoc : ∀ a b c : ℕ,
    (towerAdd D a b).hom ▷ tower D c ≫ (towerAdd D (b + a) c).hom =
      (α_ _ _ _).hom ≫ tower D a ◁ (towerAdd D b c).hom ≫ (towerAdd D a (c + b)).hom ≫
        eqToHom (tower_congr D (Nat.add_assoc c b a))
  | 0, b, c => by
    show (λ_ (tower D b)).hom ▷ tower D c ≫ (towerAdd D b c).hom =
      (α_ (𝟙 D.obj) (tower D b) (tower D c)).hom ≫ 𝟙 D.obj ◁ (towerAdd D b c).hom ≫
        (λ_ (tower D (c + b))).hom ≫ eqToHom _
    simp
  | a + 1, b, c => by
    have h := torus_eqToHom_tower D (Nat.add_assoc c b a)
    show ((α_ (torus D) (tower D a) (tower D b)).hom ≫ (torus D) ◁ (towerAdd D a b).hom) ▷
        tower D c ≫
        ((α_ (torus D) (tower D (b + a)) (tower D c)).hom ≫
          (torus D) ◁ (towerAdd D (b + a) c).hom) =
      (α_ (torus D ≫ tower D a) (tower D b) (tower D c)).hom ≫
        (torus D ≫ tower D a) ◁ (towerAdd D b c).hom ≫
          ((α_ (torus D) (tower D a) (tower D (c + b))).hom ≫
            (torus D) ◁ (towerAdd D a (c + b)).hom) ≫ eqToHom _
    calc _ = (α_ (torus D) (tower D a) (tower D b)).hom ▷ tower D c ≫
          (α_ (torus D) (tower D a ≫ tower D b) (tower D c)).hom ≫
            (torus D) ◁ ((towerAdd D a b).hom ▷ tower D c ≫ (towerAdd D (b + a) c).hom) := by
          bicategory
      _ = _ := by
          rw [towerAdd_assoc a b c]
          refine Eq.trans ?_ (congrArg (fun x => (α_ (torus D ≫ tower D a) (tower D b)
            (tower D c)).hom ≫ (torus D ≫ tower D a) ◁ (towerAdd D b c).hom ≫
              ((α_ (torus D) (tower D a) (tower D (c + b))).hom ≫
                (torus D) ◁ (towerAdd D a (c + b)).hom) ≫ x) h)
          bicategory

/-- A handle inserted at the start of a component. -/
def genus (a : ℕ) : surface D a ⟶ surface D (a + 1) :=
  D.unit ◁ ((λ_ (tower D a)).inv ≫ D.epsilonDagger ▷ tower D a) ▷ D.counit

/-- **A new component joined to the following one is nothing.** -/
theorem birth_join_first (hD : D.BiadjointLaw)
    (h : ℕ) (hs : List ℕ) : birth D (h :: hs) ≫ joinFirst D 0 h hs = 𝟙 _ := by
  dsimp only [birth, join, surfaceAdd, joinFirst, closed, surface, tower, towerAdd, Nat.add_zero]
  calc _ = 𝟙 _ ⊗≫ leftZigzag D.nu D.mu ▷ (tower D h ≫ D.counit) ▷ closed D hs ⊗≫ 𝟙 _ := by
        dsimp only [leftZigzag]
        bicategory
    _ = _ := by
        rw [hD.2.1.1]
        bicategory

/-- **Two joins of three components in either order.** -/
theorem join_assoc (a b c : ℕ) :
    join D a b ▷ surface D c ≫ join D (b + a) c =
      (α_ _ _ _).hom ≫ surface D a ◁ join D b c ≫ join D a (c + b) ≫
        eqToHom (surface_congr D (Nat.add_assoc c b a)) := by
  have e := congrArg (fun x => D.unit ◁ x ▷ D.counit) (towerAdd_assoc D a b c)
  simp only [whiskerLeft_comp, comp_whiskerRight] at e
  rw [unit_eqToHom_tower D (Nat.add_assoc c b a)] at e
  calc _ = 𝟙 _ ⊗≫ (D.unit ≫ tower D a) ◁ D.mu ▷ (tower D b ≫ D.counit ≫ surface D c) ⊗≫
        D.unit ◁ ((towerAdd D a b).hom ▷ (D.counit ≫ D.unit) ≫ tower D (b + a) ◁ D.mu) ▷
          (tower D c ≫ D.counit) ⊗≫ D.unit ◁ (towerAdd D (b + a) c).hom ▷ D.counit := by
        dsimp only [join, surfaceAdd, surface]
        bicategory
    _ = 𝟙 _ ⊗≫ (D.unit ≫ tower D a) ◁ (D.mu ▷ (tower D b ≫ D.counit ≫ D.unit) ≫
          𝟙 D.obj ◁ (tower D b ◁ D.mu)) ▷ (tower D c ≫ D.counit) ⊗≫
        (D.unit ◁ (towerAdd D a b).hom ▷ tower D c ▷ D.counit ≫
          D.unit ◁ (towerAdd D (b + a) c).hom ▷ D.counit) := by
        rw [← whisker_exchange]
        bicategory
    _ = 𝟙 _ ⊗≫ (D.unit ≫ tower D a ≫ D.counit ≫ D.unit) ◁ (tower D b ◁ D.mu) ▷
          (tower D c ≫ D.counit) ⊗≫
        (D.unit ≫ tower D a) ◁ D.mu ▷ ((tower D b ≫ tower D c) ≫ D.counit) ⊗≫
        (D.unit ◁ (α_ _ _ _).hom ▷ D.counit ≫ D.unit ◁ (tower D a ◁ (towerAdd D b c).hom) ▷
          D.counit ≫
          D.unit ◁ (towerAdd D a (c + b)).hom ▷ D.counit ≫
            eqToHom (surface_congr D (Nat.add_assoc c b a))) := by
        rw [← e, ← whisker_exchange]
        bicategory
    _ = 𝟙 _ ⊗≫ (D.unit ≫ tower D a ≫ D.counit ≫ D.unit) ◁ (tower D b ◁ D.mu) ▷
          (tower D c ≫ D.counit) ⊗≫
        (D.unit ≫ tower D a) ◁ (D.mu ▷ (tower D b ≫ tower D c) ≫ 𝟙 D.obj ◁ (towerAdd D b c).hom) ▷
          D.counit ⊗≫
          (D.unit ◁ (towerAdd D a (c + b)).hom ▷ D.counit ≫
            eqToHom (surface_congr D (Nat.add_assoc c b a))) := by
        bicategory
    _ = _ := by
        rw [← whisker_exchange]
        dsimp only [join, surfaceAdd, surface]
        bicategory

/-- **A handle inserted in the first of two components and their join, in either order.** -/
theorem genus_join_first (a b : ℕ) :
    genus D a ▷ surface D b ≫ join D (a + 1) b = join D a b ≫ genus D (b + a) := by
  dsimp only [genus, join, surfaceAdd, surface, tower, towerAdd, Iso.trans_hom,
    whiskerLeftIso_hom]
  calc _ = 𝟙 _ ⊗≫ D.unit ◁ (D.epsilonDagger ▷ (tower D a ≫ D.counit ≫ D.unit) ≫
          (torus D) ◁ (tower D a ◁ D.mu)) ▷ (tower D b ≫ D.counit) ⊗≫
        D.unit ◁ (torus D ◁ (towerAdd D a b).hom) ▷ D.counit := by
        rw [whiskerLeftIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ (D.unit ≫ tower D a) ◁ D.mu ▷ (tower D b ≫ D.counit) ⊗≫
        D.unit ◁ (D.epsilonDagger ▷ (tower D a ≫ tower D b) ≫ (torus D) ◁ (towerAdd D a b).hom) ▷
          D.counit := by
        rw [← whisker_exchange]
        bicategory
    _ = _ := by
        rw [← whisker_exchange]
        bicategory

end BordismPresentation.StandardHandle
