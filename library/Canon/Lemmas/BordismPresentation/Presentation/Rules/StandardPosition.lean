/-
The place of a handle inserted in a component.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.InsertionPosition
import Canon.Lemmas.BordismPresentation.Presentation.Rules.StandardCells

/-!
# Handles inserted at different places

The cell which inserts a handle after `a` handles of a component is the insertion of a torus into
its row, so two neighbouring places differ by an element of the twists of the component.

## Main results

* `BordismPresentation.StandardHandle.genusAt_eq_insertAt`: the row form of `genusAt`.
* `BordismPresentation.StandardHandle.genusAt_succ`: **the place of a handle**.
-/

universe w v u₁

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.StandardHandle

open MappingClass MappingClass.Position

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- A torus between two rows, as an insertion into their sum. -/
theorem towerAdd_insertAt : ∀ a b : ℕ,
    (towerAdd D a b).inv ≫ tower D a ◁ ((λ_ (tower D b)).inv ≫ D.epsilonDagger ▷ tower D b) ≫
        (towerAdd D a (b + 1)).hom =
      insertAt D (b + a) a ≫ eqToHom (tower_congr D (Nat.add_right_comm b a 1))
  | 0, b => by
    show (λ_ (tower D b)).inv ≫
        𝟙 D.obj ◁ ((λ_ (tower D b)).inv ≫ D.epsilonDagger ▷ tower D b) ≫
          (λ_ (torus D ≫ tower D b)).hom =
      ((λ_ (tower D b)).inv ≫ D.epsilonDagger ▷ tower D b) ≫ 𝟙 (torus D ≫ tower D b)
    bicategory
  | a + 1, b => by
    show ((torus D) ◁ (towerAdd D a b).inv ≫ (α_ (torus D) (tower D a) (tower D b)).inv) ≫
        (torus D ≫ tower D a) ◁ ((λ_ (tower D b)).inv ≫ D.epsilonDagger ▷ tower D b) ≫
          (α_ (torus D) (tower D a) (torus D ≫ tower D b)).hom ≫
            torus D ◁ (towerAdd D a (b + 1)).hom =
      torus D ◁ insertAt D (b + a) a ≫ eqToHom _
    have e := congrArg (fun t => torus D ◁ t) (towerAdd_insertAt a b)
    simp only [whiskerLeft_comp] at e
    refine (Eq.trans ?_ e).trans (congrArg (torus D ◁ insertAt D (b + a) a ≫ ·)
      (torus_eqToHom_tower D (Nat.add_right_comm b a 1)))
    simp only [tower]
    bicategory

/-- The cell which inserts a handle, as an insertion into the row of its component. -/
theorem genusAt_eq_insertAt (a b : ℕ) :
    genusAt D a b = D.unit ◁ insertAt D (b + a) a ▷ D.counit ≫
      eqToHom (surface_congr D (Nat.add_right_comm b a 1)) := by
  rw [← unit_eqToHom_tower D (Nat.add_right_comm b a 1), ← whiskerLeft_comp,
    ← comp_whiskerRight, ← towerAdd_insertAt]
  dsimp only [genusAt, surfaceAdd, surface, tower]
  bicategory

variable {D}

/-- **The place of a handle**: a handle inserted one place further is the one inserted before it
followed by an element of the twists of the component. -/
theorem genusAt_succ (h : D.IsModular) {g i : ℕ} (hi : i ≤ g) :
    D.unit ◁ insertAt D (g + 1) (i + 1) ▷ D.counit =
      D.unit ◁ insertAt D (g + 1) i ▷ D.counit ≫
        (surfaceHom D (g + 2) ((joinAt D (g + 2) (i + 1) (joinTube D h.1))⁻¹ *
          (torusAt D (g + 2) (i + 2) (loopTwist h))⁻¹ *
            torusAt D (g + 2) (i + 1) (loopTwist h) *
              joinAt D (g + 2) (i + 1) (joinTube D h.1))).hom := by
  rw [insertAt_succ_eq h hi, comp_whiskerRight, whiskerLeft_comp]
  rfl

end BordismPresentation.StandardHandle
