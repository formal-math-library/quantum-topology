/-
The torus removed by its two holes.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.TubeLantern

/-!
# A torus removed by holes

A cell of `m ≫ T`, with `ε†` opening the torus before it and `ε` closing it after, is a cell of
`m`; loops at its source and at its target leave the holes.

## Main definitions

* `BordismPresentation.MappingClass.holeAfter`: the construction.
-/

universe w v u₁

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.MappingClass

open Planar

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) {X : N.carrier}

/-- A cell of `g ≫ T` with the torus opened before it and closed after it. -/
def holeAfter (g : X ⟶ D.obj) (x : g ≫ torus D ⟶ g ≫ torus D) : g ⟶ g :=
  (ρ_ g).inv ≫ g ◁ D.epsilonDagger ≫ x ≫ g ◁ D.epsilon ≫ (ρ_ g).hom

/-- A loop at the target leaves the holes. -/
theorem holeAfter_outLoop (g : X ⟶ D.obj) (x : g ≫ torus D ⟶ g ≫ torus D)
    (l : 𝟙 D.obj ⟶ 𝟙 D.obj) :
    holeAfter D g (outLoop (g ≫ torus D) l ≫ x) = outLoop g l ≫ holeAfter D g x := by
  simp only [holeAfter]
  calc _ = ((ρ_ g).inv ≫ g ◁ D.epsilonDagger ≫ outLoop (g ≫ torus D) l) ≫ x ≫
        g ◁ D.epsilon ≫ (ρ_ g).hom := by simp
    _ = (outLoop g l ≫ (ρ_ g).inv ≫ g ◁ D.epsilonDagger) ≫ x ≫ g ◁ D.epsilon ≫ (ρ_ g).hom := by
        rw [outLoop_natural_assoc, outLoop_natural]
    _ = _ := by simp

/-- A loop at the source leaves the holes. -/
theorem holeAfter_inLoop (g : X ⟶ D.obj) (x : g ≫ torus D ⟶ g ≫ torus D) (l : 𝟙 X ⟶ 𝟙 X) :
    holeAfter D g (inLoop l (g ≫ torus D) ≫ x) = inLoop l g ≫ holeAfter D g x := by
  simp only [holeAfter]
  calc _ = ((ρ_ g).inv ≫ g ◁ D.epsilonDagger ≫ inLoop l (g ≫ torus D)) ≫ x ≫
        g ◁ D.epsilon ≫ (ρ_ g).hom := by simp
    _ = (inLoop l g ≫ (ρ_ g).inv ≫ g ◁ D.epsilonDagger) ≫ x ≫ g ◁ D.epsilon ≫ (ρ_ g).hom := by
        rw [inLoop_natural_assoc, inLoop_natural]
    _ = _ := by simp

end BordismPresentation.MappingClass
