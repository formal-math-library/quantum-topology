import Canon.Geometry.Manifold.FlatConnection.SUnModuli
import Mathlib.GroupTheory.SpecificGroups.Quaternion

open FlatConnection

namespace FlatConnection.SUnModuli.Widening.ExtensionGenusOne

/-- Generators of `π̃₁(Σ₁)` sent to `Q₈` (`a ↦ i`, `b ↦ j`, `c ↦ −1`). -/
def q8Gen : Option (Fin 1 × Fin 2) → QuaternionGroup 2 := fun o =>
  o.elim (QuaternionGroup.a 2) fun p =>
    if p.2 = 0 then QuaternionGroup.a 1 else QuaternionGroup.xa 0

/-- `q8Gen` kills the relations of `π̃₁(Σ₁)` (`[i, j] = −1` is central in `Q₈`). -/
theorem q8Gen_rels : ∀ r ∈ surfaceExtensionRels 1, FreeGroup.lift q8Gen r = 1 := by
  intro r hr
  simp [surfaceExtensionRels] at hr
  rcases hr with rfl | hr | hr
  all_goals try subst hr
  all_goals simp [q8Gen, surfaceWord]
  all_goals decide

/-- Widening witness: in genus `1` the central generator of `π̃₁(Σ₁)` is not trivial (its image
in `Q₈` is `−1`), while the source's standing assumption `g ≥ 2` fails at `g = 1`.
Catalogue: qt-con-universal-central-extension-of-the-fundamental-group-of-a-su. -/
theorem centre_genus_one_ne_one :
    SurfaceGroupExtension.centre 1 ≠ 1 ∧ ¬ (2 ≤ 1) := by
  refine ⟨fun h => ?_, by decide⟩
  have := congrArg (PresentedGroup.toGroup q8Gen_rels) h
  rw [map_one] at this
  change PresentedGroup.toGroup q8Gen_rels (PresentedGroup.of none) = 1 at this
  rw [PresentedGroup.toGroup.of] at this
  exact absurd this (by decide)

/-- Generators of `π̃₁(Σ₂)` sent to `Q₈` (`a₁ ↦ i`, `b₁ ↦ j`, `a₂, b₂ ↦ 1`, `c ↦ −1`). -/
def q8GenTwo : Option (Fin 2 × Fin 2) → QuaternionGroup 2 := fun o =>
  o.elim (QuaternionGroup.a 2) fun p =>
    if p.1 = 0 then (if p.2 = 0 then QuaternionGroup.a 1 else QuaternionGroup.xa 0) else 1

/-- `q8GenTwo` kills the relations of `π̃₁(Σ₂)`. -/
theorem q8GenTwo_rels : ∀ r ∈ surfaceExtensionRels 2, FreeGroup.lift q8GenTwo r = 1 := by
  rintro r (rfl | ⟨⟨i, j⟩, rfl⟩)
  · all_goals try simp [q8GenTwo, surfaceWord, List.finRange]
    all_goals decide
  · fin_cases i <;> fin_cases j
    all_goals try simp [q8GenTwo]
    all_goals decide

/-- The printed case: in genus `2`, where the source's assumption `g ≥ 2` holds, the central
generator of `π̃₁(Σ₂)` is not trivial either (its image in `Q₈` is `−1`).
Catalogue: qt-con-universal-central-extension-of-the-fundamental-group-of-a-su. -/
theorem centre_genus_two_ne_one :
    SurfaceGroupExtension.centre 2 ≠ 1 ∧ 2 ≤ 2 := by
  refine ⟨fun h => ?_, le_refl 2⟩
  have := congrArg (PresentedGroup.toGroup q8GenTwo_rels) h
  rw [map_one] at this
  change PresentedGroup.toGroup q8GenTwo_rels (PresentedGroup.of none) = 1 at this
  rw [PresentedGroup.toGroup.of] at this
  exact absurd this (by decide)

end FlatConnection.SUnModuli.Widening.ExtensionGenusOne
