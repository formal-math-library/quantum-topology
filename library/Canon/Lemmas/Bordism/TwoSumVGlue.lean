/-
The disjoint union of oriented bordisms between bordisms interchanges with the vertical gluing,
whatever the sides of the summands.
-/
import Canon.Lemmas.Bordism.CylinderReparam
import Canon.Lemmas.Bordism.TwoSumGluing
import Canon.Lemmas.Bordism.TwoVGlue
import Canon.Lemmas.Bordism.Unoriented.TwoCylinderGluing

/-!
# Vertical gluings of disjoint unions of oriented bordisms between bordisms

A vertical gluing of two oriented bordisms between bordisms stacks the sides of the two pieces
in the sides of the whole by two maps of the segment, which the gluing does not prescribe.  The
disjoint union of two vertical gluings is a vertical gluing of the disjoint unions as soon as
both use the same pair of maps (`BordismB.TwoBordism.IsVerticalGluing.sum_of_sides`).  A
vertical gluing exists for every identification of two stacked segments with one
(`BordismB.TwoBordism.exists_isVerticalGluing_isVGluing`), so any two pairs of bordisms have
vertical gluings which use the same pair.

## Main results

* `BordismB.TwoBordism.exists_isVerticalGluing_sum`: any two pairs of bordisms which share a
  face have vertical gluings whose disjoint union, with the disjoint unions of the maps, is a
  vertical gluing of the disjoint unions.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismB

namespace TwoBordism

variable {m : ℕ} {M N M' N' : ClosedOrientedManifold m} {S T U : BordismB M N}
  {S' T' U' : BordismB M' N'}

/-- **Vertical gluings of two pairs of bordisms whose disjoint union is a vertical gluing.**
Let `W₁`, `W₂` be oriented bordisms between bordisms which share a face, and `W₁'`, `W₂'` two
more, with other sides.  Then there are a vertical gluing `X` of `W₁` and `W₂` and a vertical
gluing `X'` of `W₁'` and `W₂'` such that `X ⊔ X'`, with the disjoint unions of the maps, is a
vertical gluing of `W₁ ⊔ W₁'` and `W₂ ⊔ W₂'`: both stack the sides by the same maps of the
segment. -/
theorem exists_isVerticalGluing_sum (W₁ : TwoBordism S T) (W₂ : TwoBordism T U)
    (W₁' : TwoBordism S' T') (W₂' : TwoBordism T' U') :
    ∃ (X : TwoBordism S U) (j₁ : W₁.carrier → X.carrier) (j₂ : W₂.carrier → X.carrier)
      (X' : TwoBordism S' U') (j₁' : W₁'.carrier → X'.carrier)
      (j₂' : W₂'.carrier → X'.carrier),
      IsVerticalGluing W₁ W₂ X j₁ j₂ ∧ IsVerticalGluing W₁' W₂' X' j₁' j₂' ∧
        IsVerticalGluing (W₁.sum W₁') (W₂.sum W₂') (X.sum X') (Sum.map j₁ j₁')
          (Sum.map j₂ j₂') := by
  obtain ⟨σ, hσ⟩ := exists_isCollarShift
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  obtain ⟨X, j₁, j₂, h, hV⟩ := exists_isVerticalGluing_isVGluing
    (k₁ := stackLower σ) (k₂ := stackUpper β)
    (Unoriented.BordismB.isGluing_cylinder_stack M.forget hσ hβ)
    (Unoriented.BordismB.isGluing_cylinder_stack N.forget hσ hβ) W₁ W₂
  obtain ⟨X', j₁', j₂', h', hV'⟩ := exists_isVerticalGluing_isVGluing
    (k₁ := stackLower σ) (k₂ := stackUpper β)
    (Unoriented.BordismB.isGluing_cylinder_stack M'.forget hσ hβ)
    (Unoriented.BordismB.isGluing_cylinder_stack N'.forget hσ hβ) W₁' W₂'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ε, hε, hM₁, hM₂, hN₁, hN₂⟩ := id hV
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ε', hε', hM₁', hM₂', hN₁', hN₂'⟩ := id hV'
  exact ⟨X, j₁, j₂, X', j₁', j₂', h, h', h.sum_of_sides h' (stackLower σ) (stackUpper β)
    ⟨ε, hε, fun t u x ht => ⟨hM₁ (t, (cylinderDiffeomorph M).symm (u, x)) ht,
        hM₂ (t, (cylinderDiffeomorph M).symm (u, x)) ht⟩,
      fun t u y ht => ⟨hN₁ (t, (cylinderDiffeomorph N).symm (u, y)) ht,
        hN₂ (t, (cylinderDiffeomorph N).symm (u, y)) ht⟩⟩
    ⟨ε', hε', fun t u x ht => ⟨hM₁' (t, (cylinderDiffeomorph M').symm (u, x)) ht,
        hM₂' (t, (cylinderDiffeomorph M').symm (u, x)) ht⟩,
      fun t u y ht => ⟨hN₁' (t, (cylinderDiffeomorph N').symm (u, y)) ht,
        hN₂' (t, (cylinderDiffeomorph N').symm (u, y)) ht⟩⟩⟩

end TwoBordism

end BordismB
