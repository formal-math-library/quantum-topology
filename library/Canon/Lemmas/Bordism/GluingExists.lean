/-
The cylinder on a closed manifold has a gluing with itself.
-/
import Canon.Bordism.Cylinder
import Canon.Bordism.Empty
import Canon.Bordism.Glue

/-!
# A gluing of two bordisms in every dimension

Notions that are stated for every gluing of two bordisms are tested on one: the cylinder on a
closed oriented manifold is a bordism from the manifold to itself, so that it can be glued to
itself.

## Main results

* `BordismB.exists_isGluing_cylinder`: the cylinder on a closed oriented manifold has a gluing
  with itself.
* `BordismB.exists_cylinder_isGluing`: in every dimension there is a closed oriented manifold
  whose cylinder has a gluing with itself.
-/

namespace BordismB

/-- The cylinder on a closed oriented manifold has a gluing with itself. -/
theorem exists_isGluing_cylinder {m : ℕ} (M : ClosedOrientedManifold m) :
    ∃ (Z : BordismB M M) (j₁ j₂ : (cylinder M).carrier → Z.carrier),
      IsGluing (cylinder M) (cylinder M) Z j₁ j₂ :=
  exists_isGluing (cylinder M) (cylinder M)

/-- In every dimension there is a closed oriented manifold, the empty one, whose cylinder has
a gluing with itself. -/
theorem exists_cylinder_isGluing (m : ℕ) :
    ∃ (M : ClosedOrientedManifold m) (Z : BordismB M M)
      (j₁ j₂ : (cylinder M).carrier → Z.carrier), IsGluing (cylinder M) (cylinder M) Z j₁ j₂ :=
  ⟨ClosedOrientedManifold.empty m, exists_isGluing_cylinder _⟩

end BordismB
