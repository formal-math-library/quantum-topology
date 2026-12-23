/-
The orientation reversal of marked surfaces and of their morphisms.
-/
import Canon.Bordism.MarkedMorphism
import Canon.Lemmas.Bordism.IntegralLagrangianSum
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# The orientation reversal of marked surfaces and of their morphisms

A marked surface `Σ` has an orientation reversal `-Σ`: the same surface with the opposite
orientation, and the same marked points, tangent rays and Lagrangian subgroup.  A morphism
`(f, s)` from `Σ₁` to `Σ₂` has the orientation reversal `(f, -s)` from `-Σ₁` to `-Σ₂`: the
class `f` is kept, a diffeomorphism which preserves the orientations preserving the opposite
orientations as well, and the integer changes its sign, as Wall's triple index does, so that
the reversal of a composite is the composite of the reversals.  In the modular functors of
Walker and of Andersen and Ueno the space of `-Σ` is the dual of the space of `Σ`.

## Main definitions

* `BordismB.MarkedSurface.Morphism.reverse f`: the orientation reversal `(f, -s)` of a morphism
  `(f, s)` of marked surfaces, from `-Σ₁` to `-Σ₂`.
* `BordismB.MarkedSurface.opposite S`: the orientation reversal `-Σ` of the marked surface `S`.
* `BordismB.MarkedSurface.Morphism.MarkedDiffeo.reverse f`: a diffeomorphism of marked surfaces,
  seen between the orientation reversals.
-/

open scoped Manifold ContDiff

namespace BordismB

/-- The orientation reversal `-Σ` of a marked surface `Σ = (Σ, P, V, L)`: the surface `Σ` with
the opposite orientation, with the same marked points, the same tangent rays at them and the
same Lagrangian subgroup.

Reversing the orientation changes the sign of the intersection pairing, so a subgroup is
Lagrangian for both orientations or for none. -/
noncomputable def MarkedSurface.opposite (S : MarkedSurface) : MarkedSurface where
  surface := S.surface.reverse
  points := S.points
  ray := S.ray
  lagrangian := S.lagrangian
  isIntegralLagrangian := S.isIntegralLagrangian.reverse

namespace MarkedSurface

variable {S₁ S₂ : MarkedSurface}

/-- A diffeomorphism of marked surfaces from `S₁` to `S₂`, seen as a diffeomorphism of marked
surfaces from the orientation reversal of `S₁` to the orientation reversal of `S₂`: the same
map, which preserves the opposite orientations and carries the same marked points and rays. -/
def Morphism.MarkedDiffeo.reverse (f : Morphism.MarkedDiffeo S₁ S₂) :
    Morphism.MarkedDiffeo S₁.opposite S₂.opposite :=
  ⟨f.1, Manifold.Orientation.preserves_neg_neg_iff.2 f.2.1, f.2.2⟩

/-- An isotopy of diffeomorphisms of marked surfaces is an isotopy between the orientation
reversals: the same family. -/
theorem Morphism.Isotopic.reverse {f g : Morphism.MarkedDiffeo S₁ S₂}
    (h : Morphism.Isotopic f g) : Morphism.Isotopic f.reverse g.reverse := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  exact ⟨fun t => (F t).reverse, hF, rfl, rfl⟩

/-- The **orientation reversal** `-f = (f, -s) : -Σ₁ → -Σ₂` of a morphism of marked surfaces
`f = (f, s) : Σ₁ → Σ₂`.  Here `-Σ` is the orientation reversal of a marked surface `Σ`: the
surface `Σ` with the opposite orientation and the same marked points, tangent rays and
Lagrangian subgroup.  The morphism `-f` has the isotopy class of the diffeomorphisms of the
class of `f`, each of which is a diffeomorphism of marked surfaces from `-Σ₁` to `-Σ₂`, and
the opposite integer `-s`.

See more: andersen-ueno-rt-from-cft p.5
See more: andersen-ueno-rt-from-cft p.5
Convention: `-Σ` keeps the marked points, the rays and the Lagrangian subgroup, which is Lagrangian for the opposite orientation too, the pairing changing its sign; the class of `-f` is that of the same maps, which are diffeomorphisms of marked surfaces from `-Σ₁` to `-Σ₂`, with the same isotopies. -/
def Morphism.reverse (f : Morphism S₁ S₂) : Morphism S₁.opposite S₂.opposite where
  isotopyClass := Quot.map Morphism.MarkedDiffeo.reverse (fun _ _ h => h.reverse) f.isotopyClass
  weight := -f.weight

end MarkedSurface

end BordismB
