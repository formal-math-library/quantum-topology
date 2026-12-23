import Canon.Bridge.Proofs.Manifold3.TorusBundle.Coordinates

/-!
# The necklace in space

The first coordinate circle and the rings of the necklace, drawn in space by stereographic
projection, one set for each component.

## Main definitions

* `Canon.TorusNecklace.necklacePiece`: the sets.
-/

noncomputable section

open Set

namespace Canon.TorusNecklace

open SeifertHandle (liftTube)

/-- The set in space of a component of the necklace: the first coordinate circle, or the ring of
the given number. -/
def necklacePiece (m : ℕ) : Option (Fin (2 * m)) → Set (EuclideanSpace ℝ (Fin 3))
  | none => toSphereThree ⁻¹' offCircleᶜ
  | some k => toSphereThree ⁻¹' range fun z : Circle => spherePoint (liftTube m (k : ℕ) (z, 0))

end Canon.TorusNecklace

end
