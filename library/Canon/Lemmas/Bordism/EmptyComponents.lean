/-
The empty manifold has no components.
-/
import Canon.Bordism.Empty

/-!
# The components of the empty manifold

The empty closed manifold has no connected components.
-/

namespace BordismB

/-- The empty manifold has no components. -/
instance isEmpty_connectedComponents_empty :
    IsEmpty (ConnectedComponents (ClosedOrientedManifold.empty 1).carrier) :=
  ⟨fun c => by
    obtain ⟨x, -⟩ := ConnectedComponents.surjective_coe c
    exact isEmptyElim x⟩

end BordismB
