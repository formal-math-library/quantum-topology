/-
The points of a family of surfaces over a point of the symplectisation.
-/
import Canon.EmbeddedContact.Index

/-!
# Points of a family of surfaces

## Main definition

* `EmbeddedContact.fibre u q`: the points of the punctured surfaces `u k` over `q`.
-/

namespace EmbeddedContact

/-- The points of the punctured surfaces `u k` which are mapped to `q`. -/
def fibre {M K : Type*} (u : K → Parametrisation M) (q : ℝ × M) : Set (Σ k, (u k).Domain) :=
  {r | r.2 ∈ (u r.1).interior ∧ (u r.1).map r.2 = q}

end EmbeddedContact
