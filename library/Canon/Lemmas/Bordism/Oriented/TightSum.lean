/-
The canonical oriented diffeomorphisms of disjoint unions, as tight morphisms of bordisms.
-/
import Canon.Lemmas.Bordism.Oriented.CompanionCell
import Canon.Bordism.TensorFunctor

/-!
# The canonical diffeomorphisms of disjoint unions, with their orientation

The associativity, the symmetry and the two unit diffeomorphisms of disjoint unions of closed
oriented manifolds preserve orientation, so each is a tight morphism of the companion system of
the oriented bordism bicategory.

## Main definitions

* `Oriented.CobBicat.Tight.sumAssoc`, `sumComm`, `emptySum`, `sumEmpty`.
-/

open scoped ContDiff

namespace Oriented

noncomputable section

open BordismB

namespace CobBicat

variable {m : ℕ}

/-- The empty manifold, as an object of the bordism bicategory. -/
abbrev emptyObj (m : ℕ) : CobBicat m :=
  ClosedOrientedManifold.empty m

/-- `(X ⊔ Y) ⊔ Z ≃ X ⊔ (Y ⊔ Z)`, as a tight morphism. -/
abbrev Tight.sumAssoc (X Y Z : CobBicat m) : Tight ((X.sum Y).sum Z) (X.sum (Y.sum Z)) :=
  ⟨ClosedOrientedManifold.sumAssoc X.as Y.as Z.as,
    ClosedOrientedManifold.preserves_sumAssoc X.as Y.as Z.as⟩

/-- `X ⊔ Y ≃ Y ⊔ X`, as a tight morphism. -/
abbrev Tight.sumComm (X Y : CobBicat m) : Tight (X.sum Y) (Y.sum X) :=
  ⟨ClosedOrientedManifold.sumComm X.as Y.as, ClosedOrientedManifold.preserves_sumComm X.as Y.as⟩

/-- `∅ ⊔ X ≃ X`, as a tight morphism. -/
abbrev Tight.emptySum (X : CobBicat m) : Tight ((emptyObj m).sum X) X :=
  ⟨ClosedOrientedManifold.emptySum X.as, ClosedOrientedManifold.preserves_emptySum X.as⟩

/-- `X ⊔ ∅ ≃ X`, as a tight morphism. -/
abbrev Tight.sumEmpty (X : CobBicat m) : Tight (X.sum (emptyObj m)) X :=
  ⟨ClosedOrientedManifold.sumEmpty X.as, ClosedOrientedManifold.preserves_sumEmpty X.as⟩

end CobBicat

end

end Oriented
