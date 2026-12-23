import Canon.Bordism.Unoriented.SquareCell
import Canon.Lemmas.Bordism.Unoriented.CollarUnique

/-!
# The bordism bicategory and the choice of collars

The 1-morphisms of the bordism bicategory are bordisms with collars.  Other collars on the same
bordism give an isomorphic 1-morphism.

## Main results

* `Unoriented.CobBicat.nonempty_iso_of_boundary`
-/

open CategoryTheory
open scoped Manifold ContDiff

namespace Unoriented.CobBicat

variable {m : ℕ} {X Y : CobBicat m}

/-- **The collars of a bordism do not matter** in the bordism bicategory: two bordisms with a
diffeomorphism that respects the identifications of their ends are isomorphic, whatever their
collars.  So a choice of one collar for each end of each bordism gives the same bicategory up to
equivalence. -/
theorem nonempty_iso_of_boundary {f g : X ⟶ Y}
    (ψ : BordismB.carrier f ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ BordismB.carrier g)
    (hin : ∀ x, ψ (BordismB.inCollar f (Manifold.halfLineMk 0, x)) =
      BordismB.inCollar g (Manifold.halfLineMk 0, x))
    (hout : ∀ y, ψ (BordismB.outCollar f (Manifold.halfLineMk 0, y)) =
      BordismB.outCollar g (Manifold.halfLineMk 0, y)) : Nonempty (f ≅ g) :=
  (BordismB.equiv_of_boundary (M := X) (N := Y) (W := f) (W' := g) ψ hin hout).elim fun φ h =>
    ⟨mapCyl ⟨φ, h.1, h.2⟩⟩

end Unoriented.CobBicat
