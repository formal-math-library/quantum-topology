import Canon.Bordism.CobBicat
import Canon.Lemmas.Bordism.CollarUnique

/-!
# The oriented bordism bicategory and the choice of collars

The 1-morphisms of the oriented bordism bicategory are bordisms with collars.  Other collars on the
same bordism give an isomorphic 1-morphism.

## Main results

* `Oriented.CobBicat.nonempty_iso_of_boundary`
-/

open CategoryTheory
open scoped Manifold ContDiff

namespace Oriented.CobBicat

variable {m : ℕ} {X Y : CobBicat m}

/-- **The collars of an oriented bordism do not matter** in the bordism bicategory: two bordisms
with an orientation-preserving diffeomorphism that respects the identifications of their ends are
isomorphic, whatever their collars. -/
theorem nonempty_iso_of_boundary {f g : X ⟶ Y}
    (ψ : BordismB.carrier f ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ BordismB.carrier g)
    (hψ : (BordismB.orientation f).Preserves (BordismB.orientation g) ψ)
    (hin : ∀ x, ψ (BordismB.inCollar f (Manifold.halfLineMk 0, x)) =
      BordismB.inCollar g (Manifold.halfLineMk 0, x))
    (hout : ∀ y, ψ (BordismB.outCollar f (Manifold.halfLineMk 0, y)) =
      BordismB.outCollar g (Manifold.halfLineMk 0, y)) : Nonempty (f ≅ g) :=
  (BordismB.equiv_of_boundary (M := X.as) (N := Y.as) (W := f) (W' := g) ψ hψ hin hout).elim
    fun φ h => ⟨mapCyl ⟨φ, h.1, h.2.1, h.2.2⟩⟩

end Oriented.CobBicat
