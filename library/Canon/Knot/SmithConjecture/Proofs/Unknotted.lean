/-
The fixed circle of a periodic diffeomorphism of the 3-sphere is unknotted: proof.
-/
import Canon.Bridge.Proofs.SmithConjecture.Main
import Canon.Knot.SmithConjecture.Statements
import Canon.Manifold3.Hyperbolisation.Proofs

/-!
# The Smith conjecture

* `SmithConjecture.fixedPoints_isUnknotted_proved`: the fixed circle is unknotted.
-/

open Metric Set
open scoped Manifold ContDiff

namespace SmithConjecture

/-- **The Smith conjecture: the fixed circle of a periodic map of the 3-sphere is unknotted.**

Route: the page quotes the theorem; the published proof is the one collected by Morgan and Bass.
The fixed set is a knot by Smith theory (`SmithConjecture.fixedPoints_isKnot_proved`), and a power
of prime order fixes exactly that knot (`Knot.exists_prime_period`).  If the knot is not trivial,
the orbit space of its exterior is irreducible with one boundary torus
(`Knot.exists_isPeriodicExterior`).  Where that space, or the side of an innermost torus in it
(`SmithConjecture.exists_smooth_isGeomAtoroidal_side`, `SmithConjecture.isPeriodicExterior_side`),
has no essential torus, Thurston's hyperbolisation of Haken manifolds
(`Manifold3.homeomorph_torusProduct_or_kleinBundle_or_carriesFiniteVolumeStructure_proved`) gives a
representation that is parabolic on the boundary (`SmithConjecture.exists_parabolic_representation`)
and so a closed incompressible surface (`SmithConjecture.exists_closed_surface_of_parabolic`).  By
the equivariant loop theorem (`SmithConjecture.exists_equivariant_disc`) such a surface is a torus
(`SmithConjecture.exists_torus_preimage`), and there is none
(`SmithConjecture.false_of_reduced_surface`).

Departures: Bass's theorem on finitely generated subgroups of `GL₂(ℂ)` is replaced by an action on
the tree of `SL₂` over a field with a `p`-adic valuation
(`CharacterVariety.exists_tree_action_of_parabolic`), and the minimal surfaces of Meeks and Yau by
discs of least weight and energy in a triangulation. -/
theorem fixedPoints_isUnknotted_proved
    (h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hor : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) h)
    (n : ℕ) (hn : 1 ≤ n) (hper : (⇑h)^[n] = id) (hne : ⇑h ≠ id)
    (hfix : (Function.fixedPoints h).Nonempty) :
    (∃ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        K.carrier = Function.fixedPoints h) ∧
      (∃ g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        g '' Function.fixedPoints h = Knot.sphereUnknot) ∧
      ∃ D : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        Manifold3.IsSmoothDisc D (Function.fixedPoints h) :=
  fixedPoints_isUnknotted_of_hyperbolisation
    Manifold3.homeomorph_torusProduct_or_kleinBundle_or_carriesFiniteVolumeStructure_proved
    h hor n hn hper hne hfix

end SmithConjecture
