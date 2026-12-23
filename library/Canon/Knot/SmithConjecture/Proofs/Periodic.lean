/-
A periodic diffeomorphism of the 3-sphere fixes only unknots: proof.
-/
import Canon.Bridge.Proofs.SmithConjecture.Main
import Canon.Knot.SmithConjecture.Statements
import Canon.Manifold3.Hyperbolisation.Proofs

/-!
# Periodic maps of the 3-sphere fix only unknots

* `SmithConjecture.isUnknotted_of_forall_fixed_proved`: periodic maps fix only unknots.

The proof does not import that of `SmithConjecture.fixedPoints_isUnknotted_proved`, so that each
can be checked by itself.
-/

open Metric Set
open scoped Manifold ContDiff

namespace SmithConjecture

/-- **The Smith conjecture: periodic maps of the 3-sphere fix only unknots.**

Route: the page, older than the proof, states the claim only; the published proof is the one
collected by Morgan and Bass.  Smith theory gives a power of prime order that fixes exactly the knot
(`Knot.exists_prime_period`).  If the knot is not trivial, the orbit space of its exterior is
irreducible with one boundary torus (`Knot.exists_isPeriodicExterior`).  Where that space, or the
side of an innermost torus in it (`SmithConjecture.exists_smooth_isGeomAtoroidal_side`,
`SmithConjecture.isPeriodicExterior_side`), has no essential torus, Thurston's hyperbolisation of
Haken manifolds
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
theorem isUnknotted_of_forall_fixed_proved
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hor : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) h)
    (hne : ⇑h ≠ id) (n : ℕ) (hn : 2 ≤ n) (hper : (⇑h)^[n] = id)
    (hK : ∀ x ∈ K.carrier, h x = x) :
    (∃ D : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), Manifold3.IsSmoothDisc D K.carrier) ∧
      ∃ γ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        Knot.SmoothAmbientIsotopic (𝓡 3) (K 0) γ ∧ Set.range γ = Knot.sphereUnknot :=
  isUnknotted_of_forall_fixed_of_hyperbolisation
    Manifold3.homeomorph_torusProduct_or_kleinBundle_or_carriesFiniteVolumeStructure_proved
    K h hor hne n hn hper hK

end SmithConjecture
