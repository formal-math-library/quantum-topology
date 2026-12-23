/-
Exteriors of the axes of periodic maps, seen on the space of orbits.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.Setup
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.OfAction

/-!
# Periodic exteriors

The orbit space of the exterior of an invariant tube about the fixed circle of a map of prime
order `p` of a simply connected closed 3-manifold is a toral piece with one torus as boundary. A
peripheral element `m`, the image of a meridian divided by `p`, is sent to a generator by a
homomorphism to `ℤ/p` whose kernel is the normal closure of `m ^ p`: filling the cover gives back
a simply connected manifold. Nothing else is kept.

## Main definitions

* `SmithConjecture.IsPeriodicExterior`: the predicate.
-/

open Set NormalSurfaces.TorusUniqueness
open scoped Manifold

namespace SmithConjecture

/-- A toral piece bounded by one torus, with a peripheral element `m` and a homomorphism to `ℤ/p`
sending `m` to a generator, with the normal closure of `m ^ p` as kernel. -/
structure IsPeriodicExterior (M : Type) [TopologicalSpace M] (p : ℕ) : Prop where
  prime : p.Prime
  isToralPiece : IsToralPiece M
  nonempty_torus : Nonempty (Canon.manifoldBoundary 3 M ≃ₜ Canon.Torus)
  exists_meridian : ∃ (b : Canon.manifoldBoundary 3 M)
    (a : FundamentalGroup (Canon.manifoldBoundary 3 M) b)
    (φ : FundamentalGroup M (b : M) →* Multiplicative (ZMod p)),
    let m := FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Canon.manifoldBoundary 3 M, M)) b a
    φ m = Multiplicative.ofAdd 1 ∧ φ.ker = Subgroup.normalClosure {m ^ p}

end SmithConjecture
