/-
The Hopf triplets of a morphism out of a Drinfeld double and of a quasitriangular Hopf algebra.
-/
import Canon.Lemmas.Hopf.DoubleTripletMaps

/-!
# Triplets from Drinfeld doubles

Let `H` and `K` be finite-dimensional Hopf algebras over a field `k` and `φ : D(H) → K` a
morphism of bialgebras.  Chaidez, Cotler and Cui attach to `φ` the three Hopf algebras
`H*cop,op`, `Hcop`, `K*` with the evaluation, with `(h, p) ↦ p (φ h)` and with
`(p, q) ↦ p (φ q)`.  A universal R-matrix `R` on `H` gives the case `K = H`,
`φ (q ⊗ h) = (q ⊗ id) R * h`, with third pairing `(p, q) ↦ (q ⊗ p) R`.

The co-opposite is `Hopf.Cop`, and the opposite co-opposite is `Hopf.OpCop`.

## Main definitions

* `Hopf.doubleTriplet φ`: the triplet of `φ`.
* `Hopf.quasitriangularTriplet hR`: the triplet of a universal R-matrix.
-/

open TensorProduct

noncomputable section

namespace Hopf

universe u

variable {k H K : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
  [Ring K] [HopfAlgebra k K] [FiniteDimensional k K]

/-- The **Hopf triplet of a morphism `φ : D(H) → K`** of bialgebras: the three Hopf algebras
`H*cop,op`, `Hcop`, `K*`, in this cyclic order, with the evaluation `(q, h) ↦ q h`, with
`(h, p) ↦ p (φ h)` through the inclusion of `H` in `D(H)` and with `(p, q) ↦ p (φ q)` through
the inclusion of the forms on `H` in `D(H)`.

See more: ccc-4-manifold-invariants p.68
See more: ccc-4-manifold-invariants p.25
Convention: a morphism of bialgebras, which between Hopf algebras is a morphism of Hopf algebras; no semisimplicity is asked. -/
def doubleTriplet (φ : DrinfeldDouble k H →ₐc[k] K) : Triplet k :=
  Triplet.of evalPairing
    (rightPairing ((φ : DrinfeldDouble k H →ₗ[k] K) ∘ₗ DrinfeldDouble.inr k H))
    (leftPairing ((φ : DrinfeldDouble k H →ₗ[k] K) ∘ₗ DrinfeldDouble.inl k H))
    (isTriplet_doubleRestrictions φ)

/-- The **Hopf triplet of a quasitriangular Hopf algebra `(H, R)`**: the three Hopf algebras
`H*cop,op`, `Hcop`, `H*`, in this cyclic order, with the evaluation `(q, h) ↦ q h`, the
evaluation `(h, p) ↦ p h`, and `(p, q) ↦ p ((q ⊗ id) R) = (q ⊗ p) R`.  It is the triplet of
the morphism `q ⊗ h ↦ (q ⊗ id) R * h` from the double of `H` to `H`.

See more: ccc-4-manifold-invariants p.27
See more: ccc-4-manifold-invariants p.26 -/
def quasitriangularTriplet {R : H ⊗[k] H} (hR : IsUniversalRMatrix k R) : Triplet k :=
  Triplet.of evalPairing (rightPairing LinearMap.id) (leftPairing (evalFst k H R))
    hR.isTriplet_evalFst

end Hopf
