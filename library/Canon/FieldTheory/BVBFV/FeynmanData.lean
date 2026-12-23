/-
The Feynman rules that a gauge fixing gives.
-/
import Canon.FieldTheory.BVBFV.FeynmanState
import Canon.FieldTheory.BVBFV.GaugeFixing

/-!
# The Feynman rules of a gauge fixing

For a gauge fixing and dual bases of the two cohomologies of residual fields, the graphs of the
state are evaluated with the representatives of the basis elements and with the propagator.

## Main definitions

* `BVBFV.ResidualBases P`: dual bases of `H(M, ∂₁M)` and `H(M, ∂₂M)`, giving coordinates on the
  residual fields.
* `BVBFV.ResidualBases.gaugeData`: the forms entering the Feynman rules.
-/

open scoped Manifold ContDiff
open Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- **Coordinates on the residual fields**: in each degree `p ≤ d` a basis `[χ_i]` of
`H^p(M, ∂₁M)` and the dual basis `[χ^i]` of `H^(d-p)(M, ∂₂M)`, `∫ χ^i ∧ χ_j = δ` on the closed
representatives chosen by the gauge fixing; the coordinates are `z^i` and `z⁺_i`.

See more: cmr-perturbative-quantum-gauge p.35
Convention: the bases are graded, one for each degree up to `d`; the pairing is computed on the chosen representatives, which on a manifold with boundary is the pairing of the classes by Stokes' theorem. -/
structure ResidualBases (gf : GaugeFixing P) where
  /-- The number of elements in degree `p`. -/
  rank : Fin (n + 2) → ℕ
  /-- The basis of `H^p(M, ∂₁M)`. -/
  basisA : ∀ p : Fin (n + 2), Basis (Fin (rank p)) ℝ (P.cohomologyA p)
  /-- The basis of `H^(d-p)(M, ∂₂M)`. -/
  basisB : ∀ p : Fin (n + 2), Basis (Fin (rank p)) ℝ (P.cohomologyB (n + 1 - p))
  /-- They are dual for the integral. -/
  duality : ∀ p i j,
    P.wedgeIntegral (gf.repB _ (basisB p i)).1.1 (gf.repA _ (basisA p j)).1.1 =
      if i = j then 1 else 0

/-- The forms entering the Feynman rules of a BF-like theory for a gauge fixing in the coordinates
of `c`: the propagator, and the chosen representatives `χ_i` of degree `p` and `χ^i` of degree
`d - p` of the elements of the dual bases, the residual fields being `Σ z^i χ_i` and `Σ z⁺_i χ^i`.

See more: cmr-perturbative-quantum-gauge p.35
See more: cmr-perturbative-quantum-gauge p.50 -/
def ResidualBases.gaugeData {gf : GaugeFixing P} (c : ResidualBases gf) :
    GaugeData n P.M P.N where
  incl := P.incl
  aPart := P.aPart
  Res := Σ p : Fin (n + 2), Fin (c.rank p)
  deg r := r.1
  chi r := (gf.repA _ (c.basisA r.1 r.2)).1.1
  chiDual r := (gf.repB _ (c.basisB r.1 r.2)).1.1
  eta := gf.propagator

end BVBFV
