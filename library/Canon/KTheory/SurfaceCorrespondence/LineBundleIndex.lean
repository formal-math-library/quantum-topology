/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.SurfaceCorrespondence.ConformalBlocks
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Order.Filter.AtTopBot.Defs

/-!
# The index of the line bundles on the moduli of flat connections

With a complex structure on a closed surface the moduli space of flat `G`-connections is a
projective variety, and the line bundles `O(h)` on it are holomorphic.  The index of `O(h)` is its
Euler characteristic, which is the value at zero of its Hilbert polynomial.

## Main definitions

* `KTheory.ConjugationTwisting.lineBundleIndex hG X h`: the index of `O(h)`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter
open scoped Matrix.Norms.L2Operator

namespace KTheory.ConjugationTwisting

/-- The number `i` is the value at zero of the polynomial `p` with `p(n) = f (h + n d)` for all
large `n`, for some `d > 0`. -/
def IsHilbertValue (f : ℕ → ℕ) (h : ℕ) (i : ℤ) : Prop :=
  ∃ (d : ℕ) (p : Polynomial ℚ), 0 < d ∧ (∀ᶠ n : ℕ in atTop, p.eval (n : ℚ) = f (h + n * d)) ∧
    p.eval 0 = i

open Classical in
/-- **The index** of the line bundle `O(h)`, `h ≥ 0`, on the moduli of flat `G`-connections on a
closed surface: its Euler characteristic, the alternating sum of the dimensions of the cohomology
groups `Hᵏ(M, O(h))` of the moduli space `M`, by
`KTheory.ConjugationTwisting.lineBundleIndex_eq_eulerCharacteristic`.  The surface is given with a
complex structure, as the curve `X`, and `M` is the moduli space of semistable `G_ℂ`-bundles on `X`.
There `O(h)` is the direct image of the line bundle on the stack of these bundles.  Both `M` and the
line bundle exist for every curve, by
`FurtherProofs.VerlindeRow.exists_ampleLineBundle_of_isComplexification`.  The index is defined as
the value at zero of the Hilbert polynomial of `O(h)`, the polynomial `p` such that `p(n)` is the
dimension of `H⁰(O(h + n d))` for all large `n`, for some `d > 0`. For proper moduli spaces of
semistable bundles this is the Euler characteristic of the line bundle's cohomology
(`KTheory.ConjugationTwisting.lineBundleIndex_eq_sum_finrank_cohomologyModule`).

See more: teleman-five-lectures-tft p.8; teleman-five-lectures-tft p.9
Convention: for `h ≥ 0`; the Euler characteristic in Hilbert's form, the value at 0 of the Hilbert polynomial, since higher cohomology vanishes after a large ample twist (Serre); every `d > 0` with such a polynomial gives the same value, and one exists for all `G` and `X`, so the default 0 is not used. -/
def lineBundleIndex {n L : Type*} [Fintype n] [DecidableEq n]
    {G : Subgroup (Matrix.unitaryGroup n ℂ)} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsSimple ℂ L]
    {φ : L →ₗ[ℂ] Matrix n n ℂ} (hG : LieAlgebra.IsKilling.IsSimplyConnectedCompactForm
      (G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype) φ)
    (X : Over (Spec (CommRingCat.of ℂ))) [IsSmoothProjectiveCurve X.hom] (h : ℕ) : ℤ :=
  if H : ∃ i, IsHilbertValue (conformalBlockDim hG X) h i then H.choose else 0

end KTheory.ConjugationTwisting

end
