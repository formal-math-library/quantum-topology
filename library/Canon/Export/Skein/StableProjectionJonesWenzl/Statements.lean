/-
The projections of stable Temperley–Lieb tangles are the Jones–Wenzl idempotents.
-/
import Canon.Export.Skein.StableProjection
import Canon.TemperleyLieb.JonesWenzl

/-!
# Stable projections and Jones–Wenzl idempotents

The statement that the canonical projections of stable tangles are the images of the Jones–Wenzl
idempotents.
-/

open TemperleyLiebB

namespace Export

/-- **The stable projections are the Jones–Wenzl idempotents.**  Let the loop value be
`δ = -(q + q⁻¹)`, minus the quantum integer 2.  Then for every `n` the `n`-th projection of
stable tangles is the image of the `n`-th Jones–Wenzl idempotent of the Temperley–Lieb algebra;
for `n = 0` and `n = 1` both are the identity, and from `2` on the projections satisfy Wenzl's
recursion with the Chebyshev values at `δ` and the last generator.

Catalogue: qt-thm-w-export-projection-stablestrands
Convention: any commutative ring with a unit `q`; where a quantum integer is not invertible both recursions take the value 0 for its inverse, as `TemperleyLiebB.jonesWenzl` does. -/
theorem projection_stableStrands {k : Type*} [CommRing k] (q : kˣ) :
    let δ : k := -QuantumGroup.qInt q 2
    (∀ n, stableProjection k q n = StableTangle.of k δ n (jonesWenzl k δ n)) ∧
      (stableProjection k q 0 = 1 ∧ StableTangle.of k δ 0 (jonesWenzl k δ 0) = 1) ∧
      (stableProjection k q 1 = 1 ∧ StableTangle.of k δ 1 (jonesWenzl k δ 1) = 1) ∧
      ∀ n : ℕ, stableProjection k q (n + 2) = stableProjection k q (n + 1) -
        ((Polynomial.Chebyshev.S k n).eval δ *
            Ring.inverse ((Polynomial.Chebyshev.S k (n + 1)).eval δ)) •
          (stableProjection k q (n + 1) *
            StableTangle.of k δ (n + 2) (TL.gen k δ n (Nat.lt_succ_self (n + 1))) *
            stableProjection k q (n + 1)) :=
  sorry

end Export
