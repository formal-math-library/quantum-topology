import Canon.AlgebraicTopology.Spectrum.Orthogonal.RingSmashProduct
import Canon.Lemmas.ComplementaryLemmas.RingSmash.Generators

/-!
# Maps out of the smash product of two ring spectra

Every element of a smash product `E ∧ Y` of ring spectra is `C · ey` for an orthogonal matrix `C`.
Hence commuting maps of ring spectra `E → R` and `Y → R` extend to a map `E ∧ Y → R`.

## Main definitions

* `ComplementaryLemmas.RingSmashProduct.lift`: this map.
-/

open CategoryTheory OrthogonalSpectrum FurtherNotions

noncomputable section

namespace ComplementaryLemmas

variable {E Y R : OrthogonalRing}

namespace RingSmashProduct

variable (P : RingSmashProduct E Y)

/-- The map `E ∧ Y → R` that commuting maps `f : E → R` and `g : Y → R` of ring spectra give. -/
def lift (hR : HasConvenientLevels R.toMatrixGroupSpectrum) {f : E ⟶ R} {g : Y ⟶ R}
    (hc : Commuting f g) : P.ring ⟶ R :=
  extendMul P.convenient P.inl P.inr P.commuting P.universal hR f g hc

theorem lift_mul (hR : HasConvenientLevels R.toMatrixGroupSpectrum) {f : E ⟶ R} {g : Y ⟶ R}
    (hc : Commuting f g) (n m k : ℕ) (h : n + m = k) (x : E.X n) (y : Y.X m) :
    (P.lift hR hc).f k (P.ring.μ n m k h (P.inl.f n x) (P.inr.f m y)) =
      R.μ n m k h (f.f n x) (g.f m y) :=
  extendMul_mul P.convenient P.inl P.inr P.commuting P.universal hR f g hc n m k h x y

end RingSmashProduct

end ComplementaryLemmas
