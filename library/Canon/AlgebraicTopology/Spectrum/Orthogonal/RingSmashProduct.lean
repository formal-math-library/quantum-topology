import Canon.AlgebraicTopology.Spectrum.Orthogonal.SmashProduct
import Canon.FurtherNotions.CommutativeRingSpectrum

/-!
# Smash products of orthogonal ring spectra

The smash product `E ∧ Y` of two ring spectra is a ring spectrum with the product
`(e ∧ y)(e' ∧ y') = ee' ∧ yy'`, up to the order of the coordinates.

## Main definitions

* `ComplementaryLemmas.RingSmashProduct`: smash products of ring spectra.
-/

open CategoryTheory OrthogonalSpectrum FurtherNotions

namespace ComplementaryLemmas

/-- Two maps `f : E → R` and `g : Y → R` of orthogonal ring spectra commute: `f(x)g(y)` and
`g(y)f(x)` agree up to the exchange of the two blocks of coordinates. -/
def Commuting {E Y R : OrthogonalRing} (f : E ⟶ R) (g : Y ⟶ R) : Prop :=
  ∀ n m k (h : n + m = k) (h' : m + n = k) x y, R.μ n m k h (f.f n x) (g.f m y) =
    R.act k (blockSwap n m k h) (R.μ m n k h' (g.f m y) (f.f n x))

/-- A smash product `E ∧ Y` of two orthogonal ring spectra, as a ring spectrum with commuting maps
of ring spectra `E → E ∧ Y` and `Y → E ∧ Y`. The products `e · y` of the images of elements form a
smash product of the spectra `E` and `Y`: they are universal among the bimorphisms from `(E, Y)`.

So `E ∧ Y` has the product `(e · y)(e' · y') = ee' · yy'`, up to the order of the coordinates.
See more: Schwede, Symmetric spectra, p. 386, prose. -/
structure RingSmashProduct (E Y : OrthogonalRing) where
  /-- The ring spectrum `E ∧ Y`. -/
  ring : OrthogonalRing
  convenient : HasConvenientLevels ring.toMatrixGroupSpectrum
  /-- The map `e ↦ e ∧ 1`. -/
  inl : E ⟶ ring
  /-- The map `y ↦ 1 ∧ y`. -/
  inr : Y ⟶ ring
  commuting : Commuting inl inr
  universal : ∀ Z : OrthogonalSpectrum.{0}, HasConvenientLevels Z →
    ∀ b : Bimorphism E.toMatrixGroupSpectrum Y.toMatrixGroupSpectrum Z,
      ∃! φ : ring.toMatrixGroupSpectrum ⟶ Z, ∀ n m k h x y,
        φ.f k (ring.μ n m k h (inl.f n x) (inr.f m y)) = b.map n m k h x y

end ComplementaryLemmas
