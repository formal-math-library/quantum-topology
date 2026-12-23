/-
The Jones–Wenzl idempotent is the only element with unit identity coefficient killed by the
generators.
-/
import Canon.TemperleyLieb.JonesWenzl
import Canon.Lemmas.TemperleyLieb.JonesWenzl
import Canon.Lemmas.TemperleyLieb.GenericClassification

/-!
# Recognising the image of the Jones–Wenzl idempotent

An element of a Temperley–Lieb algebra with coefficient `1` at the identity diagram that the
generators annihilate from the left equals every element with coefficient `1` that they
annihilate from the right: the product of the two is each of them. The ring of scalars and the
loop value are arbitrary, so this applies after a change of coefficients, such as the expansion
of rational functions as Laurent series.

## Main results

* `TemperleyLiebB.TL.eq_of_gen_mul_of_mul_gen`: the characterisation.
* `TemperleyLiebB.IsJonesWenzlIdempotent.mapCoeff_eq`: the image of a Jones–Wenzl idempotent
  under a change of coefficients is recognised in this way.
-/

namespace TemperleyLiebB

namespace TL

universe u

variable {k : Type u} [CommRing k] {δ : k} {n : ℕ}

/-- Two elements with coefficient `1` at the identity diagram, one annihilated by the generators
from the left and the other from the right, are equal. -/
theorem eq_of_gen_mul_of_mul_gen {x y : TL k δ n} (hx : eps k δ n x = 1) (hy : eps k δ n y = 1)
    (hxg : ∀ i hi, gen k δ i hi * x = 0) (hyg : ∀ i hi, y * gen k δ i hi = 0) : x = y := by
  have h1 := mul_clasp (P := x) (fun _ hD => basis_mul_eq_zero_of_gen_mul hxg hD) y
  have h2 := clasp_mul (P := y) (fun _ hD => mul_basis_eq_zero_of_mul_gen hyg hD) x
  rw [hy, one_smul] at h1
  rw [hx, one_smul] at h2
  exact h1.symm.trans h2

/-- The coefficient at the identity diagram commutes with a change of coefficients. -/
theorem eps_mapCoeff {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (δ : R) (n : ℕ) {τ : S}
    (hτ : φ δ = τ) (x : TL R δ n) :
    eps S τ n (mapCoeff φ δ n hτ x) = φ (eps R δ n x) :=
  rfl

/-- A change of coefficients sends a generator to the generator. -/
theorem mapCoeff_gen {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (δ : R) {n : ℕ} {τ : S}
    (hτ : φ δ = τ) (i : ℕ) (hi : i + 1 < n) :
    mapCoeff φ δ n hτ (gen R δ i hi) = gen S τ i hi :=
  mapCoeff_basis φ δ n hτ _

end TL

/-- An element with coefficient `1` at the identity diagram that the generators annihilate from
the left is the image of every Jones–Wenzl idempotent under a change of coefficients. -/
theorem IsJonesWenzlIdempotent.mapCoeff_eq {R S : Type} [CommRing R] [CommRing S] {δ : R} {τ : S}
    {n : ℕ} {p : TL R δ n} (hp : IsJonesWenzlIdempotent p) (φ : R →+* S) (hτ : φ δ = τ)
    {x : TL S τ n} (hx : TL.eps S τ n x = 1) (hxg : ∀ i hi, TL.gen S τ i hi * x = 0) :
    TL.mapCoeff φ δ n hτ p = x := by
  refine (TL.eq_of_gen_mul_of_mul_gen hx ?_ hxg fun i hi => ?_).symm
  · rw [TL.eps_mapCoeff, ((isInternalClasp_iff_isJonesWenzlIdempotent p).2 hp).1, map_one]
  · rw [← TL.mapCoeff_gen φ δ hτ i hi, ← map_mul, (hp.2.2 i hi).2, map_zero]

end TemperleyLiebB
