/-
The localisation of the crossed product of the quantum torus at nonzero polynomials in `X`.
-/
import Canon.DAHA.RankOne.CrossedProduct
import Canon.Lemmas.DAHA.RankOne.PolynomialsInX
import Mathlib.RingTheory.OreLocalization.Ring

/-!
# The rank-one algebra of q-difference operators

Over a domain the nonzero Laurent polynomials in `X` form an Ore set of the crossed product
`A_q ⋊ ℤ/2`; inverting them gives the algebra `D_q` in which the Demazure–Lusztig operators live.

## Main definitions

* `DAHA.RankOne.polynomialsInX q`: the Ore set.
* `DAHA.RankOne.DifferenceAlgebra R q`: the localisation `D_q`.
* `DAHA.RankOne.toDifferenceAlgebra q`: the map from the crossed product.
* `DAHA.RankOne.overPolynomial q f`: the fraction `1 / f(X)`.
-/

open Skein LaurentPolynomial

noncomputable section

namespace DAHA.RankOne

variable {R : Type*} [CommRing R] [IsDomain R] (q : Rˣ)

/-- The nonzero Laurent polynomials in `X`, as a multiplicative subset of the crossed product.

See more: berest-samuelson-double-affine-hecke p.17
Convention: Laurent polynomials with coefficients in the ring R, a domain. -/
def polynomialsInX : Submonoid (CrossedProduct R q) :=
  (nonZeroDivisors R[T;T⁻¹]).map (evalX q)

theorem mem_polynomialsInX_iff {a : CrossedProduct R q} :
    a ∈ polynomialsInX q ↔ ∃ f : R[T;T⁻¹], f ≠ 0 ∧ evalX q f = a := by
  simp [polynomialsInX, Submonoid.mem_map]

/-- The nonzero Laurent polynomials in `X` form a left Ore set. -/
instance instOreSetPolynomialsInX : OreLocalization.OreSet (polynomialsInX q) :=
  have key (a : CrossedProduct R q) (s : polynomialsInX q) :
      ∃ (b : CrossedProduct R q) (s' : polynomialsInX q), (s' : CrossedProduct R q) * a = b * s := by
    obtain ⟨f, hf, hs⟩ := (mem_polynomialsInX_iff q).1 s.2
    obtain ⟨g, b, hg, e⟩ := exists_evalX_mul_eq q a f hf
    exact ⟨b, ⟨_, (mem_polynomialsInX_iff q).2 ⟨g, hg, rfl⟩⟩, by rw [← hs]; exact e⟩
  { ore_right_cancel := fun a b s h => by
      obtain ⟨f, hf, hs⟩ := (mem_polynomialsInX_iff q).1 s.2
      rw [← hs] at h
      exact ⟨1, congrArg _ (sub_eq_zero.1
        (eq_zero_of_mul_evalX_eq_zero q hf (by rw [sub_mul, h, sub_self])))⟩
    oreNum := fun a s => (key a s).choose
    oreDenom := fun a s => (key a s).choose_spec.choose
    ore_eq := fun a s => (key a s).choose_spec.choose_spec }

variable (R)

/-- The algebra `D_q`: the crossed product `A_q ⋊ ℤ/2` localised at all nonzero Laurent
polynomials in `X`. A left module over the crossed product gives by the same localisation a
left module over `D_q`.

See more: berest-samuelson-double-affine-hecke p.17
Convention: coefficients in any domain R, the polynomials that are inverted having coefficients in R; fractions are left fractions. -/
abbrev DifferenceAlgebra : Type _ :=
  OreLocalization (polynomialsInX q) (CrossedProduct R q)

variable {R}

/-- The canonical map of the crossed product into its localisation, `a ↦ a / 1`.

See more: berest-samuelson-double-affine-hecke p.17 -/
def toDifferenceAlgebra : CrossedProduct R q →ₐ[R] DifferenceAlgebra R q where
  __ := OreLocalization.numeratorRingHom
  commutes' _ := rfl

/-- The fraction `1 / f(X)` of a nonzero Laurent polynomial `f`. -/
def overPolynomial (f : R[T;T⁻¹]) (hf : f ≠ 0) : DifferenceAlgebra R q :=
  (1 : CrossedProduct R q) /ₒ ⟨evalX q f, (mem_polynomialsInX_iff q).2 ⟨f, hf, rfl⟩⟩

end DAHA.RankOne

end
