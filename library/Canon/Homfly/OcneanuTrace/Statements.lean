/-
The HOMFLY-PT polynomial of the closure of a braid as a normalised Ocneanu trace: statement.
-/
import Canon.Braid.Closure
import Canon.Braid.ExponentSum
import Canon.Hecke.BraidHom
import Canon.Hecke.OcneanuTrace
import Canon.Homfly.Invariant
import Canon.Knot.Sphere
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The HOMFLY-PT polynomial through the Ocneanu trace

The field `ℚ(v, z)` of rational functions in two indeterminates is a field of fractions `K` of the
polynomial ring `MvPolynomial (Fin 2) ℚ`; the indeterminates `v` and `z` are the images in `K` of
the variables `MvPolynomial.X 0` and `MvPolynomial.X 1`.  The Hecke algebra on `n` strands with
quadratic relation `T ^ 2 = z T + 1` is `HeckeAlgebraB K z 1 n`, and the homomorphism from the
braid group to it is `HeckeAlgebraB.braidHom z 1 n`, formed with the evident inverse of `1`.
-/

open scoped Manifold

namespace Homfly

/-- The HOMFLY-PT polynomial of the closure of a braid is a normalised Ocneanu trace of the braid.

Let `K` be the field `ℚ(v, z)`, let `τ = z / (1 - v ^ 2)`, let `tr` be the Ocneanu trace with
parameter `τ` on the Hecke algebras over `K` with quadratic relation `T ^ 2 = z T + 1`, and let
`π` send each Artin generator of the braid group to the generator of the Hecke algebra with the
same index.

1. There is a function `P` on the oriented links with at least one component in the 3-sphere,
   with values in `K`, which is constant on classes of equivalent links, is `1` on the unknot and
   satisfies `v⁻¹ P(L₊) - v P(L₋) = z P(L₀)` on skein triples: the HOMFLY-PT polynomial exists.
   Every function `P` with these three properties satisfies, for every `n ≥ 1`, every braid `β`
   on `n` strands with exponent sum `e`, and every oriented link `L` that is a closure of `β`,
   `P(L) = v ^ (e - n + 1) * τ ^ (1 - n) * tr (π β) = ((v⁻¹ - v) / z) ^ (n - 1) * v ^ e * tr (π β)`.
2. The function `tr ∘ π` takes the same value on conjugate braids.
3. For a braid `w` on `n ≥ 1` strands, read on `n + 1` strands, and the last generator `σ` on
   `n + 1` strands, both `tr (π w * v π σ)` and `tr (π w * v⁻¹ π σ⁻¹)` are `v τ tr (π w)`: the
   two ways of adding a strand change the trace of the rescaled braid by the same factor.

Catalogue: qt-thm-newst-063
Convention: ℚ(v, z) is any field of fractions of the polynomial ring over ℚ in two variables, `v` and `z` being the images of the variables 0 and 1; closures are formed in ℝ³ and carried to the 3-sphere, a generator closing to a positive crossing; a closure of a braid on `n ≥ 1` strands has `k + 1` components.
First proved or stated (we believe): Ocneanu (1985), in A new polynomial invariant of knots and links; Jones (1987), Hecke algebra representations of braid groups and link polynomials. -/
theorem exists_isHomflyPolynomial_eq_ocneanuTrace {K : Type*} [Field K]
    [Algebra (MvPolynomial (Fin 2) ℚ) K] [IsFractionRing (MvPolynomial (Fin 2) ℚ) K]
    (v : Kˣ) (z τ : K)
    (hv : (v : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 0))
    (hz : z = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 1))
    (hτ : τ = z / (1 - (v : K) ^ 2)) :
    ((∃ P : (k : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ → K,
        IsHomflyPolynomial v⁻¹ z P) ∧
      ∀ P : (k : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ → K,
      IsHomflyPolynomial v⁻¹ z P →
      ∀ (n : ℕ), 1 ≤ n → ∀ (β : Braid.BraidGroup n) (k : ℕ)
        (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k.succ),
        Braid.IsClosure β L →
        P k L.toSphere =
            (v : K) ^ (Multiplicative.toAdd (Braid.BraidGroup.exponentSum n β) - (n : ℤ) + 1) *
              τ ^ (1 - (n : ℤ)) *
              HeckeAlgebraB.ocneanuTrace z 1 τ n (@HeckeAlgebraB.braidHom K _ z 1 invertibleOne n β) ∧
          P k L.toSphere =
            (((v : K)⁻¹ - (v : K)) / z) ^ (n - 1) *
              (v : K) ^ Multiplicative.toAdd (Braid.BraidGroup.exponentSum n β) *
              HeckeAlgebraB.ocneanuTrace z 1 τ n (@HeckeAlgebraB.braidHom K _ z 1 invertibleOne n β)) ∧
    (∀ (n : ℕ) (α β : Braid.BraidGroup n),
      HeckeAlgebraB.ocneanuTrace z 1 τ n
          (@HeckeAlgebraB.braidHom K _ z 1 invertibleOne n (α * β * α⁻¹)) =
        HeckeAlgebraB.ocneanuTrace z 1 τ n (@HeckeAlgebraB.braidHom K _ z 1 invertibleOne n β)) ∧
    ∀ (n : ℕ) (w : Braid.BraidGroup n) (i : Fin (n + 1 - 1)), i.val + 1 = n →
      HeckeAlgebraB.ocneanuTrace z 1 τ (n + 1)
          (HeckeAlgebraB.incl z 1 (Nat.le_succ n) (@HeckeAlgebraB.braidHom K _ z 1 invertibleOne n w) *
            (v : K) • @HeckeAlgebraB.braidHom K _ z 1 invertibleOne (n + 1) (Braid.BraidGroup.σ i)) =
        (v : K) * τ *
          HeckeAlgebraB.ocneanuTrace z 1 τ n (@HeckeAlgebraB.braidHom K _ z 1 invertibleOne n w) ∧
      HeckeAlgebraB.ocneanuTrace z 1 τ (n + 1)
          (HeckeAlgebraB.incl z 1 (Nat.le_succ n) (@HeckeAlgebraB.braidHom K _ z 1 invertibleOne n w) *
            (v : K)⁻¹ •
              @HeckeAlgebraB.braidHom K _ z 1 invertibleOne (n + 1) (Braid.BraidGroup.σ i)⁻¹) =
        (v : K) * τ *
          HeckeAlgebraB.ocneanuTrace z 1 τ n (@HeckeAlgebraB.braidHom K _ z 1 invertibleOne n w) :=
  sorry

end Homfly
