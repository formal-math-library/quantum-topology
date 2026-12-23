/-
The Morton–Franks–Williams inequality: statements.
-/
import Canon.Braid.Closure
import Canon.Braid.ExponentSum
import Canon.Braid.Positive
import Canon.Braid.Torus
import Canon.Homfly.Polynomial
import Canon.Homfly.VDegree
import Canon.Knot.BraidIndex
import Mathlib.Algebra.Order.Ring.Rat

/-!
# The Morton–Franks–Williams inequality

The HOMFLY-PT polynomial `P_L(v, z)` is `Homfly.polynomial L`, in which `l` plays the part of `v`
and `m` that of `z`: it is `1` on the unknot and satisfies `v⁻¹ P(L₊) - v P(L₋) = z P(L₀)`.
For a closure of a braid on `n` strands with exponent sum `w` the `v`-degrees lie between
`w - n + 1` and `w + n - 1`, so the braid index bounds their span; for a positive braid with a
full twist the bound on the braid index is sharp.

## Main results

* `Homfly.mfw_lowestVDegree`, `Homfly.mfw_highestVDegree`: the two estimates.
* `Homfly.mfw_braidIndex`: the lower bound for the braid index.
* `Homfly.mfw_sharp_fullTwist`: equality for positive braids with a full twist.
-/

open scoped Manifold

namespace Homfly

/-- The lower Morton–Franks–Williams estimate: the HOMFLY-PT polynomial of an oriented link is
not zero, and if the link is the closure of a braid on `n` strands with exponent sum `w`, its
lowest `v`-degree is at least `w - n + 1`.

Catalogue: qt-thm-w-mortonfrankswilliams-lower-bound-on-the-minimal
Convention: links in the 3-sphere; a generator closes to a positive crossing, so that the closure of σ₁³ is the right-handed trefoil; v is the variable l of Homfly.polynomial and z is m.
First proved or stated (we believe): Morton (1985), Closed braid representatives for a link and its Jones-Conway polynomial (preprint); Franks, Williams (1987), Braids and the Jones polynomial; Morton (1986), Seifert circles and knot polynomials. -/
theorem mfw_lowestVDegree :
    (∀ (k : ℕ) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ),
        polynomial L ≠ 0) ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (β : Braid.BraidGroup n) (k : ℕ)
        (L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k.succ)
        (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ),
        Braid.IsClosure β L₀ → L₀.toSphere.Equivalent L →
          ((Multiplicative.toAdd (Braid.BraidGroup.exponentSum n β) - (n : ℤ) + 1 : ℤ) :
              WithTop ℤ) ≤ lowestVDegree (polynomial L) :=
  sorry

/-- The upper Morton–Franks–Williams estimate: the HOMFLY-PT polynomial of an oriented link is
not zero, and if the link is the closure of a braid on `n` strands with exponent sum `w`, its
highest `v`-degree is at most `w + n - 1`.

Catalogue: qt-thm-w-mortonfrankswilliams-upper-bound-on-the-top-v-de
Convention: links in the 3-sphere; a generator closes to a positive crossing, so that w is the writhe of the closed braid; v is the variable l of Homfly.polynomial and z is m.
First proved or stated (we believe): Morton (1985), Closed braid representatives for a link and its Jones-Conway polynomial (preprint); Franks, Williams (1987), Braids and the Jones polynomial; Morton (1986), Seifert circles and knot polynomials. -/
theorem mfw_highestVDegree :
    (∀ (k : ℕ) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ),
        polynomial L ≠ 0) ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (β : Braid.BraidGroup n) (k : ℕ)
        (L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k.succ)
        (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ),
        Braid.IsClosure β L₀ → L₀.toSphere.Equivalent L →
          highestVDegree (polynomial L) ≤
            ((Multiplicative.toAdd (Braid.BraidGroup.exponentSum n β) + (n : ℤ) - 1 : ℤ) :
              WithBot ℤ) :=
  sorry

/-- The Morton–Franks–Williams inequality: for every oriented link `L`, with lowest and highest
`v`-degree `e` and `E` of its non-zero HOMFLY-PT polynomial, `b(L) ≥ (E - e) / 2 + 1`, that is,
`E - e ≤ 2 (b(L) - 1)`.

Catalogue: qt-thm-w-homfly-pt-v-span-lower-bound-for-the-braid-index
Convention: links in the 3-sphere with at least one component; the braid index of L is that of any link L₀ of ℝ³ that is isotopic to it in the sphere, and every L has one; v is the variable l of Homfly.polynomial.
First proved or stated (we believe): Morton (1985), Closed braid representatives for a link and its Jones-Conway polynomial [preprint]; Franks, Williams (1987), Braids and the Jones polynomial; Morton (1986), Seifert circles and knot polynomials. -/
theorem mfw_braidIndex (k : ℕ)
    (L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k.succ)
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ)
    (hL : L₀.toSphere.Equivalent L) :
    polynomial L ≠ 0 ∧
      ∀ e E : ℤ, lowestVDegree (polynomial L) = e → highestVDegree (polynomial L) = E →
        ((E - e : ℤ) : ℚ) / 2 + 1 ≤ (Knot.braidIndex L₀ : ℚ) ∧
          E - e ≤ 2 * ((Knot.braidIndex L₀ : ℤ) - 1) :=
  sorry

/-- Sharpness of the Morton–Franks–Williams inequality: the full twist `(σ₁ ⋯ σ_{n-1})^n` is
central, and if `L` is the closure of the full twist times a positive braid `γ` on `n` strands,
then `P_L` is not zero, the span of its `v`-degrees is `2 (n - 1)` and the braid index of `L` is
`n`, which is the lower bound that the span gives.

Catalogue: qt-thm-w-sharpness-of-the-mortonfrankswilliams-bound-for
Convention: the full twist is Braid.torusBraid n n; positive braids include the identity; links in the 3-sphere; v is the variable l of Homfly.polynomial.
First proved or stated (we believe): Franks, Williams (1987), Braids and the Jones polynomial. -/
theorem mfw_sharp_fullTwist :
    (∀ (n : ℕ) (α : Braid.BraidGroup n),
        Braid.torusBraid n (n : ℤ) * α = α * Braid.torusBraid n (n : ℤ)) ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (γ : Braid.BraidGroup n), γ ∈ Braid.positiveSubmonoid n →
        ∀ (k : ℕ) (L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k.succ)
          (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ),
          Braid.IsClosure (Braid.torusBraid n (n : ℤ) * γ) L₀ → L₀.toSphere.Equivalent L →
            polynomial L ≠ 0 ∧
              ∃ e E : ℤ, lowestVDegree (polynomial L) = e ∧ highestVDegree (polynomial L) = E ∧
                E - e = 2 * ((n : ℤ) - 1) ∧ Knot.braidIndex L₀ = n ∧
                ((E - e : ℤ) : ℚ) / 2 + 1 = (Knot.braidIndex L₀ : ℚ) :=
  sorry

end Homfly
