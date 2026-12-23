import Canon.Algebra.LaurentPolynomial.BalancedExpansion
import Canon.GukovManolescu.Plumbing
import Canon.LinearAlgebra.Matrix.Inertia

/-!
# The q-series of a plumbed 3-manifold

Gukov, Pei, Putrov and Vafa attach to a weakly negative definite plumbing tree and a spinᶜ label a
series in rational powers of `q`.  The Laplace transform turns a two-variable series into such a
series.

## Main definitions

* `Plumbing.Graph.zhatCoeff`: the coefficients of the q-series.
* `GukovManolescu.IsLaplaceDefined`, `GukovManolescu.laplaceCoeff`: the Laplace transform.
* `GukovManolescu.surgerySeries`: the product `(x^{1/(2r)} - x^{-1/(2r)}) F`.
-/

open scoped LaurentPolynomial
open LaurentPolynomial

namespace Plumbing

/-- The coefficient of `z ^ l` in the average of the expansions at `0` and at infinity of
`(z - 1/z) ^ (2 - d)`. -/
noncomputable def vertexCoeff (d : ℕ) (l : ℤ) : ℚ :=
  balancedExpansion ((T 1 - T (-1)) ^ (2 - d)) ((T 1 - T (-1)) ^ (d - 2)) l

/-- The exponent `(3σ - ∑ m_v) / 4 - (ℓ, M⁻¹ ℓ) / 4` of `q` at the vector `ℓ`. -/
noncomputable def Graph.zhatExponent {s : ℕ} (Γ : Graph s) (l : Fin s → ℤ) : ℚ :=
  (3 * ((Γ.linkingMatrix.map (Int.cast : ℤ → ℝ)).signature : ℚ) - ∑ v, (Γ.weight v : ℚ)) / 4 -
    dotProduct (fun v => (l v : ℚ))
      ((Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹.mulVec fun v => (l v : ℚ)) / 4

/-- The coefficient of `q ^ e` in the series `Ẑ_a(q)` of the plumbing graph `Γ` and the label `a`:
`(-1)^π` times the sum over the vectors `ℓ = a + 2 M n`, at which the exponent
`(3σ - ∑ m_v) / 4 - (ℓ, M⁻¹ ℓ) / 4` equals `e`, of the product over the vertices of the
coefficient of `z^{ℓ_v}` in the principal value of `(z - 1/z)^{2 - deg v}`; here `π` and `σ` are
the number of positive eigenvalues and the signature of the linking matrix `M`. It is the
coefficient of the principal value of the source's contour integral
(`Checks.ContourFormula.zhatCoeff_eq_principalValue`). For a weakly negative definite graph the sum
is finite (`Checks.WeaklyNegativeDefinite.finite_support`) and the series has integer coefficients
up to a power of two (`Checks.WeaklyNegativeDefinite.exists_series`). Blowing up a negative definite
graph does not change the series (`Plumbing.Graph.zhatCoeff_eq_of_blowUp_leaf`,
`Plumbing.Graph.zhatCoeff_eq_of_blowUp_edge`).

See more: gukov-manolescu-two-variable-series p.18
Convention: meant, as in the source, for weakly negative definite trees, where every such sum is finite; the sum runs over `n`, one for each `ℓ` as `M` is then invertible; elsewhere a sum with infinitely many terms is `0`. -/
noncomputable def Graph.zhatCoeff {s : ℕ} (Γ : Graph s) (a : Fin s → ℤ) (e : ℚ) : ℚ :=
  (-1) ^ (Γ.linkingMatrix.map (Int.cast : ℤ → ℝ)).posInertia *
    ∑ᶠ n : Fin s → ℤ,
      if Γ.zhatExponent (a + 2 • Γ.linkingMatrix.mulVec n) = e then
        ∏ v, vertexCoeff (Γ.degree v) ((a + 2 • Γ.linkingMatrix.mulVec n) v)
      else 0

end Plumbing

namespace GukovManolescu

/-- The Laplace transform `L^{(b)}_{p/r}` of the series `∑ G_u(q) x^u` is **well defined**: for
every `N` only finitely many of its monomials `x^u q^v` with `r u - b ∈ p ℤ` go to an exponent
`v - r u² / p` below `N`.  That is, the exponents of the images of its monomials tend to infinity
(`GukovManolescu.isLaplaceDefined_iff_tendsto`).  Then the images can be summed, and the sum has the
coefficients `laplaceCoeff`: `GukovManolescu.IsLaplaceDefined.exists_summableFamily`.  For exponents
with bounded denominators, as in the source, it is well defined if and only if the images can be
summed: `GukovManolescu.isLaplaceDefined_iff_exists_summableFamily`.

See more: gukov-manolescu-two-variable-series p.4; park-large-color-r p.2
Convention: meant for a coefficient `p/r` with `p ≠ 0` and `r ≥ 1`; for `p = 0`, outside that domain, `r u² / p` is read as `0`. -/
def IsLaplaceDefined (p : ℤ) (r : ℕ) (b : ℚ) (G : ℚ → HahnSeries ℚ ℚ) : Prop :=
  ∀ N : ℚ, {uv : ℚ × ℚ | (∃ i : ℤ, (r : ℚ) * uv.1 - b = p * i) ∧ (G uv.1).coeff uv.2 ≠ 0 ∧
    uv.2 - r * uv.1 ^ 2 / p < N}.Finite

/-- The coefficient of `q ^ e` in the Laplace transform `L^{(b)}_{p/r}` of `∑ G_u(q) x^u`, which
sends `x^u q^v` to `q^{v - r u² / p}` when `r u - b ∈ p ℤ` and to `0` otherwise, term by term.
Where the transform is defined, it is the sum of the images of all monomials
(`GukovManolescu.IsLaplaceDefined.exists_summableFamily`).

See more: gukov-manolescu-two-variable-series p.4
Convention: used only where the transform is well defined, so that the sum is finite; a sum with infinitely many terms is `0`; for `p = 0`, outside the domain, `r u² / p` is read as `0`. -/
noncomputable def laplaceCoeff (p : ℤ) (r : ℕ) (b : ℚ) (G : ℚ → HahnSeries ℚ ℚ) (e : ℚ) : ℚ :=
  open Classical in
  ∑ᶠ u : ℚ, if ∃ i : ℤ, (r : ℚ) * u - b = p * i then (G u).coeff (e + r * u ^ 2 / p) else 0

/-- The coefficient at `x^w` of a series given by its coefficients at the powers `x^{k/2}`. -/
noncomputable def coeffAtExponent (φ : ℤ → HahnSeries ℚ ℚ) (w : ℚ) : HahnSeries ℚ ℚ :=
  if (2 * w).den = 1 then φ (2 * w).num else 0

/-- The product of the binomial `x^{1/(2r)} - x^{-1/(2r)}` with a series `F = ∑_k φ_k x^{k/2}`,
expanded in powers of `x`: its coefficient at `x^u` is `φ` at `u - 1/(2r)` less `φ` at `u + 1/(2r)`,
each `0` off `ℤ/2`. For a series with finitely many terms it is the product in the algebra of powers
of `x`, by `GukovManolescu.surgerySeries_eq_coeff_mul`; for an infinite series each coefficient is
that of the products with its large finite parts, by
`GukovManolescu.eventually_surgerySeries_eq_coeff_mul`.

See more: gukov-manolescu-two-variable-series p.43
Convention: the object is this expanded product itself, the series to which the transform of `laplaceCoeff` is then applied; `F` is any series in `x^{1/2}`, `(x^{1/2} - x^{-1/2}) f_K` among them. Meant for `r ≥ 1`; for `r = 0`, outside that domain, every coefficient is `0`. -/
noncomputable def surgerySeries (r : ℕ) (φ : ℤ → HahnSeries ℚ ℚ) (u : ℚ) : HahnSeries ℚ ℚ :=
  coeffAtExponent φ (u - 1 / (2 * r)) - coeffAtExponent φ (u + 1 / (2 * r))

end GukovManolescu
