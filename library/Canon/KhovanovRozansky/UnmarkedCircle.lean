/-
The factorization that Khovanov and Rozansky assign to a circle without marks.
-/
import Canon.Algebra.Homology.MatrixFactorization.Duplex
import Canon.KhovanovRozansky.CohomologyRing

/-!
# The factorization `A⟨1⟩` of an unmarked circle

Khovanov and Rozansky assign to an oriented circle on which no mark is placed the 2-periodic
complex `0 → A → 0`, where `A = H^*(ℂP^{n-1}, ℚ) = ℚ[X]/(Xⁿ)`: there are no variables, the
potential is zero, and the algebra `A`, which would sit in degree `0`, is moved to degree `1` by
the shift `⟨1⟩`.

## Main definitions

* `KhovanovRozansky.unmarkedCircleFactorization n`: the 2-periodic complex `0 → A → 0` over `ℚ`.
-/

namespace KhovanovRozansky

/-- The factorization `A⟨1⟩` of an oriented circle without marks: the 2-periodic complex
`0 → A → 0` of rational vector spaces, a factorization of the potential `0`, whose module of
degree `0` is zero, whose module of degree `1` is the algebra `A = ℚ[X]/(Xⁿ)` of
`CohomologyRing n`, and whose two differentials are zero.

See more: khovanov-rozansky-matrix-factorizations-i p.40
See more: khovanov-rozansky-matrix-factorizations-i p.40
Convention: for `n = 0`, outside the source's range `n ≥ 1`, the algebra `A` is zero, and so are both modules. -/
noncomputable def unmarkedCircleFactorization (n : ℕ) : Duplex.{0} ℚ (0 : ℚ) where
  X₀ := ModuleCat.of ℚ PUnit
  X₁ := ModuleCat.of ℚ (CohomologyRing n).1
  d₀ := 0
  d₁ := 0
  d₁_comp_d₀ := (LinearMap.comp_zero _).trans (zero_smul _ _).symm
  d₀_comp_d₁ := (LinearMap.comp_zero _).trans (zero_smul _ _).symm

end KhovanovRozansky
