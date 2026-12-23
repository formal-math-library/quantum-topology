import Canon.AlgebraicTopology.Spectrum.Moore
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

universe v u

open CategoryTheory Limits MonoidalCategory

namespace UnorientedCobordism

/-- The index set `{i ∈ ℕ | i > 1, i ≠ 2ʳ - 1 for all r}` of Thom's polynomial generators `uᵢ` of
`N*`; `i ≠ 2ʳ - 1` is written `i + 1 ≠ 2ʳ` to avoid truncated subtraction.
See more: May, A concise course in algebraic topology, §6, prose (p. 230).
Catalogue: ht-def-the-dual-vector-space-n. -/
abbrev GeneratorIndex : Type :=
  {i : ℕ // 1 < i ∧ ∀ r : ℕ, i + 1 ≠ 2 ^ r}

/-- The degree-`n` part `N*ₙ` of `N* = ℤ/2[uᵢ | i > 1, i ≠ 2ʳ - 1]`, `deg uᵢ = i`: the polynomials
homogeneous of weighted degree `n`. It is `0` for `n < 0` and `ℤ/2` for `n = 0`.
See more: May, A concise course in algebraic topology, §6, prose (p. 230).
Catalogue: ht-def-the-dual-vector-space-n. -/
def nStar (n : ℤ) : Submodule (ZMod 2) (MvPolynomial GeneratorIndex (ZMod 2)) :=
  MvPolynomial.weightedHomogeneousSubmodule (ZMod 2) (fun i : GeneratorIndex => (i.1 : ℤ)) n

/-- The dual vector space `N` of `N*`, degreewise: `Nₙ = Hom_{ℤ/2}(N*ₙ, ℤ/2)`. (`N` is a coalgebra;
only its graded vector space is used.)
See more: May, A concise course in algebraic topology, §6, prose (p. 230).
Catalogue: ht-def-the-dual-vector-space-n. -/
abbrev nDual (n : ℤ) : Type :=
  Module.Dual (ZMod 2) (nStar n)

end UnorientedCobordism

namespace CategoryTheory.Pretriangulated

open UnorientedCobordism

variable (C : Type u) [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  [HasProductsOfShape ℤ C]

/-- The generalized Eilenberg–Mac Lane spectrum `K(N*) = ∏ₙ ΣⁿH(N*ₙ)` of Thom's graded algebra
`N*`, for a choice `H n` of Eilenberg–Mac Lane spectra of the `N*ₙ`; `N*ₙ` being finite, it is the
wedge `⋁ᵢ Σ^{nᵢ}HZ/2` over a basis `{yᵢ}` of `N`, and `π_*(K(N*)) ≅ N*`.
See more: May, A concise course in algebraic topology, §6, prose (p. 231).
Catalogue: ht-con-generalized-eilenberg-maclane-spectrum. -/
noncomputable abbrev thomEilenbergMacLane (H : ∀ n : ℤ, EilenbergMacLaneObject C (nStar n)) : C :=
  generalizedEilenbergMacLane (fun n : ℤ => nStar n) H

end CategoryTheory.Pretriangulated
