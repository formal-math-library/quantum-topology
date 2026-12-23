import Canon.AlgebraicTopology.StableHomotopy.AndersonDual
import Canon.AlgebraicTopology.StableHomotopy.SignTwist
import Canon.AlgebraicTopology.StableHomotopy.StableMadsenTillmann
import Canon.AlgebraicTopology.StableHomotopy.TypeP

/-!
# Stable invertible theories with reflection structure: statement

Freed–Hopkins, Corollary 7.33: the continuous invertible field theories with symmetry group `H_n`
and reflection structure whose partition function on the sphere has Type P are, up to
isomorphism, the equivariant maps out of the stable Madsen–Tillmann spectrum.
-/

open CategoryTheory

namespace SymmetryType.Stabilization

/-- Freed–Hopkins, Corollary 7.33. Let `n ≥ 1` and let `(H_n, ρ_n)` be a symmetry type in
dimension `n`. For `n ≥ 3` it has a stabilization `(H_m, ρ_m, i_m)`, and the spectrum `Iℤ(1)`
exists. For each stabilization, with its `ℤ/2`-spectra `Σⁿ MTH_n^β` and `MTH^β`, and for each
spectrum `J` that is `Iℤ(1)`, with `Iℤ(1)^γ` the twist by `γ = 1 - σ` of `J` with the trivial
involution, the restriction map `[MTH^β, Σⁿ⁺¹ Iℤ(1)^γ] → [Σⁿ MTH_n^β, Σⁿ⁺¹ Iℤ(1)^γ]` along the
equivariant stabilisation map `Σⁿ MTH_n^β → MTH^β`, between sets of morphisms in the homotopy
category of Borel `ℤ/2`-spectra, is a bijection from `[MTH^β, Σⁿ⁺¹ Iℤ(1)^γ]` onto the set of
those classes `F : Σⁿ MTH_n^β → Σⁿ⁺¹ Iℤ(1)^γ` whose partition function on the sphere, the
`ℤ(1)`-torsor with involution `F(Sⁿ)`, has Type P. These classes are the isomorphism classes of
the continuous invertible extended topological field theories of dimension `n` with symmetry
group `H_n` and a reflection structure whose partition function on `Sⁿ` has Type P.

The stabilization is the stable symmetry group `H` of `(H_n, ρ_n)` of the source: for `n ≥ 3`
its existence is Theorem 2.19 of the source and is part of the statement, and for `n ≤ 2` the
source assumes it given. The dimension `n` is the stage `0` of the stabilization:
`T.equivariantMadsenTillmannSuspension 0` is `Σⁿ MTH_n^β`, `T.equivariantRestriction 0 Y` is the
restriction map `[MTH^β, Y] → [Σⁿ MTH_n^β, Y]`, and `T.HasTypePOnSphere 0 F` says that `F(Sⁿ)`
has Type P; and `J.IsAndersonDual 0` says that `J` is `Iℤ(1)`, not suspended.

Catalogue: qt-cor-classification-of-stable-continuous-invertible-theories-with
First proved or stated (we believe): Freed, Hopkins (2021), Reflection positivity and invertible topological phases. -/
theorem bijOn_equivariantStabilization_comp {n : ℕ} [NeZero n] {H : Type} [Group H]
    [TopologicalSpace H] (S : SymmetryType n H) :
    (3 ≤ n → Nonempty S.Stabilization) ∧
      (∃ J : SequentialSpectrum.{0}, J.IsAndersonDual 0) ∧
      ∀ (T : S.Stabilization) (J : SequentialSpectrum.{0}), J.IsAndersonDual 0 →
        Set.BijOn
          (T.equivariantRestriction 0
            (GSpectrum.suspension^[n + 1] (GSpectrum.gammaTwist ((GSpectrum.trivial ℤˣ).obj J))))
          Set.univ {F | T.HasTypePOnSphere 0 F} := sorry

end SymmetryType.Stabilization
