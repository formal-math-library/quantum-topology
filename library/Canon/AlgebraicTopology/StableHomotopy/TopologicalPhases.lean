import Canon.AlgebraicTopology.StableHomotopy.Additive
import Canon.AlgebraicTopology.StableHomotopy.MadsenTillmannTower
import Canon.AlgebraicTopology.StableHomotopy.ReflectionComparison.AndersonSpectrum
import Canon.AlgebraicTopology.StableHomotopy.Suspension
import Mathlib.Algebra.Category.Grp.Basic

/-!
# The group of topological phases

Freed–Hopkins (§9.3) define the abelian group `TP_n(H)` of topological phases in `n` spacetime
dimensions with symmetry group `H` as the group `[MTH, Σ^{n+1} Iℤ(1)]` of homotopy classes of
maps of spectra from the stable Madsen–Tillmann spectrum `MTH` to the `(n+1)`-fold suspension of
the Anderson dual `Iℤ(1)` of the sphere spectrum.

The symmetry group is given by a stabilization `(H_m, ρ_m, i_m)` of a symmetry type
`(H_n, ρ_n)` in dimension `n`, whose stable Madsen–Tillmann spectrum is
`SymmetryType.Stabilization.madsenTillmann`.

## Main definitions

* `SequentialSpectrum.phases`: the abelian group `[B, Σ^{n+1} Iℤ(1)]` of a spectrum `B`.
* `SymmetryType.Stabilization.topologicalPhases`: the abelian group
  `TP_n(H) = [MTH, Σ^{n+1} Iℤ(1)]`.
-/

/-- The abelian group `[B, Σ^{n+1} Iℤ(1)]` of homotopy classes of maps from a spectrum `B` to the
`(n+1)`-fold suspension of the Anderson dual `Iℤ(1)` of the sphere spectrum. The classes are the
morphisms of the homotopy category of spectra, and the sum of two classes is that of its abelian
groups of morphisms. -/
noncomputable def SequentialSpectrum.phases (B : SequentialSpectrum.{0}) (n : ℕ) :
    AddCommGrpCat.{1} :=
  AddCommGrpCat.of (SequentialSpectrum.HomotopyClasses B
    (SequentialSpectrum.suspension^[n + 1] FurtherNotions.TheorySpaces.andersonDual))

namespace SymmetryType.Stabilization

variable {n : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType n H}

/-- The abelian group `TP_n(H) = [MTH, Σ^{n+1} Iℤ(1)]` of topological phases with symmetry group
`H` in `n` spacetime dimensions: the group of homotopy classes of maps of spectra from the stable
Madsen–Tillmann spectrum `MTH` to the `(n+1)`-fold suspension of the Anderson dual `Iℤ(1)` of the
sphere spectrum. The symmetry group `H` is that of a stabilization `(H_m, ρ_m, i_m)` of a symmetry
type `(H_n, ρ_n)` in dimension `n`, and `n` is the dimension of that symmetry type.

See more: freed-hopkins-reflection-positivity-invertible-phases p.90
See more: freed-hopkins-reflection-positivity-invertible-phases p.90
Convention: `n = 0` is allowed besides the source's positive `n`, with the same formula. -/
noncomputable def topologicalPhases (T : S.Stabilization) : AddCommGrpCat.{1} :=
  T.madsenTillmann.phases n

end SymmetryType.Stabilization
