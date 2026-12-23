import Canon.AlgebraicTopology.Spectrum.Equivariant.MahowaldInvariant.FixedPoints
import Canon.AlgebraicTopology.Spectrum.Equivariant.MahowaldInvariant.Monoid

/-!
# The classical Mahowald invariant

The invariant `M(α)` of a class `α ∈ π_l(S⁰)` in its `C₂`-equivariant form: among the
`C₂`-equivariant Mahowald invariants, with respect to the Euler class `a_σ`, of the classes of
`π_l^{C₂}(S⁰)` with geometric fixed points `α`, those of the highest degree in `σ` are taken, and
their underlying classes form `M(α)`.

## Main definitions

* `SymmetricSpectrum.mahowaldCandidates`: the equivariant invariants of all preimages.
* `SymmetricSpectrum.classicalMahowaldInvariant`: the invariant `M(α)`.
-/

open ComplementaryLemmas C2SphereMap

noncomputable section

namespace SymmetricSpectrum

/-- The elements of `M_{a_σ}^{C₂}((Φ^{C₂})⁻¹ α)` for `α ∈ π_l(S⁰)`: the `C₂`-equivariant Mahowald
invariants, with respect to `a_σ`, of the classes of `π_l^{C₂}(S⁰)` (degree `l + 0σ`) with geometric
fixed points `α`. -/
def mahowaldCandidates {l : ℤ} (α : stableStem l) : Set C2Stem :=
  {γ | ∃ f : C2SphereMap, f.q = f.n ∧ IsStableClass (.refl _) (.refl _) f.fixedPoints α ∧
    γ ∈ Monoid.mahowaldInvariant eulerClass.toStem f.toStem}

/-- The classical Mahowald invariant `M(α)` of `α ∈ π_l(S⁰)` (Bruner–Greenlees), as a set of stable
classes: the underlying classes of those elements of `mahowaldCandidates α` that have the highest
degree in `σ`. It is empty if these degrees are unbounded. A suspension can change the sign of an
underlying class of odd degree in `σ`, and then `M(α)` contains both signs.
Convention: underlying spheres are oriented by the order of coordinates, trivial ones first.
See more: hopkins-lin-shi-xu-10-8 p.10
See more: standard textbooks
Catalogue: ht-con-classical-mahowald-invariant. -/
def classicalMahowaldInvariant {l : ℤ} (α : stableStem l) : Set (Σ k : ℤ, stableStem k) :=
  {x | ∃ f : C2SphereMap, f.toStem ∈ mahowaldCandidates α ∧
    (∀ g : C2SphereMap, g.toStem ∈ mahowaldCandidates α → (g.q - g.n : ℤ) ≤ f.q - f.n) ∧
    IsStableClass (Fin.appendHomeomorph f.p f.q).symm (Fin.appendHomeomorph f.m f.n).symm f.map x.2}

end SymmetricSpectrum
