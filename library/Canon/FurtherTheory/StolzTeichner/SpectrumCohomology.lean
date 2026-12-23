import Canon.AlgebraicTopology.StableHomotopy.ExtendedSupercohomology

/-!
# The cohomology theory of a spectrum

A spectrum `E` determines a cohomology theory. Its group of degree `n` on a space `X` consists of
the maps `Σ^∞₊ X → Σⁿ E` in the stable homotopy category.

## Main definitions

* `FurtherTheory.spectrumCohomology`: the cohomology of spaces with coefficients in a spectrum.
-/

open CategoryTheory

namespace FurtherTheory

universe u

/-- The cohomology groups `Eⁿ(X) = [Σ^∞₊ X, Σⁿ E]` of spaces `X` with coefficients in a spectrum
`E`.

See more: lurie-elliptic-survey p.8, schwede-symmetric-spectra p.271
Convention: spaces need no base point: `X` stands for its suspension spectrum formed with a disjoint one; maps are taken in the stable homotopy category. -/
noncomputable def spectrumCohomology (E : SequentialSpectrum.{u}) (n : ℤ) :
    TopCat.{u}ᵒᵖ ⥤ AddCommGrpCat.{u + 1} :=
  ExtendedSupercohomology.representedCohomology E n

end FurtherTheory
