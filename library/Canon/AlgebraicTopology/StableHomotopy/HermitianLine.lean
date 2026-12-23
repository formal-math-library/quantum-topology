import Canon.AlgebraicTopology.StableHomotopy.RealStructure
import Canon.AlgebraicTopology.StableHomotopy.SuperLine

/-!
# Flat and positive definite Hermitian super lines

Freed–Hopkins (6.42) and Definition 6.45 define two spectra from the fixed real structures `γ` and
`ν'₀`: the homotopy fixed points of `(I_{ℂˣ})^{ν'₀} ∧ S^{σ-1}`, and the image of the pullback map
`I_{ℤ(1)} → I_{ℤ(1)H}`, which is a summand.

## Main definitions

* `GSpectrum.FlatHermitianLines J`: the spectrum of higher flat Hermitian super lines.
* `GSpectrum.PositiveHermitianLines ev`: the spectrum of higher positive definite Hermitian super
  lines, with its inclusion in `I_{ℤ(1)H}`.
-/

open CategoryTheory

noncomputable section

namespace GSpectrum

/-- The twist `U ∧ S^{σ-1}`, which turns a real structure into a Hermitian one. -/
def hermitianTwist (U : GSpectrum.{0} ℤˣ) : GSpectrum.{0} ℤˣ :=
  deltaTwist U

/-- The class `ev` exhibits `F` as an `Ω`-spectrum of homotopy fixed points of `U ∧ S^{σ-1}`. -/
def IsHermitianFixedPoints {U : GSpectrum.{0} ℤˣ} {F : SequentialSpectrum.{0}}
    (ev : BorelHomotopyClasses ((trivial ℤˣ).obj F) (hermitianTwist U)) : Prop :=
  F.HasLoopSpaces ∧ IsHomotopyFixedPointSpectrum ev

/-- The spectrum of higher flat Hermitian super lines `I_{ℂˣ H} = ((I_{ℂˣ})^{ν'₀} ∧ S^{σ-1})^{hℤ/2}`
of `J = I_{ℤ(1)}`, in which `units` is `I_{ℂˣ}` with the real structure `ν'₀` that corresponds to
the fixed real structure `γ` on `J`. Its `k`-th space `spectrum.space k` is the space of flat
Hermitian super `k`-lines.

See more: freed-hopkins-reflection-positivity-invertible-phases p.54
See more: freed-hopkins-reflection-positivity-invertible-phases p.54
Convention: a homotopy fixed point spectrum is given with its exhibiting class, by adjunction (6.14), and required to be an `Ω`-spectrum, so its spaces are those of its homotopy type; `∧ S^{σ-1}` is the twist by `δ = σ - 1`; the index `k` is natural, the spaces for `k < 0` being the loop spaces of the `0`-th. -/
structure FlatHermitianLines (J : SequentialSpectrum.{0}) where
  /-- The spectrum `I_{ℂˣ}` with the real structure `ν'₀`. -/
  units : GSpectrum.{0} ℤˣ
  /-- The spectrum `I_{ℂˣ H}`. -/
  spectrum : SequentialSpectrum.{0}
  /-- The class that exhibits the spectrum as homotopy fixed points. -/
  counit : BorelHomotopyClasses ((trivial ℤˣ).obj spectrum) (hermitianTwist units)
  /-- The spectrum `J` is `I_{ℤ(1)}`, the units are the cofibre of `J^γ → Hℂ` with `ν'₀`, and the
  spectrum is an `Ω`-spectrum of homotopy fixed points. -/
  isFlatHermitian : J.IsAndersonDual 0 ∧ (∃ S : FixedRealStructure J, S.units = units) ∧
    IsHermitianFixedPoints counit

/-- The class `incl` is the image of the split map `f`: the map factors as an isomorphism followed
by `incl`. -/
def IsImageOfSplit {J F P : SequentialSpectrum.{0}} (f : SequentialSpectrum.HomotopyClasses J F)
    (incl : SequentialSpectrum.HomotopyClasses P F) : Prop :=
  ∃ e : SequentialSpectrum.toHomotopyCategory.obj J ≅ SequentialSpectrum.toHomotopyCategory.obj P,
    f = e.hom ≫ incl

/-- The class `incl` is the image of the pullback map `J → F` of (6.44). -/
def IsPullbackImage {J F P : SequentialSpectrum.{0}}
    (ev : BorelHomotopyClasses ((trivial ℤˣ).obj F) (deltaTwist (gammaTwist ((trivial ℤˣ).obj J))))
    (incl : SequentialSpectrum.HomotopyClasses P F) : Prop :=
  ∃ f, IsPullbackToHermitian ev f ∧ IsImageOfSplit f incl

/-- The spectrum `I_{ℤ(1)pos}` of higher positive definite Hermitian super lines of `J = I_{ℤ(1)}`,
for a class `ev` exhibiting `F` as `I_{ℤ(1)H}`: the image of the pullback map `J → F`, with its
inclusion in `F`. The map is split by a point of `Bℤ/2`, so its image is a summand and the map is
an isomorphism onto it. Its `k`-th space `spectrum.space k` is the space of positive definite
Hermitian super `k`-lines.

See more: freed-hopkins-reflection-positivity-invertible-phases p.54
See more: freed-hopkins-reflection-positivity-invertible-phases p.54
Convention: the image of a split mono of the homotopy category is a factorisation of it as an isomorphism followed by a map; the spectrum is required to be an `Ω`-spectrum, so its spaces are those of its homotopy type; `k` is a natural number, the spaces for `k < 0` being loop spaces of the `0`-th. -/
structure PositiveHermitianLines {J F : SequentialSpectrum.{0}}
    (ev : BorelHomotopyClasses ((trivial ℤˣ).obj F)
      (deltaTwist (gammaTwist ((trivial ℤˣ).obj J)))) where
  /-- The spectrum `I_{ℤ(1)pos}`. -/
  spectrum : SequentialSpectrum.{0}
  /-- The inclusion in `I_{ℤ(1)H}`. -/
  incl : SequentialSpectrum.HomotopyClasses spectrum F
  /-- The spectrum `J` is `I_{ℤ(1)}`, that of higher complex super lines, and the inclusion is the
  image of the pullback map. -/
  isImage : J.IsAndersonDual 0 ∧ spectrum.HasLoopSpaces ∧ IsPullbackImage ev incl

end GSpectrum

end
