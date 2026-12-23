import Canon.AlgebraicTopology.Spectrum.Thom.Units
import Canon.AlgebraicTopology.Spectrum.Thom.Units.Sanity

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Thom.Units

open EInfinityRingSpace

/-- Partial: the `π₀`-level shadow of `gl₁(Hℤ)`. The space of units of the `E∞` ring space `ℤ`
is `{±1}`, the degree-0 part of the spectrum of units that `UnitsSetting.gl1` would produce. -/
theorem spaceOfUnits_int (P : Operad.EInfinityPair.{0}) :
    (ofCommRing P ℤ).spaceOfUnits = ({1, -1} : Set ℤ) :=
  spaceOfUnits_ofCommRing_int P

/-- Partial: `-1` is a unit of `π₀(Hℤ)` and `0` is not. So `GL₁(Hℤ)` is a proper,
non-trivial subspace. -/
theorem neg_one_mem_not_zero_mem (P : Operad.EInfinityPair.{0}) :
    (-1 : ℤ) ∈ (ofCommRing P ℤ).spaceOfUnits ∧ (0 : ℤ) ∉ (ofCommRing P ℤ).spaceOfUnits := by
  have h : (-1 : ℤ) ∈ ({1, -1} : Set ℤ) ∧ (0 : ℤ) ∉ ({1, -1} : Set ℤ) := by simp
  rw [spaceOfUnits_int]
  exact h

end HT.Witnesses.AlgebraicTopology.Spectrum.Thom.Units
