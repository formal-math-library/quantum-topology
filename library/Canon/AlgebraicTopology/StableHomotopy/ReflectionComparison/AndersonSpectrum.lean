import Canon.AlgebraicTopology.StableHomotopy.AndersonDual
import Canon.Lemmas.FurtherNotions.CharacterDual.Exponential
import Canon.Lemmas.FurtherNotions.CharacterDual.SerreFiniteness

/-!
# The Anderson dual of the sphere spectrum

The universal target of invertible field theories up to deformation is a shift of the spectrum
`Iℤ(1)`. Freed–Hopkins (5.21) obtain it from the exponential sequence `ℤ(1) → ℂ → ℂˣ`: the
exponential is a character of `π_0 Hℂ = ℂ`, so it gives a map of spectra `exp : Hℂ → I_{ℂˣ}`, whose
homotopy fibre is `Iℤ(1)`. The property `SequentialSpectrum.IsAndersonDual` says this of a given
spectrum; here one spectrum with that property is chosen.

## Main definitions

* `FurtherNotions.TheorySpaces.andersonDual`: the spectrum `Iℤ(1)`.
-/

noncomputable section

open SequentialSpectrum

namespace FurtherNotions.TheorySpaces

/-- The spectrum `J` is the homotopy fibre of a map of spectra `f : H → I` that represents the
exponential `ℂ → ℂˣ`. Here `H` is `Hℂ` under both of its descriptions, the Eilenberg–MacLane spectrum
of `ℂ` and the spectrum that represents the homomorphisms from `π_0` to `ℂ`, and `I` represents the
characters of `π_0`. -/
def IsExponentialFiber (J : SequentialSpectrum.{0}) : Prop :=
  ∃ (H I : SequentialSpectrum.{0}) (θ : H.homotopyGroup 0 →* Multiplicative ℂ)
    (ε : I.homotopyGroup 0 →* ℂˣ) (f : H ⟶ I),
    (H.IsEilenbergMacLane θ ∧ H.RepresentsCharacters θ) ∧ I.IsBrownComenetzDual ε ∧
      RepresentsExponential f θ ε ∧ fiber f = J

/-- The exponential map exists, by Serre's theorem that the positive stable stems are torsion
groups. -/
theorem exists_isExponentialFiber : ∃ J, IsExponentialFiber J := by
  obtain ⟨H, I, θ, ε, f, hH, h⟩ := CharacterDual.exists_exponentialMap
  exact ⟨fiber f, H, I, θ, ε, f, ⟨hH, CharacterDual.representsCharacters_of_isEilenbergMacLane
    (fun _ => CharacterDual.isMulTorsion_stem) hH⟩, h.1, h.2, rfl⟩

/-- The Anderson dual `Iℤ(1)` of the sphere spectrum: the homotopy fibre of the map of spectra
`exp : Hℂ → I_{ℂˣ}` that the exponential `ℂ → ℂˣ` gives. Here `Hℂ` is the Eilenberg–MacLane spectrum
of `ℂ`, and `I_{ℂˣ}` represents the characters of `π_0`, so that the exponential, a character of
`π_0 Hℂ = ℂ`, is a map. These spectra and the map are only determined up to isomorphism in the
homotopy category, and so is the fibre; one of them is chosen. It has the property
`SequentialSpectrum.IsAndersonDual 0`, and it is isomorphic in the homotopy category to every
spectrum with that property (`FurtherNotions.TheorySpaces.nonempty_iso_andersonDual`). The maps into its
suspensions `Σ^{n+1} Iℤ(1)` form the exact sequence (5.17), their universal property in the source
(`FurtherNotions.TheorySpaces.exists_shortExact_iterate_suspension_andersonDual`).

See more: freed-hopkins-reflection-positivity-invertible-phases p.36
Convention: `π_0 (Iℤ(1)) = ℤ(1)` and `π_k = 0` for `k > 0`, in the usual grading: this is `Iℤ(1)` itself, without the shift by `n + 1` of the Anderson dual `Σ^{n+1} Iℤ(1)`, which each use adds; it is the homotopy fibre of `exp`, which by (5.21) is the desuspension of its cofibre. -/
def andersonDual : SequentialSpectrum.{0} :=
  exists_isExponentialFiber.choose

end FurtherNotions.TheorySpaces
