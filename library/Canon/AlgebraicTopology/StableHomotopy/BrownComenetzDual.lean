import Canon.AlgebraicTopology.StableHomotopy.Preadditive
import Canon.Lemmas.StableHomotopy.HomotopyGroupCommGrp
import Mathlib.Analysis.Complex.Basic

/-!
# The Brown–Comenetz-type dual spectrum of the nonzero complex numbers

Freed–Hopkins §5.3 characterise a spectrum `I_{ℂˣ}` in the homotopy category of spectra by a
functorial isomorphism `π_0 : [B, I_{ℂˣ}] → Hom (π_0 B, ℂˣ)`, for every spectrum `B`, where `ℂˣ`
is the discrete group of nonzero complex numbers. The isomorphism for `B = I_{ℂˣ}` sends the
identity to a character of `π_0 I_{ℂˣ}`, and the isomorphism for a general `B` is composition with
that character. This file states the characterisation for a spectrum with such a character.

## Main definitions

* `SequentialSpectrum.pullbackCharacter ε f`: the character `ε ∘ π_0 f` of `π_0 B`, for a morphism
  `f : B ⟶ I` of the homotopy category and a character `ε` of `π_0 I`.
* `SequentialSpectrum.IsBrownComenetzDual I ε`: the spectrum `I`, with the character `ε` of
  `π_0 I`, has the universal property of `I_{ℂˣ}`.
-/

universe u

open CategoryTheory

namespace SequentialSpectrum

/-- The character `ε ∘ π_0 f` of `π_0 B` induced by a morphism `f : B ⟶ I` of the homotopy
category of spectra and a character `ε : π_0 I → ℂˣ`. -/
noncomputable def pullbackCharacter {B I : SequentialSpectrum.{u}} (ε : I.homotopyGroup 0 →* ℂˣ)
    (f : HomotopyClasses B I) : B.homotopyGroup 0 →* ℂˣ :=
  ε.comp ((hoHomotopyGroupCommGrp 0).map f).hom

/-- A spectrum `I` with a character `ε : π_0 I → ℂˣ` is a Brown–Comenetz-type dual spectrum
`I_{ℂˣ}` of the group `ℂˣ` of nonzero complex numbers when, for every spectrum `B`, taking the
induced map on `π_0` and composing with `ε` is an isomorphism of abelian groups from the group
`[B, I]` of morphisms `B ⟶ I` in the homotopy category of spectra onto the character group
`Hom (π_0 B, ℂˣ)`: a bijection that takes the sum of two morphisms to the product of their
characters. The group `ℂˣ` enters only as an abstract group, so it is discrete.

See more: freed-hopkins-reflection-positivity-invertible-phases p.35
See more: freed-hopkins-reflection-positivity-invertible-phases p.35
Convention: the identification of `π_0 I` with a group mapping to `ℂˣ`, which the induced map on `π_0` needs, is the datum `ε`; it is the image of the identity of `I` under the isomorphism for `B = I`. -/
def IsBrownComenetzDual (I : SequentialSpectrum.{u}) (ε : I.homotopyGroup 0 →* ℂˣ) : Prop :=
  ∀ B : SequentialSpectrum.{u}, Function.Bijective (pullbackCharacter (B := B) ε) ∧
    ∀ f g : HomotopyClasses B I,
      pullbackCharacter ε (f + g) = pullbackCharacter ε f * pullbackCharacter ε g

end SequentialSpectrum
