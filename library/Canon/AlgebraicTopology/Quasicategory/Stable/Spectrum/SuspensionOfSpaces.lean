import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations
import Canon.AlgebraicTopology.Quasicategory.GeometricRealization
import Canon.CategoryTheory.InfinityTwo.Basic
import Canon.InfinityCat.UnitTransformation
import Canon.InfinityFoundations.Spectra
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpectraAdjoint

/-!
# The suspension spectrum functor of spaces

Colimit-preserving functors out of spaces are determined by their value at the point, and the
suspension spectrum functor is the one whose value is the sphere spectrum.  The sphere spectrum
is singled out without choices: it receives, on its space of the zeroth term, a universal arrow
from the point.  Spectra are `InfinityFoundations.spectra`, with `InfinityFoundations.omegaInfinity`
to spaces.

## Main definitions and results

* `SSet.IsSphereSpectrum`: a spectrum corepresenting `Ω^∞`.
* `SSet.IsSuspensionSpectrumFunctor`: the functors that preserve small colimits and send the
  point to a sphere spectrum.
* `SSet.suspensionSpectrumOfSpaces`: the suspension spectrum functor, a left adjoint of `Ω^∞`.
* `SSet.isSuspensionSpectrumFunctor_suspensionSpectrumOfSpaces`: it is one of those functors.

That any two suspension spectrum functors are naturally equivalent is proved in
`SuspensionOfSpaces.Proofs.Uniqueness`.
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace SSet

open InfinityFoundations (spectra omegaInfinity)

/-- The functor `F` out of the ∞-category of spaces extends the object `c` along the point: it
preserves small colimits and sends the one-point space to an object isomorphic to `c`. -/
def IsColimitExtensionOfPoint {C : SSet.{u + 1}} (F : infinityCategoryOfSpaces.{u} ⟶ C)
    (c : C _⦋0⦌) : Prop :=
  PreservesSmallColimits.{u} F ∧ VertexIso C (F.app _ kanComplexNerve.point.{u}) c

/-- A spectrum `S` is a sphere spectrum when some arrow from the point to the space `Ω^∞ S` is
universal: composing with it identifies maps of spectra from `S` to `E` with maps from the point to
`Ω^∞ E`, for every spectrum `E`. -/
def IsSphereSpectrum (S : spectra.{u} _⦋0⦌) : Prop :=
  ∃ e : Edge kanComplexNerve.point.{u} (omegaInfinity.{u}.app _ S),
    InfinityCat.IsUniversalArrow omegaInfinity.{u} e

/-- A functor from the ∞-category of spaces to the ∞-category of spectra is a **suspension
spectrum functor** when it is the extension of the sphere spectrum along the point: it preserves
small colimits and sends the one-point space to a sphere spectrum.

See more: gaitsgory-rozenblyum-vol1 p.96
See more: gaitsgory-rozenblyum-vol1 p.96
Convention: spaces are `u`-small and spectra are the limit of the tower of loop functors; the unit of spectra, the sphere spectrum, is characterised as the object that corepresents `Ω^∞`, so no smash product is chosen. -/
def IsSuspensionSpectrumFunctor
    (F : infinityCategoryOfSpaces.{u} ⟶ spectra.{u}) : Prop :=
  ∃ S : spectra.{u} _⦋0⦌, IsSphereSpectrum S ∧ IsColimitExtensionOfPoint F S

/-- A left adjoint of `Ω^∞` sends the point to a sphere spectrum. -/
theorem isSphereSpectrum_app_point {L : infinityCategoryOfSpaces.{u} ⟶ spectra.{u}}
    (hL : InfinityCat.IsLeftAdjoint L omegaInfinity.{u}) :
    IsSphereSpectrum (L.app _ kanComplexNerve.point.{u}) :=
  let ⟨_, _, _, h⟩ := hL
  let ⟨e, _, he⟩ := h kanComplexNerve.point.{u}
  ⟨e, he⟩

/-- There is a suspension spectrum functor that is left adjoint to `Ω^∞`. -/
theorem exists_isSuspensionSpectrumFunctor_isLeftAdjoint :
    ∃ F : infinityCategoryOfSpaces.{u} ⟶ spectra.{u}, IsSuspensionSpectrumFunctor F ∧
      InfinityCat.IsLeftAdjoint F omegaInfinity.{u} :=
  let ⟨L, hL, hL'⟩ := FoundationalLemmas.SigmaInfinity.exists_isLeftAdjoint_preservesSmallColimits
  ⟨L, ⟨_, isSphereSpectrum_app_point hL, hL', ⟨Iso.refl _⟩⟩, hL⟩

/-- The **suspension spectrum functor** `Σ^∞` from spaces to spectra: the functor that preserves
small colimits and sends the point to the sphere spectrum, taken left adjoint to `Ω^∞`.

See more: gaitsgory-rozenblyum-vol1 p.96
See more: gaitsgory-rozenblyum-vol1 p.96
Convention: spaces are `u`-small and spectra are the limit of the tower of loop functors; the functor is chosen among the left adjoints of `Ω^∞`, any two of which are naturally equivalent; it is defined on unpointed spaces, where it is often written `Σ^∞_+`. -/
def suspensionSpectrumOfSpaces : infinityCategoryOfSpaces.{u} ⟶ spectra.{u} :=
  exists_isSuspensionSpectrumFunctor_isLeftAdjoint.choose

/-- `Σ^∞` preserves small colimits and sends the point to a sphere spectrum. -/
theorem isSuspensionSpectrumFunctor_suspensionSpectrumOfSpaces :
    IsSuspensionSpectrumFunctor suspensionSpectrumOfSpaces.{u} :=
  exists_isSuspensionSpectrumFunctor_isLeftAdjoint.choose_spec.1

/-- `Σ^∞` is left adjoint to `Ω^∞`. -/
theorem isLeftAdjoint_suspensionSpectrumOfSpaces :
    InfinityCat.IsLeftAdjoint suspensionSpectrumOfSpaces.{u} omegaInfinity.{u} :=
  exists_isSuspensionSpectrumFunctor_isLeftAdjoint.choose_spec.2

end SSet
