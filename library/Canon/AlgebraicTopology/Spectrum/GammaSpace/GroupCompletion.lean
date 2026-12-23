import Canon.AlgebraicTopology.Spectrum.GammaSpace
import Canon.AlgebraicTopology.HomotopyColimit.Pushout

universe u

open CategoryTheory Limits Opposite MonoidalCategory unitInterval

noncomputable section

namespace FinBasedSet

/-- The fold map `∇ : 2₊ → 1₊`, sending both non-basepoints to `1`.
See more: Schwede, Symmetric spectra, §7.4, unnumbered construction before Proposition 7.23.
Catalogue: ht-con-rigidified-translation-map-on-a-special-space. -/
def foldTwo : plus 2 ⟶ plus 1 := ObjectProperty.homMk ⟨Option.map fun _ => 0, rfl⟩

/-- The projection `pᵢ : 2₊ → 1₊` (`i = 0, 1` for Schwede's `p₁, p₂`), sending `i` to `1` and the
other point to the basepoint.
See more: Schwede, Symmetric spectra, §7.4, unnumbered construction before Proposition 7.23.
Catalogue: ht-con-rigidified-translation-map-on-a-special-space. -/
def projTwo (i : Fin 2) : plus 2 ⟶ plus 1 :=
  ObjectProperty.homMk ⟨fun o => o.bind fun j => if j = i then some 0 else none, rfl⟩

end FinBasedSet

namespace GammaSpace

open FinBasedSet

/-- The basepoint of `X(A)`: the image of the point `X(0₊)` under the based map `0₊ → A`.
See more: Schwede, Symmetric spectra, §7.4, unnumbered construction before Proposition 7.23.
Catalogue: ht-con-rigidified-translation-map-on-a-special-space. -/
def basepoint (X : GammaSpace.{u}) (A : FinBasedSet) : X.obj.obj A :=
  X.obj.map (ObjectProperty.homMk ⟨fun _ => A.obj.point, rfl⟩ : plus 0 ⟶ A)
    X.property.some.default

/-- A translation datum on a Γ-space `X`: a map `ψ : X(1₊) → X(2₊)` such that `p₁* ∘ ψ` is the
constant map at a point `ψ₀` and `p₂* ∘ ψ` is based homotopic to the identity of `X(1₊)`.
See more: Schwede, Symmetric spectra, §7.4, unnumbered construction before Proposition 7.23.
Catalogue: ht-con-rigidified-translation-map-on-a-special-space. -/
structure TranslationDatum (X : GammaSpace.{u}) where
  /-- The map `ψ : X(1₊) → X(2₊)`. -/
  ψ : X.obj.obj (plus 1) ⟶ X.obj.obj (plus 2)
  /-- The translating point `ψ₀ ∈ X(1₊)`. -/
  ψ₀ : X.obj.obj (plus 1)
  /-- `p₁* ∘ ψ` is the constant map at `ψ₀`. -/
  fst_comp : ψ ≫ X.obj.map (projTwo 0) = TopCat.ofHom (ContinuousMap.const _ ψ₀)
  /-- `p₂* ∘ ψ` is homotopic to the identity through maps fixing the basepoint. -/
  snd_comp : ContinuousMap.BasedHomotopic (ψ ≫ X.obj.map (projTwo 1)).hom (ContinuousMap.id _)
    (X.basepoint (plus 1)) (X.basepoint (plus 1))

namespace TranslationDatum

variable {X : GammaSpace.{u}} (D : X.TranslationDatum)

/-- The rigidified translation `λ = ∇* ∘ ψ : X(1₊) → X(2₊) → X(1₊)`; on `π₀ X(1₊)` of a special
`X` it is translation by `[ψ₀]`.
See more: Schwede, Symmetric spectra, §7.4, unnumbered construction before Proposition 7.23.
Catalogue: ht-con-rigidified-translation-map-on-a-special-space. -/
def translation : X.obj.obj (plus 1) ⟶ X.obj.obj (plus 1) := D.ψ ≫ X.obj.map foldTwo

/-- The telescope `X∞` of `X(1₊) −λ→ X(1₊) −λ→ ⋯`.
See more: Schwede, Symmetric spectra, §7.4, unnumbered construction before Proposition 7.23.
Catalogue: ht-con-mapping-telescope-x-infinity-of-iterated-translations-and-it. -/
abbrev telescope : Type u :=
  ContinuousMap.MappingTelescope (A := fun _ : ℕ => X.obj.obj (plus 1)) fun _ => D.translation.hom

/-- The inclusion `x ↦ (n, x, 0)` of the `n`-th copy of `X(1₊)` into `X∞`.
See more: Schwede, Symmetric spectra, §7.4, unnumbered construction before Proposition 7.23.
Catalogue: ht-con-mapping-telescope-x-infinity-of-iterated-translations-and-it. -/
def telescopeStage (n : ℕ) : C(X.obj.obj (plus 1), D.telescope) :=
  ⟨fun x => Quot.mk _ ⟨n, (x, 0)⟩,
    continuous_quot_mk.comp (continuous_sigmaMk.comp (continuous_id.prodMk continuous_const))⟩

end TranslationDatum

end GammaSpace
