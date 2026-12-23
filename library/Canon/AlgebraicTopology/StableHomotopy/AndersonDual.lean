import Canon.AlgebraicTopology.StableHomotopy.BrownComenetzDual
import Canon.Lemmas.StableHomotopy.Fiber
import Mathlib.Analysis.Complex.Exponential

/-!
# The Anderson dual spectrum `I_{ℤ(1)}` and its shifts

Freed–Hopkins §5.3 obtain the spectrum `I_{ℤ(1)}` from the exponential sequence
`ℤ(1) → ℂ → ℂˣ`: the exponential is a homomorphism `π_0 Hℂ = ℂ → ℂˣ`, so it corresponds to a map
of spectra `exp : Hℂ → I_{ℂˣ}` from the Eilenberg–MacLane spectrum of `ℂ` to the
Brown–Comenetz-type dual of `ℂˣ`, and `Hℂ → I_{ℂˣ} → Σ I_{ℤ(1)}` is a fibration sequence. The
Anderson dual `Σ^{n+1} I_{ℤ(1)}` is a shift of the homotopy fibre `I_{ℤ(1)}` of this map.

The definitions are properties of a given spectrum. The spectra `Hℂ` and `I_{ℂˣ}` enter with
their universal properties, `[B, Hℂ] ≅ Hom (π_0 B, ℂ)` and `[B, I_{ℂˣ}] ≅ Hom (π_0 B, ℂˣ)` for
every spectrum `B`, which determine them, the map `exp` and its homotopy fibre up to isomorphism
in the homotopy category.

## Main definitions

* `SequentialSpectrum.IsEilenbergMacLane H θ`: the spectrum `H` is an Eilenberg–MacLane spectrum
  of the abelian group `A`, by the isomorphism `θ : π_0 H → A`.
* `SequentialSpectrum.RepresentsCharacters H θ`: maps of spectra into `H` are classified by the
  homomorphisms that they induce from `π_0` to the target of `θ`.
* `SequentialSpectrum.RepresentsExponential f θ ε`: the map `f` is the exponential on `π_0`.
* `SequentialSpectrum.IsShiftedFiber m f K`: the spectrum `K` is the `m`-fold shift of the
  homotopy fibre of `f`.
* `SequentialSpectrum.IsAndersonDual m K`: the spectrum `K` is the shift `Σ^m I_{ℤ(1)}` of the
  homotopy fibre `I_{ℤ(1)}` of the exponential map `Hℂ → I_{ℂˣ}`.
-/

universe u

open CategoryTheory

namespace SequentialSpectrum

/-- A spectrum `H` with a homomorphism `θ : π_0 H → A` is an Eilenberg–MacLane spectrum of the
abelian group `A` when `θ` is an isomorphism and all the other homotopy groups of `H` are
trivial. The group `A` is written additively and the homotopy groups multiplicatively. -/
def IsEilenbergMacLane (H : SequentialSpectrum.{u}) {A : Type*} [AddCommGroup A]
    (θ : H.homotopyGroup 0 →* Multiplicative A) : Prop :=
  Function.Bijective θ ∧ ∀ k : ℤ, k ≠ 0 → Subsingleton (H.homotopyGroup k)

/-- A spectrum `H` with a homomorphism `θ : π_0 H → M` to an abelian group `M` represents the
homomorphisms from `π_0` to `M` when, for every spectrum `B`, taking the induced map on `π_0` and
composing with `θ` is a bijection from the set `[B, H]` of morphisms `B ⟶ H` in the homotopy
category of spectra onto `Hom (π_0 B, M)`. The group `M` is written multiplicatively, as the
homotopy groups are. -/
def RepresentsCharacters (H : SequentialSpectrum.{u}) {M : Type*} [CommGroup M]
    (θ : H.homotopyGroup 0 →* M) : Prop :=
  ∀ B : SequentialSpectrum.{u}, Function.Bijective fun g : HomotopyClasses B H =>
    θ.comp ((hoHomotopyGroupCommGrp 0).map g).hom

/-- The map of spectra `f : H → I` represents the exponential `ℂ → ℂˣ` through the homomorphisms
`θ : π_0 H → ℂ` and `ε : π_0 I → ℂˣ`: the composite `ε ∘ π_0 f` is `exp ∘ θ`. -/
def RepresentsExponential {H I : SequentialSpectrum.{u}} (f : H ⟶ I)
    (θ : H.homotopyGroup 0 →* Multiplicative ℂ) (ε : I.homotopyGroup 0 →* ℂˣ) : Prop :=
  ∀ x : H.homotopyGroup 0,
    (ε (Hom.homotopyGroupMap f 0 x) : ℂ) = Complex.exp (Multiplicative.toAdd (θ x))

/-- The spectrum `K` is, in the homotopy category, the `m`-fold shift of the homotopy fibre of
`f`: its `m`-fold suspension for `m ≥ 0` and its `-m`-fold loop spectrum for `m < 0`. -/
def IsShiftedFiber {H I : SequentialSpectrum.{u}} (m : ℤ) (f : H ⟶ I)
    (K : SequentialSpectrum.{u}) : Prop :=
  Nonempty (toHomotopyCategory.obj K ≅
    toHomotopyCategory.obj (suspension^[m.toNat] (loop^[(-m).toNat] (fiber f))))

/-- The spectrum `K` is the `m`-fold shift `Σ^m I_{ℤ(1)}` of the spectrum `I_{ℤ(1)}`, for an
integer `m`; for `m = n + 1` this is the Anderson dual `Σ^{n+1} I_{ℤ(1)}`, and for `m = 0` the
spectrum `I_{ℤ(1)}` itself. Here `I_{ℤ(1)}` is the homotopy fibre of a map of spectra
`f : H → I` that represents the exponential. The spectrum `H` is `Hℂ` under both of its
descriptions: the Eilenberg–MacLane spectrum of `ℂ`, by an isomorphism `θ : π_0 H → ℂ`, and the
spectrum that represents `Hom (π_0 B, ℂ)` on spectra `B`, through `θ`. The spectrum `I` with a
character `ε : π_0 I → ℂˣ` is a Brown–Comenetz-type dual of `ℂˣ`, and `ε ∘ π_0 f = exp ∘ θ`, so
that the class of `f` corresponds to the exponential under `[H, I] ≅ Hom (π_0 H, ℂˣ)`. The
definition is a property of the isomorphism class of `K` in the homotopy category of spectra:
`K` is isomorphic there to the `m`-fold suspension of such a fibre, or to its `-m`-fold loop
spectrum when `m` is negative.

See more: freed-hopkins-reflection-positivity-invertible-phases p.36
See more: freed-hopkins-reflection-positivity-invertible-phases p.36
Convention: the index `m` counts suspensions, the source's case being `m = n + 1`; a negative shift is an iterated loop spectrum; `I_{ℤ(1)}` is the homotopy fibre of `exp` (the page's departure); `Hℂ` comes with its universal property `[B, Hℂ] ≅ Hom (π_0 B, ℂ)`, making that fibre well defined. -/
def IsAndersonDual (m : ℤ) (K : SequentialSpectrum.{u}) : Prop :=
  ∃ (H I : SequentialSpectrum.{u}) (θ : H.homotopyGroup 0 →* Multiplicative ℂ)
    (ε : I.homotopyGroup 0 →* ℂˣ) (f : H ⟶ I),
    H.IsEilenbergMacLane θ ∧ H.RepresentsCharacters θ ∧ I.IsBrownComenetzDual ε ∧
    RepresentsExponential f θ ε ∧ IsShiftedFiber m f K

end SequentialSpectrum
