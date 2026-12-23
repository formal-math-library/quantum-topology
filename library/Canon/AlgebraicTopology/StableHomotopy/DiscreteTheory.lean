import Canon.AlgebraicTopology.StableHomotopy.AndersonDual
import Canon.AlgebraicTopology.StableHomotopy.SignTwist
import Canon.AlgebraicTopology.StableHomotopy.TypeP
import Canon.Lemmas.StableHomotopy.EquivariantHomotopy

/-!
# Discrete invertible theories with reflection structure

Freed–Hopkins §6.3 fix the real structure `γ = 1 - σ` on `I_{ℤ(1)}`. The exponential sequence
(6.35) then carries it to a real structure `ν'₀` on `I_{ℂˣ}`: the inclusion
`I_{ℤ(1)}^γ → Hℂ` is equivariant for complex conjugation on `Hℂ`, and `Σⁿ I_{ℂˣ}` with `ν'₀` is
the homotopy fibre of its `(n+1)`-fold suspension. A discrete theory with reflection structure
(Ansatz 7.13 (i)) is a class of equivariant maps into that fibre, and composition with the
projection of the fibre gives the continuous theory that records its deformation class.

## Main definitions

* `GSpectrum.fiber f`: the homotopy fibre of an equivariant map of naive `G`-spectra.
* `Complex.IsPeriodInclusion θ f`: the homomorphism `f : K → M` is, up to isomorphism, the
  inclusion of `ℤ(1) = 2π√-1 ℤ` in `ℂ`, with `θ` the complex conjugation.
* `GSpectrum.IsRealExponentialInclusion J d i`: the map `i` is the suspended inclusion
  `Σᵈ I_{ℤ(1)}^γ → Σᵈ Hℂ` of spectra with real structures.
* `GSpectrum.RealExponentialSequence J d`: the exponential sequence
  `Σᵈ⁻¹ I_{ℂˣ} → Σᵈ I_{ℤ(1)}^γ → Σᵈ Hℂ` of spectra with real structures.
-/

universe u

open CategoryTheory

namespace GSpectrum

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The homotopy fibre of an equivariant map `f : X → Y` of naive `G`-spectra: a group element
moves the point of `X` and, pointwise, the path in `Y`. -/
def fiber {X Y : GSpectrum.{u} G} (f : X ⟶ Y) : GSpectrum.{u} G where
  toSequentialSpectrum := SequentialSpectrum.fiber f.hom
  act n g := SequentialSpectrum.Hom.app (f.fiberAct g) n
  act_one n q := ContinuousMap.MappingFiber.ext (X.act_one n q.1.1) fun r => Y.act_one n (q.1.2 r)
  act_mul n g h q := ContinuousMap.MappingFiber.ext (X.act_mul n g h q.1.1)
    fun r => Y.act_mul n g h (q.1.2 r)
  continuous_act n := Continuous.subtype_mk (((X.continuous_act n).comp
    (continuous_fst.prodMk (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))).prodMk
      ((Y.pathSpectrum.continuous_act n).comp (continuous_fst.prodMk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))) _
  act_base n g := (f.fiberAct g).app_base n
  act_structMap n g t q := (f.fiberAct g).app_structMap n t q

/-- The projection of the homotopy fibre of an equivariant map to its source. -/
def fiberProjection {X Y : GSpectrum.{u} G} (f : X ⟶ Y) : fiber f ⟶ X :=
  ⟨SequentialSpectrum.fiberProj f.hom, fun _ _ _ => rfl⟩

end GSpectrum

/-- A homomorphism `f : K → M` with a map `θ : M → M` is, up to isomorphism, the inclusion of
`ℤ(1)`, the kernel of the exponential, in `ℂ` with complex conjugation: an isomorphism of `M`
with the additive group of `ℂ` carries `θ` to complex conjugation and the image of `f` onto
`ℤ(1)`, and `f` is injective. -/
def Complex.IsPeriodInclusion {K M : Type*} [Group K] [Group M] (θ : M → M) (f : K →* M) : Prop :=
  ∃ ι : M →* Multiplicative ℂ, Function.Bijective ι ∧
    (∀ x, Multiplicative.toAdd (ι (θ x)) = (starRingEnd ℂ) (Multiplicative.toAdd (ι x))) ∧
    Function.Injective f ∧
    Set.range (fun a => ι (f a)) = {ζ | Complex.exp (Multiplicative.toAdd ζ) = 1}

namespace GSpectrum

/-- For a spectrum `J` that is `I_{ℤ(1)}`, the equivariant map `i : Σᵈ I_{ℤ(1)}^γ → C` is the
inclusion of the suspended exponential sequence: `C` has homotopy only in degree `d`, and in that
degree `i` is the inclusion of `ℤ(1)` in `ℂ`, the reflection of `C` acting by complex
conjugation. -/
def IsRealExponentialInclusion (J : SequentialSpectrum.{0}) (d : ℕ) {C : GSpectrum.{0} ℤˣ}
    (i : gammaTwist ((trivial ℤˣ).obj (SequentialSpectrum.suspension^[d] J)) ⟶ C) : Prop :=
  J.IsAndersonDual 0 ∧ (∀ k : ℤ, k ≠ d → Subsingleton (C.toSequentialSpectrum.homotopyGroup k)) ∧
    Complex.IsPeriodInclusion (SequentialSpectrum.Hom.homotopyGroupMap (C.actMap (-1)) (d : ℤ))
      (SequentialSpectrum.Hom.homotopyGroupMap i.hom (d : ℤ))

/-- An exponential sequence of spectra with real structures in degree `d`, for a spectrum `J` that
is `I_{ℤ(1)}`: the fibration sequence

  `Σᵈ⁻¹ I_{ℂˣ} → Σᵈ I_{ℤ(1)}^γ → Σᵈ Hℂ`

of Freed–Hopkins (8.24), which the sequence (6.35) gives. It consists of the spectrum `Σᵈ Hℂ` with
complex conjugation, the inclusion of `Σᵈ I_{ℤ(1)}^γ` in it, which is `ℤ(1) ⊆ ℂ` in degree `d`, and
the spectrum `Σᵈ⁻¹ I_{ℂˣ}` with the real structure `ν'₀` and its map to `Σᵈ I_{ℤ(1)}^γ`, which are
the homotopy fibre of the inclusion and its projection. The map before it in the sequence is then
the exponential: its kernel on `π_d (Σᵈ Hℂ) = ℂ` is `ℤ(1)`, and it is onto
`π_{d-1} (Σᵈ⁻¹ I_{ℂˣ}) = ℂˣ`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.67
See more: freed-hopkins-reflection-positivity-invertible-phases p.52
Convention: the sequence is that of (8.24) on the targets, with `d` in the place of `n + 1`, so it is (6.35) suspended and rotated by one step, and `exp` is its connecting map; a cofibration sequence of spectra is a fibration sequence; `Σᵈ I_{ℤ(1)}^γ` is the twist of `Σᵈ J` with the trivial involution; `Hℂ` with conjugation is given by its homotopy, which determines it. -/
structure RealExponentialSequence (J : SequentialSpectrum.{0}) (d : ℕ) where
  /-- The spectrum `Σᵈ⁻¹ I_{ℂˣ}` with the real structure `ν'₀`. -/
  unitsDual : GSpectrum.{0} ℤˣ
  /-- The class of the map to `Σᵈ I_{ℤ(1)}^γ`. -/
  toContinuous : BorelHomotopyClasses unitsDual
    (gammaTwist ((trivial ℤˣ).obj (SequentialSpectrum.suspension^[d] J)))
  /-- The spectrum `Σᵈ Hℂ` with complex conjugation. -/
  realComplex : GSpectrum.{0} ℤˣ
  /-- The map `Σᵈ I_{ℤ(1)}^γ → Σᵈ Hℂ`. -/
  inclusion : gammaTwist ((trivial ℤˣ).obj (SequentialSpectrum.suspension^[d] J)) ⟶ realComplex
  /-- The map is the inclusion of `ℤ(1)` in `ℂ` with complex conjugation, in degree `d`. -/
  isRealExponentialInclusion : IsRealExponentialInclusion J d inclusion
  /-- The first two spectra with their map are the homotopy fibre of the inclusion. -/
  exists_iso_fiber :
    ∃ e : (toBorelHomotopyCategory ℤˣ).obj unitsDual ≅
        (toBorelHomotopyCategory ℤˣ).obj (fiber inclusion),
      toContinuous = e.hom ≫ (toBorelHomotopyCategory ℤˣ).map (fiberProjection inclusion)

/-- The map to `Σᵈ I_{ℤ(1)}^γ` is the projection of the fibre of some real exponential inclusion. -/
theorem RealExponentialSequence.exists_inclusion {J : SequentialSpectrum.{0}} {d : ℕ}
    (E : RealExponentialSequence J d) :
    ∃ (C : GSpectrum.{0} ℤˣ)
      (i : gammaTwist ((trivial ℤˣ).obj (SequentialSpectrum.suspension^[d] J)) ⟶ C),
      IsRealExponentialInclusion J d i ∧
        ∃ e : (toBorelHomotopyCategory ℤˣ).obj E.unitsDual ≅
            (toBorelHomotopyCategory ℤˣ).obj (fiber i),
          E.toContinuous = e.hom ≫ (toBorelHomotopyCategory ℤˣ).map (fiberProjection i) :=
  ⟨E.realComplex, E.inclusion, E.isRealExponentialInclusion, E.exists_iso_fiber⟩

end GSpectrum
