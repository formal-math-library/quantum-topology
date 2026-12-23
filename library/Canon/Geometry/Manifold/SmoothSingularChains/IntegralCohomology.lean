/-
Integral cochains on smooth singular chains and periods of differential forms.
-/
import Canon.Geometry.Manifold.DifferentialCharacter
import Canon.Geometry.Manifold.SmoothSingularChains.Functorial
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Integral cohomology of smooth singular cochains

An integral cochain of degree `k` on a smooth manifold is a homomorphism `C_k(M) → ℤ` on smooth
singular chains. It is a cocycle when it vanishes on boundaries and a coboundary when it is the
composite of a cochain of degree `k - 1` with the boundary. The class of a cocycle is the image of
the de Rham class of a form `Ω` in real cohomology when the periods of `Ω` on smooth cycles are
the values of the cocycle.

## Main definitions

* `Manifold.smoothCocycles`, `Manifold.smoothCoboundaries`, `Manifold.smoothCohomology`: the
  integral cocycles, coboundaries and classes of degree `k + 1`.
* `Manifold.smoothCohomology.mk`: the class of a cocycle.
* `Manifold.HasIntegralPeriods`: the periods of a form on smooth cycles are integers.
* `Manifold.HasRealImage`: the real image of an integral class is the class of a form.
* `Manifold.cycleOfChain`: a chain of positive degree with zero boundary as a cycle.
* `Manifold.HasCharacteristicPair`: a differential character has a given curvature and
  characteristic class.
-/

open CategoryTheory
open scoped Manifold ContDiff

universe u

noncomputable section

namespace Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type u) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The integral cocycles of degree `k + 1`: the homomorphisms `C_{k+1}(M) → ℤ` that vanish on
the boundaries of chains of dimension `k + 2`. -/
def smoothCocycles (k : ℕ) : Submodule ℤ ((SmoothSimplex I M (k + 1) →₀ ℤ) →ₗ[ℤ] ℤ) :=
  LinearMap.ker (LinearMap.lcomp ℤ ℤ (chainBoundary (I := I) (M := M) (k + 1)))

/-- The integral coboundaries of degree `k + 1`: the cochains `ψ ∘ ∂` for cochains `ψ` of
degree `k`. -/
def smoothCoboundaries (k : ℕ) : Submodule ℤ ((SmoothSimplex I M (k + 1) →₀ ℤ) →ₗ[ℤ] ℤ) :=
  LinearMap.range (LinearMap.lcomp ℤ ℤ (chainBoundary (I := I) (M := M) k))

/-- The integral cohomology `H^{k+1}(M; ℤ)` of the smooth singular cochains: cocycles modulo
coboundaries. -/
abbrev smoothCohomology (k : ℕ) : Type u :=
  smoothCocycles I M k ⧸ (smoothCoboundaries I M k).submoduleOf (smoothCocycles I M k)

variable {I M}

/-- The class of an integral cocycle. -/
def smoothCohomology.mk {k : ℕ} (c : smoothCocycles I M k) : smoothCohomology I M k :=
  Submodule.Quotient.mk c

variable (I) in
/-- The form `Ω` has integral periods: its integral over every smooth singular cycle is an
integer. -/
def HasIntegralPeriods {k : ℕ} (Ω : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ) : Prop :=
  ∀ z : SmoothSimplex I M (k + 1) →₀ ℤ, chainBoundary k z = 0 →
    ∃ n : ℤ, chainIntegral I Ω z = n

/-- The image `ρ(φ)` of the integral class `φ` in real cohomology is the class of the form `Ω`:
some cocycle of `φ` takes on each smooth cycle the integral of `Ω` over it. -/
def HasRealImage {k : ℕ} (φ : smoothCohomology I M k)
    (Ω : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ) : Prop :=
  ∃ c : smoothCocycles I M k, smoothCohomology.mk c = φ ∧
    ∀ z : SmoothSimplex I M (k + 1) →₀ ℤ, chainBoundary k z = 0 →
      chainIntegral I Ω z = (c.1 z : ℝ)

/-- A smooth singular chain of positive degree with zero boundary, as an element of the group of
cycles of the chain complex; it is the only cycle with that underlying chain. -/
def cycleOfChain {k : ℕ} (z : SmoothSimplex I M (k + 1) →₀ ℤ) (hz : chainBoundary k z = 0) :
    ((smoothSingularChainComplex I M).cycles (k + 1) : ModuleCat.{u} ℤ) :=
  (smoothSingularChainComplex.exists_iCycles_eq_succ I M k z hz).choose

/-- The chain underlying `cycleOfChain z hz` is `z`. -/
theorem iCycles_cycleOfChain {k : ℕ} (z : SmoothSimplex I M (k + 1) →₀ ℤ)
    (hz : chainBoundary k z = 0) :
    ((smoothSingularChainComplex I M).iCycles (k + 1)).hom (cycleOfChain z hz) = z :=
  (smoothSingularChainComplex.exists_iCycles_eq_succ I M k z hz).choose_spec

/-- The differential character `α` of degree `k + 1` has for associated pair `(Ω, φ)`, a form and
an integral class of degree `k + 2`: there are a real cochain `T` and a cocycle `c` of `φ` such
that `α` is `T` modulo `ℤ` on cycles and `∫_B Ω = ⟨c, B⟩ + T (∂B)` on all chains `B`. -/
def HasCharacteristicPair {k : ℕ} (α : differentialCharacters I M (k + 1))
    (Ω : (x : M) → TangentSpace I x [⋀^Fin (k + 2)]→L[ℝ] ℝ) (φ : smoothCohomology I M (k + 1)) :
    Prop :=
  ∃ (T : (SmoothSimplex I M (k + 1) →₀ ℤ) →ₗ[ℤ] ℝ) (c : smoothCocycles I M (k + 1)),
    smoothCohomology.mk c = φ ∧
    (∀ (z : SmoothSimplex I M (k + 1) →₀ ℤ) (hz : chainBoundary k z = 0),
      α.1 (cycleOfChain z hz) = (T z : AddCircle (1 : ℝ))) ∧
    ∀ B : SmoothSimplex I M (k + 2) →₀ ℤ,
      chainIntegral I Ω B = (c.1 B : ℝ) + T (chainBoundary (k + 1) B)

end Manifold
