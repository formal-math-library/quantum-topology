import Canon.AlgebraicTopology.StableHomotopy.ReflectionComparison.TheorySpaces
import Canon.Lemmas.FurtherNotions.TheorySpaces.ExponentialInclusion

/-!
# Deformation classes of discrete reflection positive theories

Freed–Hopkins Definition 8.8 forms the space of discrete invertible reflection positive theories
as the homotopy pullback of the continuous ones and of the discrete theories with reflection
structure over the continuous theories with reflection structure. The deformation classes of
discrete theories are the image of the homomorphism (8.27), from the classes of discrete theories
to the classes of continuous ones.

## Main definitions

* `FurtherNotions.TheorySpaces.liftableClasses δ D`: the image of the theories with a lift along `δ`.
* `FurtherNotions.TheorySpaces.exponentialSequence d`: the exponential sequence (8.24).
* `SymmetryType.Stabilization.ReflectionLift.DeformationClasses T`: the deformation classes of
  discrete invertible reflection positive theories.
-/

open CategoryTheory CartesianMonoidalCategory Opposite HigherCat

noncomputable section

namespace FurtherNotions.TheorySpaces

variable {A : SequentialSpectrum.{0}} {Z : GSpectrum.{0} ℤˣ}
  (δ : Z ⟶ ((GSpectrum.trivial ℤˣ).obj A).gammaTwist)

/-- The map `Map_{ℤ/2}(X, Z) → Map_{ℤ/2}(X, A^γ)` of a map `δ : Z → A^γ`, all smashed with
`S^{σ-1}`. -/
def changeCoefficients (X : GSpectrum.{0} ℤˣ) :
    equivariantMaps (GSpectrum.deltaTwistFunctor.obj X) (GSpectrum.deltaTwistFunctor.obj Z) ⟶
      equivariantMaps (GSpectrum.deltaTwistFunctor.obj X) (barStarTwist A) :=
  equivariantMaps.map (𝟙 _) (GSpectrum.deltaTwistFunctor.map δ)

variable (D : PositivitySpan GSpectrum.signLoopFunctor)

variable (A) in
/-- The theory with reflection structure of a reflection positive theory, a map out of the bulk. -/
def bulkPart : ((spanTheories A).obj (op D)).left ⟶
    equivariantMaps (GSpectrum.deltaTwistFunctor.obj D.bulk) (barStarTwist A) :=
  ((spanTheories A).obj (op D)).hom ≫ fst (equivariantMaps (GSpectrum.deltaTwistFunctor.obj D.bulk)
    (barStarTwist A)) (positiveTheories D.positive.loop A)

/-- The classes of reflection positive theories that come from a theory with a lift along `δ : Z →
A^γ` of its theory with reflection structure. The theories with such a lift form the homotopy
pullback of the theories with reflection structure with values in `Z` and the reflection positive
theories, over the theories with reflection structure. -/
def liftableClasses : Set (SSet.π₀ ((spanTheories A).obj (op D)).left) :=
  Set.range (SSet.mapπ₀ (hoPullback.snd (changeCoefficients δ D.bulk) (bulkPart A D)))

/-- The exponential sequence `Σᵈ⁻¹ I_{ℂˣ} → Σᵈ Iℤ(1)^γ → Σᵈ Hℂ` of spectra with real structures. -/
def exponentialSequence (d : ℕ) : GSpectrum.RealExponentialSequence andersonDual d :=
  (nonempty_realExponentialSequence_andersonDual d).some

end FurtherNotions.TheorySpaces

namespace SymmetryType.Stabilization.ReflectionLift

open FurtherNotions.TheorySpaces

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  (T : S.Stabilization)

/-- The deformation classes of discrete invertible reflection positive `n`-dimensional extended
topological field theories with symmetry type `(H_n, ρ_n)`, for `n = m + 1`: the image of the
homomorphism (8.27) from `π₀` of the space of discrete theories to `π₀` of the space of continuous
ones. The discrete theories with reflection structure have values in the spectrum `Σⁿ I_{ℂˣ}` with
the real structure `ν'₀`, the first term of the exponential sequence (8.24).

Both spaces are those of Definition 8.8 for every symmetry type. For `n = 1` and `H₁ = SO(1)` that
definition asks positivity at the positively oriented point only, as `H₀` is trivial by (2.22), and
the set is the two gradings of Example 5.3's line; Theorem 1.1, whose proof uses `H₁/H₀ = S⁰`, is
about `ρ₁` onto `O(1)` there.

See more: freed-hopkins-reflection-positivity-invertible-phases p.68
Convention: `H_{n-1}` is that of (2.22): for `SO(1)` it is trivial and both gradings of Ex. 5.3 count; Thm 1.1 needs `ρ₁` onto `O(1)`. The set is the image of (8.27) in Def. 8.8's classes; `Σⁿ I_{ℂˣ}` with its map to `Σ^{n+1} Iℤ(1)^γ` is that of a chosen exponential sequence (8.24), and all give the same set. -/
def DeformationClasses : Set (SSet.π₀ (reflectionPositiveTheories T)) :=
  liftableClasses (GSpectrum.fiberProjection (exponentialSequence (m + 1 + 1)).inclusion)
    (T.reflectionLift.span 0)

end SymmetryType.Stabilization.ReflectionLift
