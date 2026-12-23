/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.FloerAnalysis.HatComplex
import Canon.Lemmas.FloerApplications.Based.Diagram

/-!
# The hat complex of a based diagram

The results of
`Canon.FloerAnalysis.HatComplex`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open scoped Manifold ContDiff

namespace FarFloer.Based

open FloerAnalysis

namespace BasedDiagram

variable (D : BasedDiagram)

/-- The *differential* `∂` *of the hat complex* of the diagram `D` for the path `J`: the linear
map on the vector space over the field with two elements spanned by the generators that sends `x`
to the sum, over the generators `y` and the classes `φ` from `x` to `y` of Maslov index one whose
multiplicity at every basepoint is zero, of the number modulo two of the points of `M(φ)/ℝ`,
times `y`. -/
noncomputable def hatDifferential (J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) :
    (D.Generator →₀ ZMod 2) →ₗ[ZMod 2] (D.Generator →₀ ZMod 2) :=
  HeegaardFloer.hatFloerDifferential SymmetricProductSpace.mk (Set.range ∘ D.lower)
    (Set.range ∘ D.upper) D.w D.w J

/-- The *relative Maslov grading* of the generators of `D`: the degree of `x` over `y` takes the
value `m` when some class `φ` of discs from `x` to `y` has a Maslov index `μ` and multiplicities
`n_{w_i}` at the basepoints with `m = μ - 2 ∑ n_{w_i}`.  For a class that avoids all basepoints
this is its Maslov index. -/
def HasDegreeDifference (x y : D.Generator) (m : ℤ) : Prop :=
  ∃ (φ : HeegaardFloer.WhitneyClass (HeegaardFloer.torus (Set.range ∘ D.lower))
      (HeegaardFloer.torus (Set.range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d) y)
    (μ : ℤ) (nw : Fin D.k → ℤ),
    HeegaardFloer.IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ μ ∧
      (∀ i, IsClassMultiplicity (Set.range ∘ D.lower) (Set.range ∘ D.upper) (D.w i) φ (nw i)) ∧
      m = HeegaardFloer.maslovDifference μ nw

/-- The total multiplicity `n_z` at the finite set `z` of points *vanishes on the periodic
domains of `D` that vanish at all basepoints*: every such domain has sum zero over `z`.  This is
the condition under which `z` filters the hat complex; it forces every point of `z` to lie off
the circles. -/
def VanishesOnPeriodic (z : Finset D.Surface) : Prop :=
  ∀ P : D.Surface → ℤ,
    Manifold3.IsPeriodicDomain Set.univ (Manifold3.circleSet D.lower)
      (Manifold3.circleSet D.upper) (Set.range D.w) P →
    ∑ p ∈ z, P p = 0

/-- The function `A` on the generators gives the *filtration levels* for the finite set `z` of
points: for every class `φ` of discs from `x` to `y` whose multiplicities at all basepoints are
one number `c`, with multiplicities `n_p` at the points `p` of `z`, the difference `A x - A y` is
`∑_{p ∈ z} (n_p - c)`.  For a class that avoids the basepoints this is `n_z(φ)`.  The levels are
determined up to a shift on each set of generators joined by such classes.  For `k` pairs of
basepoints of a knot, with `z` the `k` second points, the value at these classes is that of
formula (5).  At a point of `z` on a circle there is no multiplicity. -/
def IsLevel {Γ : Type*} [AddCommGroupWithOne Γ] (z : Finset D.Surface) (A : D.Generator → Γ) :
    Prop :=
  ∀ (x y : D.Generator)
    (φ : HeegaardFloer.WhitneyClass (HeegaardFloer.torus (Set.range ∘ D.lower))
      (HeegaardFloer.torus (Set.range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d) y)
    (c : ℤ) (n : D.Surface → ℤ),
    (∀ i, IsClassMultiplicity (Set.range ∘ D.lower) (Set.range ∘ D.upper) (D.w i) φ c) →
    (∀ p ∈ z, IsClassMultiplicity (Set.range ∘ D.lower) (Set.range ∘ D.upper) p φ (n p)) →
    A x - A y = ((∑ p ∈ z, (n p - c) : ℤ) : Γ)

end BasedDiagram

/-- The hat complexes of `(D, J)` and of `(D', J')`, filtered by the points `z` and `z'`, have
*the same filtered chain homotopy type*: both sets of points filter, and for some filtration
levels on each side the two filtered complexes are filtered chain homotopy equivalent, the
relative Maslov gradings being kept.  The type is that of the whole hat complex, summed over the
parts with a common grading (the `Spin^c` structures), which the equivalence matches up.  With no
points on either side it is the chain homotopy type of the complex. -/
def AreEquivalent (D : BasedDiagram) (J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x)
    (z : Finset D.Surface) (D' : BasedDiagram)
    (J' : ℝ → ∀ x : SymmetricProductSpace D'.Surface D'.d,
      TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x)
    (z' : Finset D'.Surface) : Prop :=
  D.VanishesOnPeriodic z ∧ D'.VanishesOnPeriodic z' ∧
    ∃ (A : D.Generator → ℤ) (A' : D'.Generator → ℤ), D.IsLevel z A ∧ D'.IsLevel z' A' ∧
      AreFilteredHomotopyEquivalent (D.hatDifferential J) D.HasDegreeDifference A
        (D'.hatDifferential J') D'.HasDegreeDifference A'

/-- The two diagrams with analytic data have *equivalent hat complexes for generic paths*: the
filtered chain homotopy types of their hat complexes, filtered by `z` and `z'`, agree, the
complex of each being taken for a generic path of its data.  That is, there is a set of generic
paths for the data of each such that any path of the one set and any of the other give equivalent
filtered complexes. -/
def AreEquivalentForGenericPaths {D D' : BasedDiagram} (data : AnalyticData D)
    (z : Finset D.Surface) (data' : AnalyticData D') (z' : Finset D'.Surface) : Prop :=
  ∃ (P : (ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop)
    (P' : (ℝ → ∀ x : SymmetricProductSpace D'.Surface D'.d,
      TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x) → Prop),
    data.HoldsForGenericPath P ∧ data'.HoldsForGenericPath P' ∧
      ∀ J J', P J → P' J' → AreEquivalent D J z D' J' z'

end FarFloer.Based
