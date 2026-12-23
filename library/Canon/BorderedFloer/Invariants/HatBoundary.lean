/-
The differential of the hat complex of a Heegaard diagram with analytic data.
-/
import Canon.FloerAnalysis.Domain
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram

/-!
# The differential of the hat complex

The complex `CF-hat` of a Heegaard diagram is spanned over the field with two elements by the
common points of the two tori, and its differential counts holomorphic disks that miss the
basepoint.

## Main definition

* `HeegaardFloer.AnalyticDiagram.hatBoundaryMap`: the differential of `CF-hat` of a diagram.
-/

open scoped Manifold ContDiff

namespace HeegaardFloer

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- The differential of the hat complex of a diagram with analytic data, on the vector space over
the field with two elements spanned by its generators: the coefficient of `y` in `∂x` is the number
mod two of holomorphic disks from `x` to `y`, up to translation, in the classes of index one that
miss the basepoint. On an admissible diagram and for a generic path these disks form finite sets,
and the coefficients are their numbers of elements modulo two:
`FloerTheory.HatInvariance.holdsForGenericPath_hatBoundaryMap_eq_card`. Disks counted mod two have no
signs, so no system of orientations of their moduli spaces is chosen, as it is for integer
coefficients. On an admissible diagram and for a generic path the differential squares to zero and
has the homology of the manifold
(`FloerTheory.HatInvariance.holdsForGenericPath_homology_hatBoundaryMap`). It is the differential of
the hat complex for several basepoints, taken for the one basepoint:
`FloerTheory.HatBoundary.hatBoundaryMap_eq_hatFloerDifferential`.

See more: sarkar-wang-algorithm-heegaard-floer p.3 ; ozsvath-szabo-holomorphic-disks p.33 ; lipshitz-sarkar-khovanov-homology-detects p.9
Convention: one basepoint, all Spin^c structures; mod two, where Ozsváth–Szabó need no orientation system; the source's differential if the diagram is admissible and the path generic nearly symmetric; else classes without unique index or multiplicity, infinite counts and paths not almost complex count zero. -/
noncomputable def AnalyticDiagram.hatBoundaryMap (D : AnalyticDiagram o)
    (J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
      TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x) :
    (↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)) →₀ ZMod 2) →ₗ[ZMod 2]
      (↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)) →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun x => ∑ᶠ y, Finsupp.single y
    (∑ᶠ (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 y.1)
      (_ : (∀ μ, IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ μ ↔ μ = 1) ∧
        ∀ n, FloerAnalysis.IsClassMultiplicity (Set.range ∘ D.lower) (Set.range ∘ D.upper)
          D.basepoint φ n ↔ n = 0),
      ((unparametrizedModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J (torus (Set.range ∘ D.lower))
        (torus (Set.range ∘ D.upper)) x.1 y.1 φ).ncard : ZMod 2))

end HeegaardFloer
