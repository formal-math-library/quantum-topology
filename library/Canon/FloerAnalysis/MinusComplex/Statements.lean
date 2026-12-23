/-
The minus complex of a knot and its invariance: statement.
-/
import Canon.FloerAnalysis.FilteredHomotopy
import Canon.Geometry.Manifold.SymmetricProduct.HolomorphicStructure
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.KnotDiagram
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The minus complex of a knot

## Main statements

* `FloerAnalysis.exists_minusComplex_invariant`: the filtered chain homotopy type over `F₂[U]` of
  the minus complex is an invariant of the isotopy class of the knot.
-/

open scoped Manifold ContDiff

open Metric (sphere)

namespace FloerAnalysis

open HeegaardFloer

/-- **The minus complex of a knot and its invariance.**  For every oriented knot `K` in the
three-sphere there is one finitely generated free filtered complex over `F₂[U]`, given by
gradings `M₀`, `A₀` of a basis and a differential `δ₀`, such that the following holds for every
knot `K'` isotopic to `K` and every doubly pointed Heegaard diagram of `K'`, its basepoints `w`
(the one of `D`) and `z`, with a complex structure for which no non-constant holomorphic sphere
meets a generator, and data for nearly symmetric structures whose open set has its closure off
the two tori.  For a generic path `J` near the complex structure:

* the sums defining `∂` are finite: a class of Maslov index one has finitely many holomorphic
  discs up to translation, and from each generator only finitely many such classes have a disc;
* `∂ ∘ ∂ = 0`;
* the generators have the Maslov grading `M` and the Alexander grading `A`, and for any such
  gradings `∂` lowers `M` by one and respects the Alexander filtration, `U` having degree `-2`
  and lowering the level by one, and `(CF⁻, ∂)` is filtered chain homotopy equivalent over
  `F₂[U]`, by maps that keep the Maslov grading, to the complex `(M₀, A₀, δ₀)`.

So two diagrams of isotopic knots have filtered chain homotopy equivalent complexes.  The discs
and paths live in the holomorphic structure `Sym^g(j)` of the symmetric product,
`SymmetricProductSpace.holomorphicStructure`.

Catalogue: qt-thm-w-step-floer-minus-complex-and-its-invariance

Convention: dependence only on the isotopy class is one complex given by all diagrams of all isotopic knots; a diagram carries j with no sphere through a generator and (j, η, V), a marked point per region, closure of V off the tori, as for the hat complex; near: in some open set containing Sym^g(j). -/
theorem exists_minusComplex_invariant
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (n : ℕ) (M₀ : Fin n → ℤ) (A₀ : Fin n → Fin 1 → ℚ)
      (δ₀ : (Fin n →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
        (Fin n →₀ MvPolynomial (Fin 1) (ZMod 2))),
      Grid.IsFilteredComplex (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M₀)
        (alexanderLevel id A₀) δ₀ ∧
      ∀ K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, K.IsotopicB K' →
      ∀ (D : AnalyticDiagram (Manifold.sphereOrientation 3)) (z : D.Surface),
        Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
          (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
          (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z) K' →
        letI := SymmetricProductSpace.holomorphicStructure D.Surface (D.genus + 1 - 1)
        D.HoldsForGenericPath fun
          (J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
            TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
              TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x) =>
          (∀ (x y : ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)))
            (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 y.1),
            IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ 1 →
            (unparametrizedModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J
              (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 y.1 φ).Finite) ∧
          (∀ x : ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)),
            {p : Σ y : ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)),
                WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 y.1 |
              IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) p.2 1 ∧
                (unparametrizedModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J
                  (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 p.1.1
                  p.2).Nonempty}.Finite) ∧
          minusDifferential (Set.range ∘ D.lower) (Set.range ∘ D.upper)
              (fun _ : Fin 1 => D.basepoint) J ∘ₗ
            minusDifferential (Set.range ∘ D.lower) (Set.range ∘ D.upper)
              (fun _ : Fin 1 => D.basepoint) J = 0 ∧
          (∃ M A, IsGrading (Set.range ∘ D.lower) (Set.range ∘ D.upper)
            (fun _ : Fin 1 => D.basepoint) (fun _ : Fin 1 => z) J (id : Fin 1 → Fin 1) M A) ∧
          ∀ M A, IsGrading (Set.range ∘ D.lower) (Set.range ∘ D.upper)
            (fun _ : Fin 1 => D.basepoint) (fun _ : Fin 1 => z) J (id : Fin 1 → Fin 1) M A →
            Grid.IsFilteredComplex (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M)
              (alexanderLevel id A)
              (minusDifferential (Set.range ∘ D.lower) (Set.range ∘ D.upper)
                (fun _ : Fin 1 => D.basepoint) J) ∧
            FilteredHomotopyEquivalent (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M)
              (alexanderLevel id A)
              (minusDifferential (Set.range ∘ D.lower) (Set.range ∘ D.upper)
                (fun _ : Fin 1 => D.basepoint) J)
              (maslovPiece M₀) (alexanderLevel id A₀) δ₀ :=
  sorry

end FloerAnalysis
