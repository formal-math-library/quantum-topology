/-
The invariance of the minus complex of a knot: proof.
-/
import Canon.FloerAnalysis.MinusComplex.Statements
import Canon.FloerAnalysis.TrianglesAndAssociativity.Proofs
import Canon.Lemmas.FloerAnalysis.HS.TriangleTheorem
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.KnotInvariance

/-!
# The minus complex of a knot: proof

## Main results

* `FloerAnalysis.exists_minusComplex_invariant_proved`: the theorem.
-/

open scoped Manifold ContDiff

open Metric (sphere)

namespace FloerAnalysis

open HeegaardFloer

-- The statement's imports know no field structure on `ZMod 2` and find the norm of `ℂ` through
-- `NormedField`; elaborate to the same term.
attribute [local instance 2000] ZMod.commRing CommRing.toCommSemiring
  NormedField.toNormedCommRing Real.normedCommRing

/-- **The minus complex of a knot and its invariance.**

Route: Ozsváth–Szabó and Rasmussen: the single moves, through triangles, carry the complex along
the admissible moves that join the diagrams of a knot. -/
theorem exists_minusComplex_invariant_proved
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
  MinusLaws.exists_minusComplex_invariant_of_triangles (fun M Δ u hadm hu hφ =>
    HS.holdsForGenericPaths_triangleFacts (triangles_and_associativity_proved M Δ u hu hadm hφ).2.2) K

end FloerAnalysis
