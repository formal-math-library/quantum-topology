/-
The correction term is well defined.
-/
import Canon.Geometry.Manifold.SymmetricProduct.HolomorphicStructure
import Canon.HeegaardFloer.CorrectionTerm
import Canon.Manifold3.RationalHomologySphere
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The correction term is well defined

## Main statement

* `FloerAnalysis.correctionTerm_wellDefined`: the absolute grading exists and is unique, `HF^∞` of
  a rational homology sphere is one tower, and the correction term is a well-defined invariant.
-/

open scoped Manifold ContDiff Polynomial LaurentPolynomial

noncomputable section

namespace FloerAnalysis

open HeegaardFloer

/-- **The correction term is well defined.**  Let `Y` be a rational homology three-sphere with an
orientation `o`.  Every `Spin^c` structure on it has torsion first Chern class.  There is an
absolute grading, and any two agree on the generators of each structure of every diagram of `Y` of
positive genus.  Let `t` be a structure.  Diagrams admissible for `t` exist; each has systems of
orientations, and for each of these and a generic path, with integer coefficients: `HF^∞` is
`ℤ[U, U⁻¹]` over `ℤ[U]`; `HF⁺` is the direct sum of its homogeneous parts, `U` lowering the degree
by two; it is zero in all low degrees; `π` is bijective in all high degrees; in particular some
homogeneous elements of its image have infinite order and their degrees are bounded below, and the
least of them is the number `d(Y, t)`.  So this number does not depend on the grading, the diagram,
the orientations or the path, and it is unchanged by orientation preserving diffeomorphisms.  The
last clause is the normalisation: on a diagram of the three-sphere `HF⁺` is
`ℤ[U, U⁻¹] / U ℤ[U]` with its bottom in degree zero.

Catalogue: qt-thm-w-well-definedness-of-the-ozsvathszabo-correction
Convention: the degree formula for cobordism maps is a clause of `FloerAnalysis.IsAbsoluteGrading`, whose existence is asserted here; diagrams have positive genus, as stabilisation allows.
First proved or stated (we believe): Ozsváth, Szabó (2003), Absolutely graded Floer homologies and intersection forms for four-manifolds with boundary; Ozsváth, Szabó (2004), Holomorphic disks and topological invariants for closed three-manifolds [invariance of Floer homology]; Ozsváth, Szabó (2006), Holomorphic triangles and invariants for smooth four-manifolds [cobordism maps]. -/
theorem correctionTerm_wellDefined
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (o : Manifold.Orientation (𝓡 3) Y) (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) :
    (∀ s : Manifold.VectorFieldClass (𝓡 3) Y, HasTorsionChernClass o s) ∧
    (∃ deg : DegreeFamily, IsAbsoluteGrading deg) ∧
    (∀ deg deg' : DegreeFamily, IsAbsoluteGrading deg → IsAbsoluteGrading deg' →
      ∀ (D : AnalyticDiagram o) (t : Manifold.VectorFieldClass (𝓡 3) Y), 0 < D.genus →
        let G : Set ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)) := D.spinGenerators t
        ∀ x ∈ G, deg D x = deg' D x) ∧
    (∀ t : Manifold.VectorFieldClass (𝓡 3) Y,
      (∃ D : AnalyticDiagram o, 0 < D.genus ∧ (∀ f, D.IsAdmissibleFor f t)) ∧
      ∃ d : ℚ, (∀ d', IsCorrectionTerm o t d' ↔ d' = d) ∧
        ∀ deg : DegreeFamily, IsAbsoluteGrading deg → ∀ D : AnalyticDiagram o, 0 < D.genus →
          (∀ f, D.IsAdmissibleFor f t) → Nonempty D.Orientations ∧
          letI := SymmetricProductSpace.holomorphicStructure D.Surface (D.genus + 1 - 1)
          let G : Set ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)) := D.spinGenerators t
          ∀ or : D.Orientations, D.HoldsForGenericPath fun
            (J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
            TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
              TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x) =>
            Nonempty (infinityHomology or J G ≃ₗ[ℤ[X]] ℤ[T;T⁻¹]) ∧
            ∃ (M : ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)) → ℤ)
              (hM : D.IsRelativeGrading G M ∧ D.gradingIndeterminacy G = 0) (a : ℚ),
              IsLiftedGrading deg D t M a ∧
              let piece := plusPiece or J G ⟨M, hM⟩
              let pieceInfinity := infinityPiece or J G ⟨M, hM⟩
              DirectSum.IsInternal piece ∧
              (∀ k g, g ∈ piece k → (Polynomial.X : ℤ[X]) • g ∈ piece (k - 2)) ∧
              (∃ k₀, ∀ k < k₀, piece k = ⊥) ∧
              (∃ k₁, ∀ k ≥ k₁, (∀ g ∈ piece k, ∃ h ∈ pieceInfinity k, MapsToPlus or J G h g) ∧
                ∀ h ∈ pieceInfinity k, MapsToPlus or J G h 0 → h = 0) ∧
              IsTowerBottom or J t d) ∧
    (∀ (Y' : Type) [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y'] [ConnectedSpace Y']
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
      (o' : Manifold.Orientation (𝓡 3) Y') (f : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y')
      (t : Manifold.VectorFieldClass (𝓡 3) Y) (t' : Manifold.VectorFieldClass (𝓡 3) Y') (d : ℚ),
      o.Preserves o' f → IsCarriedBy f t t' →
        (IsCorrectionTerm o t d ↔ IsCorrectionTerm o' t' d)) ∧
    ∀ (deg : DegreeFamily)
      (o₀ : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (D : AnalyticDiagram o₀) (t₀), IsAbsoluteGrading deg → 0 < D.genus →
      (∀ f, D.IsAdmissibleFor f t₀) → Nonempty D.Orientations ∧
      letI := SymmetricProductSpace.holomorphicStructure D.Surface (D.genus + 1 - 1)
      let G : Set ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)) := D.spinGenerators t₀
      ∀ or : D.Orientations, D.HoldsForGenericPath fun
        (J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
            TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
              TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x) =>
        Nonempty (plusHomology or J G ≃ₗ[ℤ[X]]
          ℤ[T;T⁻¹] ⧸ Submodule.span ℤ[X] {(LaurentPolynomial.T 1 : ℤ[T;T⁻¹])}) ∧
        ∃ (M : ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)) → ℤ)
          (hM : D.IsRelativeGrading G M ∧ D.gradingIndeterminacy G = 0) (a : ℚ),
          IsLiftedGrading deg D t₀ M a ∧
          IsLeast {q : ℚ | ∃ (k : ℤ) (g : plusHomology or J G),
            g ∈ plusPiece or J G ⟨M, hM⟩ k ∧ g ≠ 0 ∧ q = k + a} 0 :=
  sorry

end FloerAnalysis
