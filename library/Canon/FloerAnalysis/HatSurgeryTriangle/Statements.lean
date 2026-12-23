/-
The surgery exact triangle of hat Heegaard Floer homology: statement.
-/
import Canon.FloerAnalysis.Moves
import Canon.Geometry.Manifold.SymmetricProduct.HolomorphicStructure
import Canon.HeegaardFloer.Holomorphic.HatComplex
import Canon.Manifold3.OrientedSurgery
import Mathlib.Algebra.Exact.Basic

/-!
# The surgery exact triangle for the hat theory

A knot in a closed oriented three-manifold `Y`, together with a tubular neighbourhood, has a
meridian `μ` and a longitude `λ`.  The hat Floer groups of `Y` and of its surgeries along `λ` and
along `μ + λ`, each computed from any admissible pointed diagram, form an exact triangle.

## Main statement

* `FloerAnalysis.exists_hat_surgery_exact_triangle`: the triangle.
-/

open scoped Manifold ContDiff

namespace FloerAnalysis

open HeegaardFloer

/-- **The surgery exact triangle for the hat theory.**  Let `Y` be a closed connected oriented
smooth three-manifold, `K` a knot in `Y` and `T` a tubular neighbourhood of `K`, positively
oriented, whose parallel is the longitude `λ` and whose meridian is `μ`.  Let `M₀` and `M₁` be
oriented manifolds obtained by surgery along `λ` and along `μ + λ`, that is, along `T` with the
coefficients `0/1` and `1/1`.  Each of `Y`, `M₀`, `M₁` has an admissible singly pointed diagram
with data for nearly symmetric structures.  For any three such diagrams, data, and generic paths
there are linear maps between the homologies of their hat complexes over the field with two
elements, all generators of whatever `Spin^c` structure together, in the cyclic order
`Y → M₀ → M₁ → Y`, that are exact at each of the three.  Almost complex
structures act on the tangent spaces of `Sym^d(Σ)` for the holomorphic structure `Sym^d(j)`,
`SymmetricProductSpace.holomorphicStructure`.

Catalogue: qt-thm-w-step-floer-hat-surgery-triangle
Convention: a longitude is given as the parallel of a tubular neighbourhood, oriented along the knot, and the meridian turns positively about it, so that `μ + λ` is the coefficient `1/1`; an exact triangle is three maps exact at all three groups; diagrams have at least one circle of each kind. -/
theorem exists_hat_surgery_exact_triangle
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (oY : Manifold.Orientation (𝓡 3) Y) (K : Knot.Link (𝓡 3) Y 1) (T : Knot.Tube K)
    (M₀ : Type) [TopologicalSpace M₀] [T2Space M₀]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₀] [IsManifold (𝓡 3) ∞ M₀]
    (o₀ : Manifold.Orientation (𝓡 3) M₀)
    (h₀ : Manifold3.IsOrientedDehnSurgery oY T (fun _ => 0) (fun _ => 1) o₀)
    (M₁ : Type) [TopologicalSpace M₁] [T2Space M₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [IsManifold (𝓡 3) ∞ M₁]
    (o₁ : Manifold.Orientation (𝓡 3) M₁)
    (h₁ : Manifold3.IsOrientedDehnSurgery oY T (fun _ => 1) (fun _ => 1) o₁) :
    ((∃ D : PointedDiagram,
        D.k = 1 ∧ D.IsAdmissible ∧ D.IsDiagramOf oY ∧ Nonempty (AnalyticData D)) ∧
      (∃ D : PointedDiagram,
        D.k = 1 ∧ D.IsAdmissible ∧ D.IsDiagramOf o₀ ∧ Nonempty (AnalyticData D)) ∧
      ∃ D : PointedDiagram,
        D.k = 1 ∧ D.IsAdmissible ∧ D.IsDiagramOf o₁ ∧ Nonempty (AnalyticData D)) ∧
    ∀ D D₀ D₁ : PointedDiagram, D.k = 1 → D₀.k = 1 → D₁.k = 1 →
      D.IsAdmissible → D₀.IsAdmissible → D₁.IsAdmissible →
      D.IsDiagramOf oY → D₀.IsDiagramOf o₀ → D₁.IsDiagramOf o₁ →
      letI := SymmetricProductSpace.holomorphicStructure D.Surface D.d
      letI := SymmetricProductSpace.holomorphicStructure D₀.Surface D₀.d
      letI := SymmetricProductSpace.holomorphicStructure D₁.Surface D₁.d
      ∀ (A : AnalyticData D) (A₀ : AnalyticData D₀) (A₁ : AnalyticData D₁),
        A.HoldsForGenericPath fun (J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
            TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p) =>
          A₀.HoldsForGenericPath fun (J₀ : ℝ → ∀ p : SymmetricProductSpace D₀.Surface D₀.d,
              TangentSpace 𝓘(ℝ, Fin D₀.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D₀.d → ℂ) p) =>
            A₁.HoldsForGenericPath fun (J₁ : ℝ → ∀ p : SymmetricProductSpace D₁.Surface D₁.d,
                TangentSpace 𝓘(ℝ, Fin D₁.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D₁.d → ℂ) p) =>
              ∃ (f : hatFloerHomology (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.w J →ₗ[ZMod 2]
                    hatFloerHomology (Set.range ∘ D₀.lower) (Set.range ∘ D₀.upper) D₀.w J₀)
                (g : hatFloerHomology (Set.range ∘ D₀.lower) (Set.range ∘ D₀.upper) D₀.w J₀
                    →ₗ[ZMod 2]
                    hatFloerHomology (Set.range ∘ D₁.lower) (Set.range ∘ D₁.upper) D₁.w J₁)
                (h : hatFloerHomology (Set.range ∘ D₁.lower) (Set.range ∘ D₁.upper) D₁.w J₁
                    →ₗ[ZMod 2]
                    hatFloerHomology (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.w J),
                Function.Exact f g ∧ Function.Exact g h ∧ Function.Exact h f :=
  sorry

end FloerAnalysis
