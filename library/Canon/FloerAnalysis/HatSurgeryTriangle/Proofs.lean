/-
Proof of the surgery exact triangle of hat Heegaard Floer homology.
-/
import Canon.FloerAnalysis.HatSurgeryTriangle.Statements
import Canon.FloerAnalysis.TrianglesAndAssociativity.Proofs
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.HatTriangleOfTriangles

/-!
# The surgery exact triangle for the hat theory, proved

A manifold and its two surgeries are the three pairs of one quadruple of small width, and the
theorem on triangles makes the triangle maps with the tops an exact triangle.

## Main result

* `FloerAnalysis.exists_hat_surgery_exact_triangle_proved`: the triangle.
-/

open scoped Manifold ContDiff

namespace FloerAnalysis

open HeegaardFloer

-- With only the imports of the statement these instances are the ones found.
attribute [local instance 2000] NormedField.toNormedCommRing
attribute [local instance 3000] Real.normedCommRing Real.semiring

/-- The surgery exact triangle for the hat theory, proved.

Route: Ozsváth and Szabó, *Holomorphic disks and three-manifold invariants*, Section 9, the proof
of the surgery triangle copied for the hat theory.  A quadruple presents the three manifolds
(`Surgery.exists_triangleDiagrams`), its product of tops vanishes and small triangles lead every
generator to its copy (`Surgery.hasTriangleModels_of_fredholm`), and associativity from
`triangles_and_associativity_proved` makes the composite null homotopic.  Departures: in place of
the energy filtration, levels compatible with weighted points away from the small picture order the
generators (`Surgery.exists_exact_triangle_of_levels`), and any other diagrams are reached by the
invariance along moves (`Surgery.exists_hat_triangle_of_inputs`). -/
theorem exists_hat_surgery_exact_triangle_proved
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
  Surgery.exists_hat_triangle_of_triangles
    (fun M Δ w hM hw hv =>
      HS.holdsForGenericPaths_triangleFacts
        (triangles_and_associativity_proved M Δ w hw hM hv).2.2) h₀ h₁

end FloerAnalysis
