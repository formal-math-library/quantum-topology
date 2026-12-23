/-
The hat rank of a three-manifold and exact triangles of hat homologies.
-/
import Canon.FloerAnalysis.Diagram
import Canon.FloerAnalysis.Moves
import Canon.Geometry.Manifold.SymmetricProduct
import Canon.HeegaardFloer.Holomorphic.HatComplex
import Canon.Manifold.Orientation

/-!
# Hat ranks and hat triangles

What is proved of surgeries is stated for all admissible diagrams with one basepoint: the
dimension of the hat homology, and exact triangles of the hat homologies of three manifolds.

## Main definitions

* `FloerAnalysis.Surgery.IsHatRank`: the dimension on every admissible diagram.
* `FloerAnalysis.Surgery.HasHatTriangle`: exact triangles on all admissible diagrams.
-/

open Set Function Module HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Surgery

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {N : Type*} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {P : Type*} [TopologicalSpace P] [T2Space P]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]

/-- For every admissible diagram with one basepoint of the oriented manifold and all analytic
data, the hat homology for a generic path has dimension `r`. -/
def IsHatRank (o : Manifold.Orientation (𝓡 3) M) (r : ℕ) : Prop :=
  ∀ D : PointedDiagram, D.k = 1 → D.IsDiagramOf o → D.IsAdmissible →
    ∀ A : AnalyticData D, A.HoldsForGenericPath fun J =>
      finrank (ZMod 2) (hatFloerHomology (range ∘ D.lower) (range ∘ D.upper) D.w J) = r

/-- For all admissible diagrams with one basepoint of the three manifolds, analytic data and
generic paths, the hat homologies form an exact triangle. -/
def HasHatTriangle (o : Manifold.Orientation (𝓡 3) M) (o₀ : Manifold.Orientation (𝓡 3) N)
    (o₁ : Manifold.Orientation (𝓡 3) P) : Prop :=
  ∀ D D₀ D₁ : PointedDiagram, D.k = 1 → D₀.k = 1 → D₁.k = 1 →
    D.IsAdmissible → D₀.IsAdmissible → D₁.IsAdmissible →
    D.IsDiagramOf o → D₀.IsDiagramOf o₀ → D₁.IsDiagramOf o₁ →
    ∀ (A : AnalyticData D) (A₀ : AnalyticData D₀) (A₁ : AnalyticData D₁),
      A.HoldsForGenericPath fun J =>
        A₀.HoldsForGenericPath fun J₀ =>
          A₁.HoldsForGenericPath fun J₁ =>
            ∃ (f : hatFloerHomology (range ∘ D.lower) (range ∘ D.upper) D.w J →ₗ[ZMod 2]
                  hatFloerHomology (range ∘ D₀.lower) (range ∘ D₀.upper) D₀.w J₀)
              (g : hatFloerHomology (range ∘ D₀.lower) (range ∘ D₀.upper) D₀.w J₀ →ₗ[ZMod 2]
                  hatFloerHomology (range ∘ D₁.lower) (range ∘ D₁.upper) D₁.w J₁)
              (h : hatFloerHomology (range ∘ D₁.lower) (range ∘ D₁.upper) D₁.w J₁ →ₗ[ZMod 2]
                  hatFloerHomology (range ∘ D.lower) (range ∘ D.upper) D.w J),
              Exact f g ∧ Exact g h ∧ Exact h f

end FloerAnalysis.Surgery

end
