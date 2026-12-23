import Canon.Topology.VectorBundle.Structure
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs


open Bundle

namespace Manifold

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H) (M : Type*) [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M]
  {G : Type*} [Group G] [TopologicalSpace G]

/-- An unstable `G`-structure: a `G`-cocycle and frames of `TM` over its opens, whose comparisons
are the images of the transition functions under `ρ`. -/
structure TangentGStructure [IsTopologicalGroup G] (ρ : G →ₜ* GL (Fin n) ℝ) extends
    Bundle.GCocycle G M where
  /-- The chart containing `U a`. -/
  chart : M → atlas H M
  U_subset : ∀ a, U a ⊆ (chart a).1.source
  /-- The frame over `U a`, read in the chart at `a`. -/
  frame : M → M → GL (Fin n) ℝ
  continuousOn_frame : ∀ a, ContinuousOn (frame a) (U a)
  spec : ∀ a b y, y ∈ U a → y ∈ U b → (ρ (transition a b y) : Matrix (Fin n) (Fin n) ℝ) =
    (frame b y)⁻¹.val * tangentCoordMatrix I M (chart a) (chart b) y * (frame a y).val

def HasGStructure [IsTopologicalGroup G] (ρ : G →ₜ* GL (Fin n) ℝ) : Prop :=
  Nonempty (TangentGStructure I M ρ)

end Manifold
