/-
The sides of a diagram are pointed families.
-/
import Canon.FloerAnalysis.Diagram

/-!
# The sides of a diagram are pointed families

## Main results

* `FloerAnalysis.INV.isPointedFamily_lower`: the sides of a diagram are pointed families.
* `FloerAnalysis.INV.isPointedFamily_upper`: the upper side of a diagram is a pointed family.
-/

open Set
open scoped Manifold ContDiff

namespace FloerAnalysis.INV

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {k d : ℕ}

/-- The circles `γ` are one side of a diagram with the basepoints `w`. -/
structure IsPointedFamily (w : Fin k → S) (γ : Fin d → Circle → S) : Prop where
  /-- The circles are smoothly embedded. -/
  isSmoothEmbedding : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ i)
  /-- The circles are disjoint. -/
  disjoint : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))
  /-- The basepoints are off the circles. -/
  notMem : ∀ m, w m ∉ ⋃ i, range (γ i)
  /-- Every component off the circles holds one basepoint. -/
  component : ∀ p ∉ ⋃ i, range (γ i), ∃! m, w m ∈ connectedComponentIn (⋃ i, range (γ i))ᶜ p

/-- The sides of a diagram are pointed families. -/
theorem isPointedFamily_lower (D : PointedDiagram) : IsPointedFamily D.w D.lower :=
  ⟨D.lower_isSmoothEmbedding, D.lower_disjoint, fun m h => D.w_notMem m (Or.inl h),
    D.lower_component⟩

/-- The upper side of a diagram is a pointed family. -/
theorem isPointedFamily_upper (D : PointedDiagram) : IsPointedFamily D.w D.upper :=
  ⟨D.upper_isSmoothEmbedding, D.upper_disjoint, fun m h => D.w_notMem m (Or.inr h),
    D.upper_component⟩

end FloerAnalysis.INV
