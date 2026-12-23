/-
Product sutured manifolds have diagrams without circles.
-/
import Canon.Bridge.Proofs.Sutured.Product.Height
import Canon.Lemmas.Sutured.DiagramOfField.Assembly
import Canon.Lemmas.Sutured.HomologyEndpoints

/-!
# Product sutured manifolds at the end of a hierarchy

A balanced product sutured manifold, over any compact surface, has an admissible diagram without
circles.  These are the pieces at which a hierarchy of a taut sutured manifold stops.

## Main results

* `Sutured.SuturedManifold.IsProduct.exists_diagram_without_circles`
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡∂ 3) M} (γ : SuturedManifold o)

/-- **A balanced product sutured manifold has a diagram without circles**, which is admissible. -/
theorem SuturedManifold.IsProduct.exists_diagram_without_circles (hγ : γ.IsProduct)
    (hbal : γ.IsBalanced) : ∃ D : BalancedDiagram γ, D.size = 0 ∧ D.IsAdmissible := by
  obtain ⟨w, f, hgl⟩ := hγ.exists_isGradientLike
  obtain ⟨D, hD, -, -⟩ := hgl.exists_balancedDiagram hγ.1 hbal.2.2 (α := -(1 / 2)) (β := 1 / 2)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (fun i => i.elim0) (fun j => j.elim0)
    fun i => i.elim0
  exact ⟨D, hD, D.isAdmissible_of_size_eq_zero hD⟩

end Sutured
