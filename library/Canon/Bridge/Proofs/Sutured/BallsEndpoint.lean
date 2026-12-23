/-
Balls with one suture each have non-zero homology modulo two.
-/
import Canon.Bridge.Proofs.Sutured.BallDiagram
import Canon.Lemmas.Sutured.DiagramOfField.Assembly
import Canon.Lemmas.Sutured.HomologyEndpoints

/-!
# The end of a hierarchy

A balanced sutured manifold made of closed balls with one suture each has an admissible diagram
without circles, whose homology modulo two is a line.  These are the pieces at which a hierarchy
of a taut sutured manifold stops.

## Main results

* `Sutured.exists_diagram_without_circles_of_balls`
* `Sutured.exists_diagram_without_circles_of_ball`: the case of one ball.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡∂ 3) M} (γ : SuturedManifold o)

/-- **Balls with one suture each have a diagram without circles.**  It is admissible and its
homology modulo two is a line, in particular not zero. -/
theorem exists_diagram_without_circles_of_balls (hγ : γ.IsBalanced) (ht : γ.tori = ∅)
    (ι : Fin γ.numAnnuli → Manifold.ClosedBall 3 → M)
    (hι : ∀ i, IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ (ι i)) (hinj : ∀ i, Injective (ι i))
    (hdisj : Pairwise fun i j => Disjoint (range (ι i)) (range (ι j)))
    (hcover : ∀ q, ∃ i, q ∈ range (ι i)) (hcol : ∀ i, range (γ.collar i) ⊆ range (ι i)) :
    ∃ D : BalancedDiagram γ, D.size = 0 ∧ D.IsAdmissible := by
  obtain ⟨w, f, hgl⟩ := exists_isGradientLike_of_balls γ ht ι hι hinj hdisj hcover hcol
  obtain ⟨D, hD, -, -⟩ := hgl.exists_balancedDiagram ht hγ.2.2 (α := -(1 / 2)) (β := 1 / 2)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (fun i => i.elim0) (fun j => j.elim0)
    fun i => i.elim0
  exact ⟨D, hD, D.isAdmissible_of_size_eq_zero hD⟩

/-- A balanced ball with one suture has a diagram without circles. -/
theorem exists_diagram_without_circles_of_ball (hγ : γ.IsBalanced) (ht : γ.tori = ∅)
    (hn : γ.numAnnuli = 1) (e : Manifold.ClosedBall 3 ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M) :
    ∃ D : BalancedDiagram γ, D.size = 0 ∧ D.IsAdmissible :=
  have : Subsingleton (Fin γ.numAnnuli) := hn ▸ inferInstance
  exists_diagram_without_circles_of_balls γ hγ ht (fun _ => e) (fun _ => e.isLocalDiffeomorph)
    (fun _ => e.injective) (fun i j h => (h (Subsingleton.elim i j)).elim)
    (fun q => ⟨⟨0, by omega⟩, e.symm q, e.apply_symm_apply q⟩)
    fun _ x _ => ⟨e.symm x, e.apply_symm_apply x⟩

end Sutured
