/-
Points over the edges of the lifts of an idealization.
-/
import Canon.Hyperbolic.BlochInvariant
import Canon.Lemmas.Hyperbolic.InfinityStabiliser
import Canon.Lemmas.Topology.SimplexVertices

/-!
# Points over the edges of lifted tetrahedra

Paired triangles of the lifts of an idealization differ by an element of the group, which carries
the points at infinity of the vertices to one another and also the points of hyperbolic space over
the middles of the edges.

## Main definitions and results

* `stdSimplex.edgeMiddle`
* `Hyperbolic.IdealizationData.exists_glue_edgeMiddle`
-/

noncomputable section

open scoped MatrixGroups

namespace stdSimplex

/-- The middle of the edge between two vertices of a simplex. -/
def edgeMiddle {n : ℕ} (i j : Fin n) : stdSimplex ℝ (Fin n) :=
  map ![i, j] barycenter

/-- Simplicial maps send middles of edges to middles of edges. -/
theorem map_edgeMiddle {n m : ℕ} (f : Fin n → Fin m) (i j : Fin n) :
    map f (edgeMiddle i j) = edgeMiddle (f i) (f j) := by
  rw [edgeMiddle, edgeMiddle, map_comp_apply]
  congr 1
  funext k
  fin_cases k <;> rfl

/-- The middle of an edge is not a vertex. -/
theorem edgeMiddle_ne_vertex {n : ℕ} {i j : Fin n} (h : i ≠ j) (k : Fin n) :
    edgeMiddle i j ≠ vertex k := by
  have hinj : Function.Injective ![i, j] := by
    intro k l
    fin_cases k <;> fin_cases l <;> simp [h, h.symm]
  refine map_ne_vertex hinj (fun l => ?_) k
  rw [Ne, eq_vertex_iff]
  show (barycenter : stdSimplex ℝ (Fin 2)).1 l ≠ 1
  rw [barycenter_apply]
  norm_num

end stdSimplex

open stdSimplex

namespace Hyperbolic

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {K : OrderedGluing}

/-- **The faces of an idealization.** An element of the group glues the points at infinity and the
middles of the edges of paired triangles of the lifts. -/
theorem IdealizationData.exists_glue_edgeMiddle (hΓ : S.IsOriented)
    {f : K.Space → CuspCompactification S.Γ} (D : IdealizationData S.Γ K f)
    (φ : Fin K.numTet × Fin 4) :
    letI := CompleteStructure.infinityAction hΓ
    ∃ γ : S.Γ,
      (∀ j, γ • D.point φ.1 (φ.2.succAbove j) =
        D.point (K.partner φ).1 ((K.partner φ).2.succAbove j)) ∧
      ∀ i j, i < j → γ • D.lift φ.1 (edgeMiddle (φ.2.succAbove i) (φ.2.succAbove j)) =
        D.lift (K.partner φ).1
          (edgeMiddle ((K.partner φ).2.succAbove i) ((K.partner φ).2.succAbove j)) := by
  let _ := CompleteStructure.infinityAction hΓ
  obtain ⟨g, hg, h₁, h₂⟩ := D.exists_glue φ
  refine ⟨⟨moebius g, hg⟩, fun j => (SiteCells.moebiusAtInfinity_eq_of_moebius_eq
    (CompleteStructure.moebius_lift hΓ ⟨moebius g, hg⟩) _).trans (h₂ j), fun i j hij => ?_⟩
  rw [← map_edgeMiddle, ← map_edgeMiddle]
  exact h₁ _ (edgeMiddle_ne_vertex hij.ne)

end Hyperbolic

end
