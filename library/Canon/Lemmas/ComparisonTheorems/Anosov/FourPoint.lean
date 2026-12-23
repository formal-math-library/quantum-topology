/-
The four-point condition for word distances.
-/
import Canon.Lemmas.GroupTheory.WordHyperbolicAction.Quasiconvex

/-!
# The four-point condition for word distances

In a word-hyperbolic group the distances in the Cayley graph of every finite generating set satisfy
the four-point condition, with a natural number as its constant.
-/

open SimpleGraph

namespace ComparisonTheorems.Anosov

/-- The word distances of a hyperbolic group satisfy the four-point condition. -/
theorem exists_fourPoint_dist {G : Type*} [Group G] (hG : Group.IsWordHyperbolic G) {S : Set G}
    (hS : S.Finite) (hgen : Subgroup.closure S = ⊤) :
    ∃ δ : ℕ, ∀ x y z w : G, (mulCayley S).dist x z + (mulCayley S).dist y w ≤
      max ((mulCayley S).dist x y + (mulCayley S).dist z w)
        ((mulCayley S).dist x w + (mulCayley S).dist y z) + δ := by
  have hc := connected_mulCayley hgen
  let _ := PseudoEMetricSpace.toPseudoMetricSpace (MetricGraph.edist_ne_top hc)
  obtain ⟨η, -, hη⟩ := hG.exists_fourPoint hS hgen
  have hd : ∀ a b : G, Dist.dist (MetricGraph.ofVertex a : MetricGraph (mulCayley S))
      (MetricGraph.ofVertex b) = ((mulCayley S).dist a b : ℝ) := fun a b => by
    rw [dist_edist, MetricGraph.edist_ofVertex hc, ENNReal.toReal_natCast]
  refine ⟨⌈η⌉₊, fun x y z w => ?_⟩
  have h := hη (MetricGraph.ofVertex x) (MetricGraph.ofVertex y) (MetricGraph.ofVertex z)
    (MetricGraph.ofVertex w)
  simp only [hd] at h
  exact_mod_cast h.trans (add_le_add le_rfl (Nat.le_ceil η))

end ComparisonTheorems.Anosov
