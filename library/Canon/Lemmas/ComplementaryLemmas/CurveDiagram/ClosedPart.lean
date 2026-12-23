/-
A connected closed part of a curve diagram without crossings is one of its components.
-/
import Canon.Lemmas.ComplementaryLemmas.CurveDiagram.Removal

/-!
# Closed parts of a diagram

The components of a curve diagram on a Hausdorff surface meet at crossings and marked points only.
So a part of it that has no crossing, meets the rest at marked points only, and stays connected
without the marked points, is one component.
-/

open Set Topology CurveDiagram

namespace ComplementaryLemmas.CurveBranches

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [T2Space S] [ChartedSpace H S] {P : Finset S} {D : CurveDiagram I S P}

/-- Let a diagram be the union of two closed sets `C` and `K` which meet at marked points only, and
let no crossing lie on `C`. If `C` without the marked points is connected and dense in `C`, then `C`
is the image of one component. -/
theorem exists_image_eq {C K : Set S} (hcross : Disjoint C D.cross) (hC : IsClosed C)
    (hK : IsClosed K) (hU : K ∪ C = D.support) (hCK : C ∩ K ⊆ P) (hconn : IsConnected (C \ P))
    (hcl : C ⊆ closure (C \ P)) : ∃ c, D.path c '' dom c = C := by
  have hin : ∀ c, D.path c '' innerDom c ⊆ D.support \ P := by
    rintro c _ ⟨s, hs, rfl⟩
    exact ⟨mem_iUnion.2 ⟨c, s, innerDom_subset_dom c hs, rfl⟩, notMem_marks D hs⟩
  have hclosed : ∀ c, IsClosed (D.path c '' dom c) := fun c ↦ by
    rw [image_dom_eq_closure]
    exact isClosed_closure
  have hdisj : ∀ y ∈ C \ P, ∀ c, y ∈ D.path c '' dom c → ∀ d, y ∈ D.path d '' dom d →
      d = c := by
    rintro _ ⟨hyC, hyP⟩ c ⟨s, hs, rfl⟩ d ⟨t, ht, hts⟩
    by_contra hdc
    exact disjoint_left.1 hcross hyC (mem_cross_of_mem_components D hdc
      ⟨t, mem_innerDom_of_notMem D ht (hts ▸ hyP), hts⟩ ⟨s, mem_innerDom_of_notMem D hs hyP, rfl⟩)
  obtain ⟨x, hx, hxP⟩ := hconn.nonempty
  obtain ⟨c, s, hs, rfl⟩ := mem_iUnion.1 (hU ▸ Or.inr hx : x ∈ D.support)
  have hs' := mem_innerDom_of_notMem D hs hxP
  refine ⟨c, Subset.antisymm ?_ ?_⟩
  · -- the component does not leave the part
    rw [image_dom_eq_closure]
    refine closure_minimal ?_ hC
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 ((isPreconnected_innerDom c).image _
      fun t ht ↦ (continuousAt_path D ht).continuousWithinAt) C K hC hK (fun y hy ↦ ?_)
      (eq_empty_of_forall_notMem fun y hy ↦ (hin c hy.1).2 (hCK hy.2))).resolve_right
        fun h ↦ hxP (hCK ⟨hx, h ⟨s, hs', rfl⟩⟩)
    exact (hU ▸ (hin c hy).1 : y ∈ K ∪ C).symm
  · -- no other component meets the part
    refine hcl.trans (closure_minimal ?_ (hclosed c))
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 hconn.isPreconnected (D.path c '' dom c)
      (⋃ d ∈ {d | d ≠ c}, D.path d '' dom d) (hclosed c)
      ((toFinite _).isClosed_biUnion fun d _ ↦ hclosed d) (fun y hy ↦ ?_)
      (eq_empty_of_forall_notMem fun y hy ↦ ?_)).resolve_right fun h ↦ ?_
    · obtain ⟨d, hd⟩ := mem_iUnion.1 (hU ▸ Or.inr hy.1 : y ∈ D.support)
      by_cases hdc : d = c
      · exact Or.inl (hdc ▸ hd)
      · exact Or.inr (mem_biUnion (show d ∈ {d | d ≠ c} from hdc) hd)
    · obtain ⟨d, hdc, hd⟩ := mem_iUnion₂.1 hy.2.2
      exact hdc (hdisj y hy.1 c hy.2.1 d hd)
    · obtain ⟨d, hdc, hd⟩ := mem_iUnion₂.1 (h ⟨hx, hxP⟩)
      exact hdc (hdisj _ ⟨hx, hxP⟩ c ⟨s, hs, rfl⟩ d hd)

end ComplementaryLemmas.CurveBranches
