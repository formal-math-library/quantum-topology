import Canon.Lemmas.Topology.Bruschlinsky
import Mathlib.Order.CompletePartialOrder
import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# Maps to the circle that are `1` on given circles

* `FloerAnalysis.Surgery.exists_circleMap_eq_one`: a map with degree zero on disjoint circles can be
  made `1` on them. On a compact Hausdorff space the new map differs from the old one by a map with
  a logarithm, so it has the same degree on every closed curve.
-/

open Set Function Topology Metric Bruschlinsky
open scoped Real

noncomputable section

namespace FloerAnalysis.Surgery

variable {S : Type*} [TopologicalSpace S]

/-- **A map with degree zero on disjoint circles can be made `1` on them.**  On a compact
Hausdorff space the new map differs from the old one by a map with a logarithm, so it has the
same degree on every closed curve. -/
theorem exists_circleMap_eq_one [T2Space S] [CompactSpace S] {ι : Type*} [Finite ι]
    (u : C(S, Circle)) (a : ι → C(Circle, S)) (ha : ∀ i, Injective (a i))
    (hd : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    (h0 : ∀ i, Circle.degree (u.comp (a i)) = 0) :
    ∃ f : C(S, Circle), (∀ i v, f (a i v) = 1) ∧
      ∀ c : C(Circle, S), Circle.degree (f.comp c) = Circle.degree (u.comp c) := by
  classical
  choose L hL using fun i => isNull_iff_degree_eq_zero.2 (h0 i)
  have : Fintype ι := Fintype.ofFinite ι
  set U : Set S := ⋃ i, range (a i) with hU
  have hcl : ∀ i, IsClosedEmbedding (a i) := fun i => (a i).continuous.isClosedEmbedding (ha i)
  -- the logarithms on the union of the circles
  let g : S → ℝ := fun x => ∑ i, if h : x ∈ range (a i) then
    L i ((hcl i).isEmbedding.toHomeomorph.symm ⟨x, h⟩) else 0
  have hg : ∀ i v, g (a i v) = L i v := fun i v => by
    rw [show g (a i v) = _ from Finset.sum_eq_single i (fun j _ hji => dif_neg fun hmem =>
      disjoint_left.1 (hd hji) hmem (mem_range_self v)) (by simp), dif_pos (mem_range_self v)]
    congr 1
    exact (hcl i).isEmbedding.toHomeomorph.symm_apply_eq.2 (Subtype.ext rfl)
  have hgc : ContinuousOn g U := by
    refine (locallyFinite_of_finite _).continuousOn_iUnion (fun i => (hcl i).isClosed_range)
      fun i => ?_
    rw [continuousOn_iff_continuous_domRestrict]
    refine ((L i).continuous.comp
      (hcl i).isEmbedding.toHomeomorph.symm.continuous).congr fun x => ?_
    obtain ⟨x, v, rfl⟩ := x
    exact (congrArg (L i)
      ((hcl i).isEmbedding.toHomeomorph.symm_apply_eq.2 (Subtype.ext rfl))).trans (hg i v).symm
  obtain ⟨G, hG⟩ := ContinuousMap.exists_extension
    (isClosed_iUnion_of_finite fun i => (hcl i).isClosed_range).isClosedEmbedding_subtypeVal
    (⟨U.domRestrict g, continuousOn_iff_continuous_domRestrict.1 hgc⟩ : C(U, ℝ))
  let ω : C(S, Circle) := ⟨fun x => Circle.exp (-G x), by fun_prop⟩
  refine ⟨u * ω, fun i v => ?_, fun c => ?_⟩
  · have hv : G (a i v) = L i v :=
      (DFunLike.congr_fun hG ⟨a i v, mem_iUnion.2 ⟨i, mem_range_self v⟩⟩).trans (hg i v)
    have hu : u (a i v) = Circle.exp (L i v) := hL i v
    simp [ω, hv, hu, Circle.exp_neg]
  · rw [show (u * ω).comp c = u.comp c * ω.comp c from rfl, Circle.degree_mul,
      isNull_iff_degree_eq_zero.1 (⟨(-G).comp c, fun _ => rfl⟩ : IsNull (ω.comp c)), add_zero]

end FloerAnalysis.Surgery
