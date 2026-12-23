import Canon.Lemmas.ComplementaryLemmas.Kontsevich.BeadClass
import Canon.Lemmas.FurtherTheorems.LoopExpansion.MarkedIso
import Canon.Topology.Knot.Kontsevich.Basic

/-!
# The series of a marked open diagram among all open diagrams

A marked open diagram stands for a series of open Jacobi diagrams. Renaming its vertices and edges
does not change this series, and its terms are the values of the underlying graph with the marks on
one half of every edge.

## Main definition

* `ComplementaryLemmas.HairMap.degreeTerm`: the terms of a series ordered by the degree.

## Main results

* `ComplementaryLemmas.HairMap.fullExpand_rename`: renaming does not change the series.
* `ComplementaryLemmas.HairMap.fullExpand_chosenOpenDiagram`: the series of a marked graph.
-/

noncomputable section

namespace ComplementaryLemmas.HairMap

open Jacobi Jacobi.Diagram SkeinStructure.LoopExpansion SkeinStructure.LoopExpansion.Beads
  FurtherTheorems.LoopExpansion

/-- The term of degree `d` of a series of graphs with `N` trivalent vertices to which legs are
attached: `x j` collects the graphs with `j` legs, whose degree is half of `N + 2 * j`. -/
def degreeTerm {A : Type*} [AddCommMonoid A] (N : ℕ) (x : ℕ → A) (d : ℕ) : A :=
  ∑ j ∈ Finset.range (d + 1), if N + 2 * j = 2 * d then x j else 0

/-- **Renaming** the vertices and the edges does not change the series. -/
theorem fullExpand_rename {M M' : MarkedOpenDiagram ℚ} {f : M.V ≃ M'.V} {g : M.E ≃ M'.E}
    (h : ∀ x, M'.glue (renamePlace f g x) = renamePlace f g (M.glue x))
    (hs : ∀ e, M'.series (g e) = M.series e) : fullExpand M' = fullExpand M := by
  refine Subtype.ext (PowerSeries.ext fun d => ?_)
  simp only [fullExpand, PowerSeries.coeff_mk]
  refine Finset.sum_equiv (g.arrowCongr (Equiv.refl ℕ)).symm (fun n => ?_) fun n _ => ?_
  · simp only [Finset.mem_filter, Fintype.mem_piFinset, Fintype.card_congr f]
    refine and_congr ⟨fun h1 e => h1 (g e), fun h1 e => ?_⟩ ?_
    · simpa using h1 (g.symm e)
    · rw [← Equiv.sum_comp g]
      rfl
  · have hgraph : M'.attachGraph n =
        (M.attachGraph fun e => n (g e)).map (renameHalf f g n) := by
      refine Diagram.ext fun y => ?_
      obtain ⟨x, rfl⟩ := (renameHalf f g n).surjective y
      rw [Diagram.map_pair_apply]
      exact (attachFun_rename h n x).symm
    rw [hgraph, FullOpenSpace.cls_map, ← Equiv.prod_comp g]
    simp only [hs]
    rfl

variable {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L] [IsEmpty L]
  {G : Diagram V L} {c : HalfEdge V L → Prop} [DecidablePred c]

/-- **The series of a marked graph** whose marks are on one half of every edge. -/
theorem fullExpand_chosenOpenDiagram (hc : OneHalf G c) {f : HalfEdge V L → PowerSeries ℚ}
    (hf : ∀ h, ¬ c h → f h = 1) (d : ℕ) :
    PowerSeries.coeff d (fullExpand (chosenOpenDiagram hc f)).1 =
      degreeTerm (Fintype.card V) (beadValue ℚ G f) d := by
  set M := chosenOpenDiagram hc f with hM
  have hcls : ∀ n : HalfEdge V L → ℕ, (∀ h, ¬ c h → n h = 0) →
      FullOpenSpace.cls ℚ (M.attachGraph fun e => n e.1) = beadClass ℚ G n := fun n hn => by
    rw [beadClass, ← attachGraph_chosenOpenDiagram hc f n hn, chosenHalf, FullOpenSpace.cls_map]
  have hcard : Fintype.card M.V = Fintype.card V := rfl
  have hoff : ∀ m h, ¬ c h → spreadCount hc f m h = 0 := fun m h hh => dif_neg hh
  have hon : ∀ m (e : M.E), spreadCount hc f m e.1 = m e := fun m e => dif_pos e.2
  have hsum : ∀ n : HalfEdge V L → ℕ, (∀ h, ¬ c h → n h = 0) →
      ∑ h, n h = ∑ e : M.E, n e.1 := by
    intro n hn
    rw [← Finset.sum_subtype (Finset.univ.filter c) (by simp) n]
    exact (Finset.sum_subset (Finset.filter_subset _ _) fun h _ hh =>
      hn h fun hc' => hh (Finset.mem_filter.2 ⟨Finset.mem_univ h, hc'⟩)).symm
  have hprod : ∀ n : HalfEdge V L → ℕ, (∀ h, ¬ c h → n h = 0) →
      ∏ h, PowerSeries.coeff (n h) (f h) = ∏ e : M.E, PowerSeries.coeff (n e.1) (f e.1) := by
    intro n hn
    rw [← Finset.prod_subtype (Finset.univ.filter c) (by simp)
      fun h => PowerSeries.coeff (n h) (f h)]
    refine (Finset.prod_subset (Finset.filter_subset _ _) fun h _ hh => ?_).symm
    have hch : ¬ c h := fun hc' => hh (Finset.mem_filter.2 ⟨Finset.mem_univ h, hc'⟩)
    rw [hn h hch, hf h hch, PowerSeries.coeff_one, if_pos rfl]
  have hkeep : ∀ n : HalfEdge V L → ℕ,
      (∏ h, PowerSeries.coeff (n h) (f h)) • beadClass ℚ G n ≠ 0 → ∀ h, ¬ c h → n h = 0 :=
    fun n hn h hh => by
    by_contra h0
    exact hn (by rw [Finset.prod_eq_zero (Finset.mem_univ h)
      (by rw [hf h hh, PowerSeries.coeff_one, if_neg h0]), zero_smul])
  simp only [fullExpand, PowerSeries.coeff_mk, hcard]
  by_cases hj : ∃ j, Fintype.card V + 2 * j = 2 * d
  swap
  · rw [Finset.sum_eq_zero fun n hn => absurd ⟨_, (Finset.mem_filter.1 hn).2⟩ hj, degreeTerm,
      Finset.sum_eq_zero fun j _ => if_neg fun h => hj ⟨j, h⟩]
  obtain ⟨j, hj⟩ := hj
  have hdeg : degreeTerm (Fintype.card V) (beadValue ℚ G f) d = beadValue ℚ G f j := by
    rw [degreeTerm, Finset.sum_eq_single j (fun i _ hi => if_neg fun h => hi (by omega))
      (fun h => absurd (Finset.mem_range.2 (by omega)) h), if_pos hj]
  rw [hdeg, beadValue, ← Finset.sum_filter_of_ne fun n _ => hkeep n]
  symm
  refine Finset.sum_bij' (fun n _ e => n e.1) (fun m _ => spreadCount hc f m) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hn ⊢
    refine ⟨fun e => lt_of_lt_of_le (hn.1.1 e.1) (by omega), ?_⟩
    rw [← hsum n hn.2, hn.1.2, hj]
  · intro m hm
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hm ⊢
    have hs : ∑ h, spreadCount hc f m h = j := by
      rw [hsum _ (hoff m), Finset.sum_congr rfl fun e _ => hon m e]
      exact Nat.eq_of_mul_eq_mul_left two_pos (Nat.add_left_cancel (hm.2.trans hj.symm))
    refine ⟨⟨fun h => ?_, hs⟩, hoff m⟩
    have := Finset.single_le_sum (fun i _ => Nat.zero_le (spreadCount hc f m i)) (Finset.mem_univ h)
    omega
  · intro n hn
    simp only [Finset.mem_filter] at hn
    funext h
    by_cases hh : c h
    · exact dif_pos hh
    · rw [hoff _ h hh, hn.2 h hh]
  · intro m _
    exact funext (hon m)
  · intro n hn
    simp only [Finset.mem_filter] at hn
    rw [← hcls n hn.2, hprod n hn.2]

end ComplementaryLemmas.HairMap
