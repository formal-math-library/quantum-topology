/-
The strands of the cores of the pair through the two bores.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.CorePassages
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.CorePolygons

/-!
# The strands of the pair

Curves near the polygons of the two cores run through the bores only at five marked edges; this
gives the strands wanted by the tower of the pair.

## Main results

* `FarFloer.HaydenSundberg.exists_pairStrands`.
-/

open Set Knot Knot.PolygonChain

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- **The strands of the pair**: curves near the two polygons, between the times `e i k` and
`e i (k + 1)` near the edge `k`, give loops through both bores with the winding numbers of a
basis. -/
theorem exists_pairStrands {K : Fin 2 → ℝ → E3} (hK : ∀ i, Continuous (K i))
    (hslab : ∀ i t, pairSheet.slabFun (K i t) < 2) (e : Fin 2 → ℕ → ℝ) (he : ∀ i, StrictMono (e i))
    (hclosed : ∀ i k, K i (e i (k + (pairCorePolygons i).length)) = K i (e i k))
    (hnear : ∀ i k, ∀ t ∈ Icc (e i k) (e i (k + 1)), ∃ x ∈ segment ℝ
      (point ((200000 : ℕ) : ℝ)⁻¹
        ((pairCorePolygons i).getD (k % (pairCorePolygons i).length) (0, 0, 0)))
      (point ((200000 : ℕ) : ℝ)⁻¹
        ((pairCorePolygons i).getD ((k + 1) % (pairCorePolygons i).length) (0, 0, 0))),
      ‖K i t - x‖ ≤ 1/1000)
    (hvert : ∀ i k, ‖K i (e i k) - point ((200000 : ℕ) : ℝ)⁻¹
      ((pairCorePolygons i).getD (k % (pairCorePolygons i).length) (0, 0, 0))‖ ≤ 1/1000) :
    ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (strand : σ → Fin 2)
      (p q rep : σ → E3) (src tgt : σ → σ) (w : Fin 2 → σ → ℤ),
      (∀ s, 0 < pairSheet.across (p s)) ∧ (∀ s, pairSheet.across (q s) < 0) ∧
      (∀ s, JoinedIn ((⋃ i, range (K i)) ∩ pairSheet.bore (![2, 3] (strand s))) (p s) (q s)) ∧
      (∀ s, JoinedIn ((⋃ i, range (K i)) ∩ pairSheet.core) (p s) (rep (src s))) ∧
      (∀ s, JoinedIn ((⋃ i, range (K i)) ∩ pairSheet.core) (q s) (rep (tgt s))) ∧
      (∀ i j, ∑ s, (if strand s = i then w j s else 0) = if i = j then 1 else 0) ∧
      ∀ j l, ∑ s, (if src s = l then w j s else 0) = ∑ s, if tgt s = l then w j s else 0 := by
  refine exists_strands_of_polygons (n := 2) (iUnion_subset fun i => ?_) (by norm_num)
    pairCorePolygons K e hK (fun j t => mem_iUnion.2 ⟨j, mem_range_self t⟩) he hclosed hnear hvert
    (m := ![2, 3]) (fun j i => ([[36, 60, 136], [67, 79, 89, 160]].getD (j : ℕ) []).getD i 0) ?_
    (fun j i => ([[0, 1], [0, 1, 0]].getD (j : ℕ) []).getD (i : ℕ) 0)
    (fun j i => ([[-1, -1], [-1, 1, 1]].getD (j : ℕ) []).getD (i : ℕ) 0) ?_ ?_
    ![![-1, -1], ![0, 1]] ?_
  · exact range_subset_iff.2 fun t => hslab i t
  all_goals decide +kernel

end FarFloer.HaydenSundberg
