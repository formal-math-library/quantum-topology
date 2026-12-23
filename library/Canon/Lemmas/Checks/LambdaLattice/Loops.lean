import Canon.Lemmas.LambdaLattice.CornerDecomposition
import Canon.Lemmas.LambdaLattice.VertexLevels
import Canon.Lemmas.SmallIndexSubfactors.CatalanWalks
import Canon.Lemmas.Subfactor.Gap.GradedFields

/-!
# Loops on the principal graph of a λ-lattice

The dimension of `A 0 k` is the number of loops of length `2 k` at the base vertex of the principal
graph.  A vertex `v` occurs on the level `k` as often as there are walks of length `k` from the
base to `v`.
-/

open Module

namespace LambdaLattice.Checks

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] (L : LambdaLattice 𝔄)

/-- Neighbours have consecutive depths. -/
theorem fst_of_adj_ne_zero {v w : L.PrincipalVertex} (h : L.principalGraph.adj v w ≠ 0) :
    w.1 = v.1 + 1 ∨ v.1 = w.1 + 1 := by
  by_contra hn
  push Not at hn
  exact h (L.adj_eq_zero_of_fst hn.1 hn.2)

/-- A vertex has finitely many neighbours. -/
theorem finite_setOf_adj (v : L.PrincipalVertex) :
    {w | L.principalGraph.adj v w ≠ 0}.Finite :=
  ((L.finite_setOf_fst_eq (v.1 + 1)).union (L.finite_setOf_fst_eq (v.1 - 1))).subset fun w hw =>
    (fst_of_adj_ne_zero L hw).imp id fun h => show w.1 = v.1 - 1 by omega

/-- Walks of length `k` from the base end on the level `k`. -/
theorem mem_levelVertices_of_walkCount : ∀ {k : ℕ} {v : L.PrincipalVertex},
    L.principalGraph.walkCount k v ≠ 0 → v ∈ L.levelVertices k
  | 0, v, h => by
    classical
    rw [PointedGraph.walkCount_zero] at h
    obtain rfl : v = L.principalGraph.base := by_contra fun hn => h (if_neg hn)
    exact L.mem_levelVertices.2 ⟨0, rfl⟩
  | k + 1, v, h => by
    rw [PointedGraph.walkCount_succ] at h
    obtain ⟨w, hw⟩ := not_forall.1 fun hw => h (finsum_eq_zero_of_forall_eq_zero hw)
    obtain ⟨t, ht⟩ := L.mem_levelVertices.1 (mem_levelVertices_of_walkCount
      (left_ne_zero_of_mul hw))
    rcases fst_of_adj_ne_zero L (right_ne_zero_of_mul hw) with h | h
    · exact L.mem_levelVertices.2 ⟨t + 1, by omega⟩
    · exact L.mem_levelVertices.2 ⟨t, by omega⟩

/-- The representatives of the vertices of a level are a list of its minimal projections. -/
theorem repAt_spec (k : ℕ) :
    (∀ v ∈ L.levelVertices k, IsMinimalProjection (L.alg 0 k) (L.repAt k v)) ∧
      (∀ v ∈ L.levelVertices k, ∀ w ∈ L.levelVertices k,
        ProjectionEquiv (L.alg 0 k) (L.repAt k v) (L.repAt k w) → v = w) ∧
      ∀ q, IsMinimalProjection (L.alg 0 k) q →
        ∃ v ∈ L.levelVertices k, ProjectionEquiv (L.alg 0 k) q (L.repAt k v) := by
  refine ⟨fun v hv => ?_, fun v hv w hw h => ?_, fun q hq => ?_⟩
  · obtain ⟨t, ht⟩ := L.mem_levelVertices.1 hv
    exact L.repAt_eq ht ▸ L.isMinimalProjection_levelRep' v ht
  · obtain ⟨t, ht⟩ := L.mem_levelVertices.1 hv
    obtain ⟨s, hs⟩ := L.mem_levelVertices.1 hw
    rw [L.repAt_eq ht, L.repAt_eq hs] at h
    exact L.eq_of_levelRep_projectionEquiv ht hs h
  · obtain ⟨v, t, ht, h⟩ := L.exists_levelRep_projectionEquiv hq
    exact ⟨v, L.mem_levelVertices.2 ⟨t, ht⟩, L.repAt_eq ht ▸ h⟩

/-- **A vertex occurs on the level `k` as often as there are walks of length `k` to it.** -/
theorem walkCount_eq_finrank_corner : ∀ {k : ℕ} {v : L.PrincipalVertex},
    v ∈ L.levelVertices k →
      L.principalGraph.walkCount k v = finrank ℂ (L.corner k 1 (L.repAt k v))
  | 0, v, h => by
    obtain ⟨hmin, hinj, -⟩ := repAt_spec L 0
    have hone : ∀ w ∈ L.levelVertices 0, L.repAt 0 w = 1 := fun w hw =>
      L.eq_one_of_isMinimalProjection_alg_zero_zero (hmin w hw)
    have hb : L.principalGraph.base ∈ L.levelVertices 0 := L.mem_levelVertices.2 ⟨0, rfl⟩
    have h1 : IsMinimalProjection (L.alg 0 0) (1 : 𝔄) := L.isMinimalProjection_one.1
    have hr := ProjectionEquiv.refl (L.alg 0 0) h1.1 h1.2.1
    obtain rfl : v = L.principalGraph.base := hinj v h _ hb (by rwa [hone v h, hone _ hb])
    rw [PointedGraph.walkCount_zero_base, hone _ hb,
      L.finrank_corner_of_projectionEquiv 0 h1 h1.2.1 hr]
  | k + 1, v, h => by
    obtain ⟨hmin, hinj, hall⟩ := repAt_spec L k
    have hv := ((repAt_spec L (k + 1)).1 v h).2.1.isSelfAdjoint.star_eq
    rw [PointedGraph.walkCount_succ, finsum_eq_sum_of_support_subset _ fun w hw =>
      mem_levelVertices_of_walkCount L (left_ne_zero_of_mul hw)]
    have key := L.finrank_corner_eq_sum_through L (StarAlgHom.id ℂ 𝔄) (k := k) (n := k + 1)
      (fun x hx => L.mem_alg_zero_of_le (by omega) hx) (L.levelVertices k) (L.repAt k) hmin hinj
      (one_mem _) ⟨.one, star_one 𝔄⟩ (fun q hq _ => hall q hq) hv
    rw [map_one] at key
    rw [key]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [walkCount_eq_finrank_corner hw]
    obtain ⟨t, ht⟩ := L.mem_levelVertices.1 hw
    obtain ⟨s, hs⟩ := L.mem_levelVertices.1 h
    congr 1
    rw [L.principalGraph.adj_comm, ← L.finrank_corner_levelRep ht hs, L.repAt_eq ht, L.repAt_eq hs]
    rfl

/-- **The loops on the principal graph.**  The dimension of `A 0 k` is the number of loops of
length `2 k` at the base vertex of the principal graph. -/
theorem finrank_alg_eq_walkCount (k : ℕ) :
    finrank ℂ (L.alg 0 k) = L.principalGraph.walkCount (2 * k) L.principalGraph.base := by
  obtain ⟨hmin, hinj, hall⟩ := repAt_spec L k
  have hone : L.corner k 1 1 = (L.alg 0 k).toSubalgebra.toSubmodule := by
    ext x
    simp [L.mem_corner k]
  have key := L.finrank_corner_eq_sum_right k (L.levelVertices k) (L.repAt k) hmin hinj
    (star_one 𝔄) (one_mem _) ⟨.one, star_one 𝔄⟩ fun q hq _ => hall q hq
  rw [hone] at key
  rw [two_mul, ← SmallIndexSubfactors.walkCount_add_eq_finsum _ (finite_setOf_adj L),
    finsum_eq_sum_of_support_subset _ fun w hw =>
      mem_levelVertices_of_walkCount L (left_ne_zero_of_mul hw)]
  refine key.trans (Finset.sum_congr rfl fun v hv => ?_)
  rw [walkCount_eq_finrank_corner L hv,
    L.finrank_corner_comm k (hmin v hv).2.1.isSelfAdjoint.star_eq (star_one 𝔄)]

end LambdaLattice.Checks
