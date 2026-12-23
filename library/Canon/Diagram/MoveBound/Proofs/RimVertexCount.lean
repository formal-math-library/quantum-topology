/-
The size of a pattern with bounded coordinates.
-/
import Canon.Diagram.MoveBound.Proofs.RimVertex
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.JoinManifold

/-!
# The points of a pattern with bounded coordinates

A tetrahedron has six edges and seven disc parts, and a reduced pattern has on an edge as many
points as the discs of a tetrahedron at it leave there.  So its points are at most forty-two times
the number of tetrahedra times a bound on the coordinates.  On the exterior of a grid diagram of
size `n`, where the coordinates of a vertex are at most two to seven times the number of tetrahedra,
this is at most `2 ^ (600 n ^ 2)`.

## Main results

* `LowDimensionalTopology.card_pts_le_of_coord_le`.
* `LowDimensionalTopology.GridJoin.card_pts_le_two_pow`.
-/

open Canon Canon.TetraComplex Canon.TetraComplex.Pattern

namespace LowDimensionalTopology

/-- A tetrahedron has at most seven disc parts. -/
theorem card_discParts_le {V : Type*} [LinearOrder V] {s : Finset V} (hs : s.card = 4) :
    (discParts s).card ≤ 7 := by
  obtain ⟨a, b, c, d, hab, hbc, hcd, rfl⟩ := exists_four hs
  rw [discParts_four hab hbc hcd]
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_six)

/-- A reduced pattern with coordinates at most `B` has at most `42 B` points for each
tetrahedron. -/
theorem card_pts_le_of_coord_le {V : Type*} [LinearOrder V] {K : TetraComplex V} {P : K.Pattern}
    (hR : P.IsReduced) {B : ℕ} (hB : ∀ s ∈ K.tets, ∀ U ∈ discParts s, P.coord s U ≤ B) :
    P.pts.card ≤ 42 * B * K.tets.card := by
  have hedge : ∀ e ∈ K.edges, P.count e ≤ 7 * B := fun e he => by
    obtain ⟨s, hs, hes, he2⟩ := K.mem_edges.1 he
    rw [hR.count_eq_crossing hs hes he2, crossing]
    exact (Finset.sum_le_card_nsmul _ _ B fun U hU => hB s hs U (Finset.mem_filter.1 hU).1).trans
      (Nat.mul_le_mul_right _
        ((Finset.card_filter_le _ _).trans (card_discParts_le (K.card_of_mem s hs))))
  have hcard : K.edges.card ≤ 6 * K.tets.card := by
    rw [mul_comm]
    refine (Finset.card_biUnion_le_card_mul _ _ 6 fun s hs => ?_)
    rw [Finset.card_powersetCard, K.card_of_mem s hs]
    rfl
  calc P.pts.card = ∑ e ∈ K.edges, P.count e := card_pts_eq_sum_count P
    _ ≤ K.edges.card * (7 * B) := Finset.sum_le_card_nsmul _ _ _ hedge
    _ ≤ 6 * K.tets.card * (7 * B) := Nat.mul_le_mul_right _ hcard
    _ = 42 * B * K.tets.card := by ring

/-- **The size of a vertex pattern in the exterior of a grid diagram.** -/
theorem GridJoin.card_pts_le_two_pow {n : ℕ} [NeZero n] (G : Grid.Diagram n)
    {P : (GridJoin.exterior G).tetraComplex.Pattern} (hR : P.IsReduced)
    (hB : ∀ s ∈ (GridJoin.exterior G).tetraComplex.tets, ∀ U ∈ discParts s,
      P.coord s U ≤ 2 ^ (7 * (GridJoin.exterior G).numTetrahedra)) :
    P.pts.card ≤ 2 ^ (600 * n ^ 2) := by
  have ht := GridJoin.numTetrahedra_exterior_le G
  have h : P.pts.card ≤ 42 * 2 ^ (7 * (GridJoin.exterior G).numTetrahedra) *
      (GridJoin.exterior G).numTetrahedra := card_pts_le_of_coord_le hR hB
  have hn : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (Nat.pos_of_neZero n)
  refine h.trans ?_
  calc 42 * 2 ^ (7 * (GridJoin.exterior G).numTetrahedra) * (GridJoin.exterior G).numTetrahedra
      ≤ 2 ^ 6 * 2 ^ (7 * (GridJoin.exterior G).numTetrahedra) *
          2 ^ (GridJoin.exterior G).numTetrahedra :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) Nat.lt_two_pow_self.le
    _ = 2 ^ (6 + 7 * (GridJoin.exterior G).numTetrahedra +
          (GridJoin.exterior G).numTetrahedra) := by rw [pow_add, pow_add]
    _ ≤ 2 ^ (600 * n ^ 2) := Nat.pow_le_pow_right two_pos (by omega)

end LowDimensionalTopology
