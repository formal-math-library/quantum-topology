import Canon.Knot.StateSurface.Proofs.BandRuns

/-!
# Linked bands obstruct a fibre

A normal subgroup of loops whose values lie, at the circle of two linked bands, in the words in
the crossings cannot contain a loop round each band, read as the quotient of the two faces beside
it: these quotients telescope along a region to the quotient of the faces at the two bands.

## Main results

* `SkeinStructure.StateSurface.false_of_normal_of_linked`
-/

noncomputable section

open Canon Canon.UnorientedDiagram

namespace SkeinStructure.StateSurface

variable {D : UnorientedDiagram} {G Γ : Type*} [Group G] [Group Γ]
  {R : Fin D.numCrossings × Fin 4 → G}

/-- Loops round the bands read the quotients of all faces of one region. -/
theorem exists_mem_map_eq_mul_inv {N : Subgroup Γ} {ψ : Γ →* G}
    (hface : ∀ x, R (D.turn (D.edge x)) = R x)
    (hband : ∀ c, ∃ n ∈ N, ψ n = R (c, 0) * (R (c, 2))⁻¹)
    {x y : Fin D.numCrossings × Fin 4} (h : D.faceGlueSetoid ∅ x y) :
    ∃ n ∈ N, ψ n = R x * (R y)⁻¹ := by
  induction h with
  | rel x y hr =>
    rcases hr with rfl | ⟨c, -, rfl, rfl⟩
    · exact ⟨1, N.one_mem, by rw [map_one, hface, mul_inv_cancel]⟩
    · exact hband c
  | refl x => exact ⟨1, N.one_mem, by rw [map_one, mul_inv_cancel]⟩
  | symm x y _ ih =>
    obtain ⟨n, hn, e⟩ := ih
    exact ⟨n⁻¹, N.inv_mem hn, by rw [map_inv, e, mul_inv_rev, inv_inv]⟩
  | trans x y z _ _ i1 i2 =>
    obtain ⟨m, hm, e⟩ := i1
    obtain ⟨n, hn, e'⟩ := i2
    exact ⟨m * n, N.mul_mem hm hn, by rw [map_mul, e, e', mul_assoc, inv_mul_cancel_left]⟩

/-- With the labels of `SkeinStructure.StateSurface.exists_dehnLabels_linked`, no normal subgroup
with values in the words in the crossings at a circle of two linked bands contains a loop round
each band. -/
theorem false_of_normal_of_linked {κ : Fin D.numCrossings × Fin 4 → G}
    {ι : FreeGroup (Fin D.numCrossings) →* G} (hface : ∀ x, R (D.turn (D.edge x)) = R x)
    {a b : Fin D.numCrossings × Fin 4} (hab : D.side a = D.side b)
    (hne : ∀ w, (R (D.turn a))⁻¹ * R (D.turn b) ≠ κ a * ι w * (κ a)⁻¹)
    (ψ : Γ →* G) (N : Subgroup Γ) [N.Normal] (p : G)
    (hN : ∀ n ∈ N, ∃ w, ψ n = p * κ a * ι w * (p * κ a)⁻¹)
    (hband : ∀ c, ∃ n ∈ N, ψ n = R (c, 0) * (R (c, 2))⁻¹)
    (hbase : ∀ x, ∃ h, ψ h = p * (R x)⁻¹) : False := by
  obtain ⟨n, hn, e⟩ := exists_mem_map_eq_mul_inv (x := D.turn a) (y := D.turn b) hface hband
    (Quotient.exact (leftFace_eq_of_side_eq hab fun z _ _ => Finset.notMem_empty z.1))
  obtain ⟨g, hg⟩ := hbase (D.turn b)
  obtain ⟨w, hw⟩ := hN _ (Subgroup.Normal.conj_mem inferInstance n hn g)
  refine hne w⁻¹ ?_
  rw [map_mul, map_mul, map_inv, e, hg] at hw
  rw [map_inv]
  calc (R (D.turn a))⁻¹ * R (D.turn b)
      = p⁻¹ * (p * (R (D.turn b))⁻¹ * (R (D.turn a) * (R (D.turn b))⁻¹) *
          (p * (R (D.turn b))⁻¹)⁻¹)⁻¹ * p := by group
    _ = _ := by rw [hw]; group

end SkeinStructure.StateSurface

end
