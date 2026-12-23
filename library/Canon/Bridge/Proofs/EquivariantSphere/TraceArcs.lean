/-
A trace with a bad fill is connected and made of arcs.
-/
import Canon.Bridge.Proofs.EquivariantSphere.Compression
import Canon.Lemmas.Manifold3.EquivariantSphere.FillPieces
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Traces with bad fills

A trace with a bad fill is connected, as a connected fill has no proper part.  So it has no circle inside a triangle, for that circle would be the whole trace and bound
a sphere in the open star of the triangle.

## Main results

* `EquivariantSphere.HasBadFill.isConnected`: such a trace is connected.
* `EquivariantSphere.IsTrace.isArcPiece_component`: its pieces are arcs.
-/

open Set Metric Topology

noncomputable section

namespace EquivariantSphere

variable {V : Type*} {T : Set (Finset V)} {τ : Set (V → ℝ)}

/-! ### A trace with a bad fill is connected -/

/-- A trace meets finitely many tetrahedra. -/
theorem IsTrace.finite_tetrahedra (hT : IsManifoldComplex T) (hτ : IsTrace T τ) :
    {s ∈ T | (τ ∩ cell s).Nonempty}.Finite := by
  simp only [inter_comm τ]
  exact finite_cells_of_isCompact hT hτ.isCompact fun p hp => (hτ.subset_interior hp).1

/-- **A trace with a bad fill is connected.** -/
theorem HasBadFill.isConnected (hT : IsManifoldComplex T) (hτ : IsTrace T τ)
    (hb : HasBadFill T τ) : IsConnected τ := by
  obtain ⟨q, r, hd, c, hc, hS, -⟩ := hb
  have hS2 : IsConnected (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    refine isConnected_sphere ?_ 0 zero_le_one
    rw [← Module.finrank_eq_rank ℝ, finrank_euclideanSpace_fin]
    norm_num
  have := isConnected_iff_connectedSpace.1 hS2
  have hfill : IsConnected (fill T τ q r) := by
    rw [← hS, ← range_comp]
    exact isConnected_range
      (continuous_subtype_val.comp (hc.continuous.comp (continuous_id.prodMk continuous_const)))
  refine ⟨?_, isPreconnected_closed_iff.2 fun C D hC hD hcov hneC hneD => ?_⟩
  · obtain ⟨p, hp⟩ := hfill.nonempty
    obtain ⟨s, -, x, hx, -⟩ := mem_fill.1 hp
    exact ⟨x, hx.1⟩
  by_contra hemp
  have hdiff : τ \ (τ ∩ C) = τ ∩ D :=
    Subset.antisymm (fun z hz => ⟨hz.1, (hcov hz.1).resolve_left fun h => hz.2 ⟨hz.1, h⟩⟩)
      fun z hz => ⟨hz.1, fun h => hemp ⟨z, hz.1, h.2, hz.2⟩⟩
  have hall := hτ.eq_of_isPreconnected_fill hT hd hfill.isPreconnected (σ := τ ∩ C)
    inter_subset_left (hτ.isCompact.isClosed.inter hC)
    (hdiff ▸ hτ.isCompact.isClosed.inter hD) hneC
  obtain ⟨z, hz⟩ := hneD
  exact hemp ⟨z, hz.1, (hall.symm.le hz.1).2, hz.2⟩

/-! ### Its pieces are arcs -/

/-- **No circles**: a trace with a bad fill meets each triangle in arcs. -/
theorem IsTrace.isArcPiece_component (hT : IsManifoldComplex T) (hτ : IsTrace T τ)
    (hb : HasBadFill T τ) {F : Finset V} (hF : F.card = 3) (hFT : ∃ s ∈ T, F ⊆ s) {p : V → ℝ} (hp : p ∈ τ ∩ cell F) :
    IsArcPiece F (connectedComponentIn (τ ∩ cell F) p) := by
  classical
  have hc := hb.isConnected hT hτ
  obtain ⟨S, hSfin, hSpc, hSdis, hSeq⟩ := hτ.exists_pieces F hF hFT
  have hcl : ∀ A ∈ S, IsClosed A := fun A hA => by
    rcases hSpc A hA with ⟨γ, hγ, -, rfl, -⟩ | ⟨f, hf, rfl, -⟩
    · exact (isCompact_Icc.image_of_continuousOn hγ).isClosed
    · exact (isCompact_range hf.continuous).isClosed
  obtain ⟨A, hA, hpA⟩ := hSeq.ge hp
  rw [← hSeq, hSfin.connectedComponentIn_sUnion hcl
    (fun B hB => IsTrace.isPreconnected_piece (hSpc B hB)) hSdis hA hpA]
  refine (hSpc A hA).resolve_right fun ⟨f, hf, hfA, hAF⟩ => ?_
  set U := {w : V → ℝ | ∀ v ∈ F, 0 < w v} with hU
  have hAU : A ⊆ U := fun w hw v hv =>
    ((hAF hw).1.2.1 v).lt_of_ne fun h => (hAF hw).2 ⟨(hAF hw).1, v, hv, h.symm⟩
  have hUo : IsOpen U := by
    simp only [hU, ofPred_forall]
    exact isOpen_biInter_finset fun v _ => isOpen_lt continuous_const (continuous_apply v)
  -- a circle is open and closed in the trace
  have hτA : τ ⊆ A := by
    have hrest : IsClosed (⋃₀ (S \ {A})) := by
      rw [sUnion_eq_biUnion]
      exact (hSfin.subset sdiff_subset).isClosed_biUnion fun B hB => hcl B hB.1
    have hsub : τ ⊆ A ∪ (τ \ U ∪ ⋃₀ (S \ {A})) := fun w hw => by
      by_cases hwU : w ∈ U
      · obtain ⟨G, hG, -, hwG⟩ := hτ.subset_skeleton hw
        have hFG : F = G := Finset.eq_of_subset_of_card_le
          (fun v hv => by_contra fun h => (hwU v hv).ne' (hwG.1 v h)) (hF ▸ hG)
        obtain ⟨B, hB, hwB⟩ := hSeq.ge ⟨hw, hFG ▸ hwG⟩
        by_cases hBA : B = A
        · exact Or.inl (hBA ▸ hwB)
        · exact Or.inr (Or.inr ⟨B, ⟨hB, hBA⟩, hwB⟩)
      · exact Or.inr (Or.inl ⟨hw, hwU⟩)
    refine ((isPreconnected_iff_subset_of_disjoint_closed.1 hc.isPreconnected) A _ (hcl A hA)
      ((hτ.isCompact.isClosed.inter hUo.isClosed_compl).union hrest) hsub ?_).resolve_right ?_
    · refine eq_empty_iff_forall_notMem.2 fun w hw => ?_
      rcases hw.2.2 with h | ⟨B, hB, hwB⟩
      · exact h.2 (hAU hw.2.1)
      · exact disjoint_left.1 (hSdis hA hB.1 (Ne.symm hB.2)) hw.2.1 hwB
    · intro h
      rcases h hp.1 with h | ⟨B, hB, hwB⟩
      · exact h.2 (hAU hpA)
      · exact disjoint_left.1 (hSdis hA hB.1 (Ne.symm hB.2)) hpA hwB
  have hτU : τ ⊆ U := hτA.trans hAU
  have hstar : ∀ {s}, ∀ x ∈ τ ∩ rim s, F ⊆ s := fun {s} x hx v hv =>
    by_contra fun h => (hτU hx.1 v hv).ne' (hx.2.1.1 v h)
  -- markers on the far side of each rim
  have hm : ∀ s, ∃ m : V → ℝ, s ∈ T → m ∈ rim s \ τ ∧
      (F ⊆ s → ∃ u ∈ s, u ∉ F ∧ m = centre {u}) := fun s => by
    by_cases hs : s ∈ T
    · by_cases hFs : F ⊆ s
      · obtain ⟨u, hu, huF⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (show F.card < s.card by rw [hT.card_eq s hs]; omega)
        obtain ⟨v, hv⟩ := Finset.card_pos.1 (show 0 < F.card by omega)
        have hvu : v ∉ ({u} : Finset V) := fun h => huF (Finset.mem_singleton.1 h ▸ hv)
        refine ⟨centre {u}, fun _ => ⟨⟨⟨cell_mono (Finset.singleton_subset_iff.2 hu)
          (centre_mem_cell (Finset.singleton_nonempty u)), v, hFs hv, centre_of_notMem hvu⟩,
            fun h => (hτU h v hv).ne' (centre_of_notMem hvu)⟩, fun _ => ⟨u, hu, huF, rfl⟩⟩⟩
      · obtain ⟨m, hm⟩ := hτ.exists_marker hT hs
        exact ⟨m, fun _ => ⟨hm, fun h => absurd h hFs⟩⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose m hm using hm
  have hd : IsFillData T τ m fun _ _ => 1 / 2 :=
    ⟨fun s hs => (hm s hs).1, fun _ _ _ _ => by norm_num, fun s hs x hx y hy h => by
      refine absurd (?_ : curveAt τ s x = curveAt τ s y) fun e => (e ▸ h).ne rfl
      have hsub : τ ⊆ τ ∩ rim s := fun w hw => by
        refine ⟨hw, ?_⟩
        obtain ⟨hwc, -⟩ := hAF (hτA hw)
        obtain ⟨u, hu, huF⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (show F.card < s.card by rw [hT.card_eq s hs]; omega)
        exact ⟨cell_mono (hstar x hx) hwc, u, hu, hwc.1 u huF⟩
      exact connectedComponentIn_eq
        (hc.isPreconnected.subset_connectedComponentIn hx.1 hsub hy.1)⟩
  obtain ⟨c, hcemb, hcS, hball⟩ := isBadSphere_fill hT hτ hb hd
  have hint : centre F ∈ interiorPart T := by
    obtain ⟨s, hs, hFs⟩ := hFT
    refine ⟨mem_biUnion hs (cell_mono hFs (centre_mem_cell (Finset.card_pos.1 (by omega)))),
      fun G hG h1 hcG => (hτ.subset_interior hp.1).2 G hG h1 ?_⟩
    have hFG : F ⊆ G := fun v hv => by_contra fun h => by
      have := hcG.1 v h
      rw [centre_of_mem hv, hF] at this
      norm_num at this
    exact Finset.eq_of_subset_of_card_le hFG (by omega) ▸ hp.2
  refine hball (boundsBall_of_subset_star hT (Finset.card_pos.1 (by omega)) hFT hint hcemb
    fun z v hv => ?_)
  obtain ⟨s, hs, x, hx, t, y, he, h⟩ := mem_fill.1
    (hcS.le ⟨_, mem_range_self z, rfl⟩)
  have hFs := hstar x hx
  obtain ⟨u, hu, huF, hmu⟩ := (hm s hs).2 hFs
  have hyr : y ∈ region s (curveAt τ s x) (m s) :=
    h.elim (fun h => curveAt_subset_region _ _ _ _ h.1) (·.1)
  have hyv : 0 < y v := (hyr.1.1.2.1 v).lt_of_ne fun hyv => hyr.2 <| by
    have hsub : cell (s.erase v) ⊆ rim s \ curveAt τ s x := fun w hw =>
      ⟨cell_erase_subset_rim (hFs hv) hw, fun hwc =>
        (hτU (curveAt_subset _ _ _ hwc).1 v hv).ne' (hw.1 v (Finset.notMem_erase v s))⟩
    refine (convex_cell _).isPreconnected.subset_connectedComponentIn ?_ hsub
      ((mem_cell_erase_iff hyr.1.1).2 hyv.symm)
    rw [hmu]
    exact cell_mono (Finset.singleton_subset_iff.2 (Finset.mem_erase.2
      ⟨by rintro rfl; exact huF hv, hu⟩)) (centre_mem_cell (Finset.singleton_nonempty u))
  rw [← he]
  simp only [radial, Pi.add_apply, Pi.smul_apply, smul_eq_mul, centre_of_mem (hFs hv)]
  have ht : 0 < t ∧ t ≤ 1 := h.elim (fun h => ⟨by linarith [h.2.1], h.2.2⟩)
    fun h => ⟨by rw [h.2]; norm_num, by rw [h.2]; norm_num⟩
  exact add_pos_of_pos_of_nonneg (mul_pos ht.1 hyv)
    (mul_nonneg (by linarith [ht.2]) (by positivity))

end EquivariantSphere

end
