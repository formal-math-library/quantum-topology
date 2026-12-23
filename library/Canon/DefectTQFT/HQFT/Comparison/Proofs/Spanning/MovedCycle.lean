/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.Shrink
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Oriented
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.Join
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.JoinOriented
import Canon.DefectTQFT.Orbifold.Proofs.Invariance.BordismUniqueness

/-!
# Systems moved up the collar of the incoming end

A system of a bordism with the orientation is moved up the collar of the incoming end and joined to
another system below height one.  Then the joined system has the orientation as well.

## Main results

* `FieldTheoryResults.RimSystem.isOriented_of_shrink`: the joined system has the orientation.
-/

open Function Set Manifold Topology AlgebraicTopology
open DefectTQFT DefectTQFT.TetraSystem
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FieldTheoryResults.RimSystem

variable {Y₀ Y₁ : BordismB.ClosedOrientedManifold 2} (V : BordismB Y₀ Y₁)

/-- A point of the collar on the boundary is at its bottom. -/
theorem inCollar_mem_boundary_iff (p : EuclideanHalfSpace 1 × Y₀.carrier) :
    V.inCollar p ∈ (𝓡∂ (2 + 1)).boundary V.carrier ↔ halfLineCoord p.1 = 0 := by
  rw [← V.range_sumElim_ends, Set.Sum.elim_range, mem_union]
  refine ⟨?_, fun hp => .inl ⟨p.2, ?_⟩⟩
  · rintro (⟨y, hy⟩ | ⟨y, hy⟩)
    · rw [← congrArg Prod.fst (V.injective_inCollar hy)]
      exact halfLineCoord_mk_of_nonneg le_rfl
    · exact absurd hy.symm (V.inCollar_ne_outCollar _ _)
  · show V.inCollar (halfLineMk 0, p.2) = _
    rw [← hp, halfLineMk_coord]

/-- Every inner point is joined in the interior to one above height one of the collar. -/
theorem exists_mem_component_above {w : V.carrier} (hw : w ∈ (𝓡∂ (2 + 1)).interior V.carrier) :
    ∃ w' ∈ connectedComponentIn ((𝓡∂ (2 + 1)).interior V.carrier) w,
      w' ∉ V.inCollar '' {p | halfLineCoord p.1 ≤ 1} := by
  by_cases hr : w ∈ V.inCollar '' {p | halfLineCoord p.1 ≤ 1}
  · obtain ⟨⟨r, p⟩, -, rfl⟩ := hr
    let f : ℝ → V.carrier := fun s => V.inCollar (halfLineMk s, p)
    have hf : Continuous f := V.isOpenEmbedding_inCollar.continuous.comp
      (continuous_halfLineMk.prodMk continuous_const)
    have hpos : ∀ q, V.inCollar q ∈ (𝓡∂ (2 + 1)).interior V.carrier ↔ 0 < halfLineCoord q.1 :=
      fun q => by
        rw [← (𝓡∂ (2 + 1)).compl_boundary, mem_compl_iff, inCollar_mem_boundary_iff V,
          (halfLineCoord_nonneg q.1).lt_iff_ne, ne_comm]
    have hsub : f '' Ioi 0 ⊆ (𝓡∂ (2 + 1)).interior V.carrier := by
      rintro _ ⟨s, hs, rfl⟩
      rw [hpos, halfLineCoord_mk_of_nonneg (le_of_lt hs)]
      exact hs
    have hr : f (halfLineCoord r) = V.inCollar (r, p) := by simp only [f, halfLineMk_coord]
    refine ⟨f 2, (isPreconnected_Ioi.image f hf.continuousOn).subset_connectedComponentIn
      (hr ▸ mem_image_of_mem f ((hpos _).1 hw)) hsub (mem_image_of_mem f (mem_Ioi.2 two_pos)),
      ?_⟩
    rintro ⟨q, hq, e⟩
    rw [V.injective_inCollar e, mem_ofPred_eq, halfLineCoord_mk_of_nonneg zero_le_two] at hq
    norm_num at hq
  · exact ⟨w, mem_connectedComponentIn hw, hr⟩

/-- **A system joined to one moved up the collar** of the incoming end has the orientation if the
one that is moved has it and the other lies below height one. -/
theorem isOriented_of_shrink {V : BordismB Y₀ Y₁} [T2Space V.carrier] {δ : C(Y₀.carrier, ℝ)}
    (h0 : ∀ y, 0 ≤ δ y ∧ δ y < 1) {W : Type} [TopologicalSpace W] {B : Set W}
    {A : TetraSystem W B} {T U : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}
    {i : C(W, V.carrier)} (e : Fin A.card ⊕ Fin T.card ≃ Fin U.card)
    (h₁ : IsPart A U i (e ∘ Sum.inl))
    (h₂ : IsPart T U (CollarShrink.shrink V.isOpenEmbedding_inCollar δ) (e ∘ Sum.inr))
    (hA : ∀ t y, i (A.cell t y) ∈ V.inCollar '' {p | halfLineCoord p.1 ≤ 1})
    (hor : T.IsOriented V.orientation) : U.IsOriented V.orientation := by
  have hc := V.isOpenEmbedding_inCollar
  set shr := CollarShrink.shrink hc δ with hshr
  -- a point of the moved system that has not moved, in the component of an inner point
  set K := V.inCollar '' {p | halfLineCoord p.1 ≤ 1}
  have hK : IsClosed K := CollarShrink.isClosed_image_le_one hc
  have : LocallyConnectedSpace V.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1)) V.carrier
  have hbdU := U.boundary_chain_mem ((𝓡∂ (2 + 1)).isClosed_boundary (by simp : (∞ : ℕ∞ω) ≠ 0))
  refine Manifold.isFundamentalCycle_iff.2 ⟨finrank_euclideanSpace_fin, hbdU, fun z hz => ?_⟩
  obtain ⟨w₀, hw₀, hw₀K⟩ := exists_mem_component_above V hz
  set Ω := connectedComponentIn ((𝓡∂ (2 + 1)).interior V.carrier) z
  have hΩ : IsOpen Ω :=
    ((𝓡∂ (2 + 1)).isOpen_interior (by simp : (∞ : ℕ∞ω) ≠ 0)).connectedComponentIn
  have hΩi : Ω ⊆ (𝓡∂ (2 + 1)).interior V.carrier := connectedComponentIn_subset _ _
  obtain ⟨u, y, hy, huΩ, huK⟩ : ∃ u, ∃ y : stdSimplex ℝ (Fin 4), (∀ i, 0 < y i) ∧
      U.cell u y ∈ Ω ∧ U.cell u y ∉ K := by
    obtain ⟨u, y, hy⟩ := U.cell_surjective w₀
    have hV := ((hΩ.inter hK.isOpen_compl).preimage (U.cell u).continuous).mem_nhds (x := y)
      (show U.cell u y ∈ Ω ∩ Kᶜ by rw [hy]; exact ⟨hw₀, hw₀K⟩)
    obtain ⟨r, hr, hsub⟩ := CutOrientation.exists_shrink_mem hV
    refine ⟨u, CutOrientation.shrink y r TetraSystem.centre, fun i => ?_, hsub _⟩
    rw [CutOrientation.shrink_apply]
    refine add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 r.2.2) (stdSimplex.zero_le y i)) ?_
    exact mul_pos hr (show (0 : ℝ) < 1 / 4 by norm_num)
  refine Manifold.IsLocalCycleAt.of_isPreconnected finrank_euclideanSpace_fin hΩ
    isPreconnected_connectedComponentIn hΩi (singularChainsIn_mono (fun w hw hwΩ => ?_) _ hbdU) huΩ
    (mem_connectedComponentIn hz) ?_
  · exact disjoint_left.1 ((𝓡∂ (2 + 1)).disjoint_interior_boundary (M := V.carrier)) (hΩi hwΩ) hw
  obtain ⟨t | t, rfl⟩ := e.surjective u
  · refine absurd ?_ huK
    rw [show U.cell (e (.inl t)) y = i (A.cell t y) from h₁.cell_eq t y]
    exact hA t y
  -- near it nothing has moved
  have hcell : U.cell (e (.inr t)) y = shr (T.cell t y) := h₂.cell_eq t y
  have hmono : ∀ (l : I) (p : EuclideanHalfSpace 1 × Y₀.carrier), halfLineCoord p.1 < 1 →
      halfLineCoord (halfLineMk (CollarShrink.raise ((l : ℝ) * δ p.2) (halfLineCoord p.1))) ≤ 1 :=
    fun l p hp => by
      have hl : 0 ≤ (l : ℝ) * δ p.2 := mul_nonneg l.2.1 (h0 _).1
      rw [halfLineCoord_mk_of_nonneg (CollarShrink.raise_nonneg hl (halfLineCoord_nonneg _))]
      exact ((CollarShrink.raise_strictMono hl
        ((mul_le_of_le_one_left (h0 _).1 l.2.2).trans_lt (h0 _).2)).monotone
          hp.le).trans_eq (CollarShrink.raise_of_one_le le_rfl)
  have hfix : T.cell t y = U.cell (e (.inr t)) y := by
    rw [hcell]
    refine (CollarShrink.shrink_eq_self hc _ ?_).symm
    rintro ⟨p, hp, hpe⟩
    refine huK ?_
    rw [hcell, ← hpe, hshr, CollarShrink.shrink_apply]
    exact mem_image_of_mem _ (by simpa using hmono 1 p hp)
  rw [← hfix] at huΩ huK ⊢
  have key : HomologousRel {T.cell t y}ᶜ U.chain T.chain := by
    have hU' := CutOrientation.homologousRel_chain_cell U (e (.inr t)) hy
    rw [← hfix, show U.positive (e (.inr t)) = T.positive t from h₂.positive_eq t] at hU'
    refine hU'.trans ((CutOrientation.homologousRel_of_homotopy
      ((CollarShrink.track hc δ).comp
        ((continuous_fst.prodMk ((T.cell t).continuous.comp continuous_snd)) |>
          fun hf => (⟨_, hf⟩ : C(I × stdSimplex ℝ (Fin 4), I × V.carrier)))) ?_
      (T.cell t) (U.cell (e (.inr t))) ?_ ?_ _).symm.trans
        (CutOrientation.homologousRel_chain_cell T t hy).symm)
    · rintro s v ⟨i, hi⟩ hv
      change CollarShrink.trackFun V.inCollar δ (s, T.cell t v) = _ at hv
      by_cases hin : T.cell t v ∈ V.inCollar '' {p | halfLineCoord p.1 < 1}
      · obtain ⟨q, hq, eq⟩ := hin
        rw [← eq, CollarShrink.trackFun_apply hc] at hv
        exact huK ⟨_, hmono s q hq, hv⟩
      · rw [CollarShrink.trackFun_eq_self hc δ hin] at hv
        obtain ⟨p, hp, hb, hch⟩ : ∃ p ∈ DualModel.openTetrahedron,
            DualModel.bary p = y ∧ T.chart t p = T.cell t y := by
          refine ⟨∑ i, y i • DualModel.vertex i, fun i => ?_,
            DualModel.bary_combination _ (stdSimplex.sum_eq_one y), ?_⟩
          · rw [DualModel.bary_combination _ (stdSimplex.sum_eq_one y)]
            exact hy i
          · rw [T.chart_of_mem
              ((DualModel.bary_combination _ (stdSimplex.sum_eq_one y)).symm ▸ y.2)]
            exact congrArg (T.cell t) (Subtype.ext
              (DualModel.bary_combination _ (stdSimplex.sum_eq_one y)))
        obtain ⟨-, e'⟩ := T.eq_of_cell_eq_chart hp (hv.trans hch.symm)
        exact (hy i).ne' (((congrFun (e'.trans hb) i)).symm.trans hi)
    · exact fun v => (CollarShrink.trackPath hc δ (T.cell t v)).source
    · exact fun v => (h₂.cell_eq t v).symm
  exact ((Manifold.isFundamentalCycle_iff.1 hor).2.2 _ (hΩi huΩ)).of_homologousRel key.symm

end FieldTheoryResults.RimSystem

end
