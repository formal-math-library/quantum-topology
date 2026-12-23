import Canon.CobordismGeneral.FramedFunctions.Proofs.Euclidean.GraphBox.Lift

/-!
# The change in a cell with a regular block

In a cell on which the block of the first `m` coordinates is uniformly regular the critical points
are those of the restriction of the family to the graph of the zeros of the first partial
derivatives.  A change given by the core in `r` variables for this restriction, made a function of
the last coordinates and multiplied by a cut-off, puts the critical points of the cell in position
and keeps everything that is read on the first `m` coordinates.

## Main results

* `CobordismGeneral.FramedFunctions.Euclidean.isSmallChange_tail_mul`: the lifted change is small.
* `CobordismGeneral.FramedFunctions.Euclidean.IsGraphBox.exists_pos_le_norm_headDeriv_off`: away
  from a window the first differential is bounded below.
* `CobordismGeneral.FramedFunctions.Euclidean.IsGraphBox.exists_change_graphRestrict`: the core
  applied to the restriction to the graph.
* `CobordismGeneral.FramedFunctions.Euclidean.exists_change_of_isUniformlyRegular`: the change.
* `CobordismGeneral.FramedFunctions.Euclidean.boxStage`: it is the step in one cell.
-/

open Set Filter Canon.Bordism
open scoped Topology

noncomputable section

namespace CobordismGeneral.FramedFunctions.Euclidean

variable {n m r l : ℕ}

variable {f : Point (m + r) l → ℝ} {ω : Label (m + r) l} {U : Set (Point (m + r) l)}
  {O : Set (stdSimplex ℝ (Fin (l + 1)))}

/-- A small change of the last coordinates, cut off by a function supported in a cell, is small
there and vanishes off the support of the cut-off over that of the change. -/
theorem isSmallChange_tail_mul {χ : Point (m + r) l → ℝ} (hχ : IsSmoothAlongFibres χ univ)
    (hχc : IsCompact (tsupport χ)) {A : Set (Fin (m + r) → ℝ)}
    {B : Set (stdSimplex ℝ (Fin (l + 1)))} (hχA : tsupport χ ⊆ A ×ˢ B) {k : Point r l → ℝ}
    {dk : Label r l} (hks : IsSmoothAlongFibres k univ) (hdk : Continuous dk)
    {Z : Set (Point r l)} (hZ : IsCompact Z) (hZ0 : ∀ v ∉ Z, k v = 0 ∧ dk v = 0) {ε : ℝ}
    (hε : ∀ q : Point (m + r) l, |k (tailPoint m r q) * χ q| ≤ ε ∧
      ‖fibreDeriv (fun p ↦ k (tailPoint m r p) * χ p) q‖ ≤ ε) :
    (∀ q ∉ tsupport χ ∩ tailPoint m r ⁻¹' Z, k (tailPoint m r q) * χ q = 0 ∧
      χ q • (dk (tailPoint m r q)).comp (tailCoord m r) = 0) ∧
    IsSmallChange (A ×ˢ univ) B (fun q ↦ k (tailPoint m r q) * χ q)
      (fun q ↦ χ q • (dk (tailPoint m r q)).comp (tailCoord m r)) ε := by
  have hoff : ∀ q ∉ tsupport χ ∩ tailPoint m r ⁻¹' Z, k (tailPoint m r q) * χ q = 0 ∧
      χ q • (dk (tailPoint m r q)).comp (tailCoord m r) = 0 := fun q hq ↦ by
    by_cases hq' : q ∈ tsupport χ
    · have h₀ := hZ0 (tailPoint m r q) fun hZq ↦ hq ⟨hq', hZq⟩
      simp [h₀.1, h₀.2]
    · simp [image_eq_zero_of_notMem_tsupport hq']
  exact ⟨hoff, isSmoothAlongFibres_tail_mul hks hχ, (continuousOn_univ.1 hχ.continuousOn).smul
    ((hdk.comp continuous_tailPoint).clm_comp continuous_const),
    ⟨_, hχc.inter_right (hZ.isClosed.preimage continuous_tailPoint),
      fun q hq ↦ ⟨⟨(hχA hq.1).1, mem_univ _⟩, (hχA hq.1).2⟩, hoff⟩, hε⟩

/-- Away from a neighbourhood of a window, and over the part of the base over it, the differential
on the first coordinates is bounded below on a compact part of a graph box. -/
theorem IsGraphBox.exists_pos_le_norm_headDeriv_off {V W N S : Set (Point (m + r) l)}
    {D : Set (Point r l)} {σ : Point r l → Fin (m + r) → ℝ} (hbox : IsGraphBox f V D σ)
    (hWc : IsCompact (closure W)) (hWV : closure W ⊆ V) (hS : IsCompact S) (hSV : S ⊆ V)
    (hN : IsOpen N) (hWN : closure W ⊆ N) :
    ∃ c > 0, ∀ q ∈ S, tailPoint m r q ∈ closure (windowBase D σ W) → q ∉ N →
      c ≤ ‖headDeriv f q‖ := by
  obtain ⟨c, hc, hcQ⟩ := exists_pos_le_norm_headDeriv hbox.isOpen hbox.smooth
    ((hS.inter_right (isClosed_closure.preimage continuous_tailPoint)).diff hN)
    (fun q hq ↦ hSV hq.1.1) fun q hq h0 ↦ by
      obtain ⟨-, he⟩ := hbox.eq_graphPoint (hSV hq.1.1) (headDeriv_eq_zero_iff.1 h0)
      exact hq.2 (hWN (he ▸ (hbox.mem_of_mem_closure_windowBase hWc hWV hq.1.2).2))
  exact ⟨c, hc, fun q hS hW hqN ↦ hcQ q ⟨⟨hS, hW⟩, hqN⟩⟩

/-- **The core on the graph.** Where the restriction of a setting to the graph over a part of the
base is a setting, the core gives a small change of the restriction after which its critical
points are in position over a compact set of parameters and where the graph meets a closed set
of positioned critical points. -/
theorem IsGraphBox.exists_change_graphRestrict {V : Set (Point (m + r) l)} {D D' : Set (Point r l)}
    {σ : Point r l → Fin (m + r) → ℝ} (hbox : IsGraphBox f V D σ) (hcore : Core r) (hVU : V ⊆ U)
    (hD'D : D' ⊆ D) {O' : Set (stdSimplex ℝ (Fin (l + 1)))}
    (hset : IsSetting (graphRestrict f σ) (graphLabel ω σ) D' O') {T : Set (Point (m + r) l)}
    (hT : IsClosed T) (hTpos : ∀ q ∈ criticalOn f U, q ∈ T → IsPositionedAt f ω (m + r) q)
    {L : Set (stdSimplex ℝ (Fin (l + 1)))} (hL : IsCompact L) (hLO' : L ⊆ O') {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ (k : Point r l → ℝ) (dk : Label r l), IsSmallChange D' O' k dk δ ∧
      ∀ v ∈ criticalOn (graphRestrict f σ + k) D', graphPoint σ v ∈ T ∨ v.2 ∈ L →
        IsPositionedAt (graphRestrict f σ + k) (graphLabel ω σ + dk) r v := by
  let Tg : Set (Point r l) := closure {v | v ∈ D' ∧ graphPoint σ v ∈ T}
  have hTg : ∀ v ∈ D', v ∈ Tg → graphPoint σ v ∈ T := fun v hv hv' ↦ by
    have hcont : ContinuousWithinAt (graphPoint σ) {v | v ∈ D' ∧ graphPoint σ v ∈ T} v :=
      ((hbox.smooth_section.continuousOn.prodMk continuous_snd.continuousOn).continuousAt
        (hbox.isOpen_domain.mem_nhds (hD'D hv))).continuousWithinAt
    exact hT.closure_subset (hcont.mem_closure hv' fun p hp ↦ hp.2)
  obtain ⟨k, dk, hk, hkpos⟩ := hcore l _ _ _ _ hset Tg isClosed_closure (fun v hv hvT ↦ by
    have hvD := hD'D hv.1
    have hq0 := (hbox.isBlockGraph.fibreDeriv_graphRestrict_eq_zero_iff hvD).1 hv.2
    exact ((hbox.isBlockGraph.isPositionedAt_iff hvD (hbox.regular _ (hbox.section_mem v hvD))
      ω rfl).1 (hTpos _ ⟨hVU (hbox.section_mem v hvD), hq0⟩ (hTg v hv.1 hvT))).2) L hL hLO' δ hδ
  exact ⟨k, dk, hk, fun v hv hvTL ↦ hkpos v hv (hvTL.imp_left fun ht ↦ subset_closure ⟨hv.1, ht⟩)⟩

/-- **The change in a cell.** Let the block of the first `m` coordinates be uniformly regular on
a convex open set of variables over an open set of parameters, in which a cell has a frontier free
of critical points and the first `m` levels are in position at its critical points.  From the core
in `r` variables there is an arbitrarily small change supported in the cell, small in the second
derivatives on the first `m` coordinates, after which the critical points of a given closed set
and those over a compact set of parameters in the cell are in position, and at every critical
point the jet on the first `m` coordinates is unchanged. -/
theorem exists_change_of_isUniformlyRegular (hcore : Core r) (hs : IsSetting f ω U O)
    {A C : Set (Fin (m + r) → ℝ)} (hA : IsOpen A) (hAc : IsCompact (closure A)) (hC : IsOpen C)
    (hconv : Convex ℝ C) (hAC : closure A ⊆ C) {B : Set (stdSimplex ℝ (Fin (l + 1)))}
    (hB : IsOpen B) (hCU : C ×ˢ closure B ⊆ U)
    (hreg : IsUniformlyRegular f m (C ×ˢ closure B))
    (hpos : ∀ q ∈ criticalOn f U, q ∈ A ×ˢ B → IsPositionedAt f ω m q)
    (hfront : Disjoint (criticalOn f U) (frontier A ×ˢ closure B))
    {T : Set (Point (m + r) l)} (hT : IsClosed T)
    (hTpos : ∀ q ∈ criticalOn f U, q ∈ T → IsPositionedAt f ω (m + r) q)
    {L : Set (stdSimplex ℝ (Fin (l + 1)))} (hL : IsCompact L) (hLB : L ⊆ B) (hBO : B ⊆ O)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (h : Point (m + r) l → ℝ) (dω : Label (m + r) l),
      IsSmallChange (A ×ˢ univ) B h dω ε ∧
      (∀ q, ∀ y ∈ flag (m + r) m, ∀ v ∈ flag (m + r) m,
        |fibreDeriv (fibreDeriv h) q y v| ≤ ε * ‖y‖ * ‖v‖) ∧
      (∀ q ∈ criticalOn (f + h) U, q ∈ T ∨ q ∈ A ×ˢ L →
        IsPositionedAt (f + h) (ω + dω) (m + r) q) ∧
      ∀ q ∈ criticalOn (f + h) U, AgreesOnFlag m (jetAt f ω q) (jetAt (f + h) (ω + dω) q) := by
  have hBcl : C ×ˢ B ⊆ C ×ˢ closure B := fun q hq ↦ ⟨hq.1, subset_closure hq.2⟩
  have hVU : C ×ˢ B ⊆ U := hBcl.trans hCU
  obtain ⟨D, σ, hbox⟩ :=
    (hreg.mono hBcl).exists_isGraphBox hs.isOpen hs.smooth hC hconv hB hVU
  obtain ⟨O', W, χ, hO', hLO', hO'B, hW, hWA, hWpos, hWcrit, hWc, hWcl, hχ, hχc, hχA, N, hN,
      hWN, hNχ⟩ := exists_window (B := B) hs hA hAc hB
    (fun q hq ↦ hVU ⟨hAC hq.1, hq.2⟩) hfront hpos hL hLB
  have hAV : A ×ˢ B ⊆ C ×ˢ B := fun q hq ↦ ⟨hAC (subset_closure hq.1), hq.2⟩
  have hWV : W ⊆ C ×ˢ B := subset_closure.trans (hWcl.trans hAV)
  have hset := hbox.isSetting_graphRestrict hs hVU hO' hW hWV
    (fun q hq ↦ ⟨hAC hq.1, hO'B (subset_closure hq.2)⟩) hAc hWA hWcrit
      ((subset_closure.trans hO'B).trans hBO)
  let D' := windowBase D σ W
  have hgraph := hbox.isBlockGraph
  have hD' : IsOpen D' := hbox.isOpen_windowBase hW
  have hD'D : D' ⊆ D := fun _ hv ↦ hv.1
  have hD'N : MapsTo (graphPoint σ) D' N := fun _ hv ↦ hWN (subset_closure hv.2)
  obtain ⟨c, hc, hcQ⟩ := hbox.exists_pos_le_norm_headDeriv_off hWc (hWcl.trans hAV) hχc
    (hχA.trans hAV) hN hWN
  obtain ⟨P, hP, hsmallP⟩ := exists_tail_mul_le hχ hχc
  obtain ⟨δ, hδ, hδP⟩ := exists_pos_mul_lt (lt_min hε hc) P
  rw [mul_comm P δ, lt_min_iff] at hδP
  -- the change for the restriction
  obtain ⟨k, dk, hk, hkpos⟩ :=
    hbox.exists_change_graphRestrict hcore hVU hD'D hset hT hTpos hL hLO' hδ
  obtain ⟨Z, hZ, hZD, hZ0⟩ := hk.exists_support
  let h : Point (m + r) l → ℝ := fun q ↦ k (tailPoint m r q) * χ q
  let dω : Label (m + r) l := fun q ↦ χ q • (dk (tailPoint m r q)).comp (tailCoord m r)
  let Zl : Set (Point (m + r) l) := tsupport χ ∩ tailPoint m r ⁻¹' Z
  have hbound := hsmallP k hk.smooth δ hδ.le hk.small
  obtain ⟨hoff, hsmall⟩ : (∀ q ∉ Zl, h q = 0 ∧ dω q = 0) ∧ IsSmallChange (A ×ˢ univ) B h dω ε :=
    isSmallChange_tail_mul hχ hχc hχA hk.smooth hk.continuous_label hZ hZ0
      fun q ↦ ⟨(hbound q).1.trans hδP.1.le, (hbound q).2.1.trans hδP.1.le⟩
  have hh : IsSmoothAlongFibres h univ := hsmall.smooth
  have heq : EqOn h (fun p ↦ k (tailPoint m r p)) N := fun p hp ↦ by simp [h, hNχ p hp]
  -- a critical point near which the change may be nonzero lies on the graph
  have honGraph : ∀ q ∈ criticalOn (f + h) U, q ∈ Zl ∨ q ∈ W →
      tailPoint m r q ∈ D' ∧ graphPoint σ (tailPoint m r q) = q := fun q hq hZW ↦ by
    obtain ⟨hD, he⟩ := hbox.eq_graphPoint_of_fibreDeriv_add_eq_zero hh hk.smooth hN heq
      (hZW.elim (fun hz ↦ hAV (hχA hz.1)) fun hw ↦ hWV hw) hq.2 <| by
        refine or_iff_not_imp_left.2 fun hqN ↦ ?_
        have hz : q ∈ Zl := hZW.resolve_right fun hw ↦ hqN (hWN (subset_closure hw))
        exact ((hbound q).2.2.1.trans_lt hδP.2).trans_le
          (hcQ q hz.1 (subset_closure (hZD hz.2).1) hqN)
    refine ⟨?_, he⟩
    rcases hZW with hz | hw
    · exact (hZD hz.2).1
    · exact ⟨hD, by rwa [he]⟩
  have hnear : ∀ q ∈ criticalOn (f + h) U, q ∉ Zl →
      q ∈ criticalOn f U ∧ jetAt (f + h) (ω + dω) q = jetAt f ω q := fun q hq hqZ ↦
    mem_criticalOn_and_jetAt_of_notMem
      (hχc.isClosed.inter (hZ.isClosed.preimage continuous_tailPoint)) (fun p hp ↦ (hoff p hp).1)
      (hoff q hqZ).2 hq hqZ
  refine ⟨h, dω, hsmall,
    fun q y hy v hv ↦ ((hbound q).2.2.2 y hy v hv).trans (by gcongr; exact hδP.1.le),
    fun q hq hTL ↦ ?_, fun q hq ↦ ?_⟩
  · by_cases hZW : q ∈ Zl ∨ q ∈ W
    · obtain ⟨hv, he⟩ := honGraph q hq hZW
      generalize tailPoint m r q = v at hv he
      subst he
      refine hgraph.isPositionedAt_add_tail (dk := dk) hD' hD'D hh hk.smooth hN heq hD'N hv
        (hbox.regular _ (hgraph.mem_domain hv.1))
        (by simp [dω, hNχ _ (hD'N hv), hgraph.tailPoint_graphPoint hv.1]) (hWpos _ hv.2) ?_
      refine hkpos v ⟨hv, ?_⟩ (hTL.imp_right fun hl ↦ hl.2)
      rw [← eqOn_fibreDeriv hD' (hgraph.eqOn_graphRestrict_add_tail hD'D heq hD'N) hv]
      exact ((hgraph.add_tail hD' hD'D hh hk.smooth hN heq
        hD'N).fibreDeriv_graphRestrict_eq_zero_iff hv).2 hq.2
    · rw [not_or] at hZW
      obtain ⟨hcrit, hjet⟩ := hnear q hq hZW.1
      rcases hTL with ht | hl
      · exact (isPositionedAt_congr hjet).2 (hTpos q hcrit ht)
      · exact absurd (hWcrit q hcrit (subset_closure hl.1) (hLO' hl.2)) hZW.2
  · by_cases hz : q ∈ Zl
    · obtain ⟨hv, he⟩ := honGraph q hq (Or.inl hz)
      rw [← he]
      exact agreesOnFlag_jetAt_add_tail hbox.isOpen hbox.smooth hh hk.smooth hN heq
        (hgraph.mem_domain hv.1) (hD'N hv) ω fun a ha ↦ by simp [dω, mem_flag_iff_tailCoord.1 ha]
    · rw [(hnear q hq hz).2]
      exact ⟨fun _ _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- **The step in one cell** from the core in the remaining variables. -/
theorem boxStage {m r : ℕ} (hcore : Core r) : BoxStage (m + r) m := by
  intro l f ω U O hs A C B L hc T hT hTpos ε hε
  have hCB : C ×ˢ closure B ⊆ closure C ×ˢ closure B := prod_mono subset_closure le_rfl
  obtain ⟨h, dω, hsmall, hhess, hpos, hflag⟩ := exists_change_of_isUniformlyRegular hcore hs
    hc.isOpen_vars hc.isCompact_closure_vars hc.isOpen_hull hc.convex_hull hc.closure_subset_hull
    hc.isOpen_params (hCB.trans hc.subset_domain) (hc.regular.mono hCB)
    (fun q hq hqAB ↦ hc.positioned q hq (prod_mono subset_closure subset_closure hqAB))
    hc.disjoint_frontier hT hTpos hc.isCompact_core hc.core_subset
    (subset_closure.trans hc.closure_subset_params) hε
  exact ⟨h, dω, hsmall, hhess, hflag, hpos⟩

end CobordismGeneral.FramedFunctions.Euclidean
