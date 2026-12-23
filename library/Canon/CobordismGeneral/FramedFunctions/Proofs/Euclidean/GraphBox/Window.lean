import Canon.CobordismGeneral.FramedFunctions.Proofs.ConvexRidge
import Canon.CobordismGeneral.FramedFunctions.Proofs.Euclidean.CellInduction
import Canon.CobordismGeneral.FramedFunctions.Proofs.Euclidean.GraphBox.Convex
import Canon.CobordismLow.DimensionTwo.Proofs.Generic.FibreDeriv

/-!
# Windows in a graph box

A cell of a graph box whose frontier has no critical point contains a window around the critical
points over a compact set of parameters in which the first levels are in position, with a cut-off
equal to one near it.  The restriction of the family to the part of the section in the window is a
setting over the parameters of the window.

## Main definitions

* `CobordismGeneral.FramedFunctions.Euclidean.windowBase`: the part of the base over a window.

## Main results

* `CobordismGeneral.FramedFunctions.Euclidean.exists_window`: windows exist.
* `CobordismGeneral.FramedFunctions.Euclidean.IsGraphBox.isSetting_graphRestrict`: the restricted
  setting.
-/

open Set Filter Canon.Bordism
open scoped Topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.FramedFunctions.Euclidean

variable {n m r l : ℕ}

/-- The critical points over closed parts of a setting with compact closure form a compact set. -/
theorem IsSetting.isCompact_criticalOn_inter {f : Point n l → ℝ} {ω : Label n l}
    {U : Set (Point n l)} {O : Set (stdSimplex ℝ (Fin (l + 1)))} (hs : IsSetting f ω U O)
    {S : Set (Point n l)} (hS : IsCompact S) (hSU : S ⊆ U) :
    IsCompact (criticalOn f U ∩ S) := by
  have h : criticalOn f U ∩ S = S ∩ fibreDeriv f ⁻¹' {0} :=
    Set.ext fun q ↦ ⟨fun hq ↦ ⟨hq.2, hq.1.2⟩, fun hq ↦ ⟨⟨hSU hq.1, hq.2⟩, hq.1⟩⟩
  rw [h]
  exact hS.of_isClosed_subset (((hs.smooth.fibreDeriv hs.isOpen).continuousOn.mono
    hSU).preimage_isClosed_of_isClosed hS.isClosed isClosed_singleton) inter_subset_left

variable {f : Point (m + r) l → ℝ} {ω : Label (m + r) l} {U : Set (Point (m + r) l)}
  {O B : Set (stdSimplex ℝ (Fin (l + 1)))} {A : Set (Fin (m + r) → ℝ)}

/-- **Windows exist.** -/
theorem exists_window (hs : IsSetting f ω U O) (hA : IsOpen A) (hAc : IsCompact (closure A))
    (hB : IsOpen B) (hAB : closure A ×ˢ B ⊆ U)
    (hfront : Disjoint (criticalOn f U) (frontier A ×ˢ closure B))
    (hpos : ∀ q ∈ criticalOn f U, q ∈ A ×ˢ B → IsPositionedAt f ω m q)
    {L : Set (stdSimplex ℝ (Fin (l + 1)))} (hL : IsCompact L) (hLB : L ⊆ B) :
    ∃ (O' : Set (stdSimplex ℝ (Fin (l + 1)))) (W : Set (Point (m + r) l))
      (χ : Point (m + r) l → ℝ),
      IsOpen O' ∧ L ⊆ O' ∧ closure O' ⊆ B ∧ IsOpen W ∧ W ⊆ A ×ˢ O' ∧
      (∀ q ∈ W, IsPositionedAt f ω m q) ∧
      (∀ q ∈ criticalOn f U, q.1 ∈ closure A → q.2 ∈ O' → q ∈ W) ∧
      IsCompact (closure W) ∧ closure W ⊆ A ×ˢ B ∧
      IsSmoothAlongFibres χ univ ∧ IsCompact (tsupport χ) ∧ tsupport χ ⊆ A ×ˢ B ∧
      ∃ N, IsOpen N ∧ closure W ⊆ N ∧ ∀ q ∈ N, χ q = 1 := by
  obtain ⟨L', hL', hLL', hL'B⟩ := exists_compact_between hL hB hLB
  have hsub : closure A ×ˢ L' ⊆ U := fun q hq ↦ hAB ⟨hq.1, hL'B hq.2⟩
  let C := criticalOn f U ∩ closure A ×ˢ L'
  have hC : IsCompact C := hs.isCompact_criticalOn_inter (hAc.prod hL') hsub
  have hCA : C ⊆ A ×ˢ B := fun q hq ↦ by
    refine ⟨?_, hL'B hq.2.2⟩
    by_contra h
    exact disjoint_left.1 hfront hq.1
      ⟨⟨hq.2.1, fun hi ↦ h (interior_subset hi)⟩, subset_closure (hL'B hq.2.2)⟩
  have hPo := isOpen_setOf_isPositionedAt hs m
  obtain ⟨K₁, hK₁, hCK, hK₁A⟩ := exists_compact_between hC ((hA.prod hB).inter hPo)
    fun q hq ↦ (⟨hCA hq, hq.1.1, hpos q hq.1 (hCA hq)⟩ :
      q ∈ A ×ˢ B ∩ {q | q ∈ U ∧ IsPositionedAt f ω m q})
  obtain ⟨K₂, hK₂, hKK, hK₂A⟩ :=
    exists_compact_between hK₁ (hA.prod hB) fun q hq ↦ (hK₁A hq).1
  obtain ⟨χ, hχ, hχc, hχA, -, hχ1⟩ := exists_nonneg_cutoff hK₂ (hA.prod hB) hK₂A
  have hWK : closure (interior K₁ ∩ Prod.snd ⁻¹' interior L') ⊆ K₁ :=
    closure_minimal (inter_subset_left.trans interior_subset) hK₁.isClosed
  refine ⟨interior L', interior K₁ ∩ Prod.snd ⁻¹' interior L', χ, isOpen_interior, hLL',
    (closure_minimal interior_subset hL'.isClosed).trans hL'B,
    isOpen_interior.inter (isOpen_interior.preimage continuous_snd), fun q hq ↦ ?_,
    fun q hq ↦ ((hK₁A (interior_subset hq.1)).2).2, fun q hq h₁ h₂ ↦ ?_,
    hK₁.of_isClosed_subset isClosed_closure hWK, fun q hq ↦ (hK₁A (hWK hq)).1, hχ, hχc, hχA,
    interior K₂, isOpen_interior, hWK.trans hKK, fun q hq ↦ hχ1 q (interior_subset hq)⟩
  · exact ⟨(hK₁A (interior_subset hq.1)).1.1, hq.2⟩
  · exact ⟨hCK ⟨hq, h₁, interior_subset h₂⟩, h₂⟩

/-- The part of the base over which the section lies in a window. -/
def windowBase (D : Set (Point r l)) (σ : Point r l → Fin (m + r) → ℝ)
    (W : Set (Point (m + r) l)) : Set (Point r l) :=
  {v | v ∈ D ∧ graphPoint σ v ∈ W}

/-- The label pulled back by the differential of the section. -/
def graphLabel (ω : Label (m + r) l) (σ : Point r l → Fin (m + r) → ℝ) : Label r l :=
  fun v ↦ (ω (graphPoint σ v)).comp (fibreDeriv σ v)

variable {V : Set (Point (m + r) l)} {D : Set (Point r l)} {σ : Point r l → Fin (m + r) → ℝ}
  {W : Set (Point (m + r) l)}

namespace IsGraphBox

/-- A point of the box is on the graph over its last coordinates when the differential vanishes
on the first ones. -/
theorem eq_graphPoint (h : IsGraphBox f V D σ) {q : Point (m + r) l} (hq : q ∈ V)
    (h0 : ∀ u ∈ flag (m + r) m, fibreDeriv f q u = 0) :
    (tailCoord m r q.1, q.2) ∈ D ∧ graphPoint σ (tailCoord m r q.1, q.2) = q :=
  ⟨((h.zero_iff q hq).1 h0).1, Prod.ext ((h.zero_iff q hq).1 h0).2.symm rfl⟩

/-- The base over a window is open. -/
theorem isOpen_windowBase (h : IsGraphBox f V D σ) (hW : IsOpen W) :
    IsOpen (windowBase D σ W) :=
  (h.smooth_section.continuousOn.prodMk continuous_snd.continuousOn).isOpen_inter_preimage
    h.isOpen_domain hW

/-- The closure of the base over a window with compact closure in the box stays in the base. -/
theorem mem_of_mem_closure_windowBase (h : IsGraphBox f V D σ) (hW : IsCompact (closure W))
    (hWV : closure W ⊆ V) {v : Point r l} (hv : v ∈ closure (windowBase D σ W)) :
    v ∈ D ∧ graphPoint σ v ∈ closure W := by
  let Z := closure W ∩ headDeriv f ⁻¹' {0}
  have hZ : IsCompact Z := by
    have hc : ContinuousOn (headDeriv f) V :=
      (ContinuousLinearMap.precomp ℝ (padEnd m r)).continuous.comp_continuousOn
        (h.smooth.fibreDeriv h.isOpen).continuousOn
    exact hW.of_isClosed_subset ((hc.mono hWV).preimage_isClosed_of_isClosed hW.isClosed
      isClosed_singleton) inter_subset_left
  let π : Point (m + r) l → Point r l := fun q ↦ (tailCoord m r q.1, q.2)
  have hsub : windowBase D σ W ⊆ π '' Z := fun w hw ↦
    ⟨graphPoint σ w, ⟨subset_closure hw.2,
      headDeriv_eq_zero_iff.2 (h.isBlockGraph.fibreDeriv_apply_eq_zero w hw.1)⟩,
      Prod.ext (h.tail_section w hw.1) rfl⟩
  obtain ⟨q, hq, rfl⟩ := closure_minimal hsub (hZ.image (by fun_prop)).isClosed hv
  obtain ⟨hD, he⟩ := h.eq_graphPoint (hWV hq.1) (headDeriv_eq_zero_iff.1 hq.2)
  exact ⟨hD, he.symm ▸ hq.1⟩

/-- **The restricted setting.** -/
theorem isSetting_graphRestrict (h : IsGraphBox f V D σ) (hs : IsSetting f ω U O) (hVU : V ⊆ U)
    {O' : Set (stdSimplex ℝ (Fin (l + 1)))} (hO' : IsOpen O') (hW : IsOpen W) (hWV : W ⊆ V)
    (hAV : closure A ×ˢ O' ⊆ V) (hAc : IsCompact (closure A)) (hWA : W ⊆ A ×ˢ O')
    (hcrit : ∀ q ∈ criticalOn f U, q.1 ∈ closure A → q.2 ∈ O' → q ∈ W) (hO'O : O' ⊆ O) :
    IsSetting (graphRestrict f σ) (graphLabel ω σ) (windowBase D σ W) O' where
  isOpen := h.isOpen_windowBase hW
  isOpen_params := hO'
  interior_params s hs' := hs.interior_params s (hO'O hs')
  smooth := h.isBlockGraph.smooth_graphRestrict.mono fun _ hv ↦ hv.1
  continuous_label := by
    refine ContinuousOn.clm_comp (hs.continuous_label.comp
      ((h.smooth_section.continuousOn.prodMk continuous_snd.continuousOn).mono fun _ hv ↦ hv.1)
      fun v hv ↦ hVU (hWV hv.2)) ?_
    exact (h.smooth_section.fibreDeriv h.isOpen_domain).continuousOn.mono fun _ hv ↦ hv.1
  proper K hKO hK := by
    have hsub : closure A ×ˢ K ⊆ U := fun q hq ↦ hVU (hAV ⟨hq.1, hKO hq.2⟩)
    have he : criticalOn (graphRestrict f σ) (windowBase D σ W) ∩ Prod.snd ⁻¹' K =
        (fun q : Point (m + r) l ↦ (tailCoord m r q.1, q.2)) ''
          (criticalOn f U ∩ closure A ×ˢ K) := by
      refine Subset.antisymm (fun v hv ↦ ?_) ?_
      · refine ⟨graphPoint σ v, ⟨⟨hVU (hWV hv.1.1.2), ?_⟩, subset_closure (hWA hv.1.1.2).1, hv.2⟩,
          Prod.ext (h.tail_section v hv.1.1.1) rfl⟩
        exact (h.isBlockGraph.fibreDeriv_graphRestrict_eq_zero_iff hv.1.1.1).1 hv.1.2
      · rintro _ ⟨q, ⟨hq, hqA, hqK⟩, rfl⟩
        have hqW := hcrit q hq hqA (hKO hqK)
        obtain ⟨hD, he⟩ := h.eq_graphPoint (hWV hqW) fun u _ ↦ by simp [hq.2]
        refine ⟨⟨⟨hD, he.symm ▸ hqW⟩, ?_⟩, hqK⟩
        exact (h.isBlockGraph.fibreDeriv_graphRestrict_eq_zero_iff hD).2 (he.symm ▸ hq.2)
    rw [he]
    exact (hs.isCompact_criticalOn_inter (hAc.prod hK) hsub).image (by fun_prop)

end IsGraphBox

end CobordismGeneral.FramedFunctions.Euclidean
