/-
Fields relative to the boundary whose segments have no bad connections.
-/
import Canon.Bridge.Proofs.Sutured.Moves.NoConnectionOfFlows
import Canon.Bridge.Proofs.Sutured.Moves.RelativePseudoGradient
import Canon.Bridge.Proofs.Sutured.Moves.SegmentFlows

/-!
# Segments of relative fields without bad connections

Two fields of one height relative to the boundary can be changed on a compact part of the
interior, off a given closed set without critical points, so that no field of the segment between
them runs from a critical point of index at least two to one of index at most one.

## Main results

* `Sutured.Moves.IsRelField.exists_segment_hasNoConnection`: the changed fields.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.Moves

open Canon EndFlow

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {P : Type u} [TopologicalSpace P]
  [T2Space P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] {ι : P → M}
  {v₀ v w : M → EuclideanSpace ℝ (Fin 3)} {g f : M → ℝ}

/-- Two fields of one height can be changed on a compact part of the interior, off a closed set
without critical points, so that no field of the segment between them has a connection into the
low critical points. -/
theorem IsRelField.exists_segment_hasNoConnection (hB : IsBoundaryPair ι v₀ g)
    (hf : IsRelFunction ι g f) (hv : IsRelField ι v₀ f v) (hw : IsRelField ι v₀ f w) {L : Set P}
    (hLc : IsClosed L) (hL : ∀ p, IsCriticalPoint (𝓡 3) (f ∘ ι) p → p ∉ L) :
    ∃ v' w', IsRelField ι v₀ f v' ∧ IsRelField ι v₀ f w' ∧
      (∀ y ∈ L, pullField ι v' y = pullField ι v y) ∧
      (∀ y ∈ L, pullField ι w' y = pullField ι w y) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ φ : ℝ → P → P,
        IsFlowOf φ (pullField ι fun q => (1 - u) • v' q + u • w' q) →
        HasNoConnection (pullField ι fun q => (1 - u) • v' q + u • w' q) φ
          {p | IsLowCritical (f ∘ ι) p} := by
  have hι := hB.isInteriorModel
  obtain ⟨hloc, hsig⟩ := locallyCompact_and_sigmaCompact (P := P) hι
  have hfin := hf.finite_critical hB
  have : Finite {p // IsCriticalPoint (𝓡 3) (f ∘ ι) p} := hfin.to_subtype
  have hm := hf.isMorse
  obtain ⟨K₀, hK₀, hKs⟩ := exists_compact_superset hfin.isCompact
  -- outside a compact neighbourhood of the critical points nothing is changed
  set L' : Set P := L ∪ (interior K₀)ᶜ
  obtain ⟨i, e, he, hdis, heL⟩ := hf.exists_normalCharts hB (L := L')
    (hLc.union isOpen_interior.isClosed_compl) fun p hp h =>
      h.elim (hL p hp) fun h => h (hKs hp)
  choose K hKc hqK hK using fun q => exists_compact_subset (e q).open_source (he q).2.1.mem_source
  have hsrc : ∀ q, ((e q).restr (interior (K q))).source = (e q).source ∩ interior (K q) :=
    fun q => (e q).restr_source' _ isOpen_interior
  have hlinear : ∀ {w₁ : M → EuclideanSpace ℝ (Fin 3)}, IsRelField ι v₀ f w₁ →
      ∃ Z, IsPseudoGradient (f ∘ ι) Z ∧ EqOn Z (pullField ι w₁) L' ∧
        ∀ q, IsLinearChart Z q.1 (i q) ((e q).restr (interior (K q))) := fun {w₁} hw₁ => by
    obtain ⟨Z, hZ, hZL, hZK⟩ := exists_linearField_of_finite hm.1 (fun q => (he q).2.1)
      (fun q => q.2) (fun p hp => ⟨⟨p, hp⟩, rfl⟩) hdis (fun q => (hKc q).isClosed) hK
      (fun q => interior_subset (hqK q)) heL (pullField ι w₁) fun x₀ _ =>
        ⟨univ, univ_mem, pullField ι w₁, hw₁.isPseudoGradient.contMDiff_field.contMDiffOn,
          fun y _ => ⟨hw₁.isPseudoGradient.pos y, fun _ => rfl⟩⟩
    refine ⟨Z, hZ, hZL, fun q => ⟨restr_mem_maximalAtlas _ (he q).2.1.mem_atlas isOpen_interior,
      by rw [hsrc q]; exact ⟨(he q).2.1.mem_source, hqK q⟩, (he q).2.1.map_center,
      fun x hx l => ?_⟩⟩
    rw [hsrc q] at hx
    exact congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z l) (hZK q x (interior_subset hx.2))
  obtain ⟨X₁, hX₁, hXL, hcX⟩ := hlinear hv
  obtain ⟨Y₁, hY₁, hYL, hcY⟩ := hlinear hw
  have hfield : ∀ {w₁ : M → EuclideanSpace ℝ (Fin 3)} {Z : P → EuclideanSpace ℝ (Fin 3)},
      IsRelField ι v₀ f w₁ → IsPseudoGradient (f ∘ ι) Z → EqOn Z (pullField ι w₁) L' →
      ∃ v', IsRelField ι v₀ f v' ∧ pullField ι v' = Z := fun hw₁ hZ hZL =>
    exists_isRelField_of_pullField hB hZ <| by
      filter_upwards [hw₁.eventually_eq hι, hK₀.compl_mem_cocompact] with y hy hyK
      rw [← hy]
      exact hZL (Or.inr fun h => hyK (interior_subset h))
  obtain ⟨X', Y', hX', hY', hX'L, hY'L, hno⟩ := exists_forall_not_connected_of_flows hm hfin
    hX₁ hY₁ hcX hcY
    (fun q q' h => (hdis q q' h).mono (by rw [hsrc]; exact inter_subset_left)
      (by rw [hsrc]; exact inter_subset_left))
    (L := L') (fun q => (heL q).mono_left (by rw [hsrc]; exact inter_subset_left))
    fun X Y hX hY hXe hYe => by
      obtain ⟨a, ha, rfl⟩ := hfield hv hX (hXe.trans hXL)
      obtain ⟨b, hb, rfl⟩ := hfield hw hY (hYe.trans hYL)
      obtain ⟨Φ, hΦs, hΦ⟩ := exists_flow_segment_of_flows hX.contMDiff_field hY.contMDiff_field
        fun u => by
          obtain ⟨-, φ, -, hφ, -⟩ := hι.exists_flow
            (v := fun q => (1 - u) • a q + u • b q)
            (ha.contMDiff.const_smul_section.add_section hb.contMDiff.const_smul_section)
            fun q hq => by simp [ha.tangent hB q hq, hb.tangent hB q hq]
          exact ⟨φ, funext (pullField_segment hι u a b) ▸ hφ⟩
      exact ⟨Φ, hΦs, fun u _ => hΦ u⟩
  obtain ⟨v', hv', rfl⟩ := hfield hv hX' (hX'L.trans hXL)
  obtain ⟨w', hw', rfl⟩ := hfield hw hY' (hY'L.trans hYL)
  refine ⟨v', w', hv', hw', fun y hy => (hX'L.trans hXL) (Or.inl hy),
    fun y hy => (hY'L.trans hYL) (Or.inl hy), fun u hu φ hφ x a b ha hb haL hbL hta => ?_⟩
  rw [funext (pullField_segment hι u v' w')] at hφ ha
  have hlow : ∀ q : {p // IsCriticalPoint (𝓡 3) (f ∘ ι) p},
      IsLowCritical (f ∘ ι) q.1 ↔ i q ≤ 1 := fun q => by
    obtain ⟨hi, -, A, hA⟩ := he q
    exact isLowCritical_iff_le_one q.2 hi hA
  have ha' := (hX'.convexComb hY' hu.1 hu.2).eq_zero_iff.1 ha
  refine hno u hu φ hφ x ⟨a, ha'⟩ ⟨b, hbL.1⟩ ?_ ((hlow ⟨b, hbL.1⟩).1 hbL) hta
  have := mt (hlow ⟨a, ha'⟩).2 haL
  omega

end Sutured.Moves
