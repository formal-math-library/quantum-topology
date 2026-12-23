/-
Smoothing the bicollar of a surface with boundary, resting on the bands near the boundary.
-/
import Canon.Manifold3.ThurstonNorm.Proofs.Smoothing.CollarBand
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Model

/-!
# Smoothing a bicollar away from the boundary

A bicollar of a compact surface with boundary in a three-manifold which is smooth over a
neighbourhood of the boundary becomes smooth on a closed band by an isotopy which moves neither the
boundary of the three-manifold nor the whole fibres over a smaller neighbourhood.

Route: as `Manifold3.exists_isotopicToId_regular_band`, with the fixed set kept.

## Main results

* `FieldTheoryResults.RTDefect.exists_regular_bandRel`
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.RTDefect

variable {N F : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
  [TopologicalSpace F] [T2Space F] [CompactSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

omit [CompactSpace N] in
/-- **Smoothing rel the ends**: a bicollar that is smooth over a neighbourhood `O` of the boundary
becomes smooth on the band of half width one by an isotopy fixing the boundary and the fibres over
a smaller neighbourhood. -/
theorem exists_regular_bandRel {c : F × ℝ → N} (hc : IsOpenEmbedding c) {O : Set F}
    (hO : IsOpen O) (hbd : (𝓡∂ 2).boundary F ⊆ O)
    (hreg : ∀ x ∈ O, ∀ t ∈ Icc (-1 : ℝ) 1,
      IsLocalDiffeomorphAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ c (x, t)) :
    ∃ O₀ : Set F, IsOpen O₀ ∧ (𝓡∂ 2).boundary F ⊆ O₀ ∧ O₀ ⊆ O ∧
      ∃ T : N ≃ₜ N, Canon.IsIsotopicToIdRel ((𝓡∂ 3).boundary N ∪ c '' (O₀ ×ˢ univ)) T ∧
        ∀ x, ∀ t ∈ Icc (-1 : ℝ) 1,
          IsLocalDiffeomorphAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ (T ∘ c) (x, t) := by
  have hcl : IsClosed ((𝓡∂ 2).boundary F) :=
    ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (M := F) (n := ∞) (by simp)
  obtain ⟨A, hA, hbdA, hAO⟩ := normal_exists_closure_subset hcl hO hbd
  obtain ⟨B, hB, hbdB, hBA⟩ := normal_exists_closure_subset hcl hA hbdA
  -- the product over the inner points, as a map of manifolds without boundary
  obtain ⟨X, _, _, _, _, j, hj, hje, hjr⟩ :=
    Canon.exists_interiorManifold_of_equiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)
      (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2) × ℝ)
        (F := EuclideanSpace ℝ (Fin 3)) (by simp))
  obtain ⟨Y, _, _, _, _, k, hk, hke, hkr⟩ := Canon.exists_interiorManifold_of_equiv (𝓡∂ 3) N
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
  have hjmem : ∀ p : F × ℝ, p ∈ range j ↔ p.1 ∉ (𝓡∂ 2).boundary F := fun p => by
    rw [hjr, ModelWithCorners.interior_prod, mem_prod,
      ModelWithCorners.interior_eq_univ (I := 𝓘(ℝ, ℝ)) (M := ℝ), ← ModelWithCorners.compl_interior]
    simp
  have hlift : ∀ y, ∃ z, k z = c (j y) := fun y => by
    have := (hjmem (j y)).1 (mem_range_self y)
    rwa [← Manifold3.mem_boundary_iff_of_prodLine hc, ← ModelWithCorners.compl_interior,
      notMem_compl_iff, ← hkr] at this
  choose l hl using hlift
  have hle : IsOpenEmbedding l := IsOpenEmbedding.of_comp l hke
    (show IsOpenEmbedding (k ∘ l) by rw [show k ∘ l = c ∘ j from funext hl]; exact hc.comp hje)
  let R : TopologicalSpace.Opens Y := ⟨range l, hle.isOpen_range⟩
  let f : X ≃ₜ R := hle.isEmbedding.toHomeomorph
  have hcpt : ∀ (W : Set F) (a b : ℝ), IsOpen W → (𝓡∂ 2).boundary F ⊆ W →
      IsCompact (j ⁻¹' (Wᶜ ×ˢ Icc a b)) := fun W a b hW hbW =>
    hje.isInducing.isCompact_preimage' (hW.isClosed_compl.isCompact.prod isCompact_Icc)
      fun p hp => (hjmem p).2 fun h => hp.1 (hbW h)
  have hKreg : j ⁻¹' (closure A ×ˢ Icc (-1) 1) ⊆ Canon.Smoothing.regularSet f := fun y hy => by
    have h1 : IsLocalDiffeomorphAt (𝓡 3) (𝓡∂ 3) ∞ (c ∘ j) y :=
      (hj y).comp (K := 𝓡∂ 3) (P := N) (hreg _ (hAO hy.1) _ hy.2)
    exact (R.isLocalDiffeomorph_val (f y)).of_comp f.continuous.continuousAt
      (((hk (l y)).of_comp hle.continuous.continuousAt
        (h1.congr_of_eventuallyEq (Eventually.of_forall hl))).congr_of_eventuallyEq
          (Eventually.of_forall fun z => rfl))
  obtain ⟨φ, hφ, -, hφr⟩ := Canon.Smoothing.exists_isIsotopicToIdRel_regular f
    (hcpt A (-1) 1 hA hbdA) ((isClosed_closure.prod isClosed_Icc).preimage hje.continuous) hKreg
    (U := j ⁻¹' ((closure B)ᶜ ×ˢ Ioo (-2) 2))
    ((isClosed_closure.isOpen_compl.prod isOpen_Ioo).preimage hje.continuous)
    fun y hy => ⟨fun h => hy.1 (hBA h), by linarith [hy.2.1], by linarith [hy.2.2]⟩
  have hD := hcpt B (-2) 2 hB hbdB
  obtain ⟨T, hT, hTj, hTout⟩ := hφ.exists_extend (hc.comp hje) hD
    fun y hy => .inl fun h => hy ⟨fun h' => h.1 (subset_closure h'), Ioo_subset_Icc_self h.2⟩
  refine ⟨B, hB, hbdB, fun x hx => hAO (subset_closure (hBA (subset_closure hx))), T,
    hT.mono ?_, fun x t ht => ?_⟩
  · rintro z (hz | ⟨⟨x, t⟩, ⟨hx, -⟩, rfl⟩) <;> refine .inl ?_
    · rintro ⟨y, -, rfl⟩
      exact (hjmem (j y)).1 (mem_range_self y)
        ((Manifold3.mem_boundary_iff_of_prodLine hc _).1 hz)
    · rintro ⟨y, hy, hyx⟩
      have := hy.1
      rw [hc.injective hyx] at this
      exact this hx
  · by_cases hx : x ∈ (𝓡∂ 2).boundary F
    · refine (hreg x (hbd hx) t ht).congr_of_eventuallyEq ?_
      have hnot : c (x, t) ∉ (c ∘ j) '' (j ⁻¹' (Bᶜ ×ˢ Icc (-2) 2)) := fun ⟨y, _, h⟩ =>
        (hjmem (x, t)).1 ⟨y, hc.injective h⟩ hx
      filter_upwards [hc.continuous.continuousAt.preimage_mem_nhds
        ((hD.image (hc.comp hje).continuous).isClosed.isOpen_compl.mem_nhds hnot)] with p hp
      exact hTout _ hp
    · obtain ⟨y, hy⟩ := (hjmem (x, t)).2 hx
      have hyr : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (φ.trans f) y := hφr (by
        by_cases h : x ∈ A
        · exact .inr (by rw [mem_preimage, hy]; exact ⟨subset_closure h, ht⟩)
        · exact .inl (by rw [mem_preimage, hy]; exact ⟨h, ht⟩))
      have h1 : IsLocalDiffeomorphAt (𝓡 3) (𝓡∂ 3) ∞ ((T ∘ c) ∘ j) y :=
        ((hyr.comp (K := 𝓡 3) (P := Y) (R.isLocalDiffeomorph_val _)).comp (K := 𝓡∂ 3) (P := N)
          (hk _)).congr_of_eventuallyEq
          (Eventually.of_forall fun z => (hTj z).trans (hl (φ z)).symm)
      exact hy ▸ (hj y).of_comp_right h1

end FieldTheoryResults.RTDefect

end
