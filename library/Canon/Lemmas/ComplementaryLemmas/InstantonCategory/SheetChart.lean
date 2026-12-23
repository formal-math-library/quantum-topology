import Canon.AlgebraicTopology.InstantonFloer.Singular.BundleMap
import Canon.Lemmas.InstantonFloer.DoubledCharts

/-!
# Charts of a doubled space through a sheet

A chart `D × ℂ` of a space, in which a subset with a covering is `D × 0`, lifts through a sheet of
the covering over `D` to an open embedding into the doubled space.

## Main result

* `ComplementaryLemmas.isOpenEmbedding_sheetChart`
-/

open Set Topology

namespace ComplementaryLemmas

variable {Y E D : Type} {K : Set Y} {p : E → K} {φ : D × ℂ → Y} {hφ : ∀ q, φ q ∈ K ↔ q.2 = 0}
  {s : D → E} {q : D × ℂ}

theorem sheetChart_toSum_of_eq (hq : q.2 = 0) :
    (sheetChart p φ hφ s q).toSum = .inr (s q.1) := by
  simp [sheetChart, hq]

theorem sheetChart_toSum_of_ne (hq : q.2 ≠ 0) : (sheetChart p φ hφ s q).toSum = .inl (φ q) := by
  simp [sheetChart, hq]

/-- The lifted chart lies over the chart. -/
theorem proj_sheetChart (hs : ∀ t, (p (s t) : Y) = φ (t, 0)) (q : D × ℂ) :
    (sheetChart p φ hφ s q).proj = φ q := by
  by_cases hq : q.2 = 0
  · rw [NonHausdorffDouble.proj, sheetChart_toSum_of_eq hq, Sum.elim_inr, hs, ← hq]
  · rw [NonHausdorffDouble.proj, sheetChart_toSum_of_ne hq, Sum.elim_inl, id]

variable [TopologicalSpace Y] [TopologicalSpace E] [TopologicalSpace D]

/-- The sheet is open in the covering. -/
theorem isOpenMap_sheet (hp : IsLocalHomeomorph p) (hφo : IsOpenEmbedding φ)
    (hφ : ∀ q, φ q ∈ K ↔ q.2 = 0) (hsc : Continuous s) (hs : ∀ t, (p (s t) : Y) = φ (t, 0)) :
    IsOpenMap s := by
  let e : D ≃ₜ φ ⁻¹' K :=
    { toFun := fun t => ⟨(t, 0), (hφ _).2 rfl⟩
      invFun := fun q => q.1.1
      left_inv := fun _ => rfl
      right_inv := fun q => Subtype.ext (Prod.ext rfl ((hφ _).1 q.2).symm)
      continuous_toFun := (continuous_id.prodMk continuous_const).subtype_mk _
      continuous_invFun := continuous_fst.comp continuous_subtype_val }
  have h : IsOpenEmbedding (p ∘ s) := by
    convert (hφo.restrictPreimage K).comp e.isOpenEmbedding using 1
    exact funext fun t => Subtype.ext (hs t)
  exact (h.isLocalHomeomorph.of_comp hp hsc).isOpenMap

/-- **Charts of a doubled space.**  The lifted chart is an open embedding. -/
theorem isOpenEmbedding_sheetChart (hp : IsLocalHomeomorph p) (hφo : IsOpenEmbedding φ)
    (hsc : Continuous s) (hs : ∀ t, (p (s t) : Y) = φ (t, 0)) :
    IsOpenEmbedding (sheetChart p φ hφ s) := by
  refine .of_continuous_injective_isOpenMap (continuous_generateFrom_iff.2 ?_) (fun q q' h =>
    hφo.injective ?_) fun O hO => ?_
  · rintro _ ⟨U, V, hU, hV, hpV, rfl⟩
    have h : sheetChart p φ hφ s ⁻¹' {y | Sum.elim (· ∈ U) (· ∈ V) y.toSum} =
        φ ⁻¹' U ∩ ({q | q.2 ≠ 0} ∪ {q | s q.1 ∈ V}) := by
      ext q
      by_cases hq : q.2 = 0
      · have hqU : s q.1 ∈ V → φ q ∈ U := fun h => by
          have h' : p (s q.1) ∈ Subtype.val ⁻¹' U := hpV ▸ mem_image_of_mem p h
          rwa [mem_preimage, hs, ← hq] at h'
        simpa [sheetChart_toSum_of_eq hq, hq] using hqU
      · simp [sheetChart_toSum_of_ne hq, hq]
    rw [h]
    exact (hU.preimage hφo.continuous).inter ((isOpen_ne.preimage continuous_snd).union
      (hV.preimage (hsc.comp continuous_fst)))
  · rw [← proj_sheetChart (hφ := hφ) hs, h, proj_sheetChart hs]
  · refine TopologicalSpace.isOpen_generateFrom_of_mem ⟨φ '' O, s '' {t | (t, (0 : ℂ)) ∈ O},
      hφo.isOpenMap O hO, isOpenMap_sheet hp hφo hφ hsc hs _
        (hO.preimage (continuous_id.prodMk continuous_const)), ?_, ?_⟩
    · ext k
      constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        exact ⟨(t, 0), ht, (hs t).symm⟩
      · rintro ⟨⟨t, z⟩, hq, hqk⟩
        obtain rfl : z = 0 := (hφ (t, z)).1 (hqk ▸ k.2)
        exact ⟨_, ⟨t, hq, rfl⟩, Subtype.ext ((hs t).trans hqk)⟩
    · ext y
      constructor
      · rintro ⟨⟨t, z⟩, hq, rfl⟩
        by_cases h0 : z = 0
        · subst h0
          simpa [sheetChart_toSum_of_eq] using ⟨t, hq, rfl⟩
        · simpa [sheetChart_toSum_of_ne, h0] using ⟨t, z, hq, rfl⟩
      · rcases y with ⟨x | e, hx⟩
        · rintro ⟨q, hq, rfl⟩
          exact ⟨q, hq, NonHausdorffDouble.ext_toSum
            (sheetChart_toSum_of_ne (mt (hφ q).2 (hx _ rfl)))⟩
        · rintro ⟨t, ht, rfl⟩
          exact ⟨(t, 0), ht, NonHausdorffDouble.ext_toSum (sheetChart_toSum_of_eq rfl)⟩

end ComplementaryLemmas
