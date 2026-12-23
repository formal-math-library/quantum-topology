/-
Where the sheets of a holomorphic curve can end.
-/
import Canon.Lemmas.FloerAnalysis.SheetCurves.LocalTuples

/-!
# Ends of sheets

If a holomorphic curve over a part of the plane goes on, off a subset of the surface, to
parameters over which it has no sheets, its sheets tend to this set at the boundary.

## Main result

* `FloerAnalysis.eventually_eq_zero_of_isSheetCurveAt`
-/

open Filter Set Topology

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {N : ℂ → S → ℕ∞} {σ₀ : ℂ}

/-- **Sheets end only where they cannot go on**: if off the set `B` the curve goes on to parameters
over which it has no sheets, its sheets tend to `B`. -/
theorem eventually_eq_zero_of_isSheetCurveAt [CompactSpace S] {Ω' : Set ℂ}
    (hΩ : IsOpen Ω') (h0 : σ₀ ∈ closure Ω') {B U : Set S} (hU : IsOpen U) (hB : B ⊆ U)
    (h : ∀ p ∉ B, IsSheetCurveAt N (σ₀, p) ∧
      ∀ᶠ q in 𝓝 (σ₀, p), q.1 ∈ Ω' → N q.1 q.2 = 0 ∨ N q.1 q.2 = ⊤) :
    ∀ᶠ σ in 𝓝[≠] σ₀, ∀ p ∉ U, N σ p = 0 := by
  have hfr : ∃ᶠ σ in 𝓝[≠] σ₀, σ ∈ Ω' := frequently_nhdsWithin_iff.2 (mem_closure_iff_frequently.1
    (closure_minimal ((dense_compl_singleton σ₀).open_subset_closure_inter hΩ) isClosed_closure h0))
  rw [eventually_nhdsWithin_iff]
  refine (hU.isClosed_compl.isCompact.eventually_forall_of_forall_eventually
    (P := fun σ p => σ ≠ σ₀ → N σ p = 0) fun p hp => ?_).mono fun σ hσ h1 p hp => hσ p hp h1
  obtain ⟨h1, h2⟩ := h p fun hpB => hp (hB hpB)
  rw [nhds_prod_eq, eventually_prod_iff] at h2
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := h2
  obtain ⟨V, hV, hV', -⟩ := h1.exists_forall_eq_zero hQ
    ((hfr.and_eventually (hP.filter_mono nhdsWithin_le_nhds)).mono fun σ hσ q hq =>
      hPQ hσ.2 hq hσ.1)
  filter_upwards [(eventually_nhdsWithin_iff.1 hV').prodMk_nhds hV] with z hz h3
    using hz.1 h3 z.2 hz.2

end FloerAnalysis
