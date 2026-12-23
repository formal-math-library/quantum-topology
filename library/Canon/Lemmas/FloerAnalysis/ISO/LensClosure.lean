/-
The closure of a lens in a band is a closed disc.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandLens
import Canon.Lemmas.Manifold3.DiscNhds

/-!
# The closure of a lens

The model of a lens is bounded, convex and open, and on its closure a band is injective, so the
closure of each of the two lenses of a band is a closed disc.

## Main results

* `FloerAnalysis.Isotopy.IsBand.nonempty_homeomorph_closure_lenses`: the closed discs.
-/

open Set Metric Function
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Isotopy

/-- The closure of the model lies in a closed rectangle narrower than a turn. -/
theorem closure_lensModel_subset :
    closure lensModel ⊆ Icc 0 π ×ˢ Icc (0 : ℝ) (1 / 4) :=
  closure_minimal (fun p hp => ⟨Ioo_subset_Icc_self hp.1, hp.2.1.le, hp.2.2.le.trans (by
    rw [lensHeight]
    linarith [Real.sin_le_one p.1])⟩) (isClosed_Icc.prod isClosed_Icc)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {G : ℝ × ℝ → S}

/-- The closure of the model is compact. -/
theorem isCompact_closure_lensModel : IsCompact (closure lensModel) :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_closure closure_lensModel_subset

/-- The closure of the lens of a band is the image of the closure of the model. -/
theorem IsBand.closure_lens [T2Space S] (hG : IsBand G) :
    closure (bandLens G) = G '' closure lensModel :=
  Subset.antisymm (closure_minimal (image_mono subset_closure)
    (isCompact_closure_lensModel.image hG.contMDiff.continuous).isClosed)
    (image_closure_subset_closure_image hG.contMDiff.continuous)

/-- The closure of the lens of a band is a closed disc. -/
theorem IsBand.nonempty_homeomorph_closure_lens [T2Space S] (hG : IsBand G) :
    Nonempty (closure (bandLens G) ≃ₜ closedBall (0 : ℂ) 1) := by
  have hK : IsCompact (closure lensModel) := isCompact_closure_lensModel
  have heq := hG.closure_lens
  have hinj : InjOn G (closure lensModel) := hG.injOn (fun p hp => by
      obtain ⟨-, h1, h2⟩ := closure_lensModel_subset hp
      rw [abs_lt]
      constructor <;> linarith) fun p hp q hq => by
    obtain ⟨⟨h1, h2⟩, -⟩ := closure_lensModel_subset hp
    obtain ⟨⟨h3, h4⟩, -⟩ := closure_lensModel_subset hq
    rw [abs_lt]
    constructor <;> linarith [Real.pi_pos]
  have : CompactSpace (closure lensModel) := isCompact_iff_compactSpace.1 hK
  let f : closure lensModel → closure (bandLens G) := fun p => ⟨G p, heq ▸ mem_image_of_mem G p.2⟩
  have hf : Bijective f :=
    ⟨fun p q h => Subtype.ext (hinj p.2 q.2 (congrArg Subtype.val h)), fun y => by
      obtain ⟨p, hp, he⟩ := heq.subset y.2
      exact ⟨⟨p, hp⟩, Subtype.ext he⟩⟩
  have hc : Continuous f := (hG.contMDiff.continuous.comp continuous_subtype_val).subtype_mk _
  set e := Complex.equivRealProdCLM.toHomeomorph
  have hmem : (π / 2, 1 / 8) ∈ lensModel :=
    ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, by norm_num,
      by norm_num [lensHeight]⟩
  obtain ⟨h⟩ := Manifold3.nonempty_homeomorph_closedBall_of_convex (s := e ⁻¹' closure lensModel)
    (convex_lensModel.closure.linear_preimage Complex.equivRealProdCLM.toLinearMap)
    (isClosed_closure.preimage e.continuous) (e.isCompact_preimage.2 hK).isBounded
    ⟨e.symm (π / 2, 1 / 8), interior_mono (preimage_mono subset_closure) (by
      rw [(isOpen_lensModel.preimage e.continuous).interior_eq]
      simpa using hmem)⟩
  exact ⟨((hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)).symm.trans
    (e.sets rfl).symm).trans h⟩

/-- **The closures of both lenses are closed discs.** -/
theorem IsBand.nonempty_homeomorph_closure_lenses [T2Space S] (hG : IsBand G) (s : Bool) :
    Nonempty (closure (bandLenses G s) ≃ₜ closedBall (0 : ℂ) 1) := by
  cases s
  exacts [hG.flipBand.nonempty_homeomorph_closure_lens, hG.nonempty_homeomorph_closure_lens]

end FloerAnalysis.Isotopy
