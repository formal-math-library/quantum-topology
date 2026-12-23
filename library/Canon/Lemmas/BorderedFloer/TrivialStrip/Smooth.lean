/-
The trivial strip is smooth up to the boundary of its source.
-/
import Canon.Lemmas.BorderedFloer.TrivialStrip
import Canon.Lemmas.FloerTheory.BorderedNice.Existence.DiscFamily

/-!
# Smoothness of the trivial strip

The strip on the closed disc less two boundary points is a logarithm of the Cayley coordinate, so
it is smooth also at the boundary.

## Main results

* `BorderedFloer.TrivialStrip.contMDiffAt_strip`: smoothness on the disc.
* `BorderedFloer.TrivialStrip.contMDiffAt_strip_family`: smoothness on a family of discs.
-/

open Set Filter
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace BorderedFloer.TrivialStrip

open Canon.Models Canon.Models.CayleyDisc EuclideanHalfSpace FloerTheory.BorderedNice

/-- The logarithm is smooth on the closed upper half-plane, off the origin. -/
theorem contDiffWithinAt_log {z : ℂ} (hz : z ≠ 0) (h : 0 ≤ z.im) :
    ContDiffWithinAt ℝ ∞ Complex.log ({w | 0 ≤ w.im} \ {0}) z := by
  have hs : -Complex.I * z ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    rcases h.lt_or_eq with h | h
    · exact Or.inl (by simpa using h)
    · exact Or.inr fun h' => hz (Complex.ext (by simpa using h') h.symm)
  have hc : ContDiffAt ℝ ∞ (fun w => Complex.log (-Complex.I * w) + π / 2 * Complex.I) z :=
    (((Complex.contDiffAt_log hs).restrict_scalars ℝ).comp z
      (contDiffAt_const.mul contDiffAt_id)).add contDiffAt_const
  have he : ∀ w : ℂ, w ≠ 0 → 0 ≤ w.im →
      Complex.log w = Complex.log (-Complex.I * w) + π / 2 * Complex.I := fun w hw hi => by
    have ha := Complex.arg_nonneg_iff.2 hi
    have hb := Complex.arg_le_pi w
    have hπ := Real.pi_pos
    rw [(Complex.log_mul_eq_add_log_iff (neg_ne_zero.2 Complex.I_ne_zero) hw).2
      (by rw [Complex.arg_neg_I]; constructor <;> linarith), Complex.log_neg_I]
    ring
  exact hc.contDiffWithinAt.congr (fun w hw => he w hw.2 hw.1) (he z hz h)

/-- The strip of unit scale is smooth off the punctures, also at the boundary. -/
theorem contMDiffAt_strip {q : CayleyDisc.Surface} (hq : q ∉ bottom ∪ top) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (strip 1) q := by
  have hc : ContinuousAt (strip 1) q := (continuousOn_strip 1).continuousAt
    (((finite_singleton _).union (finite_singleton _)).isClosed.isOpen_compl.mem_nhds hq)
  refine contMDiffAt_iff.2 ⟨hc, ?_⟩
  obtain ⟨b, hb⟩ : ∃ b, chartAt (EuclideanHalfSpace 2) q = chart b := ⟨_, rfl⟩
  have hsymm : ∀ u ∈ range (𝓡∂ 2), 0 ≤ (planeCoord u).im ∧
      (extChartAt (𝓡∂ 2) q).symm u = (chart b).symm (ofComplex (planeCoord u)) := by
    rintro _ ⟨w, rfl⟩
    have hw : planeCoord ((𝓡∂ 2) w) = toComplex w := planeCoord_apply _
    rw [hw]
    refine ⟨w.2, ?_⟩
    rw [ofComplex_toComplex, ← hb]
    exact congrArg (chartAt (EuclideanHalfSpace 2) q).symm ((𝓡∂ 2).left_inv w)
  set g : EuclideanSpace ℝ (Fin 2) → ℂ := fun u => if b then planeCoord u else -(planeCoord u)⁻¹
    with hg
  have hcoord : ∀ u ∈ range (𝓡∂ 2), coord ((extChartAt (𝓡∂ 2) q).symm u) = g u := fun u hu => by
    rw [(hsymm u hu).2, coord_symm b (hsymm u hu).1]
  set u₀ := extChartAt (𝓡∂ 2) q q with hu₀
  have hu₀r : u₀ ∈ range (𝓡∂ 2) := ⟨_, rfl⟩
  have hg0 : g u₀ ≠ 0 := fun h => hq ((coord_eq_zero_iff q).1 (by
    rw [← h, ← hcoord u₀ hu₀r, hu₀, extChartAt_to_inv]))
  have hp0 : planeCoord u₀ ≠ 0 := fun h => hg0 (by simp [hg, h])
  have hgd : ContDiffAt ℝ ∞ g u₀ := by
    cases b
    · simpa [hg] using (planeCoord.contDiff.contDiffAt.inv hp0).neg
    · simpa [hg] using planeCoord.contDiff.contDiffAt
  have hgm : MapsTo g (range (𝓡∂ 2) ∩ g ⁻¹' {0}ᶜ) ({w | 0 ≤ w.im} \ {0}) := fun u hu =>
    ⟨by rw [← hcoord u hu.1]; exact im_coord_nonneg _, hu.2⟩
  have hF : ContDiffWithinAt ℝ ∞ (fun u => Complex.log (g u) / (π * Complex.I))
      (range (𝓡∂ 2) ∩ g ⁻¹' {0}ᶜ) u₀ :=
    ((contDiffWithinAt_log hg0 (hgm ⟨hu₀r, hg0⟩).1).comp u₀ hgd.contDiffWithinAt hgm).div_const _
  refine ((hF.mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _
    (hgd.continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hg0)))).congr
      (fun u hu => ?_) ?_)
  · simp only [Function.comp_apply, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
    rw [strip_one_eq, hcoord u hu]
  · simp only [Function.comp_apply, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
    rw [strip_one_eq, hcoord u₀ hu₀r]

/-- The trivial strips on a family of discs are smooth off the punctures. -/
theorem contMDiffAt_strip_family {ι : Type} {p : DiscFamily ι} (hp : p.2 ∉ bottom ∪ top) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (fun p : DiscFamily ι => strip 1 p.2) p := by
  obtain ⟨i, q, rfl⟩ := DiscFamily.exists_mk_eq p
  obtain ⟨h1, h2⟩ := contMDiffAt_iff.1 (contMDiffAt_strip hp)
  have e : extChartAt (𝓡∂ 2) (DiscFamily.mk i q) (DiscFamily.mk i q) = extChartAt (𝓡∂ 2) q q := by
    show (𝓡∂ 2) (((chartAt (EuclideanHalfSpace 2) q).lift_openEmbedding
      (DiscFamily.isOpenEmbedding_mk i)) (DiscFamily.mk i q)) = _
    rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
    rfl
  refine contMDiffAt_iff.2 ⟨(DiscFamily.isOpenEmbedding_mk i).continuousAt_iff.1 h1, ?_⟩
  rw [e]
  exact h2

end BorderedFloer.TrivialStrip
