/-
Pull-backs of the flat metric of the complex plane squared, for charts of flat orbifolds.
-/
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Charts of flat orbifolds

A smooth embedding `D` of `ℂ × ℂ` into itself pulls the flat metric back.  If two such embeddings
agree up to an isometry of `ℂ × ℂ`, then the change of coordinates is an isometry of their metrics.

## Main definitions and results

* `ComplementaryLemmas.flatForm`, `ComplementaryLemmas.pullMetric`: the flat metric and its pull-back.
* `ComplementaryLemmas.exists_flat_transition`: the changes of coordinates are isometries.
-/

open Set Topology
open scoped ContDiff

noncomputable section

namespace ComplementaryLemmas

/-- The flat metric of `ℂ × ℂ`. -/
def flatForm : ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℝ :=
  (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ).bilinearComp (.fst ℝ ℂ ℂ) (.fst ℝ ℂ ℂ) +
    (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ).bilinearComp (.snd ℝ ℂ ℂ) (.snd ℝ ℂ ℂ)

theorem flatForm_apply (v w : ℂ × ℂ) : flatForm v w = inner ℝ v.1 w.1 + inner ℝ v.2 w.2 := rfl

/-- The flat metric is positive. -/
theorem flatForm_pos {v : ℂ × ℂ} (hv : v ≠ 0) : 0 < flatForm v v := by
  rw [flatForm_apply]
  rcases eq_or_ne v.1 0 with h | h
  · exact add_pos_of_nonneg_of_pos real_inner_self_nonneg
      (real_inner_self_pos.2 fun h' => hv (Prod.ext h h'))
  · exact add_pos_of_pos_of_nonneg (real_inner_self_pos.2 h) real_inner_self_nonneg

/-- The pull-back of the flat metric by the map `D`. -/
def pullMetric (D : ℂ × ℂ → ℂ × ℂ) (q : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℝ :=
  flatForm.bilinearComp (fderiv ℝ D q) (fderiv ℝ D q)

theorem pullMetric_apply (D : ℂ × ℂ → ℂ × ℂ) (q v w : ℂ × ℂ) :
    pullMetric D q v w = flatForm (fderiv ℝ D q v) (fderiv ℝ D q w) := rfl

variable {D D' E : ℂ × ℂ → ℂ × ℂ}

theorem contDiff_pullMetric (hD : ContDiff ℝ ∞ D) : ContDiff ℝ ∞ (pullMetric D) := by
  refine contDiff_clm_apply_iff.2 fun v => contDiff_clm_apply_iff.2 fun w => ?_
  have h : ∀ u, ContDiff ℝ ∞ fun q => fderiv ℝ D q u := fun u =>
    (hD.fderiv_right (by simp)).clm_apply contDiff_const
  exact ((contDiff_const (c := flatForm)).clm_apply (h v)).clm_apply (h w)

theorem pullMetric_symm (D : ℂ × ℂ → ℂ × ℂ) (q v w : ℂ × ℂ) :
    pullMetric D q v w = pullMetric D q w v := by
  simp only [pullMetric_apply, flatForm_apply, real_inner_comm]

/-- The pull-back by a map with a smooth inverse is positive. -/
theorem pullMetric_pos (hD : ContDiff ℝ ∞ D) {T : Set (ℂ × ℂ)} (hT : IsOpen T)
    (hE : ContDiffOn ℝ ∞ E T) (hDT : ∀ q, D q ∈ T) (hED : ∀ q, E (D q) = q) (q : ℂ × ℂ)
    {v : ℂ × ℂ} (hv : v ≠ 0) : 0 < pullMetric D q v v := by
  have h1 := ((hE.contDiffAt (hT.mem_nhds (hDT q))).differentiableAt (by simp)).hasFDerivAt.comp q
    (hD.differentiable (by simp) q).hasFDerivAt
  have h2 : HasFDerivAt (E ∘ D) (ContinuousLinearMap.id ℝ (ℂ × ℂ)) q :=
    (hasFDerivAt_id q).congr_of_eventuallyEq (.of_forall hED)
  refine flatForm_pos fun h : fderiv ℝ D q v = 0 => hv ?_
  have h3 : fderiv ℝ E (D q) (fderiv ℝ D q v) = v :=
    congrArg (fun A : ℂ × ℂ →L[ℝ] ℂ × ℂ => A v) (h1.unique h2)
  rw [← h3, h, map_zero]

/-- If a map `φ` lifts an isometry to the charts then it is an isometry of the metrics. -/
theorem pullMetric_eq (hD : ContDiff ℝ ∞ D) (hD' : ContDiff ℝ ∞ D') {A : ℂ × ℂ →L[ℝ] ℂ × ℂ}
    {b : ℂ × ℂ} (hA : ∀ v w, flatForm (A v) (A w) = flatForm v w) {r : ℂ × ℂ}
    {φ : ℂ × ℂ → ℂ × ℂ} {φ' : ℂ × ℂ →L[ℝ] ℂ × ℂ} (hφ : HasFDerivAt φ φ' r)
    (h : ∀ᶠ s in 𝓝 r, D' (φ s) = A (D s) + b) (v w : ℂ × ℂ) :
    pullMetric D' (φ r) (φ' v) (φ' w) = pullMetric D r v w := by
  have h1 := (hD'.differentiable (by simp) (φ r)).hasFDerivAt.comp r hφ
  have h2 := (A.hasFDerivAt.comp r (hD.differentiable (by simp) r).hasFDerivAt).add_const b
  have h3 := h1.unique (h2.congr_of_eventuallyEq h)
  have h4 : ∀ u, fderiv ℝ D' (φ r) (φ' u) = A (fderiv ℝ D r u) := fun u =>
    congrArg (fun B : ℂ × ℂ →L[ℝ] ℂ × ℂ => B u) h3
  rw [pullMetric_apply, pullMetric_apply, h4, h4, hA]

/-- The reflection of the second coordinate. -/
def negSnd : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
  (ContinuousLinearMap.fst ℝ ℂ ℂ).prod (-ContinuousLinearMap.snd ℝ ℂ ℂ)

theorem negSnd_apply (v : ℂ × ℂ) : negSnd v = (v.1, -v.2) := rfl

theorem flatForm_negSnd (v w : ℂ × ℂ) : flatForm (negSnd v) (negSnd w) = flatForm v w := by
  simp [flatForm_apply, negSnd_apply]

/-- The metric of a map that the reflection respects does not change under the reflection. -/
theorem pullMetric_negSnd (hD : ContDiff ℝ ∞ D) {b : ℂ × ℂ}
    (h : ∀ q : ℂ × ℂ, D (q.1, -q.2) = negSnd (D q) + b) (q v w : ℂ × ℂ) :
    pullMetric D (q.1, -q.2) (v.1, -v.2) (w.1, -w.2) = pullMetric D q v w :=
  pullMetric_eq hD hD flatForm_negSnd negSnd.hasFDerivAt (.of_forall h) v w

/-- **Changes of coordinates.**  Two points of charts that an isometry of `ℂ × ℂ` takes to each other
have neighbourhoods that a smooth isometry identifies. -/
theorem exists_flat_transition (hD : ContDiff ℝ ∞ D) (hD' : ContDiff ℝ ∞ D') {T : Set (ℂ × ℂ)}
    (hT : IsOpen T) (hE : ContDiffOn ℝ ∞ E T) (hDT : ∀ q, D' q ∈ T) (hED : ∀ q, E (D' q) = q)
    (hDE : ∀ p ∈ T, D' (E p) = p) {A : ℂ × ℂ →L[ℝ] ℂ × ℂ} {b q q' : ℂ × ℂ}
    (hA : ∀ v w, flatForm (A v) (A w) = flatForm v w) (hq : A (D q) + b = D' q') :
    ∃ U ∈ 𝓝 q, ∃ φ : ℂ × ℂ → ℂ × ℂ, ∃ φ' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ,
      φ q = q' ∧ ContDiffOn ℝ ∞ φ U ∧ ∀ r ∈ U, D' (φ r) = A (D r) + b ∧
        HasFDerivAt φ (φ' r) r ∧
          ∀ v w, pullMetric D' (φ r) (φ' r v) (φ' r w) = pullMetric D r v w := by
  have hs : ContDiff ℝ ∞ fun r => A (D r) + b := (A.contDiff.comp hD).add contDiff_const
  set U : Set (ℂ × ℂ) := (fun r => A (D r) + b) ⁻¹' T
  set φ : ℂ × ℂ → ℂ × ℂ := fun r => E (A (D r) + b)
  have hU : IsOpen U := hT.preimage hs.continuous
  have hφ : ContDiffOn ℝ ∞ φ U := hE.comp hs.contDiffOn fun r hr => hr
  have hlift : ∀ r ∈ U, D' (φ r) = A (D r) + b := fun r hr => hDE _ hr
  refine ⟨U, hU.mem_nhds (show A (D q) + b ∈ T from hq ▸ hDT q'), φ, fderiv ℝ φ, ?_, hφ,
    fun r hr => ?_⟩
  · show E (A (D q) + b) = q'
    rw [hq, hED]
  · have hd := ((hφ.contDiffAt (hU.mem_nhds hr)).differentiableAt (by simp)).hasFDerivAt
    exact ⟨hlift r hr, hd,
      pullMetric_eq hD hD' hA hd (Filter.eventually_of_mem (hU.mem_nhds hr) hlift)⟩

end ComplementaryLemmas
