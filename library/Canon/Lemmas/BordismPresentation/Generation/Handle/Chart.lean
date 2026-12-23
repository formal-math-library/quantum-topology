/-
The slab of a Morse chart in a slab with one critical point.
-/
import Canon.Lemmas.BordismPresentation.Generation.Handle.Reach
import Canon.Lemmas.BordismPresentation.Generation.Handle.StdFlow
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Morse charts and the flow lines near the critical point

A Morse chart of a slab at its critical point `p` has values in a product `U × V`; in it the
function is `f p + ‖y‖² - ‖x‖²` and the field is the standard field, so the dimension of `U` is
the index of `p`.  A flow line which starts in the part `|‖y‖² - ‖x‖²| ≤ η`, `‖x‖ ‖y‖ < ζ` of
the chart is, as long as the function stays within `η` of the critical value, the explicit curve
`BordismPresentation.Handle.stdCurve`.

## Main definitions

* `BordismPresentation.Handle.IsMorseChart I f X p χ ρ`: a Morse chart of radius squared `ρ`.
* `BordismPresentation.Handle.slab η ζ`: the part of `U × V` above.

## Main results

* `BordismPresentation.Handle.IsMorseChart.flowLine_forward`,
  `BordismPresentation.Handle.IsMorseChart.flowLine_backward`: flow lines in the slab.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace BordismPresentation.Handle

section Model

variable {U V : Type*} [NormedAddCommGroup U] [NormedAddCommGroup V]

/-- The part `|‖y‖² - ‖x‖²| ≤ η`, `‖x‖ ‖y‖ < ζ` of a product. -/
def slab (η ζ : ℝ) : Set (U × V) :=
  {z | |quad z| ≤ η ∧ ‖z.1‖ * ‖z.2‖ < ζ}

/-- The slab lies in the region `‖x‖² + ‖y‖² < ρ` as soon as `η + 2 ζ ≤ ρ`. -/
theorem sqNorm_lt_of_mem_slab {η ζ ρ : ℝ} (hρ : η + 2 * ζ ≤ ρ) {z : U × V} (hz : z ∈ slab η ζ) :
    sqNorm z < ρ := by
  linarith [sqNorm_le z, hz.1, hz.2]

end Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {J : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HF G]

/-- A Morse chart of the function `f` and the field `X` at the point `p`: a chart `χ` with
`χ p = 0`, with the image `‖x‖² + ‖y‖² < ρ`, in which `f` is `f p + ‖y‖² - ‖x‖²` and `X` is the
standard field off the origin. -/
structure IsMorseChart (f : W → ℝ) (X : (x : W) → TangentSpace I x) (p : W)
    (χ : OpenPartialHomeomorph W (U × V)) (ρ : ℝ) : Prop where
  /-- The critical point lies in the domain. -/
  mem_source : p ∈ χ.source
  /-- The critical point is sent to the origin. -/
  apply_eq : χ p = 0
  /-- The radius is positive. -/
  pos : 0 < ρ
  /-- The image of the chart. -/
  target_eq : χ.target = {z | sqNorm z < ρ}
  /-- The chart is smooth. -/
  contMDiffOn : ContMDiffOn I 𝓘(ℝ, U × V) ∞ χ χ.source
  /-- The inverse of the chart is smooth. -/
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, U × V) I ∞ χ.symm χ.target
  /-- The function in the chart. -/
  apply_symm : ∀ z ∈ χ.target, f (χ.symm z) = f p + quad z
  /-- The field in the chart. -/
  field_eq : ∀ z ∈ χ.target, z ≠ 0 → X (χ.symm z) =
    mfderiv 𝓘(ℝ, U × V) I χ.symm z (stdField z : TangentSpace 𝓘(ℝ, U × V) z)

variable {I} {f : W → ℝ} {X : (x : W) → TangentSpace I x} {p : W}
  {χ : OpenPartialHomeomorph W (U × V)} {ρ : ℝ} {a b η ζ : ℝ}
  {e₀ : EuclideanHalfSpace 1 × F → W} {e₁ : EuclideanHalfSpace 1 × G → W}

namespace IsMorseChart

/-- The origin is in the image of a Morse chart. -/
theorem zero_mem_target (hχ : IsMorseChart I f X p χ ρ) : (0 : U × V) ∈ χ.target :=
  hχ.apply_eq ▸ χ.map_source hχ.mem_source

/-- The origin of a Morse chart is the critical point. -/
theorem symm_zero (hχ : IsMorseChart I f X p χ ρ) : χ.symm 0 = p := by
  rw [← hχ.apply_eq, χ.left_inv hχ.mem_source]

/-- A point of the image other than the origin is not the critical point. -/
theorem symm_ne (hχ : IsMorseChart I f X p χ ρ) {z : U × V} (hz : z ∈ χ.target) (h0 : z ≠ 0) :
    χ.symm z ≠ p := fun e => h0 (by rw [← χ.right_inv hz, e, hχ.apply_eq])

/-- The slab lies in the image of the chart. -/
theorem slab_subset_target (hχ : IsMorseChart I f X p χ ρ) (hρ : η + 2 * ζ ≤ ρ) :
    slab η ζ ⊆ χ.target := fun _ hz => by
  rw [hχ.target_eq]
  exact sqNorm_lt_of_mem_slab hρ hz

/-- An explicit curve which stays in the image of the chart gives a flow line. -/
theorem flowLine_stdCurve (hχ : IsMorseChart I f X p χ ρ) {z : U × V} {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    (hlive : ∀ s ∈ Icc s₁ s₂, IsLive z s) (htar : ∀ s ∈ Icc s₁ s₂, stdCurve z s ∈ χ.target) :
    FlowLine I X p (s₂ - s₁) (χ.symm (stdCurve z s₁)) (χ.symm (stdCurve z s₂)) := by
  refine ⟨sub_nonneg.2 hs, fun s => χ.symm (stdCurve z (s + s₁)), by simp, by simp,
    fun t ht => ?_, fun t ht => hχ.symm_ne (htar _ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (stdCurve_ne_zero (hlive _ ⟨by linarith [ht.1], by linarith [ht.2]⟩))⟩
  have hts : t + s₁ ∈ Icc s₁ s₂ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hd : HasDerivAt (fun s => stdCurve z (s + s₁)) (stdField (stdCurve z (t + s₁))) t :=
    (hasDerivAt_stdCurve (hlive _ hts)).comp_add_const _ _
  have hsymm : HasMFDerivAt 𝓘(ℝ, U × V) I χ.symm (stdCurve z (t + s₁))
      (mfderiv 𝓘(ℝ, U × V) I χ.symm (stdCurve z (t + s₁))) :=
    (((hχ.contMDiffOn_symm _ (htar _ hts)).contMDiffAt
      (χ.open_target.mem_nhds (htar _ hts))).mdifferentiableAt (by simp)).hasMFDerivAt
  have h := hsymm.comp t hd.hasFDerivAt.hasMFDerivAt
  refine h.hasMFDerivWithinAt.congr_mfderiv (ContinuousLinearMap.ext fun (c : ℝ) => ?_)
  show mfderiv 𝓘(ℝ, U × V) I χ.symm (stdCurve z (t + s₁))
      (c • stdField (stdCurve z (t + s₁))) = c • X (χ.symm (stdCurve z (t + s₁)))
  rw [hχ.field_eq _ (htar _ hts) (stdCurve_ne_zero (hlive _ hts))]
  exact map_smul _ c _

/-- A live curve from the slab whose value stays within `η` stays in the slab. -/
theorem stdCurve_mem_slab {z : U × V} (hz : z ∈ slab η ζ) {s : ℝ} (hl : IsLive z s)
    (hs : |quad z + s| ≤ η) : stdCurve z s ∈ slab η ζ :=
  ⟨by rwa [quad_stdCurve hl], by rw [norm_mul_norm_stdCurve hl]; exact hz.2⟩

end IsMorseChart

variable [IsManifold I ∞ W] [T2Space W]

/-- A flow line which starts at a point of the slab follows the explicit curve as long as the
function stays at most `η` above the critical value; in particular the curve is live so long. -/
theorem IsMorseChart.flowLine_forward (h : IsSlab I J f X p a b e₀ e₁)
    (hχ : IsMorseChart I f X p χ ρ) (hρ : η + 2 * ζ ≤ ρ) {z : U × V} (hz : z ∈ slab η ζ)
    (hz0 : z ≠ 0) {τ : ℝ} {x : W} (hf : FlowLine I X p τ (χ.symm z) x) (hτ : quad z + τ ≤ η) :
    IsLive z τ ∧ stdCurve z τ ∈ slab η ζ ∧ x = χ.symm (stdCurve z τ) := by
  have hq := abs_le.1 hz.1
  have h0 := isLive_zero hz0
  have follow : ∀ r ∈ Icc 0 τ, IsLive z r →
      FlowLine I X p r (χ.symm z) (χ.symm (stdCurve z r)) := by
    intro r hr hl
    have hmem : ∀ s ∈ Icc 0 r, stdCurve z s ∈ slab η ζ := fun s hs =>
      IsMorseChart.stdCurve_mem_slab hz (h0.mem_Icc hl hs)
        (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2, hr.2]⟩)
    have := hχ.flowLine_stdCurve hr.1 (fun s hs => h0.mem_Icc hl hs)
      fun s hs => hχ.slab_subset_target hρ (hmem s hs)
    rwa [stdCurve_zero, sub_zero] at this
  have hlive : IsLive z τ := by
    refine ⟨fun h1 => (h0.1 h1).trans_le (by linarith [hf.nonneg]), fun h2 => ?_⟩
    by_contra hcon
    -- the curve would run into the critical point
    set s₀ := -quad z with hs₀
    have hs₀τ : s₀ ≤ τ := by linarith [not_lt.1 hcon]
    have hs₀pos : 0 < s₀ := by linarith [h0.2 h2]
    have hz1 : z.1 ≠ 0 := fun h1 => hz0 (Prod.ext h1 h2)
    obtain ⟨hτ0, γ, hγ0, hγτ, hγ, hc⟩ := hf
    have hlive' : ∀ r ∈ Ico 0 s₀, IsLive z r := fun r hr =>
      ⟨fun h1 => absurd h1 hz1, fun _ => by linarith [hr.2]⟩
    have heq : ∀ r ∈ Ico 0 s₀, γ r = χ.symm (stdCurve z r) := fun r hr => by
      have hrτ : r ∈ Icc 0 τ := ⟨hr.1, by linarith [hr.2]⟩
      refine h.unique_right ⟨hr.1, γ, hγ0, rfl, hγ.mono (Icc_subset_Icc_right hrτ.2),
        fun s hs => hc s ⟨hs.1, hs.2.trans hrτ.2⟩⟩ (follow r hrτ (hlive' r hr))
    have hend : stdCurve z s₀ = 0 := by
      simp [stdCurve, stdRoot, h2, hs₀]
    have hnhds : (𝓝[Ico 0 s₀] s₀).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ico hs₀pos.ne]; exact ⟨hs₀pos.le, le_rfl⟩)
    have t1 : Filter.Tendsto γ (𝓝[Ico 0 s₀] s₀) (𝓝 (γ s₀)) :=
      ((hγ.continuousWithinAt ⟨hs₀pos.le, hs₀τ⟩).mono fun r hr => ⟨hr.1, by linarith [hr.2]⟩)
    have t2 : Filter.Tendsto γ (𝓝[Ico 0 s₀] s₀) (𝓝 p) := by
      have hcont : ContinuousAt (fun r => χ.symm (stdCurve z r)) s₀ := by
        refine ContinuousAt.comp ?_ (continuous_stdCurve z).continuousAt
        rw [hend]
        exact χ.continuousAt_symm hχ.zero_mem_target
      have := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ico 0 s₀))
      rw [hend, hχ.symm_zero] at this
      exact this.congr' (eventually_nhdsWithin_of_forall fun r hr => (heq r hr).symm)
    exact hc s₀ ⟨hs₀pos.le, hs₀τ⟩ (tendsto_nhds_unique t1 t2)
  exact ⟨hlive, IsMorseChart.stdCurve_mem_slab hz hlive
    (abs_le.2 ⟨by linarith [hf.nonneg], hτ⟩),
    h.unique_right hf (follow τ ⟨hf.nonneg, le_rfl⟩ hlive)⟩

/-- A flow line which ends at a point of the slab has followed the explicit curve as long as the
function was at least `η` below the critical value or higher; in particular the curve is live so
long. -/
theorem IsMorseChart.flowLine_backward (h : IsSlab I J f X p a b e₀ e₁)
    (hχ : IsMorseChart I f X p χ ρ) (hρ : η + 2 * ζ ≤ ρ) {z : U × V} (hz : z ∈ slab η ζ)
    (hz0 : z ≠ 0) {τ : ℝ} {x : W} (hf : FlowLine I X p τ x (χ.symm z)) (hτ : -η ≤ quad z - τ) :
    IsLive z (-τ) ∧ stdCurve z (-τ) ∈ slab η ζ ∧ x = χ.symm (stdCurve z (-τ)) := by
  have hq := abs_le.1 hz.1
  have h0 := isLive_zero hz0
  have follow : ∀ r ∈ Icc 0 τ, IsLive z (-r) →
      FlowLine I X p r (χ.symm (stdCurve z (-r))) (χ.symm z) := by
    intro r hr hl
    have hmem : ∀ s ∈ Icc (-r) 0, stdCurve z s ∈ slab η ζ := fun s hs =>
      IsMorseChart.stdCurve_mem_slab hz (hl.mem_Icc h0 hs)
        (abs_le.2 ⟨by linarith [hs.1, hr.2], by linarith [hs.2]⟩)
    have := hχ.flowLine_stdCurve (neg_nonpos.2 hr.1) (fun s hs => hl.mem_Icc h0 hs)
      fun s hs => hχ.slab_subset_target hρ (hmem s hs)
    rwa [stdCurve_zero, zero_sub, neg_neg] at this
  have hlive : IsLive z (-τ) := by
    refine ⟨fun h1 => ?_, fun h2 => lt_of_le_of_lt (by linarith [hf.nonneg]) (h0.2 h2)⟩
    by_contra hcon
    -- the curve would have come out of the critical point
    set s₀ := quad z with hs₀
    have hs₀τ : s₀ ≤ τ := by linarith [not_lt.1 hcon]
    have hs₀pos : 0 < s₀ := by linarith [h0.1 h1]
    have hz2 : z.2 ≠ 0 := fun h2 => hz0 (Prod.ext h1 h2)
    obtain ⟨hτ0, γ, hγ0, hγτ, hγ, hc⟩ := hf
    have hlive' : ∀ r ∈ Ico 0 s₀, IsLive z (-r) := fun r hr =>
      ⟨fun _ => by linarith [hr.2], fun h2 => absurd h2 hz2⟩
    have heq : ∀ r ∈ Ico 0 s₀, γ (τ - r) = χ.symm (stdCurve z (-r)) := fun r hr => by
      have hrτ : r ∈ Icc 0 τ := ⟨hr.1, by linarith [hr.2]⟩
      have hline : FlowLine I X p r (γ (τ - r)) (χ.symm z) := by
        refine ⟨hr.1, γ ∘ (· + (τ - r)), by simp, by simp [hγτ], ?_, fun s hs => ?_⟩
        · refine (hγ.comp_add (τ - r)).mono fun t ht => ?_
          simp only [mem_ofPred_eq, mem_Icc]
          constructor <;> linarith [ht.1, ht.2, hrτ.2]
        · exact hc _ ⟨by linarith [hs.1, hrτ.2], by linarith [hs.2]⟩
      exact h.unique_left hline (follow r hrτ (hlive' r hr))
    have hend : stdCurve z (-s₀) = 0 := by
      simp [stdCurve, stdRoot, h1, hs₀]
    have hnhds : (𝓝[Ico 0 s₀] s₀).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ico hs₀pos.ne]; exact ⟨hs₀pos.le, le_rfl⟩)
    have t1 : Filter.Tendsto (fun r => γ (τ - r)) (𝓝[Ico 0 s₀] s₀) (𝓝 (γ (τ - s₀))) := by
      refine (hγ.continuousWithinAt ⟨by linarith, by linarith⟩).comp
        (t := Icc 0 τ) ((continuous_const.sub continuous_id).continuousWithinAt) ?_
      intro r hr
      exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have t2 : Filter.Tendsto (fun r => γ (τ - r)) (𝓝[Ico 0 s₀] s₀) (𝓝 p) := by
      have hcont : ContinuousAt (fun r => χ.symm (stdCurve z (-r))) s₀ := by
        refine ContinuousAt.comp ?_ ((continuous_stdCurve z).comp continuous_neg).continuousAt
        show ContinuousAt χ.symm (stdCurve z (-s₀))
        rw [hend]
        exact χ.continuousAt_symm hχ.zero_mem_target
      have := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ico 0 s₀))
      rw [hend, hχ.symm_zero] at this
      exact this.congr' (eventually_nhdsWithin_of_forall fun r hr => (heq r hr).symm)
    exact hc (τ - s₀) ⟨by linarith, by linarith⟩ (tendsto_nhds_unique t1 t2)
  exact ⟨hlive, IsMorseChart.stdCurve_mem_slab hz hlive
    (abs_le.2 ⟨by linarith, by linarith [hf.nonneg]⟩),
    h.unique_left hf (follow τ ⟨hf.nonneg, le_rfl⟩ hlive)⟩

end BordismPresentation.Handle
