/-
The sheets of a simple curve over a half disc at a point of the line over the α-curves.
-/
import Canon.Lemmas.BorderedFloer.EastInfinity
import Canon.Lemmas.BorderedFloer.Strips.Compactness.Tautological
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveDeriv
import Canon.Lemmas.RiemannSurface.UnbranchedSheets

/-!
# Sheets at the line `1 + iℝ`

In the coordinate `ζ` of the strip at `1 + i t` with `1 + i t + i ζ` the point, the strip is the
upper half-plane and heights increase along the axis.  Over a half disc on which every fibre of a
simple curve has `g` points the curve consists of `g` continuous sections, each of them a
neighbourhood of its points and holomorphic inside; where it goes to the chart at the puncture
and the structure is split, so is the surface projection in that chart.

## Main results

* `BorderedFloer.Strips.East.eastPoint`: the coordinate.
* `BorderedFloer.Strips.East.exists_sheets`: the sheets.
* `BorderedFloer.Strips.East.IsSheet.image_mem_nhds`: they are open.
* `BorderedFloer.Strips.East.IsSheet.differentiableAt_endChart`: the surface projection on a sheet.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer DiscBranchedCover EuclideanHalfSpace

noncomputable section

namespace BorderedFloer.Strips.East

/-- The point of the strip with the coordinate `ζ` at `1 + i t`. -/
def eastPoint (t : ℝ) (ζ : ℂ) : ℂ :=
  1 + t * Complex.I + Complex.I * ζ

@[simp] theorem eastPoint_re (t : ℝ) (ζ : ℂ) : (eastPoint t ζ).re = 1 - ζ.im := by
  simp [eastPoint, sub_eq_add_neg]

@[simp] theorem eastPoint_im (t : ℝ) (ζ : ℂ) : (eastPoint t ζ).im = t + ζ.re := by
  simp [eastPoint]

/-- The coordinate is injective. -/
theorem eastPoint_injective (t : ℝ) : Function.Injective (eastPoint t) := fun _ _ h =>
  mul_left_cancel₀ Complex.I_ne_zero (add_left_cancel h)

theorem continuous_eastPoint (t : ℝ) : Continuous (eastPoint t) := by
  unfold eastPoint
  fun_prop

/-- A small half disc lies in the closed strip. -/
theorem eastPoint_mem_strip (t : ℝ) {ζ : ℂ} (hn : ‖ζ‖ ≤ 1) (hi : 0 ≤ ζ.im) :
    (eastPoint t ζ).re ∈ Icc (0 : ℝ) 1 := by
  rw [eastPoint_re]
  exact ⟨by linarith [(le_abs_self ζ.im).trans (Complex.abs_im_le_norm ζ)], by linarith⟩

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ}

/-- A section of the projection over a half disc at `1 + i t`, with the other points over it at
a distance. -/
structure IsSheet (Pm Pp : Set X) (v : X → ℂ) (t R : ℝ) (σ : ℂ → X) : Prop where
  /-- The section is continuous. -/
  continuousOn : ContinuousOn σ (ball (0 : ℂ) R ∩ {ζ | 0 ≤ ζ.im})
  /-- It is a section. -/
  lifts : ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, σ ζ ∉ Pm ∪ Pp ∧ v (σ ζ) = eastPoint t ζ
  /-- The curve has no other points nearby over the half disc. -/
  isolated : ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, ∀ᶠ q in 𝓝 (σ ζ),
    ∀ ζ' ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, v q = eastPoint t ζ' → σ ζ' = q

/-- **The sheets.** -/
theorem exists_sheets (h : IsCurveData H J x y ρs Pm Pp E u v) {t R : ℝ} (hR0 : 0 < R)
    (hR : R ≤ 1) (hfull : ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im},
      {q | q ∉ Pm ∪ Pp ∧ v q = eastPoint t ζ}.ncard = H.genus) :
    ∃ S : Fin H.genus → ℂ → X, (∀ i, IsSheet Pm Pp v t R (S i)) ∧
      (∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, Function.Injective fun i => S i ζ) ∧
      ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, ∀ q, q ∉ Pm ∪ Pp → v q = eastPoint t ζ →
        ∃ i, S i ζ = q := by
  classical
  have := h.source.1
  have := h.source.2
  obtain ⟨hf, hnc, hcount, hcirc⟩ := h.exists_fibre_count
  obtain ⟨d, hd⟩ := hf.exists_degree hnc
  have hdg : d = H.genus := by
    rw [← (hd 1 (by simp)).2 fun q hq => hcirc q (by rw [hq, norm_one]),
      hcount 1 (by simp) fun q hq => hcirc q (by rw [hq, norm_one])]
  subst hdg
  set D : Set ℂ := ball (0 : ℂ) R ∩ {ζ | 0 ≤ ζ.im} with hD
  have hre : ∀ ζ ∈ D, (eastPoint t ζ).re ∈ Icc (0 : ℝ) 1 := fun ζ hζ =>
    eastPoint_mem_strip t ((mem_ball_zero_iff.1 hζ.1).le.trans hR) hζ.2
  have hgc : ContinuousOn (StripCover.toDisc ∘ eastPoint t) D := fun ζ hζ => by
    have : ContinuousAt StripCover.toDisc (eastPoint t ζ) := by
      refine ContinuousAt.div ?_ ?_ (StripCover.exp_add_I_ne_zero (hre ζ hζ)) <;> fun_prop
    exact (this.comp (continuous_eastPoint t).continuousAt).continuousWithinAt
  obtain ⟨S, hSc, hSv, hSi, hSall⟩ := hf.exists_sections hnc (fun w hw => (hd w hw).1)
    ((convex_ball _ _).inter (convex_halfSpace_im_ge 0))
    ⟨0, mem_ball_self hR0, show (0 : ℝ) ≤ (0 : ℂ).im by simp⟩ hgc
    (fun ζ hζ => StripCover.norm_toDisc_le (hre ζ hζ)) fun ζ hζ => by
      rw [Function.comp_apply, h.isStripMap.completion_fibre (hre ζ hζ)]
      exact hfull ζ hζ
  have hlift : ∀ i, ∀ ζ ∈ D, S i ζ ∉ Pm ∪ Pp ∧ v (S i ζ) = eastPoint t ζ := fun i ζ hζ =>
    (h.isStripMap.completion_fibre (hre ζ hζ)).subset (hSv i ζ hζ)
  have hall : ∀ ζ ∈ D, ∀ q, q ∉ Pm ∪ Pp → v q = eastPoint t ζ → ∃ i, S i ζ = q :=
    fun ζ hζ q hq hv => hSall ζ hζ q ((h.isStripMap.completion_fibre (hre ζ hζ)).symm.subset
      ⟨hq, hv⟩)
  refine ⟨S, fun i => ⟨hSc i, hlift i, fun ζ hζ => ?_⟩, hSi, hall⟩
  obtain ⟨O, hO, hdisj⟩ := (finite_range fun j => S j ζ).t2_separation
  have hev : ∀ᶠ ζ' in 𝓝[D] ζ, ∀ j, S j ζ' ∈ O (S j ζ) := eventually_all.2 fun j =>
    (hSc j ζ hζ).eventually_mem ((hO _).2.mem_nhds (hO _).1)
  obtain ⟨N, hN, hNsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hev
  obtain ⟨hPq, hvq⟩ := hlift i ζ hζ
  have hPo : IsOpen (Pm ∪ Pp)ᶜ := (h.punctures.1.subset subset_union_left).isClosed.isOpen_compl
  have hvc : ContinuousAt v (S i ζ) := h.continuous.2.continuousAt (hPo.mem_nhds hPq)
  have hcoord : ∀ᶠ q in 𝓝 (S i ζ), -Complex.I * (v q - 1 - t * Complex.I) ∈ N := by
    have hc : ContinuousAt (fun q => -Complex.I * (v q - 1 - t * Complex.I)) (S i ζ) := by
      fun_prop
    refine hc.eventually_mem ?_
    rwa [hvq, eastPoint, show -Complex.I * (1 + t * Complex.I + Complex.I * ζ - 1 - t * Complex.I) =
      -(Complex.I * Complex.I) * ζ by ring, Complex.I_mul_I, neg_neg, one_mul]
  filter_upwards [hcoord, hPo.mem_nhds hPq, (hO _).2.mem_nhds (hO (S i ζ)).1]
    with q hqN hqP hqO ζ' hζ' hv
  obtain ⟨j, hj⟩ := hall ζ' hζ' q hqP hv
  have hζN : ζ' ∈ N := by
    rw [hv, eastPoint, show -Complex.I * (1 + t * Complex.I + Complex.I * ζ' - 1 - t * Complex.I) =
      -(Complex.I * Complex.I) * ζ' by ring, Complex.I_mul_I, neg_neg, one_mul] at hqN
    exact hqN
  have hjO : q ∈ O (S j ζ) := hj ▸ (show ∀ j, S j ζ' ∈ O (S j ζ) from hNsub ⟨hζN, hζ'⟩) j
  have : j = i := hSi ζ hζ <| by
    by_contra hne
    exact disjoint_left.1 (hdisj (mem_range_self j) (mem_range_self i) hne) hjO hqO
  exact this ▸ hj

/-- **The surface projection along a lift is holomorphic** in the chart at the puncture: where a
continuous lift to the source of a nonconstant holomorphic map is injective near a point of the
inside that goes to that chart, where the structure is split. -/
theorem differentiableAt_endChart_lift (h : IsCurveData H J x y ρs Pm Pp E u v) {t : ℝ}
    {V : Set H.Surface}
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ V, ∀ w : ℂ, (J s a w : ℂ) = Complex.I * w) {τ : ℂ → X}
    {φ : ℂ → ℂ} {z : ℂ} (hτ : ∀ᶠ w in 𝓝 z, ContinuousAt τ w)
    (hφ : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ φ w) (hφc : ¬ ∀ᶠ w in 𝓝 z, φ w = φ z)
    (hinj : ∀ᶠ w in 𝓝[≠] z, τ w ≠ τ z) (hP : τ z ∉ Pm ∪ Pp)
    (hb : τ z ∉ (𝓡∂ 2).boundary X) (hlift : ∀ᶠ w in 𝓝 z, v (τ w) = eastPoint t (φ w))
    (hV : u (τ z) ∈ V) (hsrc : u (τ z) ∈ H.endChart.source) :
    DifferentiableAt ℂ (fun w => H.endChart (u (τ w))) z := by
  have := h.source.1
  have := h.source.2
  set e := chartAt (EuclideanHalfSpace 2) (τ z)
  have he : e ∈ atlas (EuclideanHalfSpace 2) X := chart_mem_atlas _ _
  have hqs : τ z ∈ e.source := mem_chart_source _ _
  set z₀ := coord e (τ z) with hz₀
  have hz₀pos : 0 < z₀.im := (coord_im_nonneg e _).lt_of_ne fun h0 =>
    hb ((coord_im_eq_zero_iff he hqs).1 h0.symm)
  have hq₀ : param e z₀ = τ z := param_coord e hqs
  set s := {a : ℂ | 0 < a.im ∧ ofComplex a ∈ e.target}
  have hso : IsOpen s := (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_preimage_target e)
  have hz₀s : z₀ ∈ s := ⟨hz₀pos, (coord_mem_half e hqs).2⟩
  obtain ⟨hsm, hWd, hCR⟩ := h.holomorphic e he
  set F : ℂ → ℂ := fun a => -Complex.I * (v (param e a) - 1 - t * Complex.I)
  have hFd : DifferentiableOn ℂ F s := ((hWd.sub_const _).sub_const _).const_mul _
  -- the coordinate of the lift
  set c : ℂ → ℂ := fun w => coord e (τ w)
  have hev : ∀ᶠ w in 𝓝 z, τ w ∈ e.source ∧ c w ∈ s ∧ ContinuousAt c w ∧ F (c w) = φ w := by
    have hc : ∀ w, ContinuousAt τ w → τ w ∈ e.source → ContinuousAt c w := fun w hw hws =>
      ((continuousOn_coord e).continuousAt (e.open_source.mem_nhds hws)).comp hw
    have h1 : ∀ᶠ w in 𝓝 z, τ w ∈ e.source :=
      hτ.self_of_nhds.eventually_mem (e.open_source.mem_nhds hqs)
    filter_upwards [h1, (hc z hτ.self_of_nhds hqs).eventually_mem (hso.mem_nhds hz₀s), hτ, hlift]
      with w hws hcs hwc hwl
    refine ⟨hws, hcs, hc w hwc hws, ?_⟩
    simp only [F, c, param_coord e hws, hwl, eastPoint]
    linear_combination (-(φ w)) * Complex.I_mul_I
  obtain ⟨-, hcz, hcc, -⟩ := hev.self_of_nhds
  have hne : ∀ᶠ a in 𝓝[≠] z₀, deriv F a ≠ 0 := by
    refine (((hFd.deriv hso).analyticAt
      (hso.mem_nhds hz₀s)).eventually_eq_zero_or_eventually_ne_zero
      ).resolve_left fun h0 => hφc ?_
    obtain ⟨δ, hδ, hδ0⟩ := Metric.eventually_nhds_iff.1 (h0.and (hso.eventually_mem hz₀s))
    have hconst : ∀ a ∈ ball z₀ δ, F a = F z₀ := fun a ha => by
      have h2 := (convex_ball z₀ δ).norm_image_sub_le_of_norm_deriv_le (f := F) (C := 0)
        (fun b hb => hFd.differentiableAt (hso.mem_nhds (hδ0 (mem_ball.1 hb)).2))
        (fun b hb => by rw [(hδ0 (mem_ball.1 hb)).1, norm_zero]) (mem_ball_self hδ) ha
      exact sub_eq_zero.1 (norm_le_zero_iff.1 (h2.trans_eq (zero_mul _)))
    filter_upwards [hev, hcc.eventually_mem (ball_mem_nhds z₀ hδ)] with w hw hwb
    rw [← hw.2.2.2, ← hev.self_of_nhds.2.2.2]
    exact hconst _ hwb
  have hcd : DifferentiableAt ℂ c z := by
    have hoff : ∀ᶠ w in 𝓝[≠] z, deriv F (c w) ≠ 0 := by
      have h1 : Tendsto c (𝓝[≠] z) (𝓝[≠] z₀) := by
        refine tendsto_nhdsWithin_iff.2 ⟨hcc.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [hinj, nhdsWithin_le_nhds hev] with w hw hw' e'
        exact hw (by rw [← param_coord e hw'.1, show coord e (τ w) = z₀ from e', hq₀])
      exact h1.eventually hne
    obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.1
      ((eventually_eventually_nhds.2 hev).and ((eventually_nhdsWithin_iff.1 hoff).and hφ))
    refine ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff (f := c)
      (ball_mem_nhds z hδ)).1 ⟨fun w hw => ?_, hcc⟩).differentiableAt (ball_mem_nhds z hδ)
    obtain ⟨hwev, hwne, hwφ⟩ := hδs (mem_ball.1 hw.1)
    obtain ⟨-, hws, hwc, -⟩ := hwev.self_of_nhds
    have hne' : deriv F (c w) ≠ 0 := hwne hw.2
    have hs := ((hFd.analyticAt (hso.mem_nhds hws)).contDiffAt (n := 1)).hasStrictDerivAt
      one_ne_zero
    have heq : (fun w' => hs.localInverse F (deriv F (c w)) (c w) hne' (φ w')) =ᶠ[𝓝 w] c := by
      filter_upwards [hwc.eventually (hs.eventually_left_inverse hne'), hwev] with w' h1 h2
      rw [← h2.2.2.2]
      exact h1
    have hG : DifferentiableAt ℂ (hs.localInverse F (deriv F (c w)) (c w) hne') (φ w) := by
      rw [← hwev.self_of_nhds.2.2.2]
      exact (hs.to_localInverse hne').hasDerivAt.differentiableAt
    exact ((hG.comp w hwφ).congr_of_eventuallyEq heq.symm).differentiableWithinAt
  have hU : DifferentiableAt ℂ (H.endChart ∘ (u ∘ e.symm ∘ ofComplex)) z₀ := by
    have hq : (u ∘ e.symm ∘ ofComplex) z₀ = u (τ z) := congrArg u hq₀
    exact EastInfinity.differentiableAt_endChart_comp_of_eq (J := J)
      (r := ((v ∘ e.symm ∘ ofComplex) z₀).re) (hsm.contMDiffAt (hso.mem_nhds hz₀s))
      (fun w => hJ _ (h.strip _ (by show param e z₀ ∉ Pm ∪ Pp; rwa [hq₀])) _
        (by rw [hq]; exact hV) w)
      (hCR z₀ hz₀s) (by rw [hq]; exact hsrc)
  refine ((hU.comp z hcd).congr_of_eventuallyEq ?_)
  filter_upwards [hev] with w hw
  exact congrArg (H.endChart ∘ u) (param_coord e hw.1).symm

namespace IsSheet

variable {t R : ℝ} {σ : ℂ → X}

/-- A sheet goes to the boundary exactly over the axis. -/
theorem mem_boundary_iff (hσ : IsSheet Pm Pp v t R σ) (h : IsCurveData H J x y ρs Pm Pp E u v)
    (hR : R ≤ 1) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}) :
    σ ζ ∈ (𝓡∂ 2).boundary X ↔ ζ.im = 0 := by
  have := h.source.1
  have := h.source.2
  obtain ⟨hP, hv⟩ := hσ.lifts ζ hζ
  obtain ⟨hf, hnc, -, -⟩ := h.exists_fibre_count
  constructor
  · intro hb
    have hlt : ζ.im < 1 :=
      ((le_abs_self _).trans (Complex.abs_im_le_norm ζ)).trans_lt
        ((mem_ball_zero_iff.1 hζ.1).trans_le hR)
    rcases h.isStripMap.boundary _ hb hP with h1 | h1 <;>
      rw [hv, eastPoint_re] at h1 <;> linarith
  · intro hi
    by_contra hb
    have := (h.isStripMap.re_mem_Ioo hb).2
    rw [hv, eastPoint_re, hi] at this
    linarith

/-- **A sheet is open**: it takes a neighbourhood in the half disc to a neighbourhood in the
source. -/
theorem image_mem_nhds (hσ : IsSheet Pm Pp v t R σ) (h : IsCurveData H J x y ρs Pm Pp E u v)
    {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}) {W : Set ℂ} (hW : W ∈ 𝓝 ζ) :
    σ '' (W ∩ (ball (0 : ℂ) R ∩ {ζ | 0 ≤ ζ.im})) ∈ 𝓝 (σ ζ) := by
  have := h.source.2
  obtain ⟨hP, hv⟩ := hσ.lifts ζ hζ
  have hPo : IsOpen (Pm ∪ Pp)ᶜ := (h.punctures.1.subset subset_union_left).isClosed.isOpen_compl
  have hvc : ContinuousAt v (σ ζ) := h.continuous.2.continuousAt (hPo.mem_nhds hP)
  have hc : ContinuousAt (fun q => -Complex.I * (v q - 1 - t * Complex.I)) (σ ζ) := by fun_prop
  have hval : -Complex.I * (v (σ ζ) - 1 - t * Complex.I) = ζ := by
    rw [hv, eastPoint]
    linear_combination (-ζ) * Complex.I_mul_I
  filter_upwards [hσ.isolated ζ hζ, hPo.mem_nhds hP,
    hc.eventually_mem (show W ∩ ball (0 : ℂ) R ∈ 𝓝 (-Complex.I * (v (σ ζ) - 1 - t * Complex.I)) by
      rw [hval]; exact inter_mem hW (isOpen_ball.mem_nhds hζ.1))] with q hiso hqP hqW
  set ζ' := -Complex.I * (v q - 1 - t * Complex.I) with hζ'
  have hvq : v q = eastPoint t ζ' := by
    rw [eastPoint, hζ']
    linear_combination (v q - 1 - t * Complex.I) * Complex.I_mul_I
  have him : (0 : ℝ) ≤ ζ'.im := by
    have := (h.strip q hqP).2
    rw [hvq, eastPoint_re] at this
    linarith
  exact ⟨ζ', ⟨hqW.1, hqW.2, him⟩, hiso ζ' ⟨hqW.2, him⟩ hvq⟩

/-- **The surface projection on a sheet is holomorphic** in the chart at the puncture, where it
goes to that chart and the structure is split. -/
theorem differentiableAt_endChart (hσ : IsSheet Pm Pp v t R σ)
    (h : IsCurveData H J x y ρs Pm Pp E u v) (hR : R ≤ 1) {V : Set H.Surface}
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ V, ∀ w : ℂ, (J s a w : ℂ) = Complex.I * w) {ζ : ℂ}
    (hζ : ζ ∈ ball (0 : ℂ) R) (hi : 0 < ζ.im) (hV : u (σ ζ) ∈ V)
    (hsrc : u (σ ζ) ∈ H.endChart.source) :
    DifferentiableAt ℂ (fun w => H.endChart (u (σ w))) ζ := by
  set D : Set ℂ := ball (0 : ℂ) R ∩ {ζ | 0 ≤ ζ.im}
  have hO : IsOpen (ball (0 : ℂ) R ∩ {ζ | 0 < ζ.im}) :=
    isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hsub : ball (0 : ℂ) R ∩ {ζ | 0 < ζ.im} ⊆ D := fun w hw =>
    ⟨hw.1, show (0 : ℝ) ≤ w.im from le_of_lt hw.2⟩
  have hζD : ζ ∈ D := hsub ⟨hζ, hi⟩
  have hev := hO.eventually_mem (x := ζ) ⟨hζ, hi⟩
  refine East.differentiableAt_endChart_lift h (φ := id) hJ
    (hev.mono fun w hw => (hσ.continuousOn.mono hsub).continuousAt (hO.mem_nhds hw))
    (.of_forall fun w => differentiableAt_id) (fun hc => ?_) ?_ (hσ.lifts ζ hζD).1
    (fun hb => hi.ne' ((hσ.mem_boundary_iff h hR hζD).1 hb))
    (hev.mono fun w hw => (hσ.lifts w (hsub hw)).2) hV hsrc
  · obtain ⟨w, hw, hne⟩ := ((hc.filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (a := ζ) (s := {ζ}ᶜ))).exists
    exact hne hw
  · filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with w hw hne e
    exact hne (eastPoint_injective t (by
      rw [← (hσ.lifts w (hsub hw)).2, ← (hσ.lifts ζ hζD).2, e]))

end IsSheet

end BorderedFloer.Strips.East
