/-
Curves near an axis are near it with their derivatives.
-/
import Canon.Lemmas.BareCurves.AxisCoordinates
import Canon.Lemmas.BareCurves.HolomorphicEmbedding
import Canon.Lemmas.BareCurves.LimitClass
import Canon.Lemmas.BareCurves.NearLine
import Canon.Lemmas.BareCurves.NearTangent
import Canon.Lemmas.BareCurves.TangentCharts

/-!
# Curves near an axis

In coordinates in which a curve `u` is the first axis, holomorphic curves near `u` have nearly the
derivative of `u`.  So curves that tend to `u` off a finite set do so with their derivatives.

## Main definitions

* `BareCurves.IsNearAxis`: maps close to `u` at a point, with their derivatives.
* `BareCurves.IsAxisTube`: neighbourhoods of the graph of `u` that are close to the axis.

## Main results

* `BareCurves.eventually_mem_of_isNearAxis`: maps that are near `u` locally are near `u`.
* `BareCurves.IsAxis.exists_dilated`: coordinates of small discs.
* `BareCurves.IsAxis.tendsto_tangentMap_of_approach`: convergence with derivatives.
-/

open Complex EuclideanHalfSpace Filter Manifold Metric Set SkeinCount Topology TopologicalSpace
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {L : Set X} {H : Set ℂ} {R : ℝ} {Φ : OpenPartialHomeomorph X Along}

section Axis

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {u : S → X}
  {κ : ℂ → S}

variable (E) in
/-- In the coordinates `Φ` the map `w` is close to the curve `u` at the point `p`, with its
derivative. -/
structure IsNearAxis (Φ : OpenPartialHomeomorph X Along) (u : S → X) (η : ℝ) (w : S → X) (p : S) :
    Prop where
  mdifferentiableAt : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) w p
  mem_source : w p ∈ Φ.source
  norm_sub_le : ‖Φ (w p) - Φ (u p)‖ ≤ η
  norm_mfderiv_sub_le : ∀ v,
    ‖(show Along from mfderiv (𝓡∂ 2) 𝓘(ℝ, Along) (fun q => Φ (w q)) p v) -
      (axisDeriv Φ u p v, 0)‖ ≤ η * ‖axisDeriv Φ u p v‖

/-- A map that is close to a curve is so with larger constants. -/
theorem IsNearAxis.mono {η η' : ℝ} {w : S → X} {p : S} (h : IsNearAxis E Φ u η w p)
    (hη : η ≤ η') : IsNearAxis E Φ u η' w p :=
  ⟨h.1, h.2, h.3.trans hη, fun v => (h.4 v).trans (by gcongr)⟩

/-- Being close to a curve at a point is a local property. -/
theorem IsNearAxis.congr {η : ℝ} {w w' : S → X} {p : S} (h : IsNearAxis E Φ u η w p)
    (hw : w' =ᶠ[𝓝 p] w) : IsNearAxis E Φ u η w' p := by
  have h1 : (fun q => Φ (w' q)) =ᶠ[𝓝 p] fun q => Φ (w q) := hw.fun_comp Φ
  refine ⟨h.1.congr_of_eventuallyEq hw, ?_, ?_, fun v => ?_⟩
  · rw [hw.self_of_nhds]
    exact h.2
  · rw [hw.self_of_nhds]
    exact h.3
  · rw [h1.mfderiv_eq]
    exact h.4 v

/-- **A holomorphic curve near an axis** has nearly its derivative. -/
theorem exists_isNearAxis (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {H : Set ℂ} {R : ℝ} {Φ : OpenPartialHomeomorph X Along} {κ : ℂ → S},
    IsAxis E L u H R Φ κ → 2 ≤ R → ∀ {J' : EndoField E X} {ε : ℝ}, ε ≤ C⁻¹ →
    IsNearStandard (structureIn Φ J') ε → ∀ {f : S → X},
    (∀ p ∈ axisDisc Φ u 1, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E) ∞ f p ∧ f p ∈ Φ.source ∧
      ‖Φ (f p) - Φ (u p)‖ ≤ ε ∧ (∀ v, curveDeriv (E := E) f p (turn v) =
        structureAt J' (f p) (curveDeriv f p v)) ∧ (p ∈ (𝓡∂ 2).boundary S → f p ∈ L)) →
    ∀ p ∈ axisDisc Φ u (1 / 2), IsNearAxis E Φ u (C * ε) f p := by
  obtain ⟨C, hC, hreg⟩ := exists_norm_fderivWithin_sub_le
  refine ⟨max C 1, le_max_right C 1, ?_⟩
  intro H R Φ κ h hR J' ε hε hJ f hf p hp
  have hε1 : ε ≤ 1 := hε.trans (inv_le_one_of_one_le₀ (le_max_right C 1))
  have hz1 {z : ℂ} (hz : z ∈ H ∩ ball 0 1) : z ∈ H ∩ ball 0 R :=
    ⟨hz.1, ball_subset_ball (by linarith) hz.2⟩
  have hκ {z : ℂ} (hz : z ∈ H ∩ ball 0 1) : κ z ∈ axisDisc Φ u 1 :=
    h.param_mem (hz1 hz) (mem_ball_zero_iff.1 hz.2)
  have h1 : IsCurveIn (structureIn Φ J') H (ball 0 1) fun z => Φ (f (κ z)) := by
    refine h.isCurveIn hu isOpen_ball (ball_subset_ball (by linarith)) (fun z hz => ?_)
      fun z hz => (hf _ (hκ hz)).2.2.2.2
    obtain ⟨h2, h3, h4, h5, -⟩ := hf _ (hκ hz)
    refine ⟨h2, h3, ?_, h5⟩
    have h6 := norm_le_norm_add_norm_sub' (Φ (f (κ z))) (Φ (u (κ z)))
    have h7 := (hκ hz).2
    linarith
  have hp1 : p ∈ axisDisc Φ u 1 := ⟨hp.1, hp.2.trans (by norm_num)⟩
  have hpR : p ∈ axisDisc Φ u R := ⟨hp.1, hp.2.trans (by linarith)⟩
  have hz : lineCoord Φ u p ∈ H ∩ ball 0 (1 / 2) :=
    ⟨(h.coord_mem hpR).1, mem_ball_zero_iff.2 ((h.norm_coord hpR).trans_lt hp.2)⟩
  have h2 := hreg h.isHalf (hε.trans (inv_anti₀ hC (le_max_left C 1))) hJ h1 (fun z hz => by
    have h3 := (hf _ (hκ hz)).2.2.1
    rwa [(h.chart_param (hz1 hz)).2] at h3) _ hz
  obtain ⟨hfp, hfs, hfε, -⟩ := hf p hp1
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hfε
  refine ⟨hfp.mdifferentiableAt (by simp), hfs, hfε.trans (le_mul_of_one_le_left hε0
    (le_max_right C 1)), fun v => ?_⟩
  rw [h.mfderiv_eq_fderivWithin hu hpR (g := fun p => Φ (f p)) (((h1.contDiffOn _ ⟨hz.1,
    ball_subset_ball (by norm_num) hz.2⟩).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin H (isOpen_ball.mem_nhds (ball_subset_ball (by norm_num) hz.2)))) v]
  refine (ContinuousLinearMap.le_of_opNorm_le _ h2 (axisDeriv Φ u p v)).trans ?_
  gcongr
  exact le_max_left C 1

/-- Maps that are close to a curve in its coordinates tend to it with their derivatives. -/
theorem IsAxis.tendsto_tangentMap [IsManifold (𝓡∂ 2) ∞ S] [IsManifold 𝓘(ℝ, E) ∞ X]
    (h : IsAxis E L u H R Φ κ) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) {α : Type*} {l : Filter α}
    {w : α → S → X} {ξ : α → TangentBundle (𝓡∂ 2) S} {ξ₀ : TangentBundle (𝓡∂ 2) S}
    (hξ : Tendsto ξ l (𝓝 ξ₀)) (hξ₀ : ξ₀.1 ∈ axisDisc Φ u R)
    (hw : ∀ η > 0, ∀ᶠ a in l, IsNearAxis E Φ u η (w a) (ξ a).1) :
    Tendsto (fun a => tangentMap (𝓡∂ 2) 𝓘(ℝ, E) (w a) (ξ a)) l
      (𝓝 (tangentMap (𝓡∂ 2) 𝓘(ℝ, E) u ξ₀)) := by
  have hp : Tendsto (fun a => (ξ a).1) l (𝓝 ξ₀.1) :=
    ((FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡∂ 2) (M := S))).tendsto
      _).comp hξ
  have h1 : Tendsto (fun a => axisDeriv Φ u (ξ a).1 (ξ a).2) l (𝓝 (axisDeriv Φ u ξ₀.1 ξ₀.2)) := by
    have h2 := (continuousAt_tangentMap (v := ξ₀)
      ((h.contMDiffAt_coord hu hξ₀.1).of_le (by simp))).tendsto.comp hξ
    have h3 : Continuous fun z : TangentBundle 𝓘(ℝ, ℂ) ℂ => (show ℂ from z.2) :=
      (contMDiff_snd_tangentBundle_modelSpace ℂ 𝓘(ℝ, ℂ) (n := 0)).continuous
    exact (h3.tendsto _).comp h2
  have h0 {V : Type} [NormedAddCommGroup V] {f g : α → V} {y : V} {C : ℝ} (hg : Tendsto g l (𝓝 y))
      (hC : 0 < C) (hfg : ∀ η > 0, ∀ᶠ a in l, ‖f a - g a‖ ≤ η * C) : Tendsto f l (𝓝 y) := by
    have h2 : Tendsto (fun a => f a - g a) l (𝓝 0) :=
      NormedAddGroup.tendsto_nhds_zero.2 fun ε hε => (hfg (ε / 2 / C) (by positivity)).mono
        fun a ha => ha.trans_lt (by rw [div_mul_cancel₀ _ hC.ne']; linarith)
    simpa using hg.add h2
  refine tendsto_tangentMap_of_chart h.contMDiffOn h.contMDiffOn_symm
    (hu.mdifferentiable (by simp) _) hξ₀.1 ((hw 1 one_pos).mono fun a ha =>
      ⟨ha.mdifferentiableAt, ha.mem_source⟩)
    (h0 (g := fun a => Φ (u (ξ a).1)) (C := 1) (((Φ.continuousAt hξ₀.1).tendsto.comp
      (hu.continuous.tendsto _)).comp hp) one_pos fun η hη => (hw η hη).mono fun a ha =>
        ha.norm_sub_le.trans (mul_one η).ge)
    ?_
  have h2 : (show Along from mfderiv (𝓡∂ 2) 𝓘(ℝ, Along) (Φ ∘ u) ξ₀.1 ξ₀.2) =
      (axisDeriv Φ u ξ₀.1 ξ₀.2, 0) := by
    have h3 : Φ ∘ u =ᶠ[𝓝 ξ₀.1] fun q => (lineCoord Φ u q, 0) := by
      filter_upwards [(isOpen_axisDisc hu.continuous R).mem_nhds hξ₀] with q hq using h.chart_eq hq
    have h4 := ((h.contMDiffAt_coord hu hξ₀.1).mdifferentiableAt (by simp)).hasMFDerivAt
    have h5 := (ContinuousLinearMap.inl ℝ ℂ (Fin 2 → ℂ)).hasFDerivAt.hasMFDerivAt.comp _ h4
    exact DFunLike.congr_fun (h5.congr_of_eventuallyEq h3).mfderiv ξ₀.2
  rw [h2]
  refine h0 (g := fun a => (axisDeriv Φ u (ξ a).1 (ξ a).2, 0))
    (C := ‖axisDeriv Φ u ξ₀.1 ξ₀.2‖ + 1) (h1.prodMk_nhds tendsto_const_nhds) (by positivity)
    fun η hη => ?_
  filter_upwards [hw η hη, h1.norm.eventually_lt_const (lt_add_one _)] with a ha ha'
  exact (ha.norm_mfderiv_sub_le _).trans (by gcongr)

/-- A point of the surface is in the discs around a point of the axis, or off small discs. -/
theorem IsAxis.mem_axisDisc_or [T2Space X] (h : IsAxis E L u H R Φ κ) (hR : 0 < R)
    (hu : Continuous u) (p : S) :
    p ∈ axisDisc Φ u R ∨ ∃ r > 0, ∀ᶠ q in 𝓝 p, q ∉ axisDisc Φ u r := by
  by_cases hp : u p ∈ Φ.symm '' closedBall 0 (R / 2)
  · obtain ⟨y, hy, h1⟩ := hp
    have h2 : y ∈ ball 0 R := closedBall_subset_ball (by linarith) hy
    left
    rw [axisDisc, mem_ofPred_eq, ← h1, Φ.right_inv (h.ball_subset h2)]
    exact ⟨Φ.map_target (h.ball_subset h2), mem_ball_zero_iff.1 h2⟩
  · have h1 : IsClosed (Φ.symm '' closedBall 0 (R / 2)) :=
      ((isCompact_closedBall 0 _).image_of_continuousOn (Φ.continuousOn_symm.mono
        ((closedBall_subset_ball (by linarith)).trans h.ball_subset))).isClosed
    refine .inr ⟨R / 2, by positivity, ?_⟩
    filter_upwards [hu.continuousAt.preimage_mem_nhds (h1.isOpen_compl.mem_nhds hp)] with q hq hq'
    exact hq ⟨Φ (u q), mem_closedBall_zero_iff.2 hq'.2.le, Φ.left_inv hq'.1⟩

/-- **Maps near a curve.**  A map is near the curve `u` with its tangent planes if it is locally
equal to such a map or close to `u` in small discs around finitely many points. -/
theorem eventually_mem_of_isNearAxis [IsManifold (𝓡∂ 2) ∞ S] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X]
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) {ι : Type*} [Finite ι] {H : ι → Set ℂ} {R : ι → ℝ}
    {Φ : ι → OpenPartialHomeomorph X Along} {κ : ι → ℂ → S}
    (h : ∀ j, IsAxis E L u (H j) (R j) (Φ j) (κ j)) (hR : ∀ j, 0 < R j) {𝒰 : Set (S → X)}
    (h𝒰 : 𝒰 ∈ nearTangent E u) :
    ∀ᶠ q : ℝ × (S → X) in 𝓝[>] 0 ×ˢ nearTangent E u, ∀ w : S → X,
      (∀ p, w =ᶠ[𝓝 p] q.2 ∨ ∃ j, p ∈ axisDisc (Φ j) u q.1 ∧ IsNearAxis E (Φ j) u q.1 w p) →
        w ∈ 𝒰 := by
  let l : Filter ((ℝ × (S → X)) × (S → X)) := (𝓝[>] 0 ×ˢ nearTangent E u) ×ˢ ⊤ ⊓
    𝓟 {q | ∀ p, q.2 =ᶠ[𝓝 p] q.1.2 ∨
      ∃ j, p ∈ axisDisc (Φ j) u q.1.1 ∧ IsNearAxis E (Φ j) u q.1.1 q.2 p}
  have hl : Tendsto Prod.fst l (𝓝[>] 0 ×ˢ nearTangent E u) := tendsto_fst.mono_left inf_le_left
  suffices h1 : Tendsto Prod.snd l (nearTangent E u) from
    mem_prod_top.1 (mem_inf_principal.1 (h1 h𝒰))
  refine (tendsto_nearTangent_iff hu).2 fun ξ _ V hV => ?_
  have h1 : ∀ᶠ q in l ×ˢ 𝓝 ξ, tangentMap (𝓡∂ 2) 𝓘(ℝ, E) q.1.1.2 q.2 ∈ V :=
    ((((tendsto_nearTangent_iff hu).1 tendsto_snd) ξ (mem_univ _)).comp
      (hl.prodMap tendsto_id)).eventually hV
  have h2 (j : ι) : ∀ᶠ q in l ×ˢ 𝓝 ξ, q.2.1 ∈ axisDisc (Φ j) u q.1.1.1 ∧
      IsNearAxis E (Φ j) u q.1.1.1 q.1.2 q.2.1 → tangentMap (𝓡∂ 2) 𝓘(ℝ, E) q.1.2 q.2 ∈ V := by
    have h3 : Tendsto (fun q : ((ℝ × (S → X)) × (S → X)) × TangentBundle (𝓡∂ 2) S => q.1.1.1)
        (l ×ˢ 𝓝 ξ) (𝓝[>] 0) := (tendsto_fst.comp hl).comp tendsto_fst
    rcases (h j).mem_axisDisc_or (hR j) hu.continuous ξ.1 with hξ | ⟨r, hr, hξ⟩
    · refine eventually_inf_principal.1 (((h j).tendsto_tangentMap hu
        (tendsto_snd.mono_left inf_le_left) hξ fun η hη => eventually_inf_principal.2 ?_).eventually
          hV)
      filter_upwards [h3.eventually (nhdsWithin_le_nhds (Iio_mem_nhds hη))] with q hq hq'
      exact hq'.2.mono hq.le
    · filter_upwards [h3.eventually (nhdsWithin_le_nhds (Iio_mem_nhds hr)), tendsto_snd.eventually
        ((FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡∂ 2)
          (M := S))).continuousAt.eventually hξ)] with q h4 h5 h6
      exact absurd ⟨h6.1.1, h6.1.2.trans h4⟩ h5
  change ∀ᶠ q in l ×ˢ 𝓝 ξ, tangentMap (𝓡∂ 2) 𝓘(ℝ, E) q.1.2 q.2 ∈ V
  have h5 : ∀ᶠ q in l, _ := mem_inf_of_right (mem_principal_self _)
  filter_upwards [h1, eventually_all.2 h2, tendsto_fst.eventually h5] with q h3 h4 h5
  rcases h5 q.2.1 with h6 | ⟨j, h6⟩
  · rwa [tangentMap, h6.mfderiv_eq, h6.self_of_nhds]
  · exact h4 j h6

/-- Only the structure in the ball of radius two matters. -/
theorem IsNearStandard.congr {J J' : Along → Along →L[ℝ] Along} {ε : ℝ} (h : IsNearStandard J ε)
    (hJ : EqOn J' J (ball 0 2)) : IsNearStandard J' ε :=
  ⟨h.contDiffOn.congr hJ, fun x hx => by simpa only [hJ hx] using h.sq x hx, fun x hx => by
    simpa only [hJ hx] using h.norm_sub_le x hx, fun x hx x' hx' => by
      simpa only [hJ hx, hJ hx'] using h.norm_sub_le' x hx x' hx'⟩

/-- Maps that are close to a curve in dilated coordinates are close to it. -/
theorem IsNearAxis.of_dilated {r η : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hΦ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Along) ∞ Φ Φ.source) {w : S → X} {p : S}
    (hp : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) (lineCoord Φ u) p)
    (h : IsNearAxis E (dilated Φ hr.ne') u η w p) : IsNearAxis E Φ u η w p := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h2' : w p ∈ Φ.source := h2
  have hr' {x : Along} {t : ℝ} (ht : ‖r⁻¹ • x‖ ≤ r⁻¹ * t) : ‖x‖ ≤ t := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le] at ht
    exact le_of_mul_le_mul_left ht (inv_pos.2 hr)
  refine ⟨h1, h2, hr' ?_, fun v : EuclideanSpace ℝ (Fin 2) => hr' ?_⟩
  · rw [smul_sub]
    have h5 : η ≤ r⁻¹ * η := le_mul_of_one_le_left ((norm_nonneg _).trans h3)
      ((one_le_inv₀ hr).2 hr1)
    exact h3.trans h5
  · have h5 : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Along) (fun q => Φ (w q)) p :=
      ((hΦ.contMDiffAt (Φ.open_source.mem_nhds h2')).mdifferentiableAt (by simp)).comp p h1
    let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] Along := mfderiv (𝓡∂ 2) 𝓘(ℝ, Along) (fun q => Φ (w q)) p
    let D' : EuclideanSpace ℝ (Fin 2) →L[ℝ] Along :=
      mfderiv (𝓡∂ 2) 𝓘(ℝ, Along) (fun q => dilated Φ hr.ne' (w q)) p
    have h6 : D' = r⁻¹ • D := const_smul_mfderiv h5 r⁻¹
    have h7 : ‖D' v - (axisDeriv (dilated Φ hr.ne') u p v, 0)‖ ≤
      η * ‖axisDeriv (dilated Φ hr.ne') u p v‖ := h4 v
    rw [h6, axisDeriv_dilated hr.ne' hp, smul_apply, smul_apply, norm_smul, norm_inv,
      Real.norm_of_nonneg hr.le, mul_left_comm] at h7
    change ‖r⁻¹ • (D v - (axisDeriv Φ u p v, 0))‖ ≤ _
    have h8 : r⁻¹ • ((axisDeriv Φ u p v, 0) : Along) = (r⁻¹ • axisDeriv Φ u p v, 0) := by simp
    rwa [smul_sub, h8]

/-- Small discs around a point of a curve. -/
theorem IsAxis.eventually_subset (h : IsAxis E L u H R Φ κ) (hR : 0 < R) {p : S}
    (hp : u p ∈ Φ.source) (hp0 : Φ (u p) = 0) {B : Set S} (hB : B ∈ 𝓝 p) {V : Set X}
    (hV : V ∈ 𝓝 (u p)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, r < R ∧ axisDisc Φ u r ⊆ B ∧ ∀ x ∈ Φ.source, ‖Φ x‖ < r → x ∈ V := by
  have hpR : p ∈ axisDisc Φ u R := ⟨hp, by simpa [hp0] using hR⟩
  have hc0 : lineCoord Φ u p = 0 := congrArg Prod.fst hp0
  have h0 : (0 : ℂ) ∈ H ∩ ball 0 R := hc0 ▸ h.coord_mem hpR
  have h1 : κ 0 = p := by rw [← hc0, h.param_coord hpR]
  have h2 : κ ⁻¹' B ∈ 𝓝[H ∩ ball 0 R] 0 := h.contMDiffOn_param.continuousOn 0 h0 (h1.symm ▸ hB)
  have h3 : Φ.symm ⁻¹' V ∈ 𝓝 0 := by
    have h4 := Φ.continuousAt_symm (Φ.map_source hp)
    rw [hp0] at h4
    exact h4.preimage_mem_nhds (by rwa [← hp0, Φ.left_inv hp])
  obtain ⟨r₁, hr₁, h4⟩ := Metric.mem_nhdsWithin_iff.1 h2
  obtain ⟨r₂, hr₂, h5⟩ := Metric.mem_nhds_iff.1 h3
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hR), nhdsWithin_le_nhds (Iio_mem_nhds hr₁),
    nhdsWithin_le_nhds (Iio_mem_nhds hr₂)] with r hrR hr1 hr2
  refine ⟨hrR, fun q hq => ?_, fun x hx hxr => ?_⟩
  · have hqR : q ∈ axisDisc Φ u R := ⟨hq.1, hq.2.trans hrR⟩
    have h6 := h4 ⟨mem_ball_zero_iff.2 (((h.norm_coord hqR).trans_lt hq.2).trans hr1),
      h.coord_mem hqR⟩
    rwa [mem_preimage, h.param_coord hqR] at h6
  · have h6 := h5 (mem_ball_zero_iff.2 (hxr.trans hr2))
    rwa [mem_preimage, Φ.left_inv hx] at h6

/-- **Small discs.**  Around a point of a curve there are coordinates in which the structures `J' k`
are nearly standard on a ball of radius two, and maps close to the curve in these coordinates are so
in the given ones. -/
theorem IsAxis.exists_dilated (h : IsAxis E L u H R Φ κ) (hR : 0 < R)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) {p : S} (hp : u p ∈ Φ.source) (hp0 : Φ (u p) = 0)
    {ι : Type*} {l : Filter ι} {J' : ι → EndoField E X} {ε : ℝ}
    (hJ : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ k in l,
      IsNearStandard (fun y => structureIn Φ (J' k) (r • y)) ε)
    {η : ℝ} (hη : 0 < η) {B : Set S} (hB : B ∈ 𝓝 p) {V : Set X} (hV : V ∈ 𝓝 (u p)) :
    ∃ (R' : ℝ) (Φ' : OpenPartialHomeomorph X Along) (κ' : ℂ → S), 4 ≤ R' ∧
      IsAxis E L u H R' Φ' κ' ∧ u p ∈ Φ'.source ∧ Φ' (u p) = 0 ∧ axisDisc Φ' u 4 ⊆ B ∧
      (∀ x ∈ Φ'.source, ‖Φ' x‖ < 4 → x ∈ V) ∧
      (∀ᶠ k in l, IsNearStandard (structureIn Φ' (J' k)) ε) ∧
      ∀ q ∈ axisDisc Φ' u 1, q ∈ axisDisc Φ u η ∧
        ∀ w δ, IsNearAxis E Φ' u δ w q → IsNearAxis E Φ u δ w q := by
  have h1 : Tendsto (fun r : ℝ => r * 4) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((continuous_mul_const 4).tendsto' 0 0
      (zero_mul 4)).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos (mem_Ioi.1 hr) (by norm_num)
  have h0 {a : ℝ} (ha : 0 < a) : ∀ᶠ r : ℝ in 𝓝[>] 0, r < a := nhdsWithin_le_nhds (Iio_mem_nhds ha)
  obtain ⟨r, h2, ⟨hrR, hrB, hrV⟩, hr1, hrη, hr⟩ := (hJ.and ((h1.eventually
    (h.eventually_subset hR hp hp0 hB hV)).and ((h0 one_pos).and ((h0 hη).and
      self_mem_nhdsWithin)))).exists
  have hR4 : 4 ≤ R / r := (le_div_iff₀' hr).2 hrR.le
  refine ⟨R / r, dilated Φ hr.ne', fun z => κ (r * z), hR4, h.dilate hu hr, hp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dilated_apply, hp0, smul_zero]
  · rwa [axisDisc_dilated hr]
  · exact fun x hx hx4 => hrV x hx (by rwa [norm_dilated hr, div_lt_iff₀' hr] at hx4)
  · refine h2.mono fun k hk => hk.congr fun y hy => ?_
    refine structureIn_dilated hr.ne' h.contMDiffOn h.contMDiffOn_symm (h.ball_subset ?_)
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
    have h3 := mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hy) hr
    linarith
  · intro q hq
    rw [axisDisc_dilated hr, mul_one] at hq
    exact ⟨⟨hq.1, hq.2.trans hrη⟩, fun w δ hw => hw.of_dilated hr hr1.le h.contMDiffOn
      ((h.contMDiffAt_coord hu hq.1).mdifferentiableAt (by simp))⟩

/-- In the coordinates `Φ` the points of `U` near the axis are close to the curve `u`. -/
def IsAxisTube {S : Type} (Φ : OpenPartialHomeomorph X Along) (u : S → X) (ε : ℝ)
    (U : Set (S × X)) : Prop :=
  ∀ q ∈ U, (q.1 ∈ axisDisc Φ u 3 → q.2 ∈ Φ.source ∧ ‖Φ q.2 - Φ (u q.1)‖ < ε) ∧
    (q.2 ∈ Φ.source → ‖Φ q.2‖ ≤ 2 → q.1 ∈ axisDisc Φ u 4 ∧ ‖Φ q.2 - Φ (u q.1)‖ < ε)

/-- The graph of a curve has neighbourhoods that are close to the axis. -/
theorem exists_isAxisTube [T2Space X] {S : Type} [TopologicalSpace S]
    {Φ : OpenPartialHomeomorph X Along} (hΦ : ball 0 4 ⊆ Φ.target) {u : S → X} (hu : Continuous u)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U, IsOpen U ∧ (∀ p, (p, u p) ∈ U) ∧ IsAxisTube Φ u ε U := by
  let K (r : ℝ) : Set X := Φ.symm '' closedBall 0 r
  have hK {r : ℝ} (hr : r < 4) : IsClosed (K r) := ((isCompact_closedBall 0 r).image_of_continuousOn
    (Φ.continuousOn_symm.mono ((closedBall_subset_ball hr).trans hΦ))).isClosed
  have hxK {r : ℝ} {x : X} (hx : x ∈ Φ.source) (hr : ‖Φ x‖ ≤ r) : x ∈ K r :=
    ⟨Φ x, mem_closedBall_zero_iff.2 hr, Φ.left_inv hx⟩
  have hKx {r : ℝ} (hr : r < 4) {p : S} (hp : u p ∈ K r) : p ∈ axisDisc Φ u 4 := by
    obtain ⟨y, hy, h1⟩ := hp
    have h2 := hΦ (closedBall_subset_ball hr hy)
    rw [axisDisc, mem_ofPred_eq, ← h1, Φ.right_inv h2]
    exact ⟨Φ.map_target h2, (mem_closedBall_zero_iff.1 hy).trans_lt hr⟩
  refine ⟨{q | q.1 ∈ axisDisc Φ u 4 ∧ q.2 ∈ Φ.source ∧ ‖Φ q.2 - Φ (u q.1)‖ < ε} ∪
    {q | u q.1 ∉ K 3 ∧ q.2 ∉ K 2}, ?_, fun p => ?_, ?_⟩
  · refine IsOpen.union ?_ (((hK (by norm_num)).isOpen_compl.preimage
      (hu.comp continuous_fst)).inter ((hK (by norm_num)).isOpen_compl.preimage continuous_snd))
    have h1 : IsOpen (axisDisc Φ u 4 ×ˢ Φ.source) := (isOpen_axisDisc hu 4).prod Φ.open_source
    have h2 : ContinuousOn (fun q : S × X => ‖Φ q.2 - Φ (u q.1)‖) (axisDisc Φ u 4 ×ˢ Φ.source) :=
      ((Φ.continuousOn.comp continuousOn_snd fun q hq => hq.2).sub (Φ.continuousOn.comp
        (hu.comp continuous_fst).continuousOn fun q hq => hq.1.1)).norm
    convert! h2.isOpen_inter_preimage h1 (isOpen_Iio (a := ε)) using 1
    ext q
    exact and_assoc.symm
  · by_cases hp : p ∈ axisDisc Φ u 4
    · exact .inl ⟨hp, hp.1, by simpa using hε⟩
    · exact .inr ⟨fun h => hp (hKx (by norm_num) h), fun h => hp (hKx (by norm_num) h)⟩
  · rintro q (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
    · exact ⟨fun _ => ⟨h2, h3⟩, fun _ _ => ⟨h1, h3⟩⟩
    · exact ⟨fun h => absurd (hxK h.1 h.2.le) h1, fun h h' => absurd (hxK h h') h2⟩

end Axis

/-- **Curves that tend to `u`** off a finite set tend to `u` with their derivatives. -/
theorem IsAxis.tendsto_tangentMap_of_approach [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X]
    {u : BareMap L} {κ : ℂ → u.carrier} (h : IsAxis E L u.toFun H R Φ κ) (hR : 0 < R)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun) {ι : Type*} {l : Filter ι} {J' : ι → EndoField E X}
    {P : Finset u.carrier}
    {v : ι → Σ v : BareMap L, u.carrier → v.carrier} (hv : Tendsto v l (u.exactApproach P))
    (hvs : ∀ᶠ k in l, ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (v k).1.toFun)
    {ξ : TangentBundle (𝓡∂ 2) u.carrier} (hξ : u.toFun ξ.1 ∈ Φ.source) (hξ0 : Φ (u.toFun ξ.1) = 0)
    (hξP : ξ.1 ∉ P) (hJ : ∀ ε > 0, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ k in l,
      IsNearStandard (fun y => structureIn Φ (J' k) (r • y)) ε)
    {N : Set X} (hN : N ∈ 𝓝 (u.toFun ξ.1))
    (hvJ : ∀ᶠ k in l, ∀ y, (v k).1.toFun y ∈ N → ∀ a,
      curveDeriv (E := E) (v k).1.toFun y (turn a) =
        structureAt (J' k) ((v k).1.toFun y) (curveDeriv (v k).1.toFun y a)) :
    Tendsto (fun q : ι × TangentBundle (𝓡∂ 2) u.carrier => tangentMap (𝓡∂ 2) 𝓘(ℝ, E)
      (fun p => (v q.1).1.toFun ((v q.1).2 p)) q.2) (l ×ˢ 𝓝 ξ)
        (𝓝 (tangentMap (𝓡∂ 2) 𝓘(ℝ, E) u.toFun ξ)) := by
  refine h.tendsto_tangentMap hu tendsto_snd ⟨hξ, by simpa [hξ0] using hR⟩ fun η hη => ?_
  obtain ⟨C, hC, hreg⟩ := exists_isNearAxis (L := L) hu
  have hC0 : 0 < C := one_pos.trans_le hC
  let ε := min C⁻¹ (η / C)
  have hε : 0 < ε := by positivity
  have hεC : C * ε ≤ η := (le_div_iff₀' hC0).1 (min_le_right _ _)
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans (inv_le_one_of_one_le₀ hC)
  obtain ⟨B, hB, hBc, hBP⟩ := exists_mem_nhds_isClosed_subset
    (P.finite_toSet.isClosed.isOpen_compl.mem_nhds hξP)
  obtain ⟨R', Φ', κ', hR', h', hξ', hξ0', hΦB, hΦN, hJ', hΦ⟩ :=
    h.exists_dilated hR hu hξ hξ0 (hJ ε hε) hη hB hN
  obtain ⟨U, hU, hUu, hUt⟩ := exists_isAxisTube ((ball_subset_ball hR').trans h'.ball_subset)
    u.continuous_toFun hε
  have h1 : ∀ᶠ k in l, BareMap.IsExactOff Bᶜ U (v k).2 :=
    eventually_isCloseOff hv hBc.isOpen_compl (fun p hp hpB => hBP hpB hp) hU hUu
  have h2 : ∀ᶠ p in 𝓝 ξ.1, p ∈ axisDisc Φ' u.toFun (1 / 2) :=
    (isOpen_axisDisc u.continuous_toFun _).mem_nhds ⟨hξ', by simp [hξ0']⟩
  filter_upwards [tendsto_fst.eventually (h1.and (hvs.and (hvJ.and hJ'))), tendsto_snd.eventually
    ((FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡∂ 2)
      (M := u.carrier))).continuousAt.eventually h2)]
    with q ⟨⟨⟨O, hO, hi, hh⟩, hc, _⟩, hs, hk, hq⟩ hp
  obtain ⟨hψs, hψd⟩ := contMDiffOn_of_isHolomorphic hi hh
  refine (hΦ _ ⟨hp.1, hp.2.trans (by norm_num)⟩).2 _ η ((hreg h' (by linarith) (min_le_left _ _) hq
    (f := fun p => (v q.1).1.toFun ((v q.1).2 p)) (fun p hp => ?_) _ hp).mono hεC)
  have hpB : p ∉ Bᶜ := not_not_intro (hΦB ⟨hp.1, hp.2.trans (by norm_num)⟩)
  obtain ⟨h3, h4⟩ := (hUt _ (hc p hpB)).1 ⟨hp.1, hp.2.trans (by norm_num)⟩
  have h5 := hψs.contMDiffAt (O.isOpen.mem_nhds (hO hpB))
  have h6 (a) : curveDeriv (E := E) (fun p => (v q.1).1.toFun ((v q.1).2 p)) p a =
      curveDeriv (v q.1).1.toFun ((v q.1).2 p) (surfaceDeriv (v q.1).2 p a) :=
    DFunLike.congr_fun (mfderiv_comp p (hs.mdifferentiable (by simp) _)
      (h5.mdifferentiableAt (by simp))) a
  refine ⟨(hs _).comp p h5, h3, h4.le, fun a => ?_, fun hpb =>
    (v q.1).1.mapsTo_boundary ((hψd p (hO hpB)).1.2 hpb)⟩
  have h7 := norm_le_norm_add_norm_sub' (Φ' ((v q.1).1.toFun ((v q.1).2 p))) (Φ' (u.toFun p))
  rw [h6, h6, (hψd p (hO hpB)).2.2, hk _ (hΦN _ h3 (by linarith [hp.2]))]

end BareCurves
