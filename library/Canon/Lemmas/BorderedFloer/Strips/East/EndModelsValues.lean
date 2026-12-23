/-
The values of the maps through a collision in the chart at the puncture.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.EndModelsCurve
import Canon.Lemmas.FloerAnalysis.TR.StripMapSmooth

/-!
# The values through a collision

For offsets in a neighbourhood of zero the value in a disc stays as small as the centre, so with a
small vector it is the reading of the map in the chart at the puncture.  Without offsets it is the
centre.  It is continuous in the offsets and the point together, and so are the patched values in
the family and the point, so the maps are continuous in all three where those of the model are.

## Main definitions

* `BorderedFloer.Strips.East.LevelSplit.IsSmallOffset`: small offsets.

## Main results

* `BorderedFloer.Strips.East.LevelSplit.eventually_isSmallOffset`: offsets near zero are small.
* `BorderedFloer.Strips.SourceCover.continuousOn_patch`: patched values are continuous.
* `BorderedFloer.Strips.East.LevelSplit.splitCurve_eq_puncture_iff`: the punctures.
* `BorderedFloer.Strips.East.LevelSplit.continuousAt_splitCurve`: continuity.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer StripCover FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {r : ℝ} {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Patched values are continuous in the family and the point.** -/
theorem SourceCover.continuousOn_patch (C : SourceCover H u v Pm Pp E r)
    {L : Fin C.size → Fin C.size → X → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hL : C.IsFrame L)
    (hp : 2 < p) (hp' : p ≠ ⊤) (i : Fin C.size) :
    ContinuousOn (fun z : (Fin C.size → TR.StripSections d p) × X => C.patch L z.1 i z.2)
      (univ ×ˢ (C.chart i).source) := by
  rintro ⟨η, q⟩ ⟨-, hq⟩
  refine ContinuousAt.continuousWithinAt (tendsto_finsetSum _ fun j _ => ?_)
  by_cases hj : q ∈ tsupport (C.plateau j)
  · have hqj := C.mem_source hq (C.plateau_subset j hj)
    have hO : (C.chart i).source ∩ (C.chart j).source ∈ 𝓝 q :=
      ((C.chart i).open_source.inter (C.chart j).open_source).mem_nhds ⟨hq, hqj⟩
    have hLij : ContinuousAt (L i j) q := by
      rcases eq_or_ne i j with rfl | hij
      · exact continuousAt_const.congr (eventually_of_mem ((C.chart i).open_source.mem_nhds hq)
          fun a ha => (hL.self i a ha).symm)
      · exact ((hL.smooth i j).continuousOn.mono fun a ha =>
          ⟨ha, C.notMem_east hij (C.mem_nbhd ha.1) (C.mem_nbhd ha.2)⟩).continuousAt hO
    have hx : ContinuousAt (fun a => Complex.equivRealProdCLM ((C.chart j).toFun a)) q :=
      Complex.equivRealProdCLM.continuous.continuousAt.comp
        ((C.chart j).continuousOn_toFun.continuousAt ((C.chart j).open_source.mem_nhds hqj))
    have hev : ContinuousAt (fun z : (Fin C.size → TR.StripSections d p) × X =>
        TR.stripEval hp hp' (z.1 j) (Complex.equivRealProdCLM ((C.chart j).toFun z.2))) (η, q) :=
      (continuous_eval.continuousAt).comp
        (f := fun z : (Fin C.size → TR.StripSections d p) × X =>
          (TR.stripEval hp hp' (z.1 j), Complex.equivRealProdCLM ((C.chart j).toFun z.2)))
        ((((TR.stripEval hp hp').continuous.comp
          ((continuous_apply j).comp continuous_fst)).continuousAt).prodMk
            (ContinuousAt.comp (x := (η, q))
              (g := fun a => Complex.equivRealProdCLM ((C.chart j).toFun a)) hx continuousAt_snd))
    refine (((C.plateau j).contMDiff.continuous.continuousAt.comp continuousAt_snd).smul
      ((hLij.comp continuousAt_snd).clm_apply hev)).congr ?_
    filter_upwards [continuousAt_snd.eventually_mem hO] with z hz
    simp only [Pi.smul_apply', Function.comp_apply, TR.stripEval_apply]
    rw [TR.stripClamp_of_mem]
    simpa [strip, closedStrip] using ((C.chart j).mem_region hz.2).2
  · refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [continuousAt_snd.eventually_mem
      ((isClosed_tsupport (C.plateau j)).isOpen_compl.mem_nhds hj)] with z hz
    simp [image_eq_zero_of_notMem_tsupport hz, image_eq_zero_of_notMem_tsupport hj]

namespace East

variable {m : ℕ} {κ : Fin m → ℝ} {t₀ ρ : ℝ} {φ : ℝ × ℝ → ℝ} {x : ℝ × ℝ}

/-- Without offsets the factor is the merged power. -/
theorem mergedFactor_zero (hκ : 0 < ∑ j, κ j) (t₀ ρ : ℝ) (φ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    mergedFactor κ t₀ ρ φ 0 x = upperPower (∑ j, κ j) (edgeCoord t₀ x) := by
  rw [mergedFactor]
  split_ifs
  · rcases eq_or_ne (edgeCoord t₀ x) 0 with h | h
    · rw [h, upperPower_eq_zero_iff.2 ⟨hκ.ne', rfl⟩, mergedPower_eq_zero_iff]
      obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hκ.ne'
      exact ⟨j, hj, by simp⟩
    · rw [mergedPower, upperPower_of_ne _ h, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [upperPower_of_ne _ h]
  · simp [cutCorrection, correction_zero]

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {ι κ : Type} [Fintype ι] [Fintype κ] {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ}

namespace LevelSplit

variable (S : LevelSplit M t₀)

/-- Offsets within the inner disc for which the values are as small as the centre. -/
def IsSmallOffset (δ : Fin 2 → ℝ) : Prop :=
  ‖δ‖ < S.innerRadius ∧ ∀ q ∈ S.level, ∀ x ∈ mergeRegion t₀ S.radius, ‖S.value δ q x‖ < M.size

/-- Without offsets the value is the centre. -/
theorem value_zero {q : X} (hq : q ∈ S.level) (hx : x ∈ mergeRegion t₀ S.radius) :
    S.value 0 q x = H.endChart (M.centre (chartPoint (M.cover.chart (S.chart q)) x)) := by
  have hd := S.isMergeDisc hq
  rw [hd.value x hx, value, mergedFactor_zero hd.exponent_pos]

/-- The value is continuous in the offsets and the point. -/
theorem continuousOn_value {q : X} (hq : q ∈ S.level) :
    ContinuousOn (fun z : (Fin 2 → ℝ) × (ℝ × ℝ) => S.value z.1 q z.2)
      (ball 0 S.innerRadius ×ˢ mergeRegion t₀ S.radius) := by
  have hd := S.isMergeDisc hq
  refine ((continuousOn_const.add ((hd.holomorphic.1.continuousOn.comp
    ((contDiff_edgeCoord (n := (∞ : ℕ∞ω))).continuous.comp continuous_snd).continuousOn
    fun z hz => mem_ball_zero_iff.2 hz.2.2))).cexp).mul
    ((continuousOn_mergedFactor (S.spec q hq.1 hq.2).2 S.bump_spec.1 S.bump_spec.2.1).mono
      (prod_mono Subset.rfl fun y hy => hy.1))

/-- Where a disc is, the centre is smaller than the size. -/
theorem norm_centre_lt {q : X} (hq : q ∈ S.level) (hx : x ∈ mergeRegion t₀ S.radius) :
    ‖H.endChart (M.centre (chartPoint (M.cover.chart (S.chart q)) x))‖ < M.size := by
  have hd := S.isMergeDisc hq
  exact (M.norm_endChart_centre (not_disjoint_iff.2 ⟨q, hd.puncture.2.1, hq.1⟩)
    (M.cover.mem_nbhd (M.chartPoint_mem
      ⟨mem_strip_of_mem_mergeRegion hd.radius.2 hx, (hd.part x hx).1⟩).1)).2

/-- **Offsets near zero are small.** -/
theorem eventually_isSmallOffset (hfin : E.Finite) :
    ∀ᶠ δ in 𝓝 (0 : Fin 2 → ℝ), S.IsSmallOffset δ := by
  obtain ⟨hρ, hρo, hρR⟩ := S.innerRadius_spec
  have hb : ∀ᶠ δ in 𝓝 (0 : Fin 2 → ℝ), ‖δ‖ < S.innerRadius :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const (by simpa using hρ)
  refine hb.and ((hfin.subset fun q hq => hq.1).eventually_all.2 fun q hq => ?_)
  set K : Set (ℝ × ℝ) := {x | x.1 ≤ 1 ∧ ‖edgeCoord t₀ x‖ ≤ S.cut.rOut}
  have hKR : K ⊆ mergeRegion t₀ S.radius := fun x hx => ⟨hx.1, hx.2.trans_lt S.cut_lt⟩
  have hK : IsCompact K := by
    refine ((isCompact_closedBall (0 : ℂ) S.cut.rOut).inter_right
      (isClosed_le continuous_const Complex.continuous_im)).image
        ((Complex.equivRealProdCLM.continuous).comp (continuous_eastPoint t₀)) |>.of_isClosed_subset
      ((isClosed_le continuous_fst continuous_const).inter
        (isClosed_le (contDiff_edgeCoord (n := (∞ : ℕ∞ω))).continuous.norm continuous_const))
      fun x hx => ⟨edgeCoord t₀ x, ⟨mem_closedBall_zero_iff.2 hx.2, edgeCoord_im_nonneg hx.1⟩, ?_⟩
    show Complex.equivRealProdCLM (eastPoint t₀ (edgeCoord t₀ x)) = x
    rw [← toC_eq_eastPoint, ContinuousLinearEquiv.apply_symm_apply]
  have hev : ∀ᶠ δ in 𝓝 (0 : Fin 2 → ℝ), ∀ x ∈ K,
      x ∈ mergeRegion t₀ S.radius → ‖S.value δ q x‖ < M.size := by
    refine hK.eventually_forall_of_forall_eventually fun x hx => ?_
    have hc := ((S.continuousOn_value hq) (0, x) ⟨mem_ball_self hρ, hKR hx⟩).norm
    have hlt : ‖S.value 0 q x‖ < M.size := by
      rw [S.value_zero hq (hKR hx)]
      exact S.norm_centre_lt hq (hKR hx)
    have h1 := hc.eventually (eventually_lt_nhds hlt)
    rw [eventually_nhdsWithin_iff] at h1
    filter_upwards [h1, continuousAt_fst.eventually_mem (ball_mem_nhds (0 : Fin 2 → ℝ) hρ)]
      with z hz hz1 hz2
    exact hz ⟨hz1, hz2⟩
  filter_upwards [hev, hb] with δ hδ hδb x hx
  by_cases hxK : x ∈ K
  · exact hδ x hxK hx
  · have hfar : S.cut.rOut ≤ ‖edgeCoord t₀ x‖ := le_of_lt (not_le.1 fun h => hxK ⟨hx.1, h⟩)
    have h0 : S.value δ q x = S.value 0 q x := by
      rw [value, value, mergedFactor_of_cutoff (hρo.le.trans hfar) (S.bump_spec.2.2 _ hfar),
        mergedFactor_of_cutoff (hρo.le.trans hfar) (S.bump_spec.2.2 _ hfar)]
    rw [h0, S.value_zero hq hx]
    exact S.norm_centre_lt hq hx

variable {S} {δ : Fin 2 → ℝ} (hδ : S.IsSmallOffset δ)
  {η : Fin M.cover.size → TR.StripSections 1 p}

include hδ in
/-- **The reading in the chart at the puncture.** -/
theorem splitCurve_mem {q z : X} (hq : q ∈ S.level) (hz : z ∈ S.disc q)
    (hw : ‖M.cover.patch (M.cover.frameChange M.centre) η (S.chart q) z‖ < M.radius) :
    let y := S.value δ q (Complex.equivRealProdCLM ((M.cover.chart (S.chart q)).toFun z)) *
      Complex.exp (scalarEquiv (M.cover.patch (M.cover.frameChange M.centre) η (S.chart q) z))
    S.splitCurve δ η z ∈ H.endChart.source ∧ H.endChart (S.splitCurve δ η z) = y ∧
      ‖y‖ < M.size * Real.exp M.radius := by
  intro y
  set w := M.cover.patch (M.cover.frameChange M.centre) η (S.chart q) z
  have hv := hδ.2 q hq _ hz.2
  have hlt : ‖y‖ < M.size * Real.exp M.radius := by
    rw [norm_mul, Complex.norm_exp]
    exact mul_lt_mul' hv.le (Real.exp_lt_exp.2
      (((Complex.re_le_norm _).trans (norm_le_pi_norm w 0)).trans_lt hw)) (Real.exp_pos _).le
      ((norm_nonneg _).trans_lt hv)
  have ht : y ∈ H.endChart.target := by
    rw [H.endChart_spec.2.2.1, mem_ball_zero_iff]
    exact hlt.trans M.east_spec.2.2.1
  rw [S.splitCurve_of_mem δ η hq hz]
  exact ⟨H.endChart.map_target ht, H.endChart.right_inv ht, hlt⟩

include hδ in
/-- **The punctures.**  For small vectors the map takes the puncture exactly at the offsets. -/
theorem splitCurve_eq_puncture_iff
    (hout : ∀ z, (∀ q ∈ S.level, z ∉ S.disc q) → (M.curve η z = H.puncture ↔ z ∈ E))
    (hw : ∀ q ∈ S.level, ∀ z ∈ S.disc q,
      ‖M.cover.patch (M.cover.frameChange M.centre) η (S.chart q) z‖ < M.radius) (z : X) :
    S.splitCurve δ η z = H.puncture ↔ z ∈ S.splitEast δ := by
  by_cases h : ∃ q ∈ S.level, z ∈ S.disc q
  · obtain ⟨q, hq, hz⟩ := h
    obtain ⟨h1, h2, -⟩ := splitCurve_mem hδ hq hz (hw q hq z hz)
    rw [S.mem_splitEast_iff hδ.1 hq hz]
    refine ⟨fun e => ?_, fun e => ?_⟩
    · rw [e, H.endChart_spec.2.1] at h2
      exact (mul_eq_zero.1 h2.symm).resolve_right (Complex.exp_ne_zero _)
    · refine H.endChart.injOn h1 H.endChart_spec.1 ?_
      rw [h2, e, zero_mul, H.endChart_spec.2.1]
  · push Not at h
    rw [S.splitCurve_of_notMem δ η h, hout z h]
    refine ⟨fun hE => .inl ⟨hE, fun hl => h z hl (S.mem_disc_self hl)⟩, ?_⟩
    rintro (⟨hE, -⟩ | ⟨q, hq, j, -, rfl⟩)
    · exact hE
    · refine absurd ?_ (h q hq)
      rw [S.disc_eq_image hq]
      refine ⟨_, ⟨le_rfl, ?_⟩, rfl⟩
      rw [edgeCoord_one, Complex.norm_real, add_sub_cancel_left]
      linarith [norm_le_pi_norm δ j, hδ.1, S.innerRadius_spec.1, S.innerRadius_spec.2.2]

variable (S) in
/-- Near a point off the discs only their outer parts are met. -/
theorem eventually_far [T2Space X] (hE : E.Finite) {z : X} (h : ∀ q ∈ S.level, z ∉ S.disc q) :
    ∀ᶠ z' in 𝓝 z, ∀ q ∈ S.level, z' ∈ S.disc q → S.cut.rOut ≤
      ‖edgeCoord t₀ (Complex.equivRealProdCLM ((M.cover.chart (S.chart q)).toFun z'))‖ := by
  set K : X → Set X := fun q => chartPoint (M.cover.chart (S.chart q)) ''
    {x | x.1 ≤ 1 ∧ ‖edgeCoord t₀ x‖ ≤ S.cut.rOut}
  have hK : ∀ q ∈ S.level, IsClosed (K q) := fun q hq => by
    have hd := S.isMergeDisc hq
    have hsub : {x : ℝ × ℝ | x.1 ≤ 1 ∧ ‖edgeCoord t₀ x‖ ≤ S.cut.rOut} ⊆
        mergeRegion t₀ S.radius := fun x hx => ⟨hx.1, hx.2.trans_lt S.cut_lt⟩
    refine (IsCompact.image_of_continuousOn ?_ ?_).isClosed
    · refine (((isCompact_closedBall (0 : ℂ) S.cut.rOut).inter_right
        (isClosed_le continuous_const Complex.continuous_im)).image
          ((Complex.equivRealProdCLM.continuous).comp (continuous_eastPoint t₀))).of_isClosed_subset
        ((isClosed_le continuous_fst continuous_const).inter
          (isClosed_le (contDiff_edgeCoord (n := (∞ : ℕ∞ω))).continuous.norm continuous_const))
        fun x hx => ⟨edgeCoord t₀ x, ⟨mem_closedBall_zero_iff.2 hx.2, edgeCoord_im_nonneg hx.1⟩,
          ?_⟩
      show Complex.equivRealProdCLM (eastPoint t₀ (edgeCoord t₀ x)) = x
      rw [← toC_eq_eastPoint, ContinuousLinearEquiv.apply_symm_apply]
    · exact (M.cover.chart (S.chart q)).continuousOn_invFun.comp
        Complex.equivRealProdCLM.symm.continuous.continuousOn fun x hx => M.mem_target
          ⟨mem_strip_of_mem_mergeRegion hd.radius.2 (hsub hx), (hd.part x (hsub hx)).1⟩
  have hfar : ∀ᶠ z' in 𝓝 z, ∀ q ∈ S.level, z' ∉ K q :=
    (hE.subset fun q (hq : q ∈ S.level) => hq.1).eventually_all.2 fun q hq =>
      (hK q hq).isOpen_compl.eventually_mem fun hz => h q hq (by
        rw [S.disc_eq_image hq]
        obtain ⟨x, hx, rfl⟩ := hz
        exact ⟨x, ⟨hx.1, hx.2.trans_lt S.cut_lt⟩, rfl⟩)
  filter_upwards [hfar] with z' hz' q hq hz
  refine le_of_lt (not_le.1 fun hle => ?_)
  exact hz' q hq ⟨_, ⟨hz.2.1, hle⟩, M.chartPoint_coord hz.1⟩

include hδ in
/-- **Continuity** in the offsets, the family and the point, where that of the model is. -/
theorem continuousAt_splitCurve (hp : 2 < p) (hp' : p ≠ ⊤)
    (hL : M.cover.IsFrame (M.cover.frameChange M.centre)) {z : X}
    (hM : ContinuousAt (fun a : (Fin M.cover.size → TR.StripSections 1 p) × X =>
      M.curve a.1 a.2) (η, z))
    (hE : E.Finite) [T2Space X]
    (hw : ∀ q ∈ S.level, z ∈ S.disc q →
      ‖M.cover.patch (M.cover.frameChange M.centre) η (S.chart q) z‖ < M.radius) :
    ContinuousAt (fun a : (Fin 2 → ℝ) × (Fin M.cover.size → TR.StripSections 1 p) × X =>
      S.splitCurve a.1 a.2.1 a.2.2) (δ, η, z) := by
  by_cases h : ∃ q ∈ S.level, z ∈ S.disc q
  · obtain ⟨q, hq, hz⟩ := h
    set C := M.cover.chart (S.chart q)
    have hN : ∀ᶠ a : (Fin 2 → ℝ) × (Fin M.cover.size → TR.StripSections 1 p) × X in
        𝓝 (δ, η, z), a.1 ∈ ball 0 S.innerRadius ∧ a.2.2 ∈ S.disc q :=
      (continuousAt_fst.eventually_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hδ.1))).and
        ((continuousAt_snd.comp continuousAt_snd).eventually_mem ((S.isOpen_disc q).mem_nhds hz))
    have hx : ContinuousAt (fun a : (Fin 2 → ℝ) × (Fin M.cover.size → TR.StripSections 1 p) × X =>
        (a.1, Complex.equivRealProdCLM (C.toFun a.2.2))) (δ, η, z) :=
      continuousAt_fst.prodMk (ContinuousAt.comp (x := (δ, η, z))
        (f := fun a : (Fin 2 → ℝ) × (Fin M.cover.size → TR.StripSections 1 p) × X => a.2.2)
        (Complex.equivRealProdCLM.continuous.continuousAt.comp
          (C.continuousOn_toFun.continuousAt (C.open_source.mem_nhds hz.1)))
        (by fun_prop))
    have hin : ∀ᶠ a : (Fin 2 → ℝ) × (Fin M.cover.size → TR.StripSections 1 p) × X in 𝓝 (δ, η, z),
        (a.1, Complex.equivRealProdCLM (C.toFun a.2.2)) ∈
          ball (0 : Fin 2 → ℝ) S.innerRadius ×ˢ mergeRegion t₀ S.radius :=
      hN.mono fun a ha => ⟨ha.1, ha.2.2⟩
    have hv0 := (S.continuousOn_value hq) (δ, Complex.equivRealProdCLM (C.toFun z))
      (mem_prod.2 ⟨mem_ball_zero_iff.2 hδ.1, hz.2⟩)
    have hlim := tendsto_nhdsWithin_iff.2 ⟨hx.tendsto, hin⟩
    have hval := hv0.tendsto.comp hlim
    have hpatch : ContinuousAt (fun a : (Fin 2 → ℝ) × (Fin M.cover.size → TR.StripSections 1 p) ×
        X =>
        M.cover.patch (M.cover.frameChange M.centre) a.2.1 (S.chart q) a.2.2) (δ, η, z) :=
      ((M.cover.continuousOn_patch hL hp hp' (S.chart q)).continuousAt
        ((isOpen_univ.prod C.open_source).mem_nhds ⟨mem_univ _, hz.1⟩)).comp' continuousAt_snd
    obtain ⟨h1, h2, -⟩ := splitCurve_mem hδ hq hz (hw q hq hz)
    have ht := H.endChart.map_source h1
    rw [h2] at ht
    have hy := hval.mul (scalarEquiv.continuous.continuousAt.comp' hpatch).cexp
    have hsymm := (H.endChart.continuousAt_symm ht).tendsto.comp hy
    rw [ContinuousAt, S.splitCurve_of_mem δ η hq hz]
    refine hsymm.congr' ?_
    filter_upwards [hN] with a ha
    exact (S.splitCurve_of_mem a.1 a.2.1 hq ha.2).symm
  · push Not at h
    refine (ContinuousAt.comp (x := (δ, η, z)) hM continuousAt_snd).congr ?_
    filter_upwards [(continuousAt_snd.comp continuousAt_snd).eventually (S.eventually_far hE h)]
      with a ha
    exact (S.splitCurve_of_far a.1 a.2.1 ha).symm

end LevelSplit

end East

end BorderedFloer.Strips
