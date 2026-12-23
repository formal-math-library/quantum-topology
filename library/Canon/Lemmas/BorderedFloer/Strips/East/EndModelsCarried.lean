/-
The chords of late maps through a collision.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.EndModelsSeparation

/-!
# The chords carried through a collision

At a split puncture the argument of a late map is continuous, between the angles of the ends of
the sheet on either side up to one and equal to them on the edge, so the map has the chord between
these ends.  Off the level it has the chord of the merged curve, so late maps carry the chords of
the sequence, the two levels at the split heights.

## Main results

* `BorderedFloer.Strips.East.LevelSplit.eventually_hasChord_split`: the chords at a split puncture.
* `BorderedFloer.Strips.East.LevelSplit.eventually_chords`: the chords of the sequence with the two
  levels apart.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Filter Metric HeegaardFloer StripCover FloerAnalysis SectorPuncture
open StableMappingClass.Moduli

noncomputable section

namespace BorderedFloer.Strips.East.LevelSplit

open Linear EuclideanHalfSpace DiscBranchedCover BorderedRiemannSurface

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [cs : ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ} {S : LevelSplit M t₀}

omit [BorderedRiemannSurface X] [CompactSpace X] in
/-- A point on the edge of a disc: its coordinate and projection. -/
theorem edgePoint_spec {q : X} (hq : q ∈ S.level) {s : ℝ} (hs : |s| < S.radius) :
    let z := chartPoint (M.cover.chart (S.chart q)) (1, t₀ + s)
    z ∈ S.disc q ∧ S.coord q z = s ∧ z ∈ (𝓡∂ 2).boundary X ∧
      v z = 1 + (t₀ + s : ℝ) * Complex.I := by
  intro z
  have hd := S.isMergeDisc hq
  have hx : ((1 : ℝ), t₀ + s) ∈ mergeRegion t₀ S.radius := by
    refine ⟨le_rfl, ?_⟩
    rw [edgeCoord_one, add_sub_cancel_left, Complex.norm_real]
    exact hs
  obtain ⟨h1, h2⟩ :=
    M.chartPoint_mem ⟨mem_strip_of_mem_mergeRegion hd.radius.2 hx, (hd.part _ hx).1⟩
  have hz : z ∈ S.disc q := (S.disc_eq_image hq).symm.subset ⟨_, hx, rfl⟩
  have he : Complex.equivRealProdCLM ((M.cover.chart (S.chart q)).toFun z) = (1, t₀ + s) := by
    rw [h2, ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨hz, ?_, (S.mem_boundary_iff_edge hq hz).2 (congrArg Prod.fst he), ?_⟩
  · rw [coord, he, edgeCoord_one, add_sub_cancel_left]
  · rw [(hd.part _ hx).2, Complex.equivRealProdCLM_symm_apply]
    simp

omit [BorderedRiemannSurface X] [CompactSpace X] in
/-- The coordinate determines the point of a disc. -/
theorem injOn_coord {q : X} : InjOn (S.coord q) (S.disc q) := fun z hz w hw h => by
  rw [← M.chartPoint_coord hz.1, ← M.chartPoint_coord hw.1]
  congr 1
  rw [← ContinuousLinearEquiv.apply_symm_apply Complex.equivRealProdCLM
      (Complex.equivRealProdCLM ((M.cover.chart (S.chart q)).toFun z)),
    ← ContinuousLinearEquiv.apply_symm_apply Complex.equivRealProdCLM
      (Complex.equivRealProdCLM ((M.cover.chart (S.chart q)).toFun w)),
    toC_eq_eastPoint t₀, toC_eq_eastPoint t₀]
  exact congrArg (fun e => Complex.equivRealProdCLM (eastPoint t₀ e)) h

omit [BorderedRiemannSurface X] [CompactSpace X] in
/-- The points on the edge of a disc depend continuously on their coordinate. -/
theorem continuousAt_edgePoint {q : X} (hq : q ∈ S.level) {s : ℝ} (hs : |s| < S.radius) :
    ContinuousAt (fun s : ℝ => chartPoint (M.cover.chart (S.chart q)) ((1 : ℝ), t₀ + s)) s := by
  have hd := S.isMergeDisc hq
  set C := M.cover.chart (S.chart q)
  have hmem : ∀ᶠ r : ℝ in 𝓝 s, Complex.equivRealProdCLM.symm ((1 : ℝ), t₀ + r) ∈ C.target := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hs] with r hr
    have hx : ((1 : ℝ), t₀ + r) ∈ mergeRegion t₀ S.radius := by
      refine ⟨le_rfl, ?_⟩
      rw [edgeCoord_one, add_sub_cancel_left, Complex.norm_real]
      exact hr
    exact M.mem_target ⟨mem_strip_of_mem_mergeRegion hd.radius.2 hx, (hd.part _ hx).1⟩
  have hc : ContinuousAt (fun r : ℝ => Complex.equivRealProdCLM.symm ((1 : ℝ), t₀ + r)) s := by
    fun_prop
  show Tendsto _ _ _
  exact (C.continuousOn_invFun _ hmem.self_of_nhds).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨hc, hmem⟩)

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))
  (hfin : E.Finite) (hp : 2 < p) (hp' : p ≠ ⊤)
  {η₀ : Fin M.cover.size → TR.StripSections 1 p}
  (hη₀ : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ < M.radius)
  {δ : ℕ → Fin 2 → ℝ} {η : ℕ → Fin M.cover.size → TR.StripSections 1 p}
  (hδ : Tendsto δ atTop (𝓝 0)) (hη : Tendsto η atTop (𝓝 η₀))
  {ρ σ : Finset (Fin (4 * k) × Fin (4 * k))} {pt md tp : X → Fin (4 * k)}
  (hS : S.IsSplitAlong ρ σ pt md tp) (hord : ∀ n, δ n 0 < δ n 1)
  {P₀ : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {Pn : ℕ → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface}
  {b : ℕ → M.data.Parameter}
  (hU : IsPerturbation H M.data V P₀ u Pm Pp (fun n => S.splitEast (δ n)) Pn b
    (fun n => S.splitCurve (δ n) (η n)))
  {x y : H.Generator} {ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  (hR : IsEmbeddedReference H M.data x y ρs' Pm Pp E u)

include hfin hp hp' hη₀ hδ hη hS hord hU hR in
/-- **The chords at a split puncture**, between the ends of its sheet on either side. -/
theorem eventually_hasChord_split {q : X} (hq : q ∈ S.level) {j : Fin 2} (hj : S.exps q j ≠ 0) :
    ∀ᶠ n in atTop, H.HasChord (S.splitCurve (δ n) (η n))
      (chartPoint (M.cover.chart (S.chart q)) (1, t₀ + δ n j))
      (![(pt q, md q), (md q, tp q)] j) := by
  have hπ := Real.pi_pos
  have hd := S.isMergeDisc hq
  obtain ⟨ha, hb₁, hb₀⟩ := hS.angles q hq
  have hκ := (S.spec q hq.1 hq.2).2
  set c : Fin (4 * k) × Fin (4 * k) := ![(pt q, md q), (md q, tp q)] j with hc
  have hlt : c.1 < c.2 := by
    obtain ⟨h₁, h₂⟩ := hS.order q hq
    fin_cases j
    · refine h₁.lt_of_ne fun e => hj ?_
      have e' : H.angle (pt q) = H.angle (md q) := congrArg H.angle e
      simpa [sub_eq_zero.2 e', hπ.ne'] using hb₀
    · refine h₂.lt_of_ne fun e => hj ?_
      have e' : H.angle (md q) = H.angle (tp q) := congrArg H.angle e
      simpa [sub_eq_zero.2 e', hπ.ne'] using hb₁
  -- the neighbourhoods and the late terms
  obtain ⟨K, hK⟩ := eventually_splitCurve_exp hv hbd hfin hp hp' hη₀ hδ hη hq
  have hV : ∀ᶠ a : ℕ × X in atTop ×ˢ 𝓝 q, S.splitCurve (δ a.1) (η a.1) a.2 ∈ V :=
    (hU.tendsto q).eventually ((hR.eq_puncture_iff q).2 hq.1 ▸ hU.split.1)
  obtain ⟨pa, hpa, pb, hpb, hP⟩ := eventually_prod_iff.1
    (((hK (1 / 2) (by norm_num) 1 one_pos).and (hV.and (eventually_small hv hbd hfin hp hp' hη₀ hδ
      hη hq))))
  have hzj : Tendsto (fun n => chartPoint (M.cover.chart (S.chart q)) (1, t₀ + δ n j)) atTop
      (𝓝 q) := by
    have h := (continuousAt_edgePoint hq (show |(0 : ℝ)| < S.radius by
      simpa using hd.radius.1)).tendsto.comp (((continuous_apply j).tendsto _).comp hδ)
    have hq0 : chartPoint (M.cover.chart (S.chart q)) (1, t₀ + (0 : ℝ)) = q := by
      obtain ⟨h1, h2, -⟩ := edgePoint_spec hq (s := 0) (by simpa using hd.radius.1)
      refine (hd.east _ ⟨le_rfl, by simp [edgeCoord_one, hd.radius.1]⟩).2 ?_
      simp [edgeCoord_one]
    rw [hq0] at h
    exact h
  filter_upwards [hpa, hzj.eventually (eventually_eventually_nhds.2 hpb),
    hU.tendsto_param.eventually (M.data.eventually_exists_adapted hR.isStripMap),
    hU.tendsto_param.eventually M.data.eventually_regular,
    hδ.eventually (ball_mem_nhds (0 : Fin 2 → ℝ) hd.radius.1)] with n hn hzn hC hreg hδR
  set zj := chartPoint (M.cover.chart (S.chart q)) (1, t₀ + δ n j) with hzjdef
  have hR' : ∀ i, |δ n i| < S.radius := fun i =>
    (norm_le_pi_norm (δ n) i).trans_lt (mem_ball_zero_iff.1 hδR)
  obtain ⟨hzd', hzc', hzb', -⟩ := edgePoint_spec hq (hR' j)
  have hzd : zj ∈ S.disc q := hzd'
  have hzc : S.coord q zj = (δ n j : ℂ) := hzc'
  have hzb : zj ∈ (𝓡∂ 2).boundary X := hzb'
  have hzE : zj ∈ S.splitEast (δ n) := .inr ⟨q, hq, j, hj, rfl⟩
  set U := S.splitCurve (δ n) (η n)
  set W := S.remainder (η n) q
  set θ : X → ℝ := fun z => S.angle q +
    ∑ i, S.exps q i * (upperLog (S.coord q z - δ n i)).im + (W z).im
  -- the other logarithm is nearly constant
  set o : Fin 2 := 1 - j
  have hoj : δ n j - δ n o ≠ 0 := by
    have := hord n
    fin_cases j <;> simp [o, sub_ne_zero, this.ne, this.ne']
  set lim : ℝ := (upperLog ((δ n j - δ n o : ℝ) : ℂ)).im
  have hlim : lim = if δ n j < δ n o then π else 0 := by
    simp only [lim]
    split_ifs with h
    · exact upperLog_im_of_neg (by simp) (by simpa using h)
    · exact upperLog_im_of_pos (by simp) (by
        simpa using lt_of_le_of_ne (not_lt.1 h) fun e => hoj (by linarith))
  have hcases : (j = 0 ∧ o = 1 ∧ c = (pt q, md q) ∧ lim = π) ∨
      (j = 1 ∧ o = 0 ∧ c = (md q, tp q) ∧ lim = 0) := by
    obtain rfl | rfl : j = 0 ∨ j = 1 := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) j
    · exact .inl ⟨rfl, rfl, rfl, hlim.trans (if_pos (hord n))⟩
    · exact .inr ⟨rfl, rfl, rfl, hlim.trans (if_neg (hord n).not_gt)⟩
  have hother : ∀ᶠ z in 𝓝 zj, ‖S.coord q z - (δ n j : ℂ)‖ < |δ n j - δ n o| ∧
      |S.exps q o * (upperLog (S.coord q z - δ n o)).im - S.exps q o * lim| < 1 / 2 := by
    have hco : ContinuousAt (S.coord q) zj :=
      (contDiff_edgeCoord (n := (∞ : ℕ∞ω))).continuous.continuousAt.comp
        (Complex.equivRealProdCLM.continuous.continuousAt.comp
          ((M.cover.chart _).continuousOn_toFun.continuousAt
            ((M.cover.chart _).open_source.mem_nhds hzd.1)))
    refine ((hco.sub continuousAt_const).norm.eventually_lt continuousAt_const ?_).and ?_
    · rw [Pi.sub_apply, hzc, sub_self, norm_zero]
      exact abs_pos.2 hoj
    · have hl : ContinuousAt (fun z => upperLog (S.coord q z - δ n o)) zj := by
        refine ContinuousAt.comp (x := zj) (g := upperLog) (f := fun z => S.coord q z - (δ n o : ℂ))
          (differentiableAt_upperLog ?_ ?_).continuousAt (hco.sub continuousAt_const)
        · rw [hzc]; simp
        · rw [hzc, ← Complex.ofReal_sub, Complex.ofReal_ne_zero]
          exact hoj
      refine (((Complex.continuous_im.continuousAt.comp hl).const_mul _).sub
        continuousAt_const).abs.eventually_lt continuousAt_const ?_
      simp only [Pi.sub_apply, Function.comp_apply, lim]
      rw [hzc, Complex.ofReal_sub, sub_self, abs_zero]
      norm_num
  set N := {z | ∀ᶠ w in 𝓝 z, pb w} ∩ {z | ∀ᶠ w in 𝓝 z,
    ‖S.coord q w - (δ n j : ℂ)‖ < |δ n j - δ n o| ∧
      |S.exps q o * (upperLog (S.coord q w - δ n o)).im - S.exps q o * lim| < 1 / 2}
  have hN : N ∈ 𝓝 zj := inter_mem
    (isOpen_setOfPred_eventually_nhds.mem_nhds hzn)
    (isOpen_setOfPred_eventually_nhds.mem_nhds hother)
  have hdata : ∀ z ∈ N, z ∈ S.disc q ∧ U z ∈ V ∧ U z ∈ H.endChart.source ∧
      0 ≤ (S.coord q z).im ∧ |(W z).im| < 1 / 2 ∧
      (z ≠ zj → z ∉ S.splitEast (δ n) ∧ (∀ i, S.coord q z ≠ δ n i) ∧
        H.endChart (U z) = Complex.exp ((S.angle q : ℂ) * Complex.I +
          ∑ i, (S.exps q i : ℂ) * upperLog (S.coord q z - δ n i) + W z)) ∧
      |S.exps q o * (upperLog (S.coord q z - δ n o)).im - S.exps q o * lim| < 1 / 2 := by
    intro z hz
    obtain ⟨⟨hzq, him, -, -, -, hW, hform⟩, hzV, -, hsm, hw⟩ := hP hn hz.1.self_of_nhds
    obtain ⟨hr, hl⟩ := hz.2.self_of_nhds
    refine ⟨hzq, hzV, (splitCurve_mem hsm hq hzq hw).1, him, hW, fun hne => ?_, hl⟩
    have hne' : ∀ i, S.coord q z ≠ δ n i := fun i e => by
      rcases eq_or_ne i j with rfl | hij
      · exact hne (injOn_coord hzq hzd (e.trans hzc.symm))
      · have hio : i = o := (by decide : ∀ i j : Fin 2, i ≠ j → i = 1 - j) i j hij
        rw [e, hio, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at hr
        exact lt_irrefl _ hr
    have hnE : z ∉ S.splitEast (δ n) := fun hE => by
      obtain ⟨i, -, e⟩ :=
        (S.value_eq_zero_iff hsm.1 q _).1 ((S.mem_splitEast_iff hsm.1 hq hzq).1 hE)
      exact hne' i e
    exact ⟨hnE, hne', (hform hnE).2⟩
  have hbdry : ∀ z ∈ N \ {zj}, z ∈ (𝓡∂ 2).boundary X → ∃ s : ℝ, S.coord q z = s ∧
      θ z = H.angle (if s < δ n 0 then pt q else if s < δ n 1 then md q else tp q) := by
    rintro z ⟨hz, hne⟩ hzb'
    obtain ⟨hzq, -, -, -, -, hform, -⟩ := hdata z hz
    obtain ⟨-, hne', -⟩ := hform hne
    set x := Complex.equivRealProdCLM ((M.cover.chart (S.chart q)).toFun z)
    have hx1 : ((1 : ℝ), x.2) = x := Prod.ext ((S.mem_boundary_iff_edge hq hzq).1 hzb').symm rfl
    have he : S.coord q z = ((x.2 - t₀ : ℝ) : ℂ) := by
      show edgeCoord t₀ x = _
      conv_lhs => rw [← hx1, edgeCoord_one]
    refine ⟨x.2 - t₀, he, ?_⟩
    rw [← hS.angle_eq hq (hord n), Finset.mul_sum]
    simp only [θ, W, remainder_im_eq_zero hv hbd hp' (η n) hq hzq hzb', add_zero]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : x.2 - t₀ ≠ δ n i := fun e => hne' i (he.trans (congrArg _ e))
    rw [he, ← Complex.ofReal_sub]
    rcases lt_or_gt_of_ne hi with h | h
    · rw [upperLog_im_of_neg (by simp) (by simpa using h), if_pos h, mul_comm]
    · rw [upperLog_im_of_pos (by simp) (by simpa using h), if_neg h.not_gt, mul_zero, mul_zero]
  have hθc : ContinuousOn θ (N \ {zj}) := by
    intro z hz
    obtain ⟨hzq, -, -, him, -, hform, -⟩ := hdata z hz.1
    obtain ⟨-, hne', -⟩ := hform hz.2
    have hco : ContinuousAt (S.coord q) z :=
      (contDiff_edgeCoord (n := (∞ : ℕ∞ω))).continuous.continuousAt.comp
        (Complex.equivRealProdCLM.continuous.continuousAt.comp
          ((M.cover.chart _).continuousOn_toFun.continuousAt
            ((M.cover.chart _).open_source.mem_nhds hzq.1)))
    refine (ContinuousAt.add (continuousAt_const.add (tendsto_finsetSum _ fun i _ => ?_))
      (Complex.continuous_im.continuousAt.comp
        ((continuousAt_remainder hv hbd hp hp' (η n) hq hzq).comp
          (f := fun z : X => (η n, z)) (x := z)
          (continuous_const.prodMk continuous_id).continuousAt))).continuousWithinAt
    exact continuousAt_const.mul (Complex.continuous_im.continuousAt.comp
      (ContinuousAt.comp (x := z) (g := upperLog) (f := fun w => S.coord q w - (δ n i : ℂ))
        (differentiableAt_upperLog (by simpa using him) (sub_ne_zero.2 (hne' i))).continuousAt
        (hco.sub continuousAt_const)))
  have hθb : ∀ z ∈ N \ {zj}, H.endChart (U z) ≠ 0 ∧
      H.endChart (U z) = (‖H.endChart (U z)‖ : ℂ) * Complex.exp ((θ z : ℂ) * Complex.I) ∧
      θ z ∈ Icc (H.angle c.2 - 1) (H.angle c.1 + 1) := fun z hz => by
    obtain ⟨-, -, -, him, hW, hform, hl⟩ := hdata z hz.1
    obtain ⟨-, -, hval⟩ := hform hz.2
    refine ⟨hval ▸ Complex.exp_ne_zero _, ?_, ?_⟩
    · rw [hval, Complex.norm_exp]
      conv_lhs => rw [← Complex.re_add_im ((S.angle q : ℂ) * Complex.I +
        ∑ i, (S.exps q i : ℂ) * upperLog (S.coord q z - δ n i) + W z), Complex.exp_add,
        ← Complex.ofReal_exp]
      congr 3
      simp [θ]
    · have hown := upperLog_im_mem (z := S.coord q z - δ n j) (by simpa using him)
      have h1 := mul_nonneg (hκ j) hown.1
      have h2 := mul_le_mul_of_nonneg_left hown.2 (hκ j)
      obtain ⟨l1, l2⟩ := abs_lt.1 hl
      obtain ⟨w1, w2⟩ := abs_lt.1 hW
      rw [mul_comm π] at hb₀ hb₁
      simp only [θ, Fin.sum_univ_two, mem_Icc]
      rcases hcases with ⟨hj', ho', hc', hl'⟩ | ⟨hj', ho', hc', hl'⟩ <;>
        rw [ho', hl'] at l1 l2 <;> rw [hj'] at h1 h2 <;> rw [hc'] <;>
        constructor <;> linarith
  have hθends : ∀ U' ∈ 𝓝 zj, ∀ a', a' = c.1 ∨ a' = c.2 →
      ∃ r ∈ (U' ∩ N ∩ (𝓡∂ 2).boundary X) \ {zj}, θ r = H.angle a' := fun U' hU' a' ha' => by
    have hcont := continuousAt_edgePoint hq (hR' j)
    have hev : ∀ᶠ s : ℝ in 𝓝 (δ n j),
        chartPoint (M.cover.chart (S.chart q)) (1, t₀ + s) ∈ U' ∩ N ∧
          |s - δ n j| < |δ n j - δ n o| ∧ |s| < S.radius :=
      (hcont.eventually_mem (inter_mem hU' hN)).and
        (((continuous_id.sub continuous_const).abs.continuousAt.eventually_lt continuousAt_const
          (by simpa using abs_pos.2 hoj)).and
          (continuous_abs.continuousAt.eventually_lt continuousAt_const (hR' j)))
    have hpick : ∀ (F : Filter ℝ) [F.NeBot], F ≤ 𝓝 (δ n j) → ∀ Q : ℝ → Prop, (∀ᶠ s in F, Q s) →
        ∃ s, Q s ∧ (s ≠ δ n j → ∃ r ∈ (U' ∩ N ∩ (𝓡∂ 2).boundary X) \ {zj},
          θ r = H.angle (if s < δ n 0 then pt q else if s < δ n 1 then md q else tp q) ∧
            |s - δ n j| < |δ n j - δ n o|) := fun F _ hF Q hQ => by
      obtain ⟨s, ⟨⟨hsU, hsd, hsR⟩, hQs⟩⟩ := ((hev.filter_mono hF).and hQ).exists
      refine ⟨s, hQs, fun hne => ?_⟩
      obtain ⟨h1, h2, h3, -⟩ := edgePoint_spec hq hsR
      have hne' : chartPoint (M.cover.chart (S.chart q)) (1, t₀ + s) ≠ zj := fun e => hne (by
        have := congrArg (S.coord q) e
        rw [h2, hzc] at this
        exact_mod_cast this)
      refine ⟨_, ⟨⟨hsU, h3⟩, hne'⟩, ?_, hsd⟩
      obtain ⟨s', hs', hθ⟩ := hbdry _ ⟨hsU.2, hne'⟩ h3
      obtain rfl : s = s' := by exact_mod_cast h2.symm.trans hs'
      exact hθ
    have hord' := hord n
    have hside : ∀ (below : Bool), ∃ r ∈ (U' ∩ N ∩ (𝓡∂ 2).boundary X) \ {zj},
        θ r = H.angle (if below then c.1 else c.2) := fun below => by
      cases below
      · obtain ⟨s, hQ, hs⟩ := hpick (𝓝[>] (δ n j)) nhdsWithin_le_nhds (fun s => δ n j < s)
          self_mem_nhdsWithin
        obtain ⟨r, hr, hθr, hsd⟩ := hs hQ.ne'
        refine ⟨r, hr, hθr.trans (congrArg _ ?_)⟩
        rw [abs_of_pos (sub_pos.2 hQ)] at hsd
        rcases hcases with ⟨hj', ho', hc', -⟩ | ⟨hj', ho', hc', -⟩ <;> rw [hj', ho'] at hsd <;>
          rw [hj'] at hQ <;> rw [hc']
        · rw [abs_of_neg (by linarith)] at hsd
          rw [if_neg hQ.not_gt, if_pos (by linarith)]
          rfl
        · rw [if_neg (by linarith), if_neg hQ.not_gt]
          rfl
      · obtain ⟨s, hQ, hs⟩ := hpick (𝓝[<] (δ n j)) nhdsWithin_le_nhds (fun s => s < δ n j)
          self_mem_nhdsWithin
        obtain ⟨r, hr, hθr, hsd⟩ := hs hQ.ne
        refine ⟨r, hr, hθr.trans (congrArg _ ?_)⟩
        rw [abs_of_neg (sub_neg.2 hQ)] at hsd
        rcases hcases with ⟨hj', ho', hc', -⟩ | ⟨hj', ho', hc', -⟩ <;> rw [hj', ho'] at hsd <;>
          rw [hj'] at hQ <;> rw [hc']
        · rw [if_pos hQ]
          rfl
        · rw [abs_of_pos (by linarith)] at hsd
          rw [if_neg (by linarith), if_pos hQ]
          rfl
    rcases ha' with rfl | rfl
    · obtain ⟨r, hr, h4⟩ := hside true
      exact ⟨r, hr, by simpa using h4⟩
    · obtain ⟨r, hr, h4⟩ := hside false
      exact ⟨r, hr, by simpa using h4⟩
  have hθr : ∀ z ∈ N \ {zj}, z ∈ (𝓡∂ 2).boundary X → θ z ∈ range H.angle := fun z hz hzb' =>
    let ⟨_, _, hs⟩ := hbdry z hz hzb'
    ⟨_, hs.symm⟩
  obtain ⟨C, hAd, hvC⟩ := hC
  let : ChartedSpace (EuclideanHalfSpace 2) X := cs
  have hiff := fun r => @IsAdapted.mem_boundary_iff X _ C cs inferInstance _ hAd r
  have hsurf : @BorderedRiemannSurface X _ C := @IsAdapted.surface X _ C cs _ hAd
  refine hasChord_congr hiff (@hasChord_of_argument k Z H X _ C hsurf U zj c hlt ((hiff zj).2 hzb)
    (hU.continuous n) ((hU.eq_puncture_iff n zj).2 hzE) N hN θ hθc (fun z hz => (hdata z hz).2.2.1)
    hθb (fun z hz hzb' => hθr z hz ((hiff z).1 hzb'))
    (fun U' hU' a' ha' => ?_) fun e' he' z hz ht hzN => ?_)
  · obtain ⟨r, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := hθends U' hU' a' ha'
    exact ⟨r, ⟨⟨h1, (hiff r).2 h2⟩, h3⟩, h4⟩
  · obtain ⟨-, hzV, hs, -⟩ := hdata _ hzN
    have hnP : param e' z ∉ Pm ∪ Pp := fun h => hz.ne' (by
      have h1 := (@coord_im_eq_zero_iff X _ C _ _ he' _
        (param_mem_source e' ⟨hz.le, ht⟩)).2 (@IsStripMap.subset_boundary X _ C _ _ _ hvC _ h)
      rwa [coord_param e' ⟨hz.le, ht⟩] at h1)
    exact EastInfinity.differentiableAt_endChart_comp_of_eq (J := Pn n) (U := U ∘ param e')
      ((hU.solvesAt n _).contMDiffAt_adapted hAd he' hz ht)
      (((hU.split.2.2 n).2 _ (@IsStripMap.strip X _ C _ _ _ hvC _ hnP)).2 _ hzV)
      ((hU.solvesAt n _).equation_adapted hR.isStripMap hreg hAd he' hz ht) hs

omit [TopologicalSpace X] cs [BorderedRiemannSurface X] [CompactSpace X] in
/-- Off the two levels the merged list carries the sets of the sequence. -/
private theorem getElem_merged {α : Type*} {ρs : List α} {l : ℕ} (hl : l + 1 < ρs.length) {J : α}
    {i : ℕ} (hi : i < ρs.length) (h1 : i ≠ l) (h2 : i ≠ l + 1)
    (h : (if i ≤ l then i else i - 1) < (ρs.take l ++ J :: ρs.drop (l + 2)).length) :
    (ρs.take l ++ J :: ρs.drop (l + 2))[if i ≤ l then i else i - 1] = ρs[i] := by
  have hlt : l ≤ ρs.length := by omega
  by_cases hil : i ≤ l
  · simp only [if_pos hil]
    rw [List.getElem_append_left (by rw [List.length_take_of_le hlt]; omega), List.getElem_take]
  · simp only [if_neg hil]
    rw [List.getElem_append_right (by rw [List.length_take_of_le hlt]; omega)]
    simp only [List.length_take_of_le hlt]
    rw [List.getElem_cons, dif_neg (by omega), List.getElem_drop]
    congr 1
    omega

/-- Heights moved by offsets tending to zero stay in order. -/
private theorem eventually_strictMono_offsets {N m l : ℕ} {t : Fin m → ℝ} (ht : StrictMono t)
    {δ : ℕ → Fin 2 → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (hord : ∀ n, δ n 0 < δ n 1)
    (old : Fin N → Fin m)
    (hold : ∀ i j, i < j → old i < old j ∨ old i = old j ∧ (i : ℕ) = l ∧ (j : ℕ) = l + 1) :
    ∀ᶠ n in atTop, StrictMono fun i : Fin N =>
      t (old i) + if (i : ℕ) = l then δ n 0 else if (i : ℕ) = l + 1 then δ n 1 else 0 := by
  have hT : ∀ c : Fin N, Tendsto (fun n =>
      t (old c) + if (c : ℕ) = l then δ n 0 else if (c : ℕ) = l + 1 then δ n 1 else 0)
      atTop (𝓝 (t (old c))) := fun c => by
    have hc : ∀ j : Fin 2, Tendsto (fun n => t (old c) + δ n j) atTop (𝓝 (t (old c))) := fun j => by
      simpa using tendsto_const_nhds.add (((continuous_apply j).tendsto _).comp hδ)
    split_ifs
    exacts [hc 0, hc 1, by simp]
  have hpair : ∀ c : {c : Fin N × Fin N // c.1 < c.2}, ∀ᶠ n in atTop,
      (t (old c.1.1) + if (c.1.1 : ℕ) = l then δ n 0 else
        if (c.1.1 : ℕ) = l + 1 then δ n 1 else 0) <
      t (old c.1.2) + if (c.1.2 : ℕ) = l then δ n 0 else
        if (c.1.2 : ℕ) = l + 1 then δ n 1 else 0 := fun ⟨(i, j), hij⟩ => by
    rcases hold i j hij with h | ⟨h, hi, hj⟩
    · exact (hT i).eventually_lt (hT j) (ht h)
    · exact .of_forall fun n => by simpa [h, hi, hj] using hord n
  filter_upwards [eventually_all.2 hpair] with n hn i j hij using hn ⟨(i, j), hij⟩

omit [BorderedRiemannSurface X] [CompactSpace X] in
include hR hS in
/-- **The labelling by the levels of the sequence**, from the chords of a map at the punctures. -/
private theorem exists_labels {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {l : ℕ}
    (hl : l + 1 < ρs.length) (hρ : ρ = ρs[l]) (hσ : σ = ρs[l + 1])
    {J : Finset (Fin (4 * k) × Fin (4 * k))}
    (hL : ρs' = ρs.take l ++ J :: ρs.drop (l + 2)) {t : Fin ρs'.length → ℝ}
    {lab : E → Fin ρs'.length × (Fin (4 * k) × Fin (4 * k))} (ht : StrictMono t)
    (hlab : BijOn lab univ {c | c.2 ∈ ρs'[(c.1 : ℕ)]'c.1.isLt})
    (hch : ∀ q : E, v q = 1 + t (lab q).1 * Complex.I ∧ H.HasChord u q (lab q).2)
    (hlL : l < ρs'.length) (ht₀ : t ⟨l, hlL⟩ = t₀) {d : Fin 2 → ℝ} (hsR : ∀ j, |d j| < S.radius)
    (old : Fin ρs.length → Fin ρs'.length)
    (holdEq : ∀ i : Fin ρs.length, (old i : ℕ) = if (i : ℕ) ≤ l then (i : ℕ) else (i : ℕ) - 1)
    (T : Fin ρs.length → ℝ) (hTn : StrictMono T)
    (hT : ∀ i : Fin ρs.length,
      T i = t (old i) + if (i : ℕ) = l then d 0 else if (i : ℕ) = l + 1 then d 1 else 0)
    {f : X → H.Surface}
    (hsplit : ∀ q : E, (q : X) ∈ S.level → ∀ j, S.exps q j ≠ 0 →
      H.HasChord f (chartPoint (M.cover.chart (S.chart q)) (1, t₀ + d j))
        (![(pt q, md q), (md q, tp q)] j))
    (hkeep : ∀ q : E, (q : X) ∉ S.level → H.HasChord f q (lab q).2) :
    ∃ lab' : S.splitEast d → Fin ρs.length × (Fin (4 * k) × Fin (4 * k)),
      BijOn lab' univ {c | c.2 ∈ ρs[(c.1 : ℕ)]'c.1.isLt} ∧ ∀ z : S.splitEast d,
        (z : X) ∈ (𝓡∂ 2).boundary X ∧ v z = 1 + T (lab' z).1 * Complex.I ∧
          H.HasChord f z (lab' z).2 := by
  classical
  have hlen : ρs'.length + 1 = ρs.length := by simp [hL]; omega
  have hold : ∀ i : Fin ρs.length, (i : ℕ) ≠ l → (i : ℕ) ≠ l + 1 →
      ρs'[(old i : ℕ)] = ρs[(i : ℕ)] ∧ (old i : ℕ) ≠ l := fun i h1 h2 => by
    refine ⟨?_, by rw [holdEq]; split_ifs <;> omega⟩
    simp only [holdEq]
    exact (List.getElem_of_eq hL _).trans (getElem_merged hl i.2 h1 h2 _)
  have hlevel : ∀ q : E, (q : X) ∈ S.level ↔ (lab q).1 = ⟨l, hlL⟩ := fun q =>
    ⟨fun h => ht.injective (by simpa [ht₀] using congrArg Complex.im ((hch q).1.symm.trans h.2)),
      fun h => ⟨q.2, by rw [(hch q).1, h, ht₀]⟩⟩
  have hexps : ∀ q ∈ S.level, (S.exps q 0 ≠ 0 ↔ pt q ≠ md q) ∧ (S.exps q 1 ≠ 0 ↔ md q ≠ tp q) :=
    fun q hq => by
    obtain ⟨-, hb₁, hb₀⟩ := hS.angles q hq
    have key : ∀ (e : ℝ) (a a' : Fin (4 * k)), π * e = H.angle a - H.angle a' →
        (e ≠ 0 ↔ a ≠ a') := fun e a a' h => by
      rw [ne_eq, ne_eq, ← H.angle_spec.1.injective.eq_iff, ← sub_eq_zero (a := H.angle a), ← h]
      simp [Real.pi_pos.ne']
    exact ⟨key _ _ _ hb₀, key _ _ _ hb₁⟩
  set pt' : X → Fin 2 → X := fun q j => chartPoint (M.cover.chart (S.chart q)) (1, t₀ + d j)
  have hinj : ∀ {q q' : X} {j : Fin 2}, q ∈ S.level → q' ∈ S.level → pt' q j = pt' q' j → q = q' :=
    fun {q q' j} hq hq' e => S.eq_of_mem_disc hq hq' (edgePoint_spec hq (hsR j)).1
      (by
        show pt' q j ∈ _
        rw [e]
        exact (edgePoint_spec hq' (hsR j)).1)
  -- the point of a label
  let R : X → Fin ρs.length × (Fin (4 * k) × Fin (4 * k)) → Prop := fun z c =>
    ((c.1 : ℕ) = l ∧ ∃ q ∈ S.level, pt q ≠ md q ∧ (pt q, md q) = c.2 ∧ z = pt' q 0) ∨
    ((c.1 : ℕ) = l + 1 ∧ ∃ q ∈ S.level, md q ≠ tp q ∧ (md q, tp q) = c.2 ∧ z = pt' q 1) ∨
    ((c.1 : ℕ) ≠ l ∧ (c.1 : ℕ) ≠ l + 1 ∧ ∃ q : E, lab q = (old c.1, c.2) ∧ z = q)
  have hval : ∀ z c, R z c → z ∈ (𝓡∂ 2).boundary X ∧ v z = 1 + (T c.1 : ℝ) * Complex.I := by
    rintro z ⟨i, e⟩ (⟨hi, q, hq, -, -, rfl⟩ | ⟨hi, q, hq, -, -, rfl⟩ | ⟨hi, hi', q, hq, rfl⟩) <;>
      simp only at hi ⊢
    · obtain ⟨-, -, h1, h2⟩ := edgePoint_spec hq (hsR 0)
      refine ⟨h1, h2.trans ?_⟩
      simp [hT, show old i = ⟨l, hlL⟩ from Fin.ext (by simp [holdEq, hi]), hi, ht₀]
    · obtain ⟨-, -, h1, h2⟩ := edgePoint_spec hq (hsR 1)
      refine ⟨h1, h2.trans ?_⟩
      simp [hT, show old i = ⟨l, hlL⟩ from Fin.ext (by simp [holdEq, hi]), hi, ht₀]
    · exact ⟨hR.punctures.2.1 (.inr q.2), (hch q).1.trans (by simp [hT, hi, hi', hq])⟩
  have hmem : ∀ z c, R z c → z ∈ S.splitEast d ∧ c.2 ∈ ρs[(c.1 : ℕ)] ∧
      H.HasChord f z c.2 := by
    rintro z ⟨i, e⟩ (⟨hi, q, hq, hne, rfl, rfl⟩ | ⟨hi, q, hq, hne, rfl, rfl⟩ |
      ⟨hi, hi', q, hq, rfl⟩) <;> simp only at hi ⊢
    · refine ⟨.inr ⟨q, hq, 0, (hexps q hq).1.2 hne, rfl⟩, ?_,
        hsplit ⟨q, hq.1⟩ hq 0 ((hexps q hq).1.2 hne)⟩
      simp only [hi, ← hρ]
      exact (hS.lower _).2 ⟨q, hq, hne, rfl⟩
    · refine ⟨.inr ⟨q, hq, 1, (hexps q hq).2.2 hne, rfl⟩, ?_,
        hsplit ⟨q, hq.1⟩ hq 1 ((hexps q hq).2.2 hne)⟩
      simp only [hi, ← hσ]
      exact (hS.upper _).2 ⟨q, hq, hne, rfl⟩
    · have hql : (q : X) ∉ S.level := fun h => (hold i hi hi').2 (by
        have h' := (hlevel q).1 h
        rw [hq] at h'
        exact congrArg Fin.val h')
      refine ⟨.inl ⟨q.2, hql⟩, ?_, ?_⟩
      · have h := hlab.mapsTo (mem_univ q)
        simp only [hq, mem_ofPred] at h
        simpa [(hold i hi hi').1] using h
      · simpa [hq] using hkeep q hql
  have htotal : ∀ z ∈ S.splitEast d, ∃ c, R z c := by
    rintro z (⟨hz, hzl⟩ | ⟨q, hq, j, hj, rfl⟩)
    · have hne : ((lab ⟨z, hz⟩).1 : ℕ) ≠ l := fun h => hzl ((hlevel ⟨z, hz⟩).2 (Fin.ext h))
      have hlt := (lab ⟨z, hz⟩).1.2
      refine ⟨(⟨if ((lab ⟨z, hz⟩).1 : ℕ) < l then ((lab ⟨z, hz⟩).1 : ℕ)
          else ((lab ⟨z, hz⟩).1 : ℕ) + 1, by split_ifs <;> omega⟩, (lab ⟨z, hz⟩).2),
        .inr (.inr ⟨?_, ?_, ⟨z, hz⟩, Prod.ext (Fin.ext ?_) rfl, rfl⟩)⟩ <;>
        simp only [holdEq] <;> split_ifs <;> omega
    · obtain rfl | rfl : j = 0 ∨ j = 1 := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) j
      · exact ⟨(⟨l, by omega⟩, (pt q, md q)), .inl ⟨rfl, q, hq, (hexps q hq).1.1 hj, rfl, rfl⟩⟩
      · exact ⟨(⟨l + 1, hl⟩, (md q, tp q)),
          .inr (.inl ⟨rfl, q, hq, (hexps q hq).2.1 hj, rfl, rfl⟩)⟩
  have hunique : ∀ z c c', R z c → R z c' → c = c' := by
    rintro z ⟨i, e⟩ ⟨i', e'⟩ h h'
    obtain rfl : i = i' := hTn.injective (by
      simpa using congrArg Complex.im ((hval z _ h).2.symm.trans (hval z _ h').2))
    rcases h with ⟨hi, q, hq, -, rfl, rfl⟩ | ⟨hi, q, hq, -, rfl, rfl⟩ | ⟨hi, hi', q, hq, rfl⟩ <;>
      rcases h' with ⟨hj, q', hq', -, rfl, he⟩ | ⟨hj, q', hq', -, rfl, he⟩ |
        ⟨hj, hj', q', hq', he⟩ <;> simp only at * <;> try omega
    · rw [hinj hq hq' he]
    · rw [hinj hq hq' he]
    · rw [Subtype.ext he] at hq
      simpa using congrArg Prod.snd (hq.symm.trans hq')
  choose lab' hlab' using fun z : S.splitEast d => htotal z z.2
  refine ⟨lab', ⟨fun z _ => (hmem _ _ (hlab' z)).2.1, fun z _ z' _ e => ?_, fun c hc => ?_⟩,
    fun z => ⟨(hval _ _ (hlab' z)).1, (hval _ _ (hlab' z)).2, (hmem _ _ (hlab' z)).2.2⟩⟩
  · have h := hlab' z
    have h' := hlab' z'
    rw [e] at h
    generalize lab' z' = c at h h'
    refine Subtype.ext ?_
    rcases h with ⟨hi, q, hq, -, he, hz⟩ | ⟨hi, q, hq, -, he, hz⟩ | ⟨hi, hi', q, hq, hz⟩ <;>
      rcases h' with ⟨hj, q', hq', -, he', hz'⟩ | ⟨hj, q', hq', -, he', hz'⟩ |
        ⟨hj, hj', q', hq', hz'⟩ <;> (try omega) <;> rw [hz, hz']
    · have := hS.apart.1 hq hq' (congrArg (Z.matching ∘ Prod.fst) (he.trans he'.symm))
      rw [this]
    · have := hS.apart.2.1 hq hq' (congrArg (Z.matching ∘ Prod.fst) (he.trans he'.symm))
      rw [this]
    · rw [hlab.injOn (mem_univ q) (mem_univ q') (hq.trans hq'.symm)]
  · obtain ⟨i, e⟩ := c
    have hc' : e ∈ ρs[(i : ℕ)] := hc
    suffices h : ∃ z, R z (i, e) by
      obtain ⟨z, hz⟩ := h
      exact ⟨⟨z, (hmem _ _ hz).1⟩, mem_univ _, hunique _ _ _ (hlab' _) hz⟩
    by_cases hi : (i : ℕ) = l
    · simp only [hi, ← hρ] at hc'
      obtain ⟨q, hq, hne, he⟩ := (hS.lower e).1 hc'
      exact ⟨_, .inl ⟨hi, q, hq, hne, he, rfl⟩⟩
    by_cases hi' : (i : ℕ) = l + 1
    · simp only [hi', ← hσ] at hc'
      obtain ⟨q, hq, hne, he⟩ := (hS.upper e).1 hc'
      exact ⟨_, .inr (.inl ⟨hi', q, hq, hne, he, rfl⟩)⟩
    obtain ⟨q, -, hq⟩ := hlab.surjOn (show (old i, e) ∈ {c | c.2 ∈ ρs'[(c.1 : ℕ)]'c.1.isLt} by
      simpa [(hold i hi hi').1] using hc')
    exact ⟨q, .inr (.inr ⟨hi, hi', q, hq, rfl⟩)⟩

include hfin hp hp' hη₀ hδ hη hS hord hU hR in
/-- **The chords of the sequence.**  Late maps carry the chords of the two levels at the two split
heights and the other chords of the merged curve. -/
theorem eventually_chords {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {l : ℕ}
    (hl : l + 1 < ρs.length) (hρ : ρ = ρs[l]) (hσ : σ = ρs[l + 1])
    {J : Finset (Fin (4 * k) × Fin (4 * k))}
    (hL : ρs' = ρs.take l ++ J :: ρs.drop (l + 2)) {t : Fin ρs'.length → ℝ}
    {lab : E → Fin ρs'.length × (Fin (4 * k) × Fin (4 * k))} (ht : StrictMono t)
    (hlab : BijOn lab univ {c | c.2 ∈ ρs'[(c.1 : ℕ)]'c.1.isLt})
    (hch : ∀ q : E, v q = 1 + t (lab q).1 * Complex.I ∧ H.HasChord u q (lab q).2)
    (hlL : l < ρs'.length) (ht₀ : t ⟨l, hlL⟩ = t₀)
    (hexp : IsExpNear H (E \ S.level) u fun n => S.splitCurve (δ n) (η n)) :
    ∀ᶠ n in atTop, ∃ (t' : Fin ρs.length → ℝ)
      (lab' : S.splitEast (δ n) → Fin ρs.length × (Fin (4 * k) × Fin (4 * k))),
      StrictMono t' ∧ BijOn lab' univ {c | c.2 ∈ ρs[(c.1 : ℕ)]'c.1.isLt} ∧
        ∀ z : S.splitEast (δ n), M.data.deform (b n) z = 1 + t' (lab' z).1 * Complex.I ∧
          H.HasChord (S.splitCurve (δ n) (η n)) z (lab' z).2 := by
  classical
  have := hfin.to_subtype
  have hlen : ρs'.length + 1 = ρs.length := by simp [hL]; omega
  -- the level of the merged list of a level of the sequence, and its offset
  let old : Fin ρs.length → Fin ρs'.length := fun i =>
    ⟨if (i : ℕ) ≤ l then (i : ℕ) else (i : ℕ) - 1, by have := i.2; split_ifs <;> omega⟩
  let T : ℕ → Fin ρs.length → ℝ := fun n i =>
    t (old i) + if (i : ℕ) = l then δ n 0 else if (i : ℕ) = l + 1 then δ n 1 else 0
  have hmono : ∀ᶠ n in atTop, StrictMono (T n) := eventually_strictMono_offsets ht hδ hord old
    (fun i j hij => by
      have hij' : (i : ℕ) < j := hij
      by_cases hsame : (i : ℕ) = l ∧ (j : ℕ) = l + 1
      · exact .inr ⟨Fin.ext (by simp [old, hsame.1, hsame.2]), hsame⟩
      · refine .inl (show (old i : ℕ) < old j from ?_)
        simp only [old]
        split_ifs <;> omega)
  -- the chords at the punctures
  have hsplit : ∀ᶠ n in atTop, ∀ q : E, (q : X) ∈ S.level → ∀ j, S.exps q j ≠ 0 →
      H.HasChord (S.splitCurve (δ n) (η n)) (chartPoint (M.cover.chart (S.chart q)) (1, t₀ + δ n j))
        (![(pt q, md q), (md q, tp q)] j) := by
    refine eventually_all.2 fun q => ?_
    by_cases hq : (q : X) ∈ S.level
    swap
    · exact .of_forall fun n h => absurd h hq
    refine Eventually.mono (eventually_all.2 fun j => ?_) fun n h _ => h
    by_cases hj : S.exps q j = 0
    · exact .of_forall fun n h => absurd hj h
    · exact (eventually_hasChord_split hv hbd hfin hp hp' hη₀ hδ hη hS hord hU hR hq hj).mono
        fun n h _ => h
  have hkeep : ∀ᶠ n in atTop, ∀ q : E, (q : X) ∉ S.level →
      H.HasChord (S.splitCurve (δ n) (η n)) q (lab q).2 := by
    refine eventually_all.2 fun q => ?_
    by_cases hq : (q : X) ∈ S.level
    · exact .of_forall fun n h => absurd hq h
    · exact (hU.eventually_hasChord hR hexp q.2 ⟨q.2, hq⟩
        (.of_forall fun a => hU.solvesAt a.1 a.2)).mono fun n h _ => h _ (hch q).2
  filter_upwards [hmono, hsplit, hkeep, hU.eventually_strictMono_height,
    hδ.eventually (S.eventually_isSmallOffset hfin)] with n hTn hsplit hkeep hshift hsm
  have hsR : ∀ j, |δ n j| < S.radius := fun j => (norm_le_pi_norm (δ n) j).trans_lt (by
    have := hsm.1; have := S.innerRadius_spec; linarith)
  obtain ⟨lab', hbij, hlab'⟩ := exists_labels hS hR hl hρ hσ hL ht hlab hch hlL ht₀ hsR old
    (fun i => rfl) (T n) hTn (fun i => rfl) hsplit hkeep
  refine ⟨fun i => (heightShift M.data.bump (b n).2 (1 + T n i * Complex.I)).im, lab',
    hshift.comp hTn, hbij, fun z => ⟨?_, (hlab' z).2.2⟩⟩
  rw [M.data.deform_of_mem_boundary (b n) (hlab' z).1, (hlab' z).2.1]
  exact Complex.ext (by simp) (by simp)

end BorderedFloer.Strips.East.LevelSplit
