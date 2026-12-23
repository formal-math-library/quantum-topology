/-
Crossing charts at the crossings of small translates, holding fixed points of the quarters.
-/
import Canon.Lemmas.FloerAnalysis.CLS.CrossingChart
import Canon.Lemmas.FloerAnalysis.HS.FarData
import Canon.Lemmas.FloerApplications.Signs.Finger.Crossings

/-!
# Shifted crossing charts

A straightening of a crossing with the core of a band has the core as its imaginary axis.  The
graph of a small multiple of a function in the band is there a graph over that axis, so a shift of
the real coordinate turns the straightening into a crossing chart with the graph, in which the
middles of the quarters stay in their quarters.

## Main results

* `FarFloer.Signs.contDiffOn_straightening_band`: a straightening in band coordinates.
* `FarFloer.Signs.exists_shift`: the graph in a straightening of the core.
* `FarFloer.Signs.exists_shifted_chart`: the chart.
-/

noncomputable section

open Set Function Filter Topology Metric Complex FloerAnalysis FloerAnalysis.Isotopy
open FloerAnalysis.CornerChart HeegaardFloer Manifold3
open scoped Manifold ContDiff Real

namespace FarFloer.Signs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- A straightening in band coordinates is twice differentiable. -/
theorem contDiffOn_straightening_band {G : ℝ × ℝ → S} (hG : IsBand G) {p : S}
    {Ψ : OpenPartialHomeomorph S ℂ} (hΨ : IsStraightening 2 p Ψ) :
    ContDiffOn ℝ 2 (fun q => Ψ (G q)) (G ⁻¹' Ψ.source) := by
  intro q hq
  have hsrc : G q ∈ (chartAt ℂ p).source := hΨ.source_subset hq
  have h1 : ContDiffAt ℝ 2 (chartAt ℂ p ∘ G) q :=
    (contMDiffAt_iff_contDiffAt.1 (((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (n := ∞)).contMDiffAt
      ((chartAt ℂ p).open_source.mem_nhds hsrc)).comp q
        hG.contMDiff.contMDiffAt)).of_le (WithTop.coe_le_coe.2 le_top)
  have h2 : ContDiffAt ℝ 2 (Ψ ∘ (chartAt ℂ p).symm) (chartAt ℂ p (G q)) :=
    hΨ.contDiffOn_symm.contDiffAt (((chartAt ℂ p).isOpen_image_of_subset_source Ψ.open_source
      hΨ.source_subset).mem_nhds ⟨_, hq, rfl⟩)
  refine ((h2.comp q h1).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [(Ψ.open_source.preimage hG.contMDiff.continuous).mem_nhds hq] with q' hq'
  simp only [Function.comp_apply]
  rw [(chartAt ℂ p).left_inv (hΨ.source_subset hq')]

variable {n : Type*} [Finite n]

/-- **The graph in a straightening of the core.**  Inside the disc of radius `19/20` of a
straightening with the core as imaginary axis the graphs of a small multiple are the graph of a
small continuous function of the imaginary part. -/
theorem exists_shift {K : Set S} {G : n → ℝ × ℝ → S} {h : n → ℝ → ℝ} (hG : IsBandFamily K G)
    (hh : ∀ i, ContDiff ℝ ∞ (h i)) (hhp : ∀ i, Periodic (h i) (2 * π)) {p : S}
    {Ψ : OpenPartialHomeomorph S ℂ} (hΨ : IsStraightening 2 p Ψ) {i₀ : n} {φ σ : ℝ} (hσ : σ ≠ 0)
    (hcore : ∀ v : ℝ, |v| < 1 → Ψ.symm (v * I) = G i₀ (φ + σ * v, 0))
    (hax : ∀ x ∈ Ψ.source, x ∈ (⋃ i, range fun v => G i (v, 0)) → (Ψ x).re = 0) :
    ∀ᶠ k in 𝓝 (0 : ℝ), ∃ s : ℝ → ℝ, Continuous s ∧ (∀ y, |s y| < 1 / 100) ∧
      ∀ z ∈ closedBall (0 : ℂ) (19 / 20),
        (Ψ.symm z ∈ ⋃ i, range (bandGraph G h k i)) ↔ z.re = s z.im := by
  classical
  have hcont := (hG.isBand i₀).contMDiff.continuous
  set O : Set (ℝ × ℝ) := {q | G i₀ q ∈ Ψ.source} with hO
  have hOo : IsOpen O := Ψ.open_source.preimage hcont
  set P : ℝ × ℝ → ℂ := fun q => Ψ (G i₀ q) with hP
  have hPd : ContDiffOn ℝ 2 P O := contDiffOn_straightening_band (hG.isBand i₀) hΨ
  have hP0 : ∀ v : ℝ, |v| < 1 → (φ + σ * v, (0 : ℝ)) ∈ O ∧ P (φ + σ * v, 0) = v * I :=
    fun v hv => by
      have ht : (v : ℂ) * I ∈ Ψ.target := by
        rw [hΨ.target_eq, mem_ball_zero_iff]
        simpa using hv
      exact ⟨show G i₀ (φ + σ * v, 0) ∈ Ψ.source from hcore v hv ▸ Ψ.map_target ht,
        by rw [hP]; simp only; rw [← hcore v hv, Ψ.right_inv ht]⟩
  set R : ℝ := 49 / 50 with hR
  have hRlt : ∀ v ∈ Icc (-R) R, |v| < 1 := fun v hv => abs_lt.2
    ⟨by linarith [hv.1, hR ▸ (by norm_num : (49 / 50 : ℝ) < 1)],
      by linarith [hv.2, hR ▸ (by norm_num : (49 / 50 : ℝ) < 1)]⟩
  set w : ℝ → ℝ → ℂ := fun k v => P (φ + σ * v, k * h i₀ (φ + σ * v)) with hw
  set d : ℝ → ℝ → ℝ := fun k v =>
    (fderiv ℝ P (φ + σ * v, k * h i₀ (φ + σ * v)) (σ, k * (deriv (h i₀) (φ + σ * v) * σ))).im
    with hd
  have hdwim : ∀ k v, (φ + σ * v, k * h i₀ (φ + σ * v)) ∈ O →
      HasDerivAt (fun v => (w k v).im) (d k v) v := by
    intro k v hv
    have e1 : HasDerivAt (fun v => φ + σ * v) σ v := by
      simpa using ((hasDerivAt_id v).const_mul σ).const_add φ
    have e2 : HasDerivAt (fun v => (φ + σ * v, k * h i₀ (φ + σ * v)))
        (σ, k * (deriv (h i₀) (φ + σ * v) * σ)) v :=
      e1.prodMk ((((hh i₀).differentiable (by simp) _).hasDerivAt.comp v e1).const_mul k)
    have e3 := ((hPd.contDiffAt (hOo.mem_nhds hv)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt v e2
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt v e3
  -- near the core the curve of the graph is a small perturbation of the axis
  have hgood : ∀ᶠ k in 𝓝 (0 : ℝ), ∀ v ∈ Icc (-R) R,
      (φ + σ * v, k * h i₀ (φ + σ * v)) ∈ O ∧ 1 / 2 < d k v ∧ |(w k v).re| < 1 / 200 ∧
        |(w k v).im - v| < 1 / 200 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun v hv => ?_
    obtain ⟨hvO, hvP⟩ := hP0 v (hRlt v hv)
    set q₀ : ℝ × ℝ → ℝ × ℝ := fun x => (φ + σ * x.2, x.1 * h i₀ (φ + σ * x.2)) with hq₀
    have hq₀c : Continuous q₀ := by
      have := (hh i₀).continuous
      fun_prop
    have hq₀v : q₀ (0, v) = (φ + σ * v, 0) := by simp [hq₀]
    have hq₀O : q₀ (0, v) ∈ O := hq₀v ▸ hvO
    have hPc : ContinuousAt (fun x => P (q₀ x)) ((0 : ℝ), v) :=
      (hPd.continuousOn.continuousAt (hOo.mem_nhds hq₀O)).comp hq₀c.continuousAt
    have hdc : ContinuousAt (fun x : ℝ × ℝ => d x.1 x.2) ((0 : ℝ), v) := by
      have h1 : ContinuousAt (fun x => fderiv ℝ P (q₀ x)) ((0 : ℝ), v) :=
        ((hPd.continuousOn_fderiv_of_isOpen hOo (by norm_num)).continuousAt
          (hOo.mem_nhds hq₀O)).comp hq₀c.continuousAt
      have h2 : Continuous fun x : ℝ × ℝ =>
          ((σ, x.1 * (deriv (h i₀) (φ + σ * x.2) * σ)) : ℝ × ℝ) := by
        have := (hh i₀).continuous_deriv (by simp)
        fun_prop
      exact Complex.continuous_im.continuousAt.comp (h1.clm_apply h2.continuousAt)
    have hd0 : d 0 v = 1 := by
      have h1 := hdwim 0 v (by simpa using hvO)
      have h2 : (fun v => (w 0 v).im) =ᶠ[𝓝 v] id := by
        filter_upwards [(continuous_abs.continuousAt (x := v)).eventually_lt continuousAt_const
          (hRlt v hv)] with v' hv'
        simp [hw, (hP0 v' hv').2]
      exact h1.unique ((hasDerivAt_id v).congr_of_eventuallyEq h2)
    refine Filter.Eventually.and (hq₀c.continuousAt.preimage_mem_nhds (hOo.mem_nhds hq₀O)) ?_
    exact
      (continuousAt_const.eventually_lt hdc (by rw [hd0]; norm_num)).and
      (((continuous_abs.comp Complex.continuous_re).continuousAt.comp hPc).eventually_lt
          continuousAt_const (by simp [hq₀v, hvP]) |>.and
        ((continuous_abs.continuousAt.comp ((Complex.continuous_im.continuousAt.comp hPc).sub
          continuousAt_snd)).eventually_lt continuousAt_const (by simp [hq₀v, hvP])))
  -- a point of the graphs in the smaller disc comes from that stretch of the core
  set C : Set S := Ψ.symm '' closedBall 0 (19 / 20) with hC
  have hball : closedBall (0 : ℂ) (19 / 20) ⊆ Ψ.target := by
    rw [hΨ.target_eq]
    exact closedBall_subset_ball (by norm_num)
  have hCc : IsClosed C :=
    ((isCompact_closedBall _ _).image_of_continuousOn (Ψ.continuousOn_symm.mono hball)).isClosed
  have hsrcC : C ⊆ Ψ.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact Ψ.map_target (hball hz)
  have hfrom : ∀ᶠ k in 𝓝 (0 : ℝ), ∀ i, ∀ u ∈ Icc 0 (2 * π), bandGraph G h k i u ∈ C →
      i = i₀ ∧ ∃ (l : ℤ) (v : ℝ), v ∈ Icc (-R) R ∧ u = φ + σ * v + l * (2 * π) := by
    refine eventually_all.2 fun i => isCompact_Icc.eventually_forall_of_forall_eventually
      fun u _ => ?_
    have hgc : Continuous fun x : ℝ × ℝ => G i (x.2, x.1 * h i x.2) :=
      (hG.isBand i).contMDiff.continuous.comp
        (continuous_snd.prodMk (continuous_fst.mul ((hh i).continuous.comp continuous_snd)))
    by_cases hu : G i (u, 0) ∈ C
    · obtain ⟨z, hz, hze⟩ := hu
      have hzt := hball hz
      have hre : z.re = 0 := by
        have := hax _ (Ψ.map_target hzt) (hze ▸ mem_iUnion.2 ⟨i, u, rfl⟩)
        rwa [Ψ.right_inv hzt] at this
      have hzn : |z.im| ≤ 19 / 20 := (Complex.abs_im_le_norm z).trans (mem_closedBall_zero_iff.1 hz)
      have he : G i₀ (φ + σ * z.im, 0) = G i (u, 0) := by
        rw [← hcore z.im (by linarith), ← hze]
        congr 1
        exact Complex.ext (by simp [hre]) (by simp)
      obtain rfl := hG.eq_of_apply_eq i₀ i _ _ (by simp) (by simp) he
      obtain ⟨-, l, hl⟩ := (hG.isBand i₀).injective _ _ (by simp) (by simp) he
      simp only at hl
      have hnear : ∀ᶠ x in 𝓝 ((0 : ℝ), u), |(x.2 + l * (2 * π) - φ) / σ| < R := by
        refine (continuous_abs.comp (show Continuous fun x : ℝ × ℝ =>
          (x.2 + l * (2 * π) - φ) / σ by fun_prop)).continuousAt.eventually_lt continuousAt_const ?_
        simp only [Function.comp_apply]
        rw [show (u + l * (2 * π) - φ) / σ = z.im by field_simp; linarith, hR]
        linarith
      exact hnear.mono fun x hx _ => ⟨rfl, -l, (x.2 + l * (2 * π) - φ) / σ,
        abs_le.1 hx.le, by push_cast; field_simp; ring⟩
    · filter_upwards [hgc.continuousAt.preimage_mem_nhds (hCc.isOpen_compl.mem_nhds
        (show (fun x : ℝ × ℝ => G i (x.2, x.1 * h i x.2)) (0, u) ∈ Cᶜ by simpa using hu))]
        with x hx hxC
      exact absurd hxC hx
  filter_upwards [hgood, hfrom] with k hk hkf
  set f : ℝ → ℝ := fun v => (w k v).im with hf
  have hfd : ∀ v ∈ Icc (-R) R, HasDerivAt f (d k v) v := fun v hv => hdwim k v (hk v hv).1
  have hfc : ContinuousOn f (Icc (-R) R) := fun v hv => (hfd v hv).continuousAt.continuousWithinAt
  have hfm : StrictMonoOn f (Icc (-R) R) := strictMonoOn_of_deriv_pos (convex_Icc _ _) hfc
    fun v hv => by
      rw [(hfd v (interior_subset hv)).deriv]; linarith [(hk v (interior_subset hv)).2.1]
  have hwc : ContinuousOn (fun v => (w k v).re) (Icc (-R) R) := fun v hv =>
    (Complex.continuous_re.continuousAt.comp
      ((hPd.continuousOn.continuousAt (hOo.mem_nhds (hk v hv).1)).comp
        (f := fun v => (φ + σ * v, k * h i₀ (φ + σ * v)))
        (show Continuous fun v => (φ + σ * v, k * h i₀ (φ + σ * v)) by
          have := (hh i₀).continuous
          fun_prop).continuousAt)).continuousWithinAt
  -- the inverse of the imaginary part
  let e₀ : Icc (-R) R ≃ f '' Icc (-R) R := Equiv.Set.imageOfInjOn f _ hfm.injOn
  have he₀ : Continuous e₀ := (hfc.comp_continuous continuous_subtype_val fun v => v.2).subtype_mk _
  let e : Icc (-R) R ≃ₜ f '' Icc (-R) R := he₀.homeoOfEquivCompactToT2
  have hsub : Icc (-(19 / 20) : ℝ) (19 / 20) ⊆ f '' Icc (-R) R := by
    refine Subset.trans ?_ (intermediate_value_Icc (by norm_num [hR]) hfc)
    have h1 := (abs_lt.1 (hk (-R) ⟨le_rfl, by norm_num [hR]⟩).2.2.2).2
    have h2 := (abs_lt.1 (hk R ⟨by norm_num [hR], le_rfl⟩).2.2.2).1
    intro y hy
    constructor <;> simp only [hf] <;> norm_num [hR] at * <;> linarith [hy.1, hy.2]
  let inv : ℝ → Icc (-R) R := fun y =>
    e.symm ⟨projIcc _ _ (by norm_num) y, hsub (projIcc (-(19 / 20) : ℝ) (19 / 20) _ y).2⟩
  have hinv : ∀ y ∈ Icc (-(19 / 20) : ℝ) (19 / 20), f (inv y) = y := fun y hy => by
    exact (congrArg Subtype.val (e.apply_symm_apply
      ⟨projIcc _ _ (by norm_num) y, hsub (projIcc (-(19 / 20) : ℝ) (19 / 20) (by norm_num) y).2⟩)
      ).trans (by simp [projIcc_of_mem _ hy])
  refine ⟨fun y => (w k (inv y)).re, ?_, fun y => ?_, fun z hz => ?_⟩
  · exact hwc.comp_continuous (continuous_subtype_val.comp (e.symm.continuous.comp
      ((continuous_subtype_val.comp continuous_projIcc).subtype_mk _))) fun y => (inv y).2
  · exact ((hk _ (inv y).2).2.2.1).trans (by norm_num)
  have hzt := hball hz
  have hzy : z.im ∈ Icc (-(19 / 20) : ℝ) (19 / 20) :=
    abs_le.1 ((Complex.abs_im_le_norm z).trans (mem_closedBall_zero_iff.1 hz))
  constructor
  · intro hm
    obtain ⟨i, u, hu⟩ := mem_iUnion.1 hm
    obtain ⟨u', hu', he'⟩ := (show Periodic (bandGraph G h k i) (2 * π) from fun θ => by
      simp only [bandGraph, hhp i θ]
      exact (hG.isBand i).periodic θ _).exists_mem_Ico₀ Real.two_pi_pos u
    obtain ⟨rfl, l, v, hv, rfl⟩ := hkf i u' ⟨hu'.1, hu'.2.le⟩ ⟨z, hz, by rw [← hu, he']⟩
    have hwv : w k v = z := by
      have e1 : G i (φ + σ * v, k * h i (φ + σ * v)) = Ψ.symm z := by
        rw [← hu, he']
        simp only [bandGraph, (hhp i).int_mul l _]
        exact ((hG.isBand i).periodic_int l _ _).symm
      simp only [hw, hP, e1, Ψ.right_inv hzt]
    have : inv z.im = ⟨v, hv⟩ := Subtype.ext (hfm.injOn (inv z.im).2 hv
      ((hinv _ hzy).trans (by simp only [hf, hwv])))
    simp only [this, hwv]
  · intro hre
    have hwz : w k (inv z.im) = z := Complex.ext hre.symm (hinv _ hzy)
    refine mem_iUnion.2 ⟨i₀, φ + σ * (inv z.im : ℝ), ?_⟩
    conv_rhs => rw [← hwz]
    exact (Ψ.left_inv (hk _ (inv z.im).2).1).symm

/-- The signs of the middle of a quarter survive a small horizontal shift and a scaling. -/
theorem shift_middle_mem_sector (j : ZMod 4) {t : ℝ} (ht : |t| < 1 / 100) :
    (⟨(((1 + I) / 2 * I ^ j.val).re - t) / (23 / 25),
      ((1 + I) / 2 * I ^ j.val).im / (23 / 25)⟩ : ℂ) ∈ sector j := by
  obtain ⟨-, hre, him⟩ := (mem_sector_iff j _).1 (middle_mem_sector j)
  obtain ⟨x, hx, y, hy, he⟩ := HS.middle_re_im j
  rw [he] at hre him ⊢
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add] at hre him ⊢
  obtain ⟨ht1, ht2⟩ := abs_lt.1 ht
  rw [mem_sector_iff]
  refine ⟨?_, ?_, ?_⟩
  · refine (sq_lt_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [Complex.sq_norm, Complex.normSq_mk, one_pow]
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> nlinarith
  · generalize ((-1 : ℝ) ^ ((j.val + 1) / 2)) = e at hre ⊢
    rcases hx with rfl | rfl <;> nlinarith
  · generalize ((-1 : ℝ) ^ (j.val / 2)) = e at him ⊢
    rcases hy with rfl | rfl <;> nlinarith

/-- **The shifted chart.**  For every small multiple a straightening of a crossing with the core
gives a chart at the one crossing with the graphs in the smaller disc, and the middles of its
quarters lie in the quarters of that chart. -/
theorem exists_shifted_chart {K : Set S} {G : n → ℝ × ℝ → S} {h : n → ℝ → ℝ}
    (hG : IsBandFamily K G) (hh : ∀ i, ContDiff ℝ ∞ (h i)) (hhp : ∀ i, Periodic (h i) (2 * π))
    {A : Set S} {p : S} {Ψ : OpenPartialHomeomorph S ℂ} (hΨ : IsStraightening 2 p Ψ) {i₀ : n}
    {φ σ : ℝ} (hσ : σ ≠ 0)
    (hcore : ∀ v : ℝ, |v| < 1 → Ψ.symm (v * I) = G i₀ (φ + σ * v, 0))
    (hax : ∀ x ∈ Ψ.source, (x ∈ A ↔ (Ψ x).im = 0) ∧
      (x ∈ (⋃ i, range fun v => G i (v, 0)) ↔ (Ψ x).re = 0)) :
    ∀ᶠ k in 𝓝 (0 : ℝ), ∃ (x₀ : ℝ) (ch : OpenPartialHomeomorph (univ : Set S) ℂ),
      |x₀| < 1 / 100 ∧
      IsCrossingChart univ A (⋃ i, range (bandGraph G h k i)) (Ψ.symm x₀) ch ∧
      (∀ j : ZMod 4, Ψ.symm ((1 + I) / 2 * I ^ j.val) ∈ cornerSet ch j) ∧
      ∀ x : ℝ, |x| ≤ 1 / 2 → Ψ.symm x ∈ (⋃ i, range (bandGraph G h k i)) → x = x₀ := by
  filter_upwards [exists_shift hG hh hhp hΨ hσ hcore fun x hx => (hax x hx).2.1]
    with k ⟨s, hs, hsb, hsiff⟩
  let E : ℂ ≃ₜ ℂ :=
    { toFun := fun z => ⟨(z.re - s z.im) / (23 / 25), z.im / (23 / 25)⟩
      invFun := fun w => ⟨23 / 25 * w.re + s (23 / 25 * w.im), 23 / 25 * w.im⟩
      left_inv := fun z => by
        refine Complex.ext ?_ ?_ <;> simp only
        · rw [show 23 / 25 * (z.im / (23 / 25)) = z.im by ring]
          ring
        · ring
      right_inv := fun w => by refine Complex.ext ?_ ?_ <;> simp only <;> ring
      continuous_toFun := by
        simp only [Complex.mk_eq_add_mul_I]
        fun_prop
      continuous_invFun := by
        simp only [Complex.mk_eq_add_mul_I]
        fun_prop }
  have hE : ∀ w ∈ ball (0 : ℂ) 1, E.symm w ∈ closedBall (0 : ℂ) (19 / 20) := by
    intro w hw
    rw [mem_closedBall_zero_iff]
    have hEw : E.symm w = ((23 / 25 : ℝ) : ℂ) * w + (s (23 / 25 * w.im) : ℂ) :=
      Complex.ext (show 23 / 25 * w.re + s (23 / 25 * w.im) = _ by simp)
        (show 23 / 25 * w.im = _ by simp)
    rw [hEw]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 23 / 25)]
    have := hsb (23 / 25 * w.im)
    nlinarith [mem_ball_zero_iff.1 hw, norm_nonneg w]
  have hball : closedBall (0 : ℂ) (19 / 20) ⊆ Ψ.target := by
    rw [hΨ.target_eq]
    exact closedBall_subset_ball (by norm_num)
  let Φ : OpenPartialHomeomorph S ℂ :=
    (Ψ.trans E.toOpenPartialHomeomorph).trans (OpenPartialHomeomorph.ofSet (ball 0 1) isOpen_ball)
  have hΦt : Φ.target = ball 0 1 := by
    refine Subset.antisymm (fun w hw => ?_) fun w hw => ?_
    · simpa [Φ] using hw.1
    · simp [Φ, hball (hE w hw), hw]
  have hΦs : ∀ x ∈ Φ.source, x ∈ Ψ.source ∧ E (Ψ x) ∈ ball (0 : ℂ) 1 := fun x hx => by
    simpa [Φ] using hx
  have hΦsymm : ∀ w, Φ.symm w = Ψ.symm (E.symm w) := fun w => rfl
  have hx₀ : |s 0| < 1 / 100 := hsb 0
  have hin₀ : (s 0 : ℂ) ∈ closedBall (0 : ℂ) (19 / 20) := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hE0 : E.symm 0 = (s 0 : ℂ) := Complex.ext (by simp [E]) (by simp [E])
  refine ⟨s 0, onUniv Φ, hx₀, isCrossingChart_onUniv hΦt ?_ ?_ fun x hx => ?_, fun j => ?_,
    fun x hx hmem => ?_⟩
  · rw [← hE0, ← hΦsymm]
    exact Φ.map_target (hΦt ▸ mem_ball_self one_pos)
  · rw [← hE0, ← hΦsymm]
    exact Φ.right_inv (hΦt ▸ mem_ball_self one_pos)
  · obtain ⟨hxΨ, hxE⟩ := hΦs x hx
    have hx' : Ψ x ∈ closedBall (0 : ℂ) (19 / 20) := by simpa using hE _ hxE
    refine ⟨(hax x hxΨ).1.trans ?_, ?_⟩
    · show _ ↔ (Ψ x).im / (23 / 25) = 0
      simp
    · have := hsiff _ hx'
      rw [Ψ.left_inv hxΨ] at this
      show _ ↔ ((Ψ x).re - s (Ψ x).im) / (23 / 25) = 0
      simp [this, sub_eq_zero]
  · refine ⟨E ((1 + I) / 2 * I ^ j.val), shift_middle_mem_sector j (hsb _), ?_⟩
    simp only [onUniv_symm_apply, hΦsymm, E.symm_apply_apply]
  · have hxin : (x : ℂ) ∈ closedBall (0 : ℂ) (19 / 20) := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      linarith
    simpa using (hsiff _ hxin).1 hmem

end FarFloer.Signs

end
