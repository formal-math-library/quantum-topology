/-
The slab of zeros at two sheets that merge at east infinity.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.EndModelsBasic
import Canon.Lemmas.BorderedFloer.Strips.East.Families

/-!
# The slab at two merging sheets

At a merged curve whose derivative in the unknowns is bijective together with a functional the
zeros near it are a graph over `(p, q)` and the value `τ` of the functional.  For exponents of
opposite signs the matching `α log p + β log q = M` and the gap `2 √(p q)` determine `p`, `q`:
they are
`u ^ A exp m` and `u ^ B exp (-m)` with `u` half the gap and `m = M / (α - β)`.  As `A` and `B` are
positive this stays solvable down to the gap `0`, with the powers as independent parameters.

## Main results

* `BorderedFloer.Strips.East.exists_double_slab`: the matched zeros are a slab over the gap and
  one variable.
-/

open Set Filter Metric
open scoped Topology

noncomputable section

namespace BorderedFloer.Strips.East

variable {W L : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]

/-- The matching equation and the gap, in the logarithms of `p` and `q`. -/
private theorem matching_iff {α β m s lp lq : ℝ} (h : α - β ≠ 0) :
    (α * lp + β * lq = (α - β) * m ∧ lp + lq = 2 * s) ↔
      (lp = -2 * β / (α - β) * s + m ∧ lq = 2 * α / (α - β) * s - m) := by
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · field_simp
      linear_combination h1 - β * h2
    · field_simp
      linear_combination -h1 + α * h2
  · rintro ⟨rfl, rfl⟩
    constructor <;> · field_simp; ring

/-- **The slab at two merging sheets.**  For exponents of opposite signs and a functional that
makes the derivative in the unknowns bijective the matched zeros near the merged curve are a slab
whose parameters are the gap `2 √(p q)`, up to the gap zero, and the functional. -/
theorem exists_double_slab {Φ : (ℝ × ℝ) × W → L} {w₀ : W} (hΦ : ContDiffAt ℝ 1 Φ (0, w₀))
    (h₀ : Φ (0, w₀) = 0)
    {ℓ : W →L[ℝ] ℝ}
    (hℓ : Function.Bijective ((fderiv ℝ Φ (0, w₀) ∘L .inr ℝ (ℝ × ℝ) W).prod ℓ))
    {M : (ℝ × ℝ) × W → ℝ} (hM : ContDiffAt ℝ 1 M (0, w₀)) {α β : ℝ} (hαβ : α * β < 0) :
    ∃ η > (0 : ℝ), ∃ a > (0 : ℝ), ∃ G : ℝ × ℝ → (ℝ × ℝ) × W,
      ContinuousOn G (Icc 0 η ×ˢ Icc (-a) a) ∧ G (0, 0) = (0, w₀) ∧
      InjOn G (Icc 0 η ×ˢ Icc (-a) a) ∧
      (∀ d ∈ Ioc 0 η, ∀ τ ∈ Icc (-a) a,
        0 < (G (d, τ)).1.1 ∧ 0 < (G (d, τ)).1.2 ∧ Φ (G (d, τ)) = 0 ∧
        α * Real.log (G (d, τ)).1.1 + β * Real.log (G (d, τ)).1.2 = M (G (d, τ)) ∧
        2 * Real.sqrt ((G (d, τ)).1.1 * (G (d, τ)).1.2) = d) ∧
      (∀ τ ∈ Icc (-a) a, (G (0, τ)).1 = 0 ∧ Φ (G (0, τ)) = 0) ∧
      (∀ x ∈ Icc 0 η ×ˢ Icc (-a) a, ℓ ((G x).2 - w₀) = x.2) ∧
      ∀ᶠ z in 𝓝 ((0 : ℝ × ℝ), w₀), 0 < z.1.1 → 0 < z.1.2 → Φ z = 0 →
        α * Real.log z.1.1 + β * Real.log z.1.2 = M z →
        ∃ x ∈ Ioc 0 η ×ˢ Icc (-a) a, G x = z := by
  -- the exponents
  have hne : α - β ≠ 0 := sub_ne_zero.2 fun h => by subst h; nlinarith
  set A := -2 * β / (α - β) with hAdef
  set B := 2 * α / (α - β) with hBdef
  have hA : 0 < A := by
    rw [hAdef]
    rcases mul_neg_iff.1 hαβ with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact div_pos (by linarith) (by linarith)
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  have hB : 0 < B := by
    rw [hBdef]
    rcases mul_neg_iff.1 hαβ with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact div_pos (by linarith) (by linarith)
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  set m : (ℝ × ℝ) × W → ℝ := fun z => M z / (α - β) with hm
  -- the equations with the two powers as parameters
  set Ψ : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × W) → (ℝ × ℝ) × (L × ℝ) := fun y =>
    ((y.2.1.1 - y.1.1.1 * Real.exp (m y.2), y.2.1.2 - y.1.1.2 * Real.exp (-m y.2)),
      (Φ y.2, ℓ (y.2.2 - w₀) - y.1.2)) with hΨ
  have hs : ContDiffAt ℝ 1 Ψ (0, (0, w₀)) := by
    have hm' : ContDiffAt ℝ 1 (fun y : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × W) => m y.2) (0, (0, w₀)) :=
      (hM.div_const _).comp (0, (0, w₀)) contDiffAt_snd
    refine ((ContDiffAt.sub ?_ (ContDiffAt.mul ?_ hm'.exp)).prodMk
      (ContDiffAt.sub ?_ (ContDiffAt.mul ?_ hm'.neg.exp))).prodMk
        ((hΦ.comp (0, (0, w₀)) contDiffAt_snd).prodMk (ContDiffAt.sub ?_ ?_))
    · exact (contDiff_fst.comp (contDiff_fst.comp contDiff_snd)).contDiffAt
    · exact (contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).contDiffAt
    · exact (contDiff_snd.comp (contDiff_fst.comp contDiff_snd)).contDiffAt
    · exact (contDiff_snd.comp (contDiff_fst.comp contDiff_fst)).contDiffAt
    · exact (ℓ.contDiff.comp ((contDiff_snd.comp contDiff_snd).sub contDiff_const)).contDiffAt
    · exact (contDiff_snd.comp contDiff_fst).contDiffAt
  set D := fderiv ℝ Φ (0, w₀)
  set K : (ℝ × ℝ) × W →L[ℝ] (ℝ × ℝ) × (L × ℝ) :=
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) W).prod
      (D.prod (ℓ ∘L ContinuousLinearMap.snd ℝ (ℝ × ℝ) W)) with hK
  have hfd : fderiv ℝ Ψ (0, (0, w₀)) ∘L .inr ℝ ((ℝ × ℝ) × ℝ) ((ℝ × ℝ) × W) = K := by
    have h1 : HasFDerivAt (fun z => Ψ (0, z))
        (fderiv ℝ Ψ (0, (0, w₀)) ∘L .inr ℝ ((ℝ × ℝ) × ℝ) ((ℝ × ℝ) × W)) ((0 : ℝ × ℝ), w₀) :=
      (hs.differentiableAt one_ne_zero).hasFDerivAt.comp _ (hasFDerivAt_prodMk_right 0 _)
    have h2 : HasFDerivAt (fun z => Ψ (0, z)) K ((0 : ℝ × ℝ), w₀) := by
      have hB' : HasFDerivAt (fun z : (ℝ × ℝ) × W => ℓ (z.2 - w₀) - 0)
          (ℓ ∘L ContinuousLinearMap.snd ℝ (ℝ × ℝ) W) ((0 : ℝ × ℝ), w₀) := by
        simpa using (ℓ ∘L ContinuousLinearMap.snd ℝ (ℝ × ℝ) W).hasFDerivAt.sub_const (ℓ w₀)
      have := (hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ × ℝ), w₀))).prodMk
        (((hΦ.differentiableAt one_ne_zero).hasFDerivAt).prodMk hB')
      exact this.congr_of_eventuallyEq (Eventually.of_forall fun z => by simp [hΨ])
    exact h1.unique h2
  have hinv : (fderiv ℝ Ψ (0, (0, w₀)) ∘L
      .inr ℝ ((ℝ × ℝ) × ℝ) ((ℝ × ℝ) × W)).IsInvertible := by
    rw [hfd]
    have hsplit : ∀ x w, D (x, w) = D (x, 0) + D (0, w) := fun x w => by
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    have hbij : Function.Bijective K := by
      refine ⟨fun z z' h => ?_, fun y => ?_⟩
      · obtain ⟨x, w⟩ := z
        obtain ⟨x', w'⟩ := z'
        simp only [hK, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_snd', Function.comp_apply,
          Prod.mk_inj] at h
        obtain ⟨rfl, h2, h3⟩ := h
        rw [hsplit, hsplit x w'] at h2
        exact Prod.ext rfl (hℓ.1 (Prod.ext (add_left_cancel h2) h3))
      · obtain ⟨x, l, t⟩ := y
        obtain ⟨w, hw⟩ := hℓ.2 (l - D (x, 0), t)
        have hw1 : D (0, w) = l - D (x, 0) := congrArg Prod.fst hw
        have hw2 : ℓ w = t := congrArg Prod.snd hw
        exact ⟨(x, w), by simp [hK, hsplit x w, hw1, hw2]⟩
    exact ⟨ContinuousLinearEquiv.ofBijective K (LinearMap.ker_eq_bot.2 hbij.1)
      (LinearMap.range_eq_top.2 hbij.2), ContinuousLinearMap.ext fun _ => rfl⟩
  obtain ⟨g, hg0, -, ρ, hρ, r, hr, hgc, hgu⟩ :=
    exists_family (x₀ := (0 : (ℝ × ℝ) × ℝ)) hs (by simp [hΨ, h₀]) hinv
  -- the slab is the graph along the two powers
  set param : ℝ × ℝ → (ℝ × ℝ) × ℝ := fun x => (((x.1 / 2) ^ A, (x.1 / 2) ^ B), x.2) with hparam
  have hparamc : Continuous param :=
    (((continuous_fst.div_const 2).rpow_const fun _ => Or.inr hA.le).prodMk
      ((continuous_fst.div_const 2).rpow_const fun _ => Or.inr hB.le)).prodMk continuous_snd
  have hparam0 : param 0 = 0 := by
    simp [hparam, Real.zero_rpow hA.ne', Real.zero_rpow hB.ne']
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.1
    (hparamc.continuousAt.preimage_mem_nhds (x := 0) (by rw [hparam0]; exact ball_mem_nhds _ hr))
  set η := ε / 2
  have hη : 0 < η := half_pos hε
  have hbox : ∀ x ∈ Icc 0 η ×ˢ Icc (-η) η, param x ∈ ball 0 r := fun x hx => by
    refine hεsub (mem_ball_zero_iff.2 ?_)
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_lt ((abs_le.2 ⟨by linarith [hx.1.1], hx.1.2⟩).trans_lt (half_lt_self hε))
      ((abs_le.2 hx.2).trans_lt (half_lt_self hε))
  have hzero : ∀ x ∈ Icc 0 η ×ˢ Icc (-η) η,
      (g (param x)).1.1 = (x.1 / 2) ^ A * Real.exp (m (g (param x))) ∧
      (g (param x)).1.2 = (x.1 / 2) ^ B * Real.exp (-m (g (param x))) ∧
      Φ (g (param x)) = 0 ∧ ℓ ((g (param x)).2 - w₀) = x.2 := fun x hx => by
    have h := ((hgu _ (hbox x hx)).2 _ (hgu _ (hbox x hx)).1).2 rfl
    simp only [hΨ, Prod.mk_eq_zero, sub_eq_zero, hparam] at h
    exact ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩
  refine ⟨η, hη, η, hη, fun x => g (param x), ?_, ?_, ?_, fun d hd τ hτ => ?_, fun τ hτ => ?_,
    fun x hx => (hzero x hx).2.2.2, ?_⟩
  · exact hgc.comp hparamc.continuousOn hbox
  · show g (param 0) = _
    rw [hparam0, hg0]
  · intro x hx x' hx' h
    obtain ⟨hp, -, -, hl⟩ := hzero x hx
    obtain ⟨hp', -, -, hl'⟩ := hzero x' hx'
    simp only at h
    rw [h] at hp hl
    refine Prod.ext ?_ (hl.symm.trans hl')
    have := (Real.rpow_left_inj (by linarith [hx.1.1]) (by linarith [hx'.1.1]) hA.ne').1
      (mul_right_cancel₀ (Real.exp_ne_zero _) (hp.symm.trans hp'))
    linarith
  · obtain ⟨hp, hq, hz, -⟩ := hzero (d, τ) ⟨Ioc_subset_Icc_self hd, hτ⟩
    have hu : 0 < d / 2 := half_pos hd.1
    refine ⟨?_, ?_, hz, ?_, ?_⟩
    · rw [hp]; positivity
    · rw [hq]; positivity
    · have hlp : Real.log (g (param (d, τ))).1.1 = A * Real.log (d / 2) + m (g (param (d, τ))) := by
        rw [hp, Real.log_mul (Real.rpow_pos_of_pos hu _).ne' (Real.exp_ne_zero _),
          Real.log_rpow hu, Real.log_exp]
      have hlq : Real.log (g (param (d, τ))).1.2 = B * Real.log (d / 2) - m (g (param (d, τ))) := by
        rw [hq, Real.log_mul (Real.rpow_pos_of_pos hu _).ne' (Real.exp_ne_zero _),
          Real.log_rpow hu, Real.log_exp, sub_eq_add_neg]
      rw [((matching_iff hne).2 ⟨hlp, hlq⟩).1, hm]
      field_simp
    · have hAB : A + B = 2 := by rw [hAdef, hBdef]; field_simp; ring
      rw [hp, hq, mul_mul_mul_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one,
        ← Real.rpow_add hu, hAB, Real.rpow_two, Real.sqrt_sq hu.le]
      ring
  · obtain ⟨hp, hq, hz, -⟩ := hzero (0, τ) ⟨left_mem_Icc.2 hη.le, hτ⟩
    refine ⟨Prod.ext (hp.trans ?_) (hq.trans ?_), hz⟩ <;>
      simp [Real.zero_rpow hA.ne', Real.zero_rpow hB.ne']
  · set coord : (ℝ × ℝ) × W → ℝ × ℝ := fun z =>
      (2 * Real.sqrt (z.1.1 * z.1.2), ℓ (z.2 - w₀)) with hcoord
    have hcc : Continuous coord := by fun_prop
    have hc0 : coord ((0 : ℝ × ℝ), w₀) = 0 := by simp [hcoord]
    have h1 := hcc.continuousAt.preimage_mem_nhds (x := ((0 : ℝ × ℝ), w₀)) (t := ball 0 η)
      (by rw [hc0]; exact ball_mem_nhds _ hη)
    filter_upwards [h1, ball_mem_nhds ((0 : ℝ × ℝ), w₀) hρ] with z hz hzρ hp hq hΦz hMz
    obtain ⟨hd', hτ'⟩ : coord z ∈ ball (0 : ℝ) η ×ˢ ball (0 : ℝ) η := by
      rw [ball_prod_same]; exact hz
    have hd : (coord z).1 ∈ Ioc 0 η := by
      refine ⟨by simp only [hcoord]; positivity, ?_⟩
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at hd'
      exact ((le_abs_self _).trans hd'.le)
    have hτ : (coord z).2 ∈ Icc (-η) η :=
      abs_le.1 (by rw [mem_ball_zero_iff, Real.norm_eq_abs] at hτ'; exact hτ'.le)
    refine ⟨coord z, ⟨hd, hτ⟩, (((hgu _ (hbox _ ⟨Ioc_subset_Icc_self hd, hτ⟩)).2 z hzρ).1 ?_).symm⟩
    have hu : (coord z).1 / 2 = Real.sqrt (z.1.1 * z.1.2) := by simp [hcoord]
    have hlu : Real.log z.1.1 + Real.log z.1.2 = 2 * Real.log (Real.sqrt (z.1.1 * z.1.2)) := by
      rw [Real.log_sqrt (by positivity), Real.log_mul hp.ne' hq.ne']
      ring
    obtain ⟨hlp, hlq⟩ := (matching_iff (m := m z) hne).1
      ⟨by rw [hMz, hm]; field_simp, hlu⟩
    have hu0 : 0 < Real.sqrt (z.1.1 * z.1.2) := Real.sqrt_pos.2 (mul_pos hp hq)
    have hp' : z.1.1 = Real.sqrt (z.1.1 * z.1.2) ^ A * Real.exp (m z) := by
      rw [Real.rpow_def_of_pos hu0, ← Real.exp_add, mul_comm _ A, ← hlp, Real.exp_log hp]
    have hq' : z.1.2 = Real.sqrt (z.1.1 * z.1.2) ^ B * Real.exp (-m z) := by
      rw [Real.rpow_def_of_pos hu0, ← Real.exp_add, mul_comm _ B, ← sub_eq_add_neg, ← hlq,
        Real.exp_log hq]
    simp only [hΨ, hparam, hu, Prod.mk_eq_zero, sub_eq_zero]
    exact ⟨⟨hp', hq'⟩, hΦz, rfl⟩

end BorderedFloer.Strips.East
