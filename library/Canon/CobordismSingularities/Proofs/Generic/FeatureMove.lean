import Canon.CobordismLow.Structured.Proofs.Generic.Bump

/-!
# Moves of the times by features of the positions

Given a family of bordisms, a window inside its box, a smooth feature of the positions and a
space of smooth functions of feature and time, there is one small move of the times, over the
parameters of the family times those of the functions, which is the function near all points
that it brings into the window.  Near the heights of the family it depends only on the
feature, the times and the parameters, so it respects every symmetry and every collar that the
feature respects.  It never moves positions and does nothing outside a compact part of the box.

## Main results

* `CobordismSingularities.Generic.exists_featureMove`.

## Main definitions

* `CobordismSingularities.Generic.midWindow σ lo hi s`: times halfway to the edge of the box.
-/

open CategoryTheory Opposite Set Filter Canon Canon.Bordism
open CobordismLow.DimensionOne (pullFamily)
open CobordismLow.Generic
open scoped Topology ContDiff

noncomputable section

namespace CobordismSingularities.Generic

variable {n m N K : ℕ} {k : Fin n → ℕ} {b : SimplexCategory}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A cut-off in the times with continuous walls and steepness: one within the inner walls and
zero outside the outer ones, smooth along the times. -/
theorem exists_timeCut {S : Type*} [TopologicalSpace S] {a b g : Fin n → S → ℝ}
    (ha : ∀ i, Continuous (a i)) (hb : ∀ i, Continuous (b i)) (hg : ∀ i, Continuous (g i))
    (hg₀ : ∀ i s, 0 < g i s) :
    ∃ (cut : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
      (φ : C(S, (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ))), ContDiff ℝ ∞ cut ∧
      (∀ t s, ¬(∀ i, a i s ≤ t i ∧ t i ≤ b i s) → cut (t, φ s) = 0) ∧
      ∀ t s, (∀ i, a i s + g i s ≤ t i ∧ t i ≤ b i s - g i s) → cut (t, φ s) = 1 := by
  refine ⟨fun z ↦ ∏ i, Real.smoothTransition ((z.1 i - z.2.1 i) * z.2.2.2 i) *
      Real.smoothTransition ((z.2.2.1 i - z.1 i) * z.2.2.2 i),
    ⟨fun s ↦ (fun i ↦ a i s, fun i ↦ b i s, fun i ↦ (g i s)⁻¹),
      (continuous_pi ha).prodMk ((continuous_pi hb).prodMk
        (continuous_pi fun i ↦ (hg i).inv₀ fun s ↦ (hg₀ i s).ne'))⟩,
    contDiff_prod fun i _ ↦ ?_, fun t s ht ↦ ?_, fun t s ht ↦ ?_⟩
  · exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
      (Real.smoothTransition.contDiff.comp (by fun_prop))
  · obtain ⟨i, hi⟩ := not_forall.1 ht
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rcases not_and_or.1 hi with hi | hi
    · exact mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (not_le.1 hi).le)
          (inv_nonneg.2 (hg₀ i s).le))) _
    · exact mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (not_le.1 hi).le)
          (inv_nonneg.2 (hg₀ i s).le)))
  · refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, one_mul]
    · show 1 ≤ (b i s - t i) * (g i s)⁻¹
      rw [← div_eq_mul_inv, one_le_div (hg₀ i s)]
      linarith [(ht i).2]
    · show 1 ≤ (t i - a i s) * (g i s)⁻¹
      rw [← div_eq_mul_inv, one_le_div (hg₀ i s)]
      linarith [(ht i).1]

/-- The times halfway between a window inside the box of a family and the edge of the box. -/
def midWindow (σ : BordismFamily n m k b.len) (lo hi : C(TopologicalSimplex b.len, Fin n → ℝ))
    (s : TopologicalSimplex b.len) : Set (Fin n → ℝ) :=
  {t | ∀ i, t i ∈ Ioo (((σ.intervals i).lo 0 s + lo s i) / 2)
    ((hi s i + (σ.intervals i).hi (Fin.last _) s) / 2)}

/-- The mid window is open. -/
theorem isOpen_midWindow (σ : BordismFamily n m k b.len)
    (lo hi : C(TopologicalSimplex b.len, Fin n → ℝ)) (s : TopologicalSimplex b.len) :
    IsOpen (midWindow σ lo hi s) := by
  have h := isOpen_iInter_of_finite fun i : Fin n ↦ (isOpen_Ioo
    (a := ((σ.intervals i).lo 0 s + lo s i) / 2)
    (b := (hi s i + (σ.intervals i).hi (Fin.last _) s) / 2)).preimage (continuous_apply i)
  refine (congrArg IsOpen (Set.ext fun t ↦ ?_)).mp h
  simp [midWindow]

/-- The mid windows lie in a compact part of the box. -/
theorem exists_isCompact_midWindow (σ : BordismFamily n m k b.len)
    (lo hi : C(TopologicalSimplex b.len, Fin n → ℝ))
    (hlo : ∀ s i, (σ.intervals i).lo 0 s < lo s i)
    (hhi : ∀ s i, hi s i < (σ.intervals i).hi (Fin.last _) s) :
    ∃ Kt, IsCompact Kt ∧ Kt ⊆ σ.intervals.box ∧
      ∀ s, ∀ t ∈ midWindow σ lo hi s, (t, s) ∈ Kt := by
  refine ⟨{q | ∀ i, ((σ.intervals i).lo 0 q.2 + lo q.2 i) / 2 ≤ q.1 i ∧
      q.1 i ≤ (hi q.2 i + (σ.intervals i).hi (Fin.last _) q.2) / 2},
    isCompact_setOf_between
      (fun i ↦ (((σ.intervals i).continuous_lo 0).add
        ((continuous_apply i).comp lo.continuous)).div_const 2)
      (fun i ↦ (((continuous_apply i).comp hi.continuous).add
        ((σ.intervals i).continuous_hi _)).div_const 2),
    fun q hq i ↦ ⟨by linarith [(hq i).1, hlo q.2 i], by linarith [(hq i).2, hhi q.2 i]⟩,
    fun s t ht i ↦ ⟨(ht i).1.le, (ht i).2.le⟩⟩

/-- **The move by a feature.**  `G` tells the change near the heights of the family from the
feature, the times and the parameters. -/
theorem exists_featureMove (σ : BordismFamily n m k b.len) (hN : IsChartBound σ N)
    (Φ : (Fin N → ℝ) → E) (hΦ : ContDiff ℝ ∞ Φ)
    (ev : (Fin K → ℝ) →ₗ[ℝ] E × (Fin n → ℝ) → Fin n → ℝ)
    (hev : ContDiff ℝ ∞ fun z : (Fin K → ℝ) × (E × (Fin n → ℝ)) ↦ ev z.1 z.2)
    (lo hi : C(TopologicalSimplex b.len, Fin n → ℝ))
    (hlo : ∀ s i, (σ.intervals i).lo 0 s < lo s i)
    (hhi : ∀ s i, hi s i < (σ.intervals i).hi (Fin.last _) s) :
    ∃ ε > 0, ∃ (F : Move n N (TopologicalSimplex b.len × (Fin K → ℝ))) (R : ℝ)
        (G : (Fin n → ℝ) × (TopologicalSimplex b.len × (Fin K → ℝ)) → E → Fin n → ℝ),
      (∀ x s, F.change (x, (s, 0)) = 0) ∧
      (∀ (a : SimplexCategory)
        (w : C(TopologicalSimplex a.len, TopologicalSimplex b.len × (Fin K → ℝ))),
        (F.pull w).Fits (pullFamily ((ContinuousMap.mk Prod.fst continuous_fst).comp w) σ)) ∧
      (∀ (s : TopologicalSimplex b.len) (c : Fin K → ℝ) (x : ((Fin N → ℝ) × (Fin n → ℝ))),
        ‖c‖ ≤ ε → inclPoint N (x, s) ∈ σ.total →
          (x + F.change (x, (s, c))).2 ∈ Icc (lo s) (hi s) →
            x.2 ∈ midWindow σ lo hi s ∧
              ∀ᶠ y in 𝓝 x, F.change (y, (s, c)) = (0, ev c (Φ y.1, y.2))) ∧
      (∀ q, (F.change q).1 = 0) ∧
      (∀ x s, inclPoint N (x, s) ∈ σ.total → ‖x.1‖ ≤ R) ∧
      (∀ x p, ‖x.1‖ ≤ R + 1 → F.change (x, p) = (0, G (x.2, p) (Φ x.1))) ∧
      ∃ Kt, IsCompact Kt ∧ Kt ⊆ σ.intervals.box ∧
        ∀ x s c, (x.2, s) ∉ Kt → F.change (x, (s, c)) = 0 := by
  obtain ⟨R, hR₀, hR⟩ := exists_norm_le_of_mem_total (N := N) σ
  let B₀ : Fin n → TopologicalSimplex b.len → ℝ := fun i s ↦ (σ.intervals i).lo 0 s
  let B₁ : Fin n → TopologicalSimplex b.len → ℝ := fun i s ↦ (σ.intervals i).hi (Fin.last _) s
  let g : Fin n → TopologicalSimplex b.len → ℝ :=
    fun i s ↦ min (lo s i - B₀ i s) (B₁ i s - hi s i) / 3
  have hB₀ : ∀ i, Continuous (B₀ i) := fun i ↦ (σ.intervals i).continuous_lo 0
  have hB₁ : ∀ i, Continuous (B₁ i) := fun i ↦ (σ.intervals i).continuous_hi _
  have hg : ∀ i, Continuous (g i) := fun i ↦ by fun_prop
  have hg₀ : ∀ i s, 0 < g i s := fun i s ↦
    div_pos (lt_min (sub_pos.2 (hlo s i)) (sub_pos.2 (hhi s i))) three_pos
  obtain ⟨δ, hδ, hδg⟩ := exists_pos_le hg hg₀
  obtain ⟨cut, φ, hcut, hcut₀, hcut₁⟩ := exists_timeCut (a := fun i s ↦ B₀ i s + g i s)
    (b := fun i s ↦ B₁ i s - g i s) (fun i ↦ (hB₀ i).add (hg i))
    (fun i ↦ (hB₁ i).sub (hg i)) hg hg₀
  let bump : ContDiffBump (0 : Fin N → ℝ) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  let Kt : Set ((Fin n → ℝ) × TopologicalSimplex b.len) :=
    {q | ∀ i, B₀ i q.2 + g i q.2 ≤ q.1 i ∧ q.1 i ≤ B₁ i q.2 - g i q.2}
  have hKt : IsCompact Kt :=
    isCompact_setOf_between (fun i ↦ (hB₀ i).add (hg i)) fun i ↦ (hB₁ i).sub (hg i)
  have hKbox : Kt ⊆ σ.intervals.box := fun q hq i ↦
    ⟨by linarith [(hq i).1, hg₀ i q.2], by linarith [(hq i).2, hg₀ i q.2]⟩
  let T : Set (((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex b.len) :=
    {q | ‖q.1.1‖ ≤ R + 2 ∧ (q.1.2, q.2) ∈ Kt}
  have hT : IsCompact T := isCompact_setOf_norm_le_and_mem (R + 2) hKt
  let raw : ((Fin N → ℝ) × (Fin n → ℝ)) × (TopologicalSimplex b.len × (Fin K → ℝ)) →
      (Fin N → ℝ) × (Fin n → ℝ) :=
    fun q ↦ (0, (bump q.1.1 * cut (q.1.2, φ q.2.1)) • ev q.2.2 (Φ q.1.1, q.1.2))
  have hraw : IsSmoothAlongFibres raw univ :=
    IsSmoothAlongFibres.of_contDiff_param
      (g := fun z : ((Fin N → ℝ) × (Fin n → ℝ)) ×
          (((Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) × (Fin K → ℝ)) ↦
        ((0 : Fin N → ℝ), (bump z.1.1 * cut (z.1.2, z.2.1)) • ev z.2.2 (Φ z.1.1, z.1.2)))
      (contDiff_const.prodMk
        (((bump.contDiff.comp (contDiff_fst.comp contDiff_fst)).mul
            (hcut.comp (by fun_prop : ContDiff ℝ ∞ fun z : ((Fin N → ℝ) × (Fin n → ℝ)) ×
              (((Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) × (Fin K → ℝ)) ↦ (z.1.2, z.2.1)))).smul
          (hev.comp ((contDiff_snd.comp contDiff_snd).prodMk
            ((hΦ.comp (contDiff_fst.comp contDiff_fst)).prodMk
              (contDiff_snd.comp contDiff_fst))))))
      (φ := fun p : TopologicalSimplex b.len × (Fin K → ℝ) ↦ (φ p.1, p.2))
      ((φ.continuous.comp continuous_fst).prodMk continuous_snd) univ
  have hzero : ∀ x s c, (x, s) ∉ T → raw (x, (s, c)) = 0 := fun x s c hx ↦ by
    refine Prod.ext rfl (smul_eq_zero_of_left ?_ _)
    by_cases hu : ‖x.1‖ ≤ R + 2
    · exact mul_eq_zero_of_right _ (hcut₀ _ _ fun h ↦ hx ⟨hu, h⟩)
    · exact mul_eq_zero_of_left (bump.zero_of_le_dist (by
        rw [dist_zero_right]; exact (not_le.1 hu).le)) _
  have hhom : ∀ (t : ℝ) x s c, raw (x, (s, t • c)) = t • raw (x, (s, c)) := fun t x s c ↦ by
    simp only [raw, Prod.smul_mk, smul_zero, map_smul, Pi.smul_apply, smul_comm t]
  obtain ⟨C, hC0, hC⟩ := exists_bound_of_homogeneous hraw hT hzero hhom
  obtain ⟨ε₀, hε₀, hmove⟩ := exists_smallMove σ hN hT fun q hq ↦ hKbox hq.2
  obtain ⟨ε, hε, hε1, hεC, hεδ⟩ := exists_small_radius hC0 hε₀ hδ
  obtain ⟨clamp, hclamp, hclamp_le, hclamp_self⟩ := exists_clamp (P := Fin K → ℝ) hε
  let f : ((Fin N → ℝ) × (Fin n → ℝ)) × (TopologicalSimplex b.len × (Fin K → ℝ)) →
      (Fin N → ℝ) × (Fin n → ℝ) := fun q ↦ raw (q.1, (q.2.1, clamp q.2.2))
  have hf : IsSmoothAlongFibres f univ :=
    (hraw.pullback (g := fun p : TopologicalSimplex b.len × (Fin K → ℝ) ↦
      (p.1, clamp p.2)) (by fun_prop)).mono (by simp)
  have hfε : ∀ q, ‖f q‖ ≤ C * ε ∧ ‖fibreDeriv f q‖ ≤ C * ε := fun q ↦ by
    have h := hC q.1 q.2.1 _ ((hclamp_le q.2.2).trans hε1)
    have hm := mul_le_mul_of_nonneg_left (hclamp_le q.2.2) hC0.le
    exact ⟨h.1.trans hm, h.2.trans hm⟩
  obtain ⟨F, hFf, hfit⟩ := hmove ⟨Prod.fst, continuous_fst⟩ f hf (fun q hq ↦ hzero _ _ _ hq)
    (fun q ↦ (hfε q).1.trans hεC) fun q ↦ (hfε q).2.trans hεC
  refine ⟨ε, hε, F, R, fun p e ↦ cut (p.1, φ p.2.1) • ev (clamp p.2.2) (e, p.1), fun x s ↦ ?_,
    fun a w ↦ hfit a w, fun s c x hc hx hwin ↦ ?_, fun q ↦ by rw [hFf], hR, fun x p hx ↦ ?_,
    Kt, hKt, hKbox, fun x s c h ↦ by rw [hFf]; exact hzero _ _ _ fun h' ↦ h h'.2⟩
  · simpa [hFf, f, hclamp_self 0 (by simpa using hε.le)] using hhom 0 x s 0
  · have hx₂ : ∀ i, B₀ i s + g i s + g i s < x.2 i ∧ x.2 i < B₁ i s - g i s - g i s := fun i ↦ by
      have hb : |(F.change (x, (s, c))).2 i| < δ := by
        refine lt_of_le_of_lt ?_ hεδ
        rw [← Real.norm_eq_abs]
        refine ((norm_le_pi_norm (F.change (x, (s, c))).2 i).trans
          (norm_snd_le (F.change (x, (s, c))))).trans ?_
        rw [hFf]
        exact (hfε _).1
      have w₁ := hwin.1 i
      have w₂ := hwin.2 i
      simp only [Prod.snd_add, Pi.add_apply] at w₁ w₂
      have h3 : 3 * g i s ≤ lo s i - B₀ i s ∧ 3 * g i s ≤ B₁ i s - hi s i := by
        simp only [g]
        exact ⟨by linarith [min_le_left (lo s i - B₀ i s) (B₁ i s - hi s i)],
          by linarith [min_le_right (lo s i - B₀ i s) (B₁ i s - hi s i)]⟩
      have := abs_lt.1 hb
      constructor <;> linarith [hδg i s, h3.1, h3.2]
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hb : |(F.change (x, (s, c))).2 i| < δ := by
        refine lt_of_le_of_lt ?_ hεδ
        rw [← Real.norm_eq_abs]
        refine ((norm_le_pi_norm (F.change (x, (s, c))).2 i).trans
          (norm_snd_le (F.change (x, (s, c))))).trans ?_
        rw [hFf]
        exact (hfε _).1
      have := abs_lt.1 hb
      have w₁ := hwin.1 i
      have w₂ := hwin.2 i
      simp only [Prod.snd_add, Pi.add_apply] at w₁ w₂
      have h3 : 3 * g i s ≤ lo s i - B₀ i s ∧ 3 * g i s ≤ B₁ i s - hi s i := by
        simp only [g]
        exact ⟨by linarith [min_le_left (lo s i - B₀ i s) (B₁ i s - hi s i)],
          by linarith [min_le_right (lo s i - B₀ i s) (B₁ i s - hi s i)]⟩
      exact ⟨by show (B₀ i s + lo s i) / 2 < x.2 i; linarith [hδg i s, h3.1, hg₀ i s],
        by show x.2 i < (hi s i + B₁ i s) / 2; linarith [hδg i s, h3.2, hg₀ i s]⟩
    filter_upwards [continuous_fst.norm.continuousAt.eventually_lt continuousAt_const
        ((hR x s hx).trans_lt (lt_add_one R)),
      eventually_all.2 fun i ↦ (continuousAt_const.eventually_lt
        (((continuous_apply i).comp continuous_snd).continuousAt) (hx₂ i).1).and
          ((((continuous_apply i).comp continuous_snd).continuousAt).eventually_lt
            continuousAt_const (hx₂ i).2)] with y hy₁ hy₂
    rw [hFf]
    show raw (y, (s, clamp c)) = _
    simp only [raw, hclamp_self c hc]
    rw [bump.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hy₁.le), one_mul,
      hcut₁ y.2 s fun i ↦ ⟨(hy₂ i).1.le, (hy₂ i).2.le⟩, one_smul]
  · rw [hFf]
    show raw (x, (p.1, clamp p.2)) = _
    simp only [raw]
    rw [bump.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hx), one_mul]

end CobordismSingularities.Generic
