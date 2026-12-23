import Canon.Lemmas.Links2.ManifoldSpace.Ambient
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Pushing the part of a submanifold between two walls

Sets that tend to a submanifold `S₀` of `ℝ × ℝ^N` are its images under maps that tend to the
identity. If all of them are products with a line near the walls of a slab, then the maps can be
chosen in such a way that they keep the part in the slab, even if the walls move.

## Main results

* `ComparisonTheorems.CobordismCategory.exists_push_slab`: the maps.
-/

open Filter HigherBord Set Topology
open Published2.ManifoldSpace
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.CobordismCategory

/-- Constants that tend to a constant do so with all derivatives. -/
theorem tendstoJets_of_tendsto {P E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter P} {c : P → F} {c₀ : F}
    (h : Tendsto c l (𝓝 c₀)) (x : E) : TendstoJets ⊤ l (fun s _ ↦ c s) (fun _ ↦ c₀) x := by
  refine ⟨.of_forall fun _ ↦ contDiffAt_const, .of_forall fun _ ↦ contDiffAt_const, fun k _ ↦ ?_⟩
  cases k with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp]
    exact ((continuousMultilinearCurryFin0 ℝ E F).symm.continuous.tendsto c₀).comp
      (h.comp tendsto_fst)
  | succ k =>
    simp only [iteratedFDeriv_succ_const]
    exact tendsto_const_nhds

/-- Maps that tend to the identity move the points less and less. -/
theorem eventually_norm_sub_lt {P E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter P}
    {K : Set E} {Θ : P → E → E} (h : TendstoId l K Θ) (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ s in l, ∀ e, ‖Θ s e - e‖ < δ :=
  (h.eventually_norm_lt hK 0 hδ).mono fun s hs e ↦ by simpa using hs e 0 le_rfl

/-- Maps that tend to the identity are surjective in the end. -/
theorem eventually_surjective {P E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {l : Filter P} {K : Set E} {Θ : P → E → E} (h : TendstoId l K Θ)
    (hK : IsCompact K) : ∀ᶠ s in l, Function.Surjective (Θ s) := by
  filter_upwards [h.eventually_isAmbient isOpen_univ hK (subset_univ K),
    h.eventually_norm_lt hK 1 one_half_pos] with s hs hs' w
  have hd : Differentiable ℝ fun e ↦ Θ s e - e := (hs.contDiff.differentiable (by simp)).sub
    differentiable_id
  have hL : LipschitzWith (1 / 2) fun e ↦ Θ s e - e := lipschitzWith_of_nnnorm_fderiv_le
    (fun e ↦ hd e) fun e ↦ by
      have := (hs' e 1 le_rfl).le
      rw [norm_iteratedFDeriv_one] at this
      simpa [← NNReal.coe_le_coe] using this
  have hc : ContractingWith (1 / 2) fun e ↦ w - (Θ s e - e) :=
    ⟨NNReal.half_lt_self one_ne_zero, by simpa using (LipschitzWith.const w).sub hL⟩
  have h₁ : w - (Θ s (hc.fixedPoint _) - hc.fixedPoint _) = hc.fixedPoint _ :=
    hc.fixedPoint_isFixedPt
  exact ⟨hc.fixedPoint, by rw [sub_eq_iff_eq_add, add_sub_cancel] at h₁; exact h₁.symm⟩

/-- **Sets near a submanifold are its images between two walls**, if they are products near the
walls. -/
theorem exists_push_slab {N : ℕ} {P : Type*} {l : Filter P} {d : ℕ}
    {S : P → Set (EuclideanSpace ℝ (Fin (N + 1)))} {S₀ : Set (EuclideanSpace ℝ (Fin (N + 1)))}
    (hs : IsSubmanifold d S₀) (hcl : IsClosed S₀) (hS : ∀ e, TendstoAt l S S₀ e) {t : P → ℝ × ℝ}
    {a b : ℝ} (hab : a < b) (ht : Tendsto t l (𝓝 (a, b))) {ε : ℝ} (hε : 0 < ε)
    (hc : ∀ᶠ s in l, ∀ e r, (e 0 < (t s).1 + ε ∧ e 0 + r < (t s).1 + ε ∨
      (t s).2 - ε < e 0 ∧ (t s).2 - ε < e 0 + r) → (e + EuclideanSpace.single 0 r ∈ S s ↔ e ∈ S s))
    (R : ℝ) : ∃ (K : Set (EuclideanSpace ℝ (Fin (N + 1))))
      (Ψ : P → EuclideanSpace ℝ (Fin (N + 1)) → EuclideanSpace ℝ (Fin (N + 1))),
      IsCompact K ∧ TendstoId l K Ψ ∧ ∀ᶠ s in l, ∀ e, ‖e‖ ≤ R →
        (Ψ s e ∈ S s ∧ Ψ s e 0 ∈ Icc (t s).1 (t s).2 ↔ e ∈ S₀ ∧ e 0 ∈ Icc a b) := by
  obtain ⟨K₁, Φ, hK₁, -, hΦ, hΦS⟩ := exists_push (U := univ) isOpen_univ hs
    (by rw [hcl.closure_eq]; exact inter_subset_left) (fun e _ ↦ hS e)
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (N + 1))) (R + 1)) (subset_univ _)
  let δ := min ε (b - a) / 8
  have hδ : 0 < δ := div_pos (lt_min hε (sub_pos.2 hab)) (by norm_num)
  have hδε : 8 * δ ≤ ε := by simp only [δ]; linarith [min_le_left ε (b - a)]
  have hδh : 8 * δ ≤ b - a := by simp only [δ]; linarith [min_le_right ε (b - a)]
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin (N + 1))) :=
    ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  let β : ContDiffBump ((a + b) / 2) :=
    ⟨(b - a) / 2 - 2 * δ, (b - a) / 2 - δ, by linarith, by linarith⟩
  let v : EuclideanSpace ℝ (Fin (N + 1)) := EuclideanSpace.single 0 1
  let τ (w : EuclideanSpace ℝ (Fin (N + 1)) × EuclideanSpace ℝ (Fin (N + 1)) × ℝ × ℝ) : ℝ :=
    χ w.1 * (1 - β (w.1 0)) *
      (w.2.2.1 + (w.1 0 - a) * ((w.2.2.2 - w.2.2.1) / (b - a)) - w.2.1 0)
  have h₀ : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin (N + 1)) ↦ w 0 :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin (N + 1)) →L[ℝ] ℝ).contDiff
  have hτ : ContDiff ℝ ∞ τ :=
    ((χ.contDiff.comp contDiff_fst).mul
      (contDiff_const.sub (β.contDiff.comp (h₀.comp contDiff_fst)))).mul
        ((contDiff_snd.snd.fst.add (((h₀.comp contDiff_fst).sub contDiff_const).mul
          ((contDiff_snd.snd.snd.sub contDiff_snd.snd.fst).div_const _))).sub
            (h₀.comp contDiff_snd.fst))
  have hm : ContDiff ℝ ∞ fun w ↦ w.2.1 + τ w • v :=
    contDiff_snd.fst.add (hτ.smul contDiff_const)
  let Ψ : P → EuclideanSpace ℝ (Fin (N + 1)) → EuclideanSpace ℝ (Fin (N + 1)) := fun s e ↦
    Φ s e + τ (e, Φ s e, t s) • v
  have hΨ : TendstoId l (K₁ ∪ Metric.closedBall 0 (|R| + 2)) Ψ := by
    refine ⟨fun e ↦ ?_, fun s e he ↦ ?_⟩
    · have h := (TendstoJets.const contDiff_id e).prodMk
        ((hΦ.tendstoJets e).prodMk (tendstoJets_of_tendsto ht e))
      refine (TendstoJets.comp (.const hm _) h).congr (.of_forall fun _ ↦ rfl)
        (.of_forall fun e ↦ ?_)
      have h₁ : b - a ≠ 0 := (sub_pos.2 hab).ne'
      simp [τ, div_self h₁]
    · have h₁ : χ e = 0 := χ.zero_of_le_dist
        (not_le.1 fun h ↦ he (.inr (Metric.mem_closedBall.2 h))).le
      simp [Ψ, τ, h₁, hΦ.apply_eq s e fun h ↦ he (.inl h)]
  refine ⟨_, Ψ, hK₁.union (isCompact_closedBall _ _), hΨ, ?_⟩
  have hδ₁ : 0 < min (δ / 2) 1 := lt_min (half_pos hδ) one_pos
  filter_upwards [hΦS, hc, eventually_norm_sub_lt hΦ hK₁ hδ₁,
    eventually_norm_sub_lt hΨ (hK₁.union (isCompact_closedBall _ _)) hδ₁,
    hΦ.eventually_isAmbient isOpen_univ hK₁ (subset_univ _),
    ht.eventually (Metric.ball_mem_nhds _ (half_pos hδ))] with s h₁ h₂ h₃ h₄ h₅ h₆ e he
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt] at h₆
  have h₇ := abs_lt.1
    ((PiLp.norm_apply_le (Φ s e - e) 0).trans_lt ((h₃ e).trans_le (min_le_left _ _)))
  have h₈ := abs_lt.1
    ((PiLp.norm_apply_le (Ψ s e - e) 0).trans_lt ((h₄ e).trans_le (min_le_left _ _)))
  rw [PiLp.sub_apply] at h₇ h₈
  have hv : τ (e, Φ s e, t s) • v = EuclideanSpace.single 0 (τ (e, Φ s e, t s)) := by
    ext i
    by_cases hi : i = 0 <;> simp [v, hi]
  have hΨ₀ : Ψ s e 0 = Φ s e 0 + τ (e, Φ s e, t s) := by simp [Ψ, v]
  have hχ : χ e = 1 := χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2
    (he.trans ((le_abs_self R).trans (le_add_of_nonneg_right zero_le_one))))
  have hΦe : Φ s e ∈ S s ↔ e ∈ S₀ := by
    have hR : Φ s e ∈ Metric.closedBall 0 (R + 1) := by
      have := norm_le_norm_add_norm_sub' (Φ s e) e
      rw [mem_closedBall_zero_iff]
      linarith [(h₃ e).trans_le (min_le_right _ _)]
    have := Set.ext_iff.1 h₁ (Φ s e)
    rw [mem_inter_iff, mem_inter_iff, and_iff_left hR, and_iff_left hR] at this
    rw [this, h₅.isEmbedding.injective.mem_set_image]
  refine and_congr (Iff.trans ?_ hΦe) ?_
  · by_cases hβ : e 0 ∈ Metric.closedBall ((a + b) / 2) ((b - a) / 2 - 2 * δ)
    · have : Ψ s e = Φ s e := by simp [Ψ, τ, β.one_of_mem_closedBall hβ]
      rw [this]
    · change Φ s e + τ (e, Φ s e, t s) • v ∈ S s ↔ _
      rw [hv]
      refine h₂ _ _ ?_
      rw [← hΨ₀]
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le, not_and_or, not_le, not_le] at hβ
      exact hβ.imp (fun h ↦ ⟨by linarith, by linarith⟩) fun h ↦ ⟨by linarith, by linarith⟩
  · by_cases hβ : e 0 ∈ Metric.ball ((a + b) / 2) ((b - a) / 2 - δ)
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hβ
      exact iff_of_true ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    · have h₉ : β (e 0) = 0 := β.zero_of_le_dist (not_lt.1 hβ)
      have h₁₀ : Ψ s e 0 = (t s).1 + (e 0 - a) * (((t s).2 - (t s).1) / (b - a)) := by
        rw [hΨ₀]
        simp [τ, hχ, h₉]
      have h₁₁ : 0 < ((t s).2 - (t s).1) / (b - a) := div_pos (by linarith) (sub_pos.2 hab)
      rw [h₁₀]
      refine and_congr ?_ ?_
      · rw [le_add_iff_nonneg_right, mul_nonneg_iff_of_pos_right h₁₁, sub_nonneg]
      · have h₁₂ := mul_le_mul_iff_of_pos_right h₁₁ (b := e 0 - a) (c := b - a)
        rw [mul_div_cancel₀ _ (sub_pos.2 hab).ne', sub_le_sub_iff_right] at h₁₂
        rw [← le_sub_iff_add_le', h₁₂]

end ComparisonTheorems.CobordismCategory
