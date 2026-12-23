/-
Families of sections with jointly smooth readings are smooth in every order of the scale.
-/
import Canon.Lemmas.Analysis.DiracBootstrap.Linearisation
import Canon.Lemmas.Analysis.DiracSystem.Scale.Family.Evaluation
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Jointly smooth families are smooth on the scale

Let the readings of a family of sections over an open set of a finite-dimensional space be
jointly smooth. Its difference quotients are Cauchy in every order, so the partial derivatives
are families of sections again, and the error of linearisation is quadratic in every order. So
the family is smooth into every order; conversely such a family has jointly smooth readings.

## Main results

* `DiracSystem.Readings.IsDirac.exists_read_eq_fderiv`: the partial derivatives are sections.
* `DiracSystem.Readings.IsDirac.contDiffOn_embed_of_read`: smoothness into every order.
* `DiracSystem.Readings.IsDirac.contDiffOn_embed_iff_read`: the equivalence.
-/

open MeasureTheory Module Set Filter UniformSpace Asymptotics
open scoped RealInnerProductSpace ContDiff Topology

noncomputable section

namespace DiracSystem.Readings.IsDirac

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {κ : Type*} [Fintype κ]
  {ι : Type*} [Fintype ι] {X : Readings F S κ μ} {T : End ℝ S}
  {a : κ → ι → E → F →L[ℝ] F} {b : κ → E → F →L[ℝ] F} {bas : Basis ι ℝ E}
  (h : X.IsDirac bas T a b) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] {V : Set P} (hV : IsOpen V) {σ : P → S}
  (hσ : ∀ c, ContDiffOn ℝ ∞ (fun z : P × E => X.read c (σ z.1) z.2) (V ×ˢ X.domain c))

include h hV hσ

/-- The partial derivative of a jointly smooth family is a section. -/
theorem exists_read_eq_fderiv {p : P} (hp : p ∈ V) (w : P) :
    ∃ u : S, ∀ c, ∀ x ∈ X.domain c,
      X.read c u x = fderiv ℝ (fun z : P × E => X.read c (σ z.1) z.2) (p, x) (w, 0) := by
  obtain ⟨r, hr, hrV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds hp)
  have hB := isCompact_closedBall p r
  have hBc := convex_closedBall p r
  set t : ℕ → ℝ := fun i => r / ((i + 1) * (‖w‖ + 1)) with ht
  have ht0 : ∀ i, 0 < t i := fun i => by positivity
  have htl : Tendsto t atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (r / (‖w‖ + 1))
    rw [mul_zero] at this
    exact this.congr fun i => by simp only [ht]; field_simp
  have hq : ∀ i, p + t i • w ∈ Metric.closedBall p r := fun i => by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (ht0 i), ht]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h1 : ‖w‖ ≤ (i + 1 : ℝ) * (‖w‖ + 1) := by
      nlinarith [norm_nonneg w, Nat.cast_nonneg (α := ℝ) i]
    exact mul_le_mul_of_nonneg_left h1 hr.le
  set u : ℕ → S := fun i => (t i)⁻¹ • (σ (p + t i • w) - σ p)
  have hrd : ∀ c i, ∀ x ∈ X.domain c, X.read c (u i) x - fderiv ℝ
      (fun z : P × E => X.read c (σ z.1) z.2) (p, x) (w, 0) =
      (t i)⁻¹ • (X.read c (σ (p + t i • w)) x - X.read c (σ p) x -
        fderiv ℝ (fun z : P × E => X.read c (σ z.1) z.2) (p, x) (p + t i • w - p, 0)) := by
    intro c i x _
    rw [add_sub_cancel_left,
      show ((t i • w, 0) : P × E) = t i • (w, 0) from by simp [Prod.smul_mk], map_smul]
    simp only [map_smul, map_sub, Pi.smul_apply, Pi.sub_apply, smul_sub,
      inv_smul_smul₀ (ht0 i).ne']
  have hcs : ∀ m, CauchySeq fun i => h.solvableOperator.embed m (u i) := by
    intro m
    obtain ⟨C, hC⟩ := h.exists_norm_pow_le_of_read (m := m)
      (p := fun n : ℕ × ℕ => (t n.1 + t n.2)⁻¹ • (u n.1 - u n.2)) fun c => by
      have hsum : ∀ n : ℕ × ℕ, 0 < t n.1 + t n.2 := fun n => add_pos (ht0 _) (ht0 _)
      have hb := fun (π : ℕ × ℕ → ℕ) (e : ℝ) (he : |e| ≤ 1)
          (hle : ∀ n, t (π n) ≤ t n.1 + t n.2) =>
        isBddSobolev_linearisation (μ := μ) (v := bas) hV (X.isOpen_domain c) (hσ c) hB hBc hrV
          (p := fun _ => p) (q := fun n => p + t (π n) • w)
          (s := fun n => e * ((t n.1 + t n.2)⁻¹ * (t (π n))⁻¹)) (M := ‖w‖ ^ 2)
          (fun _ => Metric.mem_closedBall_self hr.le) (fun n => hq _) (fun n => by
            rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (ht0 _), mul_pow,
              abs_mul, abs_of_pos (mul_pos (inv_pos.mpr (hsum n)) (inv_pos.mpr (ht0 _)))]
            have h1 : (t n.1 + t n.2)⁻¹ * (t (π n))⁻¹ * t (π n) ^ 2 ≤ 1 := by
              rw [pow_two, mul_assoc, inv_mul_cancel_left₀ (ht0 _).ne',
                inv_mul_le_iff₀ (hsum n), mul_one]
              exact hle n
            nlinarith [mul_le_mul he h1 (mul_nonneg (mul_nonneg (inv_nonneg.mpr (hsum n).le)
              (inv_nonneg.mpr (ht0 (π n)).le)) (sq_nonneg _)) zero_le_one, sq_nonneg ‖w‖]) m
      refine ((hb Prod.fst 1 (by norm_num) fun n => le_add_of_nonneg_right (ht0 _).le).add
        (X.isOpen_domain c) (hb Prod.snd (-1) (by norm_num)
          fun n => le_add_of_nonneg_left (ht0 _).le)).congr (X.isOpen_domain c) fun n x hx => ?_
      dsimp only
      rw [one_mul, neg_one_mul, neg_smul, mul_smul, mul_smul, ← hrd c n.1 x hx,
        ← hrd c n.2 x hx]
      simp only [map_smul, map_sub, Pi.smul_apply, Pi.sub_apply, smul_sub]
      abel
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (0, 0))
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htl (ε / (2 * (C + 1))) (by positivity)
    refine ⟨N, fun i hi j hj => ?_⟩
    have h2 := hC (i, j)
    have hs := add_pos (ht0 i) (ht0 j)
    rw [map_smul, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hs, inv_mul_le_iff₀ hs,
      ← h.solvableOperator.norm_embed, map_sub] at h2
    have hi' := hN i hi
    have hj' := hN j hj
    rw [Real.dist_eq, sub_zero, abs_of_pos (ht0 _), lt_div_iff₀ (by positivity)] at hi' hj'
    rw [dist_eq_norm]
    refine h2.trans_lt ?_
    nlinarith [ht0 i, ht0 j]
  obtain ⟨u', hu'⟩ := h.exists_tendsto_embed_of_cauchySeq hcs
  refine ⟨u', fun c x hx => ?_⟩
  obtain ⟨L, -, hL⟩ :=
    h.exists_contDiffOn_evaluation (k := 0) (m := 1 + Fintype.card ι) (by omega) c
  have h1 : Tendsto (fun i => X.read c (u i) x) atTop (𝓝 (X.read c u' x)) := by
    simpa only [Function.comp_def, hL x hx] using
      ((L x).continuous.tendsto _).comp (hu' (1 + Fintype.card ι))
  refine tendsto_nhds_unique h1 (tendsto_iff_norm_sub_tendsto_zero.mpr ?_)
  obtain ⟨C, hC0, hC⟩ := exists_norm_linearisation_le hV (X.isOpen_domain c) (hσ c) hB hBc hrV
    (isCompact_singleton (x := x)) (singleton_subset_iff.mpr hx)
  refine squeeze_zero (fun i => norm_nonneg _) (fun i => ?_)
    (show Tendsto (fun i => C * ‖w‖ ^ 2 * t i) atTop (𝓝 0) by simpa using htl.const_mul _)
  rw [hrd c i x hx, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (ht0 i),
    inv_mul_le_iff₀ (ht0 i)]
  refine (hC p (Metric.mem_closedBall_self hr.le) _ (hq i) x rfl).trans_eq ?_
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (ht0 i)]
  ring

/-- A jointly smooth family is of every class `C^k` into every order. -/
theorem contDiffOn_embed_of_read_nat (k m : ℕ) :
    ContDiffOn ℝ k (fun p => h.solvableOperator.embed m (σ p)) V := by
  classical
  set β := Module.finBasis ℝ P
  have key : ∀ {τ : P → S},
      (∀ c, ContDiffOn ℝ ∞ (fun z : P × E => X.read c (τ z.1) z.2) (V ×ˢ X.domain c)) →
      ∃ τ' : Fin (finrank ℝ P) → P → S,
        (∀ i c, ContDiffOn ℝ ∞ (fun z : P × E => X.read c (τ' i z.1) z.2)
          (V ×ˢ X.domain c)) ∧
        ∀ p ∈ V, HasFDerivAt (fun q => h.solvableOperator.embed m (τ q))
          (∑ i, (LinearMap.toContinuousLinearMap (β.coord i)).smulRight
            (h.solvableOperator.embed m (τ' i p))) p := by
    intro τ hτ
    choose! τ' hτ' using fun i => fun p hp => h.exists_read_eq_fderiv hV hτ (p := p) hp (β i)
    refine ⟨τ', fun i c => (contDiffOn_fderiv_apply (hV.prod (X.isOpen_domain c)) (hτ c)
      (β i, 0)).congr fun z hz => hτ' i z.1 hz.1 c z.2 hz.2, fun p hp => ?_⟩
    obtain ⟨r, hr, hrV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds hp)
    obtain ⟨C, hC⟩ := h.exists_norm_pow_le_of_read (m := m)
      (p := fun q : Metric.closedBall p r =>
        (‖(q : P) - p‖ ^ 2)⁻¹ • (τ q - τ p - ∑ i, β.coord i (q - p) • τ' i p)) fun c => by
      refine (isBddSobolev_linearisation (μ := μ) (v := bas) hV (X.isOpen_domain c) (hτ c)
        (isCompact_closedBall p r) (convex_closedBall p r) hrV (p := fun _ => p)
        (q := fun q : Metric.closedBall p r => (q : P))
        (s := fun q => (‖(q : P) - p‖ ^ 2)⁻¹) (M := 1)
        (fun _ => Metric.mem_closedBall_self hr.le) (fun q => q.2) (fun q => ?_) m).congr
        (X.isOpen_domain c) fun q x hx => ?_
      · rw [abs_of_nonneg (by positivity)]
        exact inv_mul_le_one
      · have hlin : ((q : P) - p, (0 : E)) = ∑ i, β.coord i (q - p) • (β i, (0 : E)) := by
          conv_lhs => rw [← β.sum_repr ((q : P) - p)]
          simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
        simp only [map_smul, map_sub, map_sum, Pi.smul_apply, Pi.sub_apply, Finset.sum_apply,
          hlin, hτ' _ p hp c x hx]
    rw [hasFDerivAt_iff_isLittleO]
    refine IsBigO.trans_isLittleO (IsBigO.of_bound (max C 0) ?_)
      (isLittleO_pow_sub_sub p one_lt_two)
    filter_upwards [Metric.closedBall_mem_nhds p hr] with q hq
    rw [norm_pow, norm_norm]
    rcases eq_or_ne q p with rfl | hqp
    · simp
    have h2 := hC ⟨q, hq⟩
    have hpos : 0 < ‖q - p‖ ^ 2 := by positivity [sub_ne_zero.mpr hqp]
    rw [map_smul, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hpos, inv_mul_le_iff₀ hpos,
      ← h.solvableOperator.norm_embed, mul_comm] at h2
    refine le_trans (le_of_eq_of_le ?_ h2) (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le)
    simp [map_sum]
  induction k generalizing σ with
  | zero =>
    obtain ⟨τ', -, hd⟩ := key hσ
    exact contDiffOn_zero.mpr fun p hp => (hd p hp).continuousAt.continuousWithinAt
  | succ k ih =>
    obtain ⟨τ', hτ', hd⟩ := key hσ
    rw [show ((k + 1 : ℕ) : ℕ∞ω) = (k : ℕ∞ω) + 1 from by norm_cast,
      contDiffOn_succ_iff_fderiv_of_isOpen hV]
    exact ⟨fun p hp => (hd p hp).differentiableAt.differentiableWithinAt, by simp,
      (ContDiffOn.sum fun i _ => (contDiffOn_const
        (c := LinearMap.toContinuousLinearMap (β.coord i))).smulRight (ih (hτ' i))).congr
        fun p hp => (hd p hp).fderiv⟩

/-- **A family with jointly smooth readings is smooth into every order.** -/
theorem contDiffOn_embed_of_read (m : ℕ) :
    ContDiffOn ℝ ∞ (fun p => h.solvableOperator.embed m (σ p)) V :=
  contDiffOn_infty.mpr fun k => h.contDiffOn_embed_of_read_nat hV hσ k m

omit hσ in
/-- Families smooth into every order are those with jointly smooth readings. -/
theorem contDiffOn_embed_iff_read :
    (∀ m, ContDiffOn ℝ ∞ (fun p => h.solvableOperator.embed m (σ p)) V) ↔
      ∀ c, ContDiffOn ℝ ∞ (fun z : P × E => X.read c (σ z.1) z.2) (V ×ˢ X.domain c) :=
  ⟨fun hm c => h.contDiffOn_read_of_embed hm c, fun hc m => h.contDiffOn_embed_of_read hV hc m⟩

end DiracSystem.Readings.IsDirac
