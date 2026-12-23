/-
Straightening the rows of a chart about a column.
-/
import Canon.Lemmas.Analysis.RowRescale

/-!
# Straightening the rows of a chart

Let `K` be a smooth map of the plane into a Banach space, a chart of a band around the column
`x = x₀`. For a scale `l` the chart with straightened rows is
`(x, t) ↦ K (x₀, t) + rowRescale (K (x₀ + ·, ·)) l (x - x₀, t)`: for `l = 1` it is `K`, for
`0 < l < 1` its rows are the rows of `K` magnified about the column `x₀`, and for `l = 0` they
are the tangent lines of the rows of `K` at the column `x₀`. The points of the column `x₀` are
not moved.

## Main definitions and results

* `RowRescale.straightChart K x₀ l`: the chart `K` with its rows straightened by the scale `l`
  about the column `x₀`.
* `RowRescale.contDiff_straightChart`: it is smooth, jointly in the scale and the point.
* `RowRescale.straightChart_one`, `straightChart_zero`, `straightChart_of_ne`,
  `straightChart_of_affine`: its values.
* `RowRescale.hasDerivAt_straightChart`: its derivative along the rows.
* `RowRescale.straightChart_congr_row`: a straightened row depends on the row of the chart only.
* `RowRescale.apply_straightChart_of_forall`: a continuous linear function that is constant
  along a row of `K` near the column `x₀` is constant along the straightened row.
* `RowRescale.injOn_straightChart`: the straightened rows of an embedded row are embedded.
* `RowRescale.exists_forall_dist_straightChart_lt`: near the column `x₀` the straightened
  rows stay close to the column, uniformly in the scale.
-/

open scoped ContDiff Topology
open Set MeasureTheory

noncomputable section

namespace RowRescale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {K : ℝ × ℝ → E} {x₀ : ℝ}

/-- The chart `K` with its rows straightened by the scale `l` about the column `x₀`. -/
def straightChart (K : ℝ × ℝ → E) (x₀ l : ℝ) (q : ℝ × ℝ) : E :=
  K (x₀, q.2) + rowRescale (fun p : ℝ × ℝ => K (x₀ + p.1, p.2)) l (q.1 - x₀, q.2)

omit [CompleteSpace E] in
/-- For a smooth chart `K`, the map `(x, t) ↦ K (x₀ + x, t)` has at each point the derivative of `K`
at the shifted point. -/
theorem hasFDerivAt_shift (hK : ContDiff ℝ ∞ K) (x₀ : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => K (x₀ + p.1, p.2)) (fderiv ℝ K (x₀ + p.1, p.2)) p := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => (x₀ + p.1, p.2)) (ContinuousLinearMap.id ℝ (ℝ × ℝ))
      p := by
    have e : (fun p : ℝ × ℝ => (x₀ + p.1, p.2)) = fun p : ℝ × ℝ => (x₀, (0 : ℝ)) + p := by
      funext p
      ext <;> simp
    rw [e]
    exact (hasFDerivAt_id p).const_add _
  exact ((hK.differentiable (by simp)) (x₀ + p.1, p.2)).hasFDerivAt.comp p h1

omit [CompleteSpace E] in
/-- For a smooth chart `K`, the map `(x, t) ↦ K (x₀ + x, t)` is smooth. -/
theorem contDiff_shift (hK : ContDiff ℝ ∞ K) (x₀ : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => K (x₀ + p.1, p.2) :=
  hK.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd)

/-- The chart with straightened rows is smooth, jointly in the scale and the point. -/
theorem contDiff_straightChart {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hK : ContDiff ℝ ∞ K) (x₀ : ℝ) {L : X → ℝ} {Q : X → ℝ × ℝ} (hL : ContDiff ℝ ∞ L)
    (hQ : ContDiff ℝ ∞ Q) : ContDiff ℝ ∞ fun x => straightChart K x₀ (L x) (Q x) := by
  have h1 : ContDiff ℝ ∞ fun x => K (x₀, (Q x).2) := hK.comp (contDiff_const.prodMk hQ.snd)
  have h2 : ContDiff ℝ ∞ fun x : X => (L x, ((Q x).1 - x₀, (Q x).2)) :=
    hL.prodMk ((hQ.fst.sub contDiff_const).prodMk hQ.snd)
  exact h1.add ((contDiff_rowRescale (contDiff_shift hK x₀)).comp h2)

/-- For the scale `1` the rows are not changed. -/
theorem straightChart_one (hK : ContDiff ℝ ∞ K) (x₀ : ℝ) (q : ℝ × ℝ) :
    straightChart K x₀ 1 q = K q := by
  unfold straightChart
  rw [rowRescale_one (contDiff_shift hK x₀)]
  simp

/-- For a scale other than `0` the rows are the rows of the chart magnified about the
column. -/
theorem straightChart_of_ne (hK : ContDiff ℝ ∞ K) (x₀ : ℝ) {l : ℝ} (hl : l ≠ 0) (q : ℝ × ℝ) :
    straightChart K x₀ l q =
      K (x₀, q.2) + l⁻¹ • (K (x₀ + l * (q.1 - x₀), q.2) - K (x₀, q.2)) := by
  unfold straightChart
  rw [rowRescale_of_ne (contDiff_shift hK x₀) hl]
  simp

/-- For the scale `0` the rows are the tangent lines of the rows at the column. -/
theorem straightChart_zero (hK : ContDiff ℝ ∞ K) (x₀ : ℝ) (q : ℝ × ℝ) :
    straightChart K x₀ 0 q = K (x₀, q.2) + (q.1 - x₀) • fderiv ℝ K (x₀, q.2) (1, 0) := by
  unfold straightChart
  rw [rowRescale_zero, (hasFDerivAt_shift hK x₀ (0, q.2)).fderiv, ← map_smul]
  simp

/-- A row of the chart that is a line is not changed. -/
theorem straightChart_of_affine (hK : ContDiff ℝ ∞ K) (x₀ : ℝ) {t : ℝ} {A v : E}
    (h : ∀ x, K (x, t) = A + x • v) (l x : ℝ) : straightChart K x₀ l (x, t) = K (x, t) := by
  unfold straightChart
  rw [rowRescale_of_affine (contDiff_shift hK x₀) (t := t) (A := A + x₀ • v) (v := v)
    (fun y => by simp only; rw [h, add_smul, add_assoc]), h, h, sub_smul]
  abel

omit [CompleteSpace E] in
/-- The points of the column are not moved. -/
theorem straightChart_column (x₀ l t : ℝ) : straightChart K x₀ l (x₀, t) = K (x₀, t) := by
  unfold straightChart
  simp [rowRescale_zero_left]

/-- The derivative of a straightened row is the derivative of the row of the chart at the
rescaled point. -/
theorem hasDerivAt_straightChart (hK : ContDiff ℝ ∞ K) (x₀ l x t : ℝ) :
    HasDerivAt (fun x' => straightChart K x₀ l (x', t))
      (fderiv ℝ K (x₀ + l * (x - x₀), t) (1, 0)) x := by
  have h1 := hasDerivAt_rowRescale (contDiff_shift hK x₀) l (x - x₀) t
  rw [(hasFDerivAt_shift hK x₀ (l * (x - x₀), t)).fderiv] at h1
  have h2 : HasDerivAt (fun x' : ℝ => x' - x₀) 1 x := (hasDerivAt_id x).sub_const x₀
  have h3 := h1.scomp x h2
  rw [one_smul] at h3
  exact h3.const_add (K (x₀, t))

omit [CompleteSpace E] in
/-- The derivative of a chart along a row depends on the row of the chart only. -/
theorem fderiv_one_zero_congr_row {K K' : ℝ × ℝ → E} (hK : ContDiff ℝ ∞ K)
    (hK' : ContDiff ℝ ∞ K') {t : ℝ} (h : ∀ x, K' (x, t) = K (x, t)) (x : ℝ) :
    fderiv ℝ K' (x, t) (1, 0) = fderiv ℝ K (x, t) (1, 0) := by
  refine fderiv_apply_one_zero (hK'.differentiable (by simp)).differentiableAt ?_
  have h2 : HasDerivAt (fun x' : ℝ => (x', t)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
  have h3 := ((hK.differentiable (by simp)) (x, t)).hasFDerivAt.comp_hasDerivAt x h2
  have e : (fun x' => K' (x', t)) = fun x' => K (x', t) := funext h
  rw [e]
  exact h3

/-- The straightened row depends on the row of the chart only. -/
theorem straightChart_congr_row {K K' : ℝ × ℝ → E} (hK : ContDiff ℝ ∞ K)
    (hK' : ContDiff ℝ ∞ K') (x₀ l : ℝ) {t : ℝ} (h : ∀ x, K' (x, t) = K (x, t)) (x : ℝ) :
    straightChart K' x₀ l (x, t) = straightChart K x₀ l (x, t) := by
  rcases eq_or_ne l 0 with rfl | hl
  · rw [straightChart_zero hK', straightChart_zero hK, h, fderiv_one_zero_congr_row hK hK' h]
  · rw [straightChart_of_ne hK' x₀ hl, straightChart_of_ne hK x₀ hl, h, h]

/-- A continuous linear function that is constant along a row of the chart near the column is
constant, with the same value, along the straightened row. -/
theorem apply_straightChart_of_forall (hK : ContDiff ℝ ∞ K) (ψ : E →L[ℝ] ℝ) {t ε h l : ℝ}
    (hψ : ∀ x, |x - x₀| < ε → ψ (K (x, t)) = h) (hl : l ∈ Icc (0 : ℝ) 1) {x : ℝ}
    (hx : |x - x₀| < ε) : ψ (straightChart K x₀ l (x, t)) = h := by
  have hε : 0 < ε := lt_of_le_of_lt (abs_nonneg _) hx
  have h0 : ψ (K (x₀, t)) = h := hψ x₀ (by simpa using hε)
  rcases eq_or_ne l 0 with rfl | hl0
  · rw [straightChart_zero hK, map_add, map_smul, h0]
    have hd : HasDerivAt (fun x' : ℝ => ψ (K (x', t))) (ψ (fderiv ℝ K (x₀, t) (1, 0))) x₀ := by
      have h2 : HasDerivAt (fun x' : ℝ => (x', t)) ((1 : ℝ), (0 : ℝ)) x₀ :=
        (hasDerivAt_id x₀).prodMk (hasDerivAt_const x₀ t)
      exact ψ.hasFDerivAt.comp_hasDerivAt x₀
        (((hK.differentiable (by simp)) (x₀, t)).hasFDerivAt.comp_hasDerivAt x₀ h2)
    have hc : (fun x' : ℝ => ψ (K (x', t))) =ᶠ[𝓝 x₀] fun _ => h := by
      have ho : IsOpen {x' : ℝ | |x' - x₀| < ε} :=
        isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
      filter_upwards [ho.mem_nhds (show |x₀ - x₀| < ε by simpa using hε)] with x' hx'
      exact hψ x' hx'
    have hz : ψ (fderiv ℝ K (x₀, t) (1, 0)) = 0 :=
      hd.unique ((hasDerivAt_const x₀ h).congr_of_eventuallyEq hc)
    simp [hz]
  · rw [straightChart_of_ne hK x₀ hl0, map_add, map_smul, map_sub, h0]
    have h1 : ψ (K (x₀ + l * (x - x₀), t)) = h := by
      refine hψ _ ?_
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hl.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hl.2) hx
    simp [h1]

/-- The straightened rows of an embedded row are embedded. -/
theorem injOn_straightChart (hK : ContDiff ℝ ∞ K) {t w l : ℝ}
    (hinj : InjOn (fun x => K (x, t)) (Icc (x₀ - w) (x₀ + w)))
    (h0 : fderiv ℝ K (x₀, t) (1, 0) ≠ 0) (hl : l ∈ Icc (0 : ℝ) 1) :
    InjOn (fun x => straightChart K x₀ l (x, t)) (Icc (x₀ - w) (x₀ + w)) := by
  intro x hx x' hx' e
  simp only at e
  rcases eq_or_ne l 0 with rfl | hl0
  · rw [straightChart_zero hK, straightChart_zero hK] at e
    have e1 : (x - x') • fderiv ℝ K (x₀, t) (1, 0) = 0 := by
      have e2 := add_left_cancel e
      simp only at e2
      rw [sub_smul, sub_smul] at e2
      rw [sub_smul]
      have e3 := congrArg (fun z => z + x₀ • fderiv ℝ K (x₀, t) (1, 0)) e2
      simp only [sub_add_cancel] at e3
      rw [e3, sub_self]
    rcases smul_eq_zero.1 e1 with h | h
    · linarith
    · exact absurd h h0
  · rw [straightChart_of_ne hK x₀ hl0, straightChart_of_ne hK x₀ hl0] at e
    have e1 := smul_right_injective E (inv_ne_zero hl0) (add_left_cancel e)
    have e2 : K (x₀ + l * (x - x₀), t) = K (x₀ + l * (x' - x₀), t) := sub_left_injective e1
    have hmem : ∀ y ∈ Icc (x₀ - w) (x₀ + w), x₀ + l * (y - x₀) ∈ Icc (x₀ - w) (x₀ + w) := by
      intro y hy
      have h1 : |l * (y - x₀)| ≤ w := by
        rw [abs_mul, abs_of_nonneg hl.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hl.2).trans
          (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)
      have h2 := abs_le.1 h1
      exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
    have e3 : x₀ + l * (x - x₀) = x₀ + l * (x' - x₀) := hinj (hmem x hx) (hmem x' hx') e2
    have e4 : l * (x - x') = 0 := by linarith
    rcases mul_eq_zero.1 e4 with h | h
    · exact absurd h hl0
    · linarith

/-- **Near the column the straightened rows stay close to the column.** For every `ρ > 0`
there is `δ > 0` such that, for all scales in `[0, 1]` and all rows between `t₀` and `t₁`, the
points of the straightened row within `δ` of the column are closer than `ρ` to the point of the
column. -/
theorem exists_forall_dist_straightChart_lt (hK : ContDiff ℝ ∞ K) (x₀ t₀ t₁ : ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∃ δ > 0, ∀ l ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc t₀ t₁, ∀ x : ℝ, |x - x₀| ≤ δ →
      dist (straightChart K x₀ l (x, t)) (K (x₀, t)) < ρ := by
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ × ℝ → E, F = fun p : ℝ × ℝ => K (x₀ + p.1, p.2) := ⟨_, rfl⟩
  have hF : ContDiff ℝ ∞ F := by
    rw [hFdef]
    exact contDiff_shift hK x₀
  have hg : Continuous fun p : ℝ × (ℝ × ℝ) => rowRescale F p.1 p.2 :=
    (contDiff_rowRescale hF).continuous
  have hU : IsOpen {p : ℝ × (ℝ × ℝ) | ‖rowRescale F p.1 p.2‖ < ρ} :=
    isOpen_lt hg.norm continuous_const
  have hC : IsCompact (Icc (0 : ℝ) 1 ×ˢ (({0} : Set ℝ) ×ˢ Icc t₀ t₁)) :=
    isCompact_Icc.prod (isCompact_singleton.prod isCompact_Icc)
  have hCU : Icc (0 : ℝ) 1 ×ˢ (({0} : Set ℝ) ×ˢ Icc t₀ t₁) ⊆
      {p : ℝ × (ℝ × ℝ) | ‖rowRescale F p.1 p.2‖ < ρ} := by
    rintro ⟨l, y, t⟩ ⟨-, hy, -⟩
    have hy0 : y = 0 := hy
    subst hy0
    simpa [rowRescale_zero_left] using hρ
  obtain ⟨δ, hδ, hsub⟩ := hC.exists_thickening_subset_open hU hCU
  refine ⟨δ / 2, half_pos hδ, fun l hl t ht x hx => ?_⟩
  have hmem : ((l, (x - x₀, t)) : ℝ × (ℝ × ℝ)) ∈
      Metric.thickening δ (Icc (0 : ℝ) 1 ×ˢ (({0} : Set ℝ) ×ˢ Icc t₀ t₁)) := by
    rw [Metric.mem_thickening_iff]
    refine ⟨(l, (0, t)), ⟨hl, rfl, ht⟩, ?_⟩
    rw [Prod.dist_eq, Prod.dist_eq]
    simp only [dist_self, Real.dist_eq, sub_zero]
    rw [max_eq_right (le_max_of_le_left (abs_nonneg (x - x₀))),
      max_eq_left (abs_nonneg (x - x₀))]
    linarith
  have h1 : ‖rowRescale F l (x - x₀, t)‖ < ρ := hsub hmem
  rw [dist_eq_norm]
  unfold straightChart
  rw [add_sub_cancel_left, ← hFdef]
  exact h1

end RowRescale

end
