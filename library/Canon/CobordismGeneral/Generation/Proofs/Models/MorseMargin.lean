import Canon.CobordismGeneral.Generation.Proofs.Models.MorseStandard
import Mathlib.Topology.Order.Compact

/-!
# How far a window must shrink

For Morse data the least ratio, over the unit sphere, of the forms on the span against the rows
gives a positive factor, continuous and natural in the parameter, by which the window of the last
time shrinks to be narrow against the gaps for the given rows and the standard ones, and for the
given form and the standard one.

## Main definitions

* `CobordismGeneral.Generation.QuadraticData.IsMorseData.margin`: the factor.

## Main results

* `QuadraticData.IsMorseData.margin_pos`, `margin_le_one`, `margin_mul_depth_le`,
  `margin_mul_le`: what it achieves.
* `QuadraticData.IsMorseData.margin_congr`: it is natural.
-/

open Set Matrix Canon Canon.Bordism CobordismLow
open scoped Matrix

noncomputable section

namespace CobordismGeneral.Generation.QuadraticData

variable {n c : ℕ} {P : Type} [TopologicalSpace P] {k : Fin (n + 1) → ℕ} (X : QuadraticData n P k)
  (B : C(P, FramingSpace c (n + 1)))

/-- The depth of the window below the centre. -/
def depth (p : P) : ℝ := X.centre p (Fin.last n) - X.grid.lo (Fin.last n) 0 p

/-- A lower bound of all gaps which is at most one. -/
def gapBound (p : P) : ℝ := ∏ r, ∏ j, min 1 (X.gap p r j)

/-- The lesser of minus the form and minus the standard one on the span, plus the square off it. -/
def spanForm (p : P) (u : Coord (n + 1)) : ℝ :=
  min (-X.form p (frameProjection (B p).1 u) (frameProjection (B p).1 u))
      (-framingForm (B p).1 (frameProjection (B p).1 u) (frameProjection (B p).1 u)) +
    (u - frameProjection (B p).1 u) ⬝ᵥ (u - frameProjection (B p).1 u)

/-- The squares of the rows and of the standard rows on the span. -/
def spanRows (p : P) (u : Coord (n + 1)) : ℝ :=
  ‖X.rows p (frameProjection (B p).1 u)‖ ^ 2 + ‖standardRows B p (frameProjection (B p).1 u)‖ ^ 2

/-- The ratio whose least value is the margin. -/
def marginRatio (p : P) (u : Metric.sphere (0 : Coord (n + 1)) 1) : ℝ :=
  X.gapBound p * X.spanForm B p u /
    (X.gapBound p * X.spanForm B p u + X.depth p * (X.spanForm B p u + X.spanRows B p u))

variable {X} {θ : ∀ r, Fin (k r + 1) →o Fin 2}

/-- The window reaches below the centre. -/
theorem HasSlots.depth_pos (h : X.HasSlots θ) (p : P) : 0 < X.depth p :=
  sub_pos.2 ((X.grid.lo_lt_hi _ _ p).trans (h.hi_lt p _ 0 (h.slot_ends _).1))

/-- The bound of the gaps is positive. -/
theorem HasSlots.gapBound_pos (h : X.HasSlots θ) (p : P) : 0 < X.gapBound p :=
  Finset.prod_pos fun r _ ↦ Finset.prod_pos fun j _ ↦ lt_min one_pos (h.gap_pos p r j)

/-- The bound of the gaps is at most one. -/
theorem HasSlots.gapBound_le_one (h : X.HasSlots θ) (p : P) : X.gapBound p ≤ 1 :=
  Finset.prod_le_one (fun r _ ↦ Finset.prod_nonneg fun j _ ↦
      (lt_min one_pos (h.gap_pos p r j)).le) fun r _ ↦
    Finset.prod_le_one (fun j _ ↦ (lt_min one_pos (h.gap_pos p r j)).le) fun _ _ ↦ min_le_left _ _

/-- The bound of the gaps is at most each gap. -/
theorem HasSlots.gapBound_le (h : X.HasSlots θ) (p : P) (r : Fin (n + 1)) (j : Fin (k r + 1)) :
    X.gapBound p ≤ X.gap p r j := by
  have h0 : ∀ r, 0 ≤ ∏ j, min 1 (X.gap p r j) := fun r ↦
    Finset.prod_nonneg fun j _ ↦ (lt_min one_pos (h.gap_pos p r j)).le
  have h1 : ∀ r, ∏ j, min 1 (X.gap p r j) ≤ 1 := fun r ↦
    Finset.prod_le_one (fun j _ ↦ (lt_min one_pos (h.gap_pos p r j)).le) fun _ _ ↦ min_le_left _ _
  rw [gapBound, ← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
  refine (mul_le_of_le_one_right (h0 r) (Finset.prod_le_one (fun r _ ↦ h0 r) fun r _ ↦ h1 r)).trans
    ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  exact (mul_le_of_le_one_right (lt_min one_pos (h.gap_pos p r j)).le
    (Finset.prod_le_one (fun j _ ↦ (lt_min one_pos (h.gap_pos p r j)).le)
      fun _ _ ↦ min_le_left _ _)).trans (min_le_right _ _)

namespace IsMorseData

variable {B} (h : X.IsMorseData B θ)
include h

/-- The form of the margin is positive off zero. -/
theorem spanForm_pos (p : P) {u : Coord (n + 1)} (hu : u ≠ 0) : 0 < X.spanForm B p u := by
  have hn : 0 ≤ (u - frameProjection (B p).1 u) ⬝ᵥ (u - frameProjection (B p).1 u) :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  by_cases h0 : frameProjection (B p).1 u = 0
  · simp only [spanForm, h0, map_zero, neg_zero, min_self, zero_add, sub_zero]
    exact (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)).lt_of_ne'
      (mt dotProduct_self_eq_zero.1 hu)
  · exact add_pos_of_pos_of_nonneg (lt_min (neg_pos.2 ((h.shape p).neg u h0))
      (neg_pos.2 ((isMorseShape_standard (B p)).neg u h0))) hn

/-- The ratios are positive. -/
theorem marginRatio_pos (p : P) (u : Metric.sphere (0 : Coord (n + 1)) 1) :
    0 < X.marginRatio B p u := by
  have hu := h.spanForm_pos p (ne_zero_of_mem_unit_sphere u)
  have hG := h.admissible.gapBound_pos p
  have hD := h.admissible.depth_pos p
  have hR : 0 ≤ X.spanRows B p u := by unfold spanRows; positivity
  unfold marginRatio
  positivity

/-- The ratios are continuous. -/
theorem continuous_marginRatio : Continuous fun q : P × Metric.sphere (0 : Coord (n + 1)) 1 ↦
    X.marginRatio B q.1 q.2 := by
  have hu : Continuous fun q : P × Metric.sphere (0 : Coord (n + 1)) 1 ↦ (q.2 : Coord (n + 1)) :=
    continuous_subtype_val.comp continuous_snd
  have hP : Continuous fun q : P × Metric.sphere (0 : Coord (n + 1)) 1 ↦
      frameProjection (B q.1).1 q.2 :=
    continuous_frameProjection (continuous_subtype_val.comp (B.continuous.comp continuous_fst))
      (fun q ↦ (B q.1).2) hu
  have hstd : Continuous fun q : P × Metric.sphere (0 : Coord (n + 1)) 1 ↦ framingForm (B q.1).1 :=
    continuous_framingForm (continuous_subtype_val.comp (B.continuous.comp continuous_fst))
      fun q ↦ (B q.1).2
  have hform : Continuous fun q : P × Metric.sphere (0 : Coord (n + 1)) 1 ↦
      X.spanForm B q.1 q.2 :=
    ((((X.form.continuous.comp continuous_fst).clm_apply hP).clm_apply hP).neg.min
      ((hstd.clm_apply hP).clm_apply hP).neg).add ((hu.sub hP).dotProduct (hu.sub hP))
  have hrows : Continuous fun q : P × Metric.sphere (0 : Coord (n + 1)) 1 ↦
      X.spanRows B q.1 q.2 :=
    ((((X.rows.continuous.comp continuous_fst).clm_apply hP).norm).pow 2).add
      ((((standardRows B).continuous.comp continuous_fst).clm_apply hP).norm.pow 2)
  have hG : Continuous X.gapBound :=
    continuous_finsetProd _ fun r _ ↦ continuous_finsetProd _ fun j _ ↦
      continuous_const.min (X.continuous_gap r j)
  have hD : Continuous X.depth :=
    ((continuous_apply _).comp X.centre.continuous).sub (X.grid.lo _ _).continuous
  refine ((hG.comp continuous_fst).mul hform).div
    (((hG.comp continuous_fst).mul hform).add ((hD.comp continuous_fst).mul (hform.add hrows)))
    fun q ↦ ne_of_gt ?_
  have h₁ := h.spanForm_pos q.1 (ne_zero_of_mem_unit_sphere q.2)
  have h₂ := h.admissible.gapBound_pos q.1
  have h₃ := h.admissible.depth_pos q.1
  have h₄ : 0 ≤ X.spanRows B q.1 q.2 := by unfold spanRows; positivity
  positivity

/-- The factor by which the window shrinks. -/
def margin : C(P, ℝ) :=
  ⟨fun p ↦ sInf (X.marginRatio B p '' univ),
    isCompact_univ.continuous_sInf (f := X.marginRatio B) h.continuous_marginRatio⟩

/-- The margin is the least ratio. -/
theorem exists_margin_eq (p : P) :
    (∃ u, h.margin p = X.marginRatio B p u) ∧ ∀ u, h.margin p ≤ X.marginRatio B p u := by
  have hc : IsCompact (X.marginRatio B p '' univ) :=
    isCompact_univ.image (f := X.marginRatio B p)
      (Continuous.comp (g := fun q : P × Metric.sphere (0 : Coord (n + 1)) 1 ↦
        X.marginRatio B q.1 q.2) (f := fun u ↦ (p, u)) h.continuous_marginRatio (by fun_prop))
  have hne : (univ : Set (Metric.sphere (0 : Coord (n + 1)) 1)).Nonempty :=
    ⟨⟨fun _ ↦ 1, mem_sphere_zero_iff_norm.2 ((pi_norm_const (1 : ℝ)).trans norm_one)⟩, trivial⟩
  obtain ⟨u, -, hu⟩ := hc.sInf_mem (hne.image _)
  exact ⟨⟨u, hu.symm⟩, fun u ↦ csInf_le hc.bddBelow ⟨u, trivial, rfl⟩⟩

/-- The margin is positive. -/
theorem margin_pos (p : P) : 0 < h.margin p := by
  obtain ⟨⟨u, hu⟩, -⟩ := h.exists_margin_eq p
  exact hu ▸ h.marginRatio_pos p u

/-- The margin is at most one. -/
theorem margin_le_one (p : P) : h.margin p ≤ 1 := by
  obtain ⟨⟨u, hu⟩, -⟩ := h.exists_margin_eq p
  have h₁ := h.spanForm_pos p (ne_zero_of_mem_unit_sphere u)
  have h₂ := h.admissible.gapBound_pos p
  have h₃ := h.admissible.depth_pos p
  have h₄ : 0 ≤ X.spanRows B p u := by unfold spanRows; positivity
  rw [hu, marginRatio, div_le_one (by positivity)]
  exact le_add_of_nonneg_right (by positivity)

/-- The shrunk window is less deep than the gaps. -/
theorem margin_mul_depth_le (p : P) : h.margin p * X.depth p ≤ X.gapBound p := by
  obtain ⟨⟨u, hu⟩, -⟩ := h.exists_margin_eq p
  have h₁ := h.spanForm_pos p (ne_zero_of_mem_unit_sphere u)
  have h₂ := h.admissible.gapBound_pos p
  have h₃ := h.admissible.depth_pos p
  have h₄ : 0 ≤ X.spanRows B p u := by unfold spanRows; positivity
  rw [hu, marginRatio, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg h₂.le (mul_nonneg h₃.le h₄), mul_nonneg (mul_nonneg h₂.le h₂.le) h₁.le]

/-- **The shrunk window is narrow**: over the span it is against both rows and both forms. -/
theorem margin_mul_le (p : P) {a : Coord (n + 1)} (ha : frameProjection (B p).1 a = a) :
    h.margin p * X.depth p * (‖X.rows p a‖ ^ 2 + ‖standardRows B p a‖ ^ 2) ≤
      X.gapBound p * min (-X.form p a a) (-framingForm (B p).1 a a) := by
  rcases eq_or_ne a 0 with rfl | h0
  · simp
  have hr : 0 < ‖a‖ := norm_pos_iff.2 h0
  let u : Metric.sphere (0 : Coord (n + 1)) 1 :=
    ⟨‖a‖⁻¹ • a, by simp [norm_smul, inv_mul_cancel₀ hr.ne']⟩
  obtain ⟨-, hle⟩ := h.exists_margin_eq p
  have h₁ := h.spanForm_pos p (ne_zero_of_mem_unit_sphere u)
  have h₂ := h.admissible.gapBound_pos p
  have h₃ := h.admissible.depth_pos p
  have h₄ : 0 ≤ X.spanRows B p u := by unfold spanRows; positivity
  have key : h.margin p * X.depth p * X.spanRows B p u ≤ X.gapBound p * X.spanForm B p u := by
    have := (le_div_iff₀ (by positivity)).1 (hle u)
    nlinarith [mul_nonneg (h.margin_pos p).le (mul_nonneg h₃.le h₁.le),
      mul_nonneg (h.margin_pos p).le (mul_nonneg h₂.le h₁.le)]
  have hform : X.spanForm B p u =
      ‖a‖⁻¹ ^ 2 * min (-X.form p a a) (-framingForm (B p).1 a a) := by
    simp only [spanForm, u, map_smul, ha, sub_self, zero_dotProduct, add_zero, _root_.smul_apply,
      smul_eq_mul]
    rw [mul_min_of_nonneg _ _ (sq_nonneg _)]
    congr 1 <;> ring
  have hrows : X.spanRows B p u =
      ‖a‖⁻¹ ^ 2 * (‖X.rows p a‖ ^ 2 + ‖standardRows B p a‖ ^ 2) := by
    simp only [spanRows, u, map_smul, ha, norm_smul, norm_inv, norm_norm]
    ring
  rw [hform, hrows] at key
  refine le_of_mul_le_mul_left (le_trans ?_ (key.trans_eq ?_)) (pow_pos (inv_pos.2 hr) 2)
  · exact (mul_left_comm _ _ _).le
  · exact mul_left_comm _ _ _

/-- The margins are natural. -/
theorem margin_congr {Q : Type} [TopologicalSpace Q] {Y : QuadraticData n Q k}
    {B' : C(Q, FramingSpace c (n + 1))} (h' : Y.IsMorseData B' θ) {p : P} {q : Q}
    (e : X.SameAt p Y q) (eB : B p = B' q) : h.margin p = h'.margin q := by
  have hrows : standardRows B p = standardRows B' q := by
    rw [standardRows_apply, standardRows_apply, eB]
  have hG : X.gapBound p = Y.gapBound q := by
    simp [gapBound, gap, e.lo_eq, e.hi_eq, e.centre_eq]
  have hD : X.depth p = Y.depth q := by simp [depth, e.lo_eq, e.centre_eq]
  exact congrArg (fun f ↦ sInf (f '' univ)) (funext fun u ↦ by
    simp [marginRatio, spanForm, spanRows, hG, hD, hrows, eB, e.form_eq, e.rows_eq])

end IsMorseData

end CobordismGeneral.Generation.QuadraticData
