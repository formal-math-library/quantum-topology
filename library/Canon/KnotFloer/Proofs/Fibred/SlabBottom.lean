/-
The bottom of a slab and the germ of the rounded cuts.
-/
import Canon.KnotFloer.Proofs.Fibred.SlabFlows
import Canon.Lemmas.FloerApplications.FibredDetection.SideGerm

/-!
# The bottom of a slab

A piece less a sheet contains the collar just above the sheet and the germ of `R₋`; together they
are the bottom of a slab.  The points next to the edges of thin rounded cuts at which the suture
function of the cuts is negative lie in it.

## Main definitions

* `FarFloer.FibredDetection.cutInterior`, `FarFloer.FibredDetection.collarAbove`,
  `FarFloer.FibredDetection.slabBottom`,
  `FarFloer.FibredDetection.cutGerm`

## Main results

* `FarFloer.FibredDetection.exists_cutGerm_subset`
-/

noncomputable section

open Set Filter Topology Function Canon Canon.Sutured Canon.Sutured.Piece
open scoped Manifold ContDiff

namespace FarFloer.FibredDetection

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  (P : Piece N) (φ : N → ℂ)

/-- The open piece less the sheet. -/
def cutInterior : Set N := {x | 0 < P.height x ∧ φ x ≠ 1}

/-- The collar of the open sheet on the side of positive imaginary part. -/
def collarAbove (a : ℝ) : Set N :=
  {x | 0 < P.height x ∧ 0 < (φ x).re ∧ (φ x).im ∈ Ioo 0 a}

/-- The bottom of a slab: the collar above the sheet and the germ of `R₋`, off the sheet. -/
def slabBottom (η a : ℝ) : Set N :=
  (collarAbove P φ a ∪ sideGerm P.height P.sign η) ∩ cutInterior P φ

/-- The points next to the edges of the rounded cuts at which their suture function is negative. -/
def cutGerm (δ : ℝ) : Set N :=
  {x | cutGauge φ x * P.height x ∈ Ioo 0 δ ∧ P.cutSign φ x < 0}

variable {P φ}

theorem isOpen_cutInterior (hφ : P.IsSheet φ) : IsOpen (cutInterior P φ) :=
  (isOpen_lt continuous_const P.continuous_height).inter
    (isOpen_ne_fun hφ.contMDiff.continuous continuous_const)

theorem slabBottom_subset_cutInterior (η a : ℝ) : slabBottom P φ η a ⊆ cutInterior P φ :=
  inter_subset_right

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
theorem cutGauge_pos_of_ne {x : N} (h : φ x ≠ 1) : 0 < cutGauge φ x :=
  Complex.normSq_pos.2 (sub_ne_zero.2 h)

/-- The gauge and the parts of the sheet map on the piece. -/
theorem cutGauge_bounds (hφ : P.IsSheet φ) {x : N} (hx : 0 ≤ P.height x) :
    |(φ x).im| ≤ 1 ∧ (φ x).im ^ 2 ≤ cutGauge φ x ∧ cutGauge φ x ≤ 4 ∧
      cutGauge φ x = 2 - 2 * (φ x).re ∧ (φ x).re ^ 2 + (φ x).im ^ 2 = 1 := by
  have h1 : (φ x).re * (φ x).re + (φ x).im * (φ x).im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hφ.norm_eq_one x hx, one_pow]
  have h2 : cutGauge φ x = ((φ x).re - 1) * ((φ x).re - 1) + (φ x).im * (φ x).im := by
    rw [cutGauge, Complex.normSq_apply]
    simp
  refine ⟨abs_le.2 ⟨by nlinarith, by nlinarith⟩, ?_, by nlinarith, by nlinarith, by nlinarith⟩
  nlinarith [sq_nonneg ((φ x).re - 1)]

/-- Next to the sheet on the side of positive real part the gauge is at most twice the square of
the imaginary part. -/
theorem cutGauge_le_two_mul_sq (hφ : P.IsSheet φ) {x : N} (hx : 0 ≤ P.height x)
    (hr : 0 ≤ (φ x).re) : cutGauge φ x ≤ 2 * (φ x).im ^ 2 := by
  obtain ⟨-, -, -, hg, hn⟩ := cutGauge_bounds hφ hx
  nlinarith

/-- For small `δ` the germ of the rounded cuts lies at the bottom of the slab. -/
theorem exists_cutGerm_subset (hφ : P.IsSheet φ) {η a : ℝ} (hη : 0 < η) (ha : 0 < a) :
    ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, cutGerm P φ δ ⊆ slabBottom P φ η a := by
  have hc := hφ.contMDiff.continuous
  have him : Continuous fun x => (φ x).im := Complex.continuous_im.comp hc
  have hre : Continuous fun x => (φ x).re := Complex.continuous_re.comp hc
  have hG : Continuous fun x => cutGauge φ x * P.height x :=
    (Complex.continuous_normSq.comp (hc.sub continuous_const)).mul P.continuous_height
  have hS : Continuous fun x => P.cutSign φ x :=
    ((Complex.continuous_normSq.comp (hc.sub continuous_const)).mul P.continuous_sign).sub
      (P.continuous_height.mul him)
  have key : ∀ x ∈ P.side, ∀ᶠ q in 𝓝 ((0 : ℝ), x), 0 ≤ P.height q.2 →
      cutGauge φ q.2 * P.height q.2 ∈ Ioo 0 q.1 → P.cutSign φ q.2 < 0 →
        q.2 ∈ slabBottom P φ η a := by
    intro x hx
    have hx' : 0 ≤ P.height x := hx
    have hne : ∀ y, 0 < cutGauge φ y * P.height y → 0 ≤ P.height y → y ∈ cutInterior P φ :=
      fun y hy h0 => ⟨h0.lt_of_ne fun h => by simp [← h] at hy,
        fun h => by simp [cutGauge, h] at hy⟩
    have hsnd : ∀ {O : Set N}, IsOpen O → x ∈ O → ∀ᶠ q in 𝓝 ((0 : ℝ), x), q.2 ∈ O :=
      fun hO hx => (continuous_snd.tendsto _).eventually_mem (hO.mem_nhds hx)
    by_cases hx0 : 0 < cutGauge φ x * P.height x
    · filter_upwards [(continuous_fst.tendsto _).eventually_lt
        ((hG.comp continuous_snd).tendsto ((0 : ℝ), x)) hx0] with q hq _ h
      exact absurd h.2 hq.not_gt
    by_cases hgerm : P.height x < η ∧ P.sign x < η
    · filter_upwards [hsnd ((isOpen_lt P.continuous_height continuous_const).inter
        (isOpen_lt P.continuous_sign continuous_const)) hgerm] with q hq h0 hG' _
      exact ⟨Or.inr ⟨(hne q.2 hG'.1 h0).1, hq.1, hq.2⟩, hne q.2 hG'.1 h0⟩
    have hsx : P.height x = 0 → η ≤ P.sign x :=
      fun h => not_lt.1 fun hs => hgerm ⟨h ▸ hη, hs⟩
    by_cases hφx : φ x = 1
    swap
    · -- off the sheet the suture function of the cuts is positive
      have hg := cutGauge_pos_of_ne hφx
      have h0 : P.height x = 0 := le_antisymm (not_lt.1 fun h => hx0 (mul_pos hg h)) hx
      have hs : 0 < P.cutSign φ x := by
        unfold cutSign
        rw [h0, zero_mul, sub_zero]
        exact mul_pos hg (hη.trans_le (hsx h0))
      filter_upwards [((hS.comp continuous_snd).tendsto ((0 : ℝ), x)).eventually_const_lt hs]
        with q hq _ _ h
      exact absurd h hq.not_gt
    -- next to the sheet the imaginary part has to be positive
    obtain ⟨O, hO, hxO, hOP⟩ : ∃ O : Set N, IsOpen O ∧ x ∈ O ∧ ∀ y ∈ O,
        0 < P.sign y ∨ |(φ y).im| * (2 * |P.sign y|) < P.height y := by
      rcases hx'.eq_or_lt with h | h
      · exact ⟨_, isOpen_lt continuous_const P.continuous_sign,
          hη.trans_le (hsx h.symm), fun y hy => Or.inl hy⟩
      · exact ⟨_, isOpen_lt (him.abs.mul (continuous_const.mul P.continuous_sign.abs))
          P.continuous_height, by simpa [hφx] using h, fun y hy => Or.inr hy⟩
    filter_upwards [hsnd (hO.inter ((isOpen_lt him.abs continuous_const).inter
      (isOpen_lt continuous_const hre))) ⟨hxO, show |(φ x).im| < a by simpa [hφx] using ha,
        show 0 < (φ x).re by simp [hφx]⟩] with q hq h0 hG' hs
    obtain ⟨hqO, hqa, hqr⟩ := hq
    have hq' := hne q.2 hG'.1 h0
    have hg := cutGauge_pos_of_ne hq'.2
    refine ⟨Or.inl ⟨hq'.1, hqr, ?_, (le_abs_self _).trans_lt hqa⟩, hq'⟩
    by_contra hle
    rw [not_lt] at hle
    have hgap := cutGauge_le_two_mul_sq hφ h0 hqr.le
    unfold cutSign at hs
    rcases hOP _ hqO with hpos | hlt
    · nlinarith [mul_pos hg hpos, mul_nonneg hq'.1.le (neg_nonneg.2 hle)]
    rw [abs_of_nonpos hle] at hlt
    rcases hle.eq_or_lt with h4 | h4
    · rw [h4] at hgap
      linarith
    have e1 : cutGauge φ q.2 * |P.sign q.2| ≤ 2 * (φ q.2).im ^ 2 * |P.sign q.2| :=
      mul_le_mul_of_nonneg_right hgap (abs_nonneg _)
    have e2 : -(φ q.2).im * (-(φ q.2).im * (2 * |P.sign q.2|)) <
        -(φ q.2).im * P.height q.2 := mul_lt_mul_of_pos_left hlt (neg_pos.2 h4)
    have e3 := mul_le_mul_of_nonneg_left (neg_abs_le (P.sign q.2)) hg.le
    nlinarith [e1, e2, e3]
  obtain ⟨δ₀, hδ₀, hP⟩ := exists_pos_forall_abs_le
    (P.isCompact_side.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun δ y => 0 ≤ P.height y → cutGauge φ y * P.height y ∈ Ioo 0 δ →
        P.cutSign φ y < 0 → y ∈ slabBottom P φ η a) key)
  refine ⟨δ₀, hδ₀, fun δ hδ y hy => ?_⟩
  have h0 : 0 ≤ P.height y :=
    (pos_of_mul_pos_right hy.1.1 (Complex.normSq_nonneg _)).le
  exact hP δ (by rw [abs_of_pos hδ.1]; exact hδ.2) y h0 h0 hy.1 hy.2

end FarFloer.FibredDetection
