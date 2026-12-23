/-
The front of a corner in the chart of its pair.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.Chart
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.Order
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The front of a corner

In the chart of a pair the loop of the corner, read at the place `X` of its turned fibre, is a
front; it runs from the place where the frame has turned half way, round the corner and along the
far half of the row back to that place, and rises with `X`.

## Main definitions

* `DiscEmbedding.PlumbedDiscs.CornerPlan.cornerPlaces`: the two real coordinates.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.cornerTwist`: the two imaginary ones.

## Main results

* `DiscEmbedding.PlumbedDiscs.CornerPlan.quadrant_corner`: the chart reads the loop there.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.exists_isRising_cornerPlaces`: the fronts rise.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.quadrantGlue_corner`: the two ends are glued.
-/

open Set Metric Complex
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

namespace CapModel

theorem cornerFoot_monotone : Monotone cornerFoot :=
  monotone_of_deriv_nonneg (contDiff_cornerFoot.differentiable (by simp)) deriv_cornerFoot_nonneg

theorem cornerFoot_lt {a b : ℝ} (hab : a < b) (hb : 0 < b) : cornerFoot a < cornerFoot b := by
  rcases le_or_gt a 0 with h | h
  · rw [cornerFoot_of_nonpos h]
    exact cornerFoot_pos hb
  · exact mul_lt_mul hab (Real.smoothTransition.monotone (by linarith))
      (Real.smoothTransition.pos_of_pos (by linarith)) hb.le

theorem cornerAngle_mem (τ : ℝ) : cornerAngle τ ∈ Icc 0 (Real.pi / 2) :=
  ⟨mul_nonneg (by positivity) (Real.smoothTransition.nonneg _),
    mul_le_of_le_one_right (by positivity) (Real.smoothTransition.le_one _)⟩

theorem cornerAngle_of_le {τ : ℝ} (h : τ ≤ 1 / 3) : cornerAngle τ = 0 := by
  rw [cornerAngle, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

theorem cornerAngle_of_ge {τ : ℝ} (h : 2 / 3 ≤ τ) : cornerAngle τ = Real.pi / 2 := by
  rw [cornerAngle, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem cos_cornerAngle_nonneg (τ : ℝ) : 0 ≤ Real.cos (cornerAngle τ) :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith [(cornerAngle_mem τ).1, Real.pi_pos],
    (cornerAngle_mem τ).2⟩

theorem sin_cornerAngle_nonneg (τ : ℝ) : 0 ≤ Real.sin (cornerAngle τ) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (cornerAngle_mem τ).1
    (by linarith [(cornerAngle_mem τ).2, Real.pi_pos])

theorem cos_cornerAngle_pos {τ : ℝ} (h : τ < 2 / 3) : 0 < Real.cos (cornerAngle τ) := by
  refine Real.cos_pos_of_mem_Ioo ⟨by linarith [(cornerAngle_mem τ).1, Real.pi_pos], ?_⟩
  rw [cornerAngle]
  exact mul_lt_of_lt_one_right (by positivity)
    (Real.smoothTransition.lt_one_of_lt_one (by linarith))

theorem sin_cornerAngle_pos {τ : ℝ} (h : 1 / 3 < τ) : 0 < Real.sin (cornerAngle τ) :=
  Real.sin_pos_of_pos_of_lt_pi
    (mul_pos (by positivity) (Real.smoothTransition.pos_of_pos (by linarith)))
    (by linarith [(cornerAngle_mem τ).2, Real.pi_pos])

/-- A differentiable function constant before `1 / 3` and after `2 / 3` moves no faster than a
monotone function which is the identity there. -/
theorem exists_abs_sub_le_of_steady {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hlo : ∀ τ ≤ (1 / 3 : ℝ), f τ = f (1 / 3)) (hhi : ∀ τ, (2 / 3 : ℝ) ≤ τ → f τ = f (2 / 3))
    (hg : Monotone g) (hid : ∀ τ ∈ Icc (1 / 3 : ℝ) (2 / 3), g τ = τ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a b, a ≤ b → |f a - f b| ≤ K * (g b - g a) := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (1 / 3 : ℝ)) (b := 2 / 3)).exists_bound_of_continuousOn
    (hf.continuous_deriv le_rfl).continuousOn
  refine ⟨max K 0, le_max_right _ _, fun a b hab => ?_⟩
  have hkey : ∀ a ∈ Icc (1 / 3 : ℝ) (2 / 3), ∀ b ∈ Icc (1 / 3 : ℝ) (2 / 3), a ≤ b →
      |f a - f b| ≤ max K 0 * (b - a) := fun a ha b hb hab => by
    have := (convex_Icc (1 / 3 : ℝ) (2 / 3)).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => (hf.differentiable one_ne_zero).differentiableAt) (fun x hx => (hK x hx).trans
        (le_max_left _ (0 : ℝ))) ha hb
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hab), abs_sub_comm] at this
    exact this
  have hclamp : ∀ τ, max (1 / 3 : ℝ) (min (2 / 3) τ) ∈ Icc (1 / 3 : ℝ) (2 / 3) := fun τ =>
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hf' : ∀ τ, f τ = f (max (1 / 3) (min (2 / 3) τ)) := fun τ => by
    rcases le_or_gt τ (1 / 3) with h | h
    · rw [max_eq_left (le_trans (min_le_right _ _) h), hlo τ h]
    rcases le_or_gt (2 / 3) τ with h' | h'
    · rw [min_eq_left h', max_eq_right (by norm_num), hhi τ h']
    · rw [min_eq_right h'.le, max_eq_right h.le]
  have hmono : max (1 / 3 : ℝ) (min (2 / 3) a) ≤ max (1 / 3) (min (2 / 3) b) :=
    max_le_max le_rfl (min_le_min le_rfl hab)
  rw [hf' a, hf' b]
  rcases hmono.eq_or_lt with e | e
  · rw [e, sub_self, abs_zero]
    exact mul_nonneg (le_max_right _ _) (sub_nonneg.2 (hg hab))
  refine (hkey _ (hclamp a) _ (hclamp b) hmono).trans
    (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _))
  have h1 : g a ≤ max (1 / 3 : ℝ) (min (2 / 3) a) := by
    rw [← hid _ (hclamp a)]
    refine hg ?_
    rcases le_or_gt a (2 / 3) with h | h
    · rw [min_eq_right h]; exact le_max_right _ _
    · rw [min_eq_left h.le, min_eq_left (h.le.trans hab)] at e
      exact absurd e (lt_irrefl _)
  have h2 : max (1 / 3 : ℝ) (min (2 / 3) b) ≤ g b := by
    rw [← hid _ (hclamp b)]
    refine hg ?_
    rcases le_or_gt (1 / 3) b with h | h
    · exact max_le h (min_le_right _ _)
    · rw [max_eq_left (le_trans (min_le_right _ _) h.le),
        max_eq_left (le_trans (min_le_right _ _) (hab.trans h.le))] at e
      exact absurd e (lt_irrefl _)
  linarith

/-- The turn of the corner is slow against its two feet. -/
theorem exists_abs_sub_cornerAngle_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ a b, a ≤ b →
    |Real.cos (cornerAngle a) - Real.cos (cornerAngle b)| ≤ K * (cornerFoot b - cornerFoot a) ∧
    |Real.sin (cornerAngle a) - Real.sin (cornerAngle b)| ≤
      K * (cornerFoot (1 - a) - cornerFoot (1 - b)) := by
  have hθ : ContDiff ℝ 1 cornerAngle := contDiff_cornerAngle.of_le (by exact_mod_cast le_top)
  have hid : ∀ τ ∈ Icc (1 / 3 : ℝ) (2 / 3), cornerFoot τ = τ := fun τ hτ =>
    cornerFoot_of_le (by linarith [hτ.1])
  obtain ⟨K, hK0, hK⟩ := exists_abs_sub_le_of_steady (f := fun τ => Real.cos (cornerAngle τ))
    (Real.contDiff_cos.comp hθ)
    (fun τ h => by simp only [cornerAngle_of_le h, cornerAngle_of_le le_rfl])
    (fun τ h => by simp only [cornerAngle_of_ge h, cornerAngle_of_ge le_rfl]) cornerFoot_monotone hid
  obtain ⟨L, hL0, hL⟩ := exists_abs_sub_le_of_steady (f := fun τ => Real.sin (cornerAngle τ))
    (g := fun τ => 1 - cornerFoot (1 - τ)) (Real.contDiff_sin.comp hθ)
    (fun τ h => by simp only [cornerAngle_of_le h, cornerAngle_of_le le_rfl])
    (fun τ h => by simp only [cornerAngle_of_ge h, cornerAngle_of_ge le_rfl])
    (fun a b hab => sub_le_sub_left (cornerFoot_monotone (sub_le_sub_left hab 1)) 1)
    (fun τ hτ => by
      rw [cornerFoot_of_le (by linarith [hτ.2])]
      ring)
  refine ⟨max K L, le_max_of_le_left hK0, fun a b hab => ⟨(hK a b hab).trans ?_,
    (hL a b hab).trans ?_⟩⟩
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _)
      (sub_nonneg.2 (cornerFoot_monotone hab))
  · rw [sub_sub_sub_cancel_left]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _)
      (sub_nonneg.2 (cornerFoot_monotone (sub_le_sub_left hab 1)))

end CapModel

open CapModel

namespace PlumbedDiscs.CornerPlan

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {C : PlumbedDiscs J M ι} (P : C.CornerPlan) {pq : (ι × ℂ) × (ι × ℂ)}

/-- The real coordinates of the front at the place `X`: along the far half of the row up to the
loop's place `1 / 4`, then round the corner. -/
def cornerPlaces (s X : ℝ) : ℝ × ℝ :=
  (P.scale * cornerFoot (4 * s - 2) + X * Real.cos (cornerAngle (4 * s - 2)),
    (if 1 / 4 ≤ s then P.scale * cornerFoot (1 - (4 * s - 2))
      else P.len - stripPos P.scale P.len s) + X * Real.sin (cornerAngle (4 * s - 2)))

/-- The imaginary coordinates: the offset `h` from the line and the second coordinate `Y` of the
turned fibre, rotated by the corner. -/
def cornerTwist (b : Bool) (s h Y : ℝ) : ℂ :=
  ⟨Real.sin (cornerAngle (4 * s - 2)) * h -
      signValue (b) * Real.cos (cornerAngle (4 * s - 2)) * Y,
    signValue (b) * Real.cos (cornerAngle (4 * s - 2)) * h +
      Real.sin (cornerAngle (4 * s - 2)) * Y⟩

theorem continuous_cornerPlaces : Continuous fun q : ℝ × ℝ => P.cornerPlaces q.1 q.2 := by
  have := contDiff_cornerFoot.continuous
  have := contDiff_cornerAngle.continuous
  have := (contDiff_stripPos P.scale P.len).continuous
  refine Continuous.prodMk (by fun_prop) (Continuous.add (Continuous.if_le (by fun_prop)
    (by fun_prop) continuous_const continuous_fst fun q hq => ?_) (by fun_prop))
  rw [← hq, stripPos_of_ge _ _ (by norm_num),
    cornerFoot_of_le (show (1 / 4 : ℝ) ≤ 1 - (4 * (1 / 4) - 2) by norm_num)]
  ring

theorem abs_cornerTwist_le (b : Bool) (s h Y : ℝ) :
    |(cornerTwist b s h Y).re| ≤ |h| + |Y| ∧ |(cornerTwist b s h Y).im| ≤ |h| + |Y| := by
  have h1 := Real.abs_sin_le_one (cornerAngle (4 * s - 2))
  have h2 : |signValue (b) * Real.cos (cornerAngle (4 * s - 2))| ≤ 1 := by
    rw [abs_mul, abs_signValue, one_mul]
    exact Real.abs_cos_le_one _
  constructor
  · refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul] <;>
      exact mul_le_of_le_one_left (abs_nonneg _) ‹_›
  · refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul] <;>
      exact mul_le_of_le_one_left (abs_nonneg _) ‹_›

theorem stripPos_mem_corner {s : ℝ} (hs : s ∈ Icc (-13 / 64 : ℝ) (1 / 4)) :
    stripPos P.scale P.len s ∈ Icc (19 / 16 * P.scale) (P.len - 2 * P.scale) := by
  have hm := (strictMono_stripPos P.scale_pos.1
    (by linarith [P.scale_pos.1, P.scale_pos.2.2] : 5 * P.scale ≤ P.len)).monotone
  have h1 := hm hs.1
  have h2 := hm hs.2
  rw [stripPos_of_le _ _ (by norm_num : (-13 / 64 : ℝ) ≤ 3 / 32)] at h1
  rw [stripPos_of_ge _ _ (by norm_num : (7 / 32 : ℝ) ≤ 1 / 4)] at h2
  constructor <;> linarith

theorem cornerPlaces_row (X : ℝ) {s : ℝ} (hs : s ≤ 1 / 4) :
    P.cornerPlaces s X = (X, P.len - stripPos P.scale P.len s) := by
  have h1 : cornerAngle (4 * s - 2) = 0 := cornerAngle_of_le (by linarith)
  have h2 : cornerFoot (4 * s - 2) = 0 := cornerFoot_of_nonpos (by linarith)
  rcases hs.lt_or_eq with h | rfl
  · rw [cornerPlaces, if_neg (not_le.2 h), h1, h2]
    simp
  · have h3 : cornerFoot (1 - (4 * (1 / 4) - 2)) = 2 := by
      rw [cornerFoot_of_le (by norm_num)]; norm_num
    rw [cornerPlaces, if_pos le_rfl, h1, h2, h3, stripPos_of_ge _ _ (by norm_num)]
    simp
    ring

/-- The front lies where the chart is used. -/
theorem cornerPlaces_mem {R : ℝ} (hR : 8 * R ≤ P.scale) {b : Bool} {s X h Y : ℝ}
    (hs : s ∈ Icc (-13 / 64 : ℝ) (51 / 64)) (hX : |X| ≤ R) (hh : |h| ≤ R) (hY : |Y| ≤ R) :
    (P.cornerPlaces s X, cornerTwist b s h Y) ∈ P.quadrantDom (2 * R) := by
  obtain ⟨ht, -, hL⟩ := P.scale_pos
  obtain ⟨hA, hB⟩ := abs_cornerTwist_le b s h Y
  obtain ⟨x1, x2⟩ := abs_le.1 hX
  have hR0 : 0 ≤ R := (abs_nonneg X).trans hX
  suffices key : -P.scale < (P.cornerPlaces s X).1 ∧ (P.cornerPlaces s X).1 ≤ P.middle ∧
      -P.scale < (P.cornerPlaces s X).2 ∧ (P.cornerPlaces s X).2 ≤ P.len - P.middle ∧
      (2 * P.scale ≤ (P.cornerPlaces s X).2 → (P.cornerPlaces s X).1 < P.scale) from
    ⟨key.1, key.2.1, key.2.2.1, key.2.2.2.1, key.2.2.2.2, by linarith, by linarith⟩
  simp only [middle]
  rcases le_or_gt s (1 / 4) with h4 | h4
  · obtain ⟨g1, g2⟩ := P.stripPos_mem_corner ⟨hs.1, h4⟩
    rw [P.cornerPlaces_row X h4]
    exact ⟨by linarith, by linarith, by linarith, by linarith, fun _ => by linarith⟩
  simp only [cornerPlaces, if_pos h4.le]
  set τ := 4 * s - 2 with hτ
  have t1 : -1 < τ := by linarith
  have t2 : τ ≤ 19 / 16 := by linarith [hs.2]
  have f0 := mul_nonneg ht.le (cornerFoot_nonneg τ)
  have g0 := mul_nonneg ht.le (cornerFoot_nonneg (1 - τ))
  have hc : |X * Real.cos (cornerAngle τ)| ≤ R := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans hX
  have hs' : |X * Real.sin (cornerAngle τ)| ≤ R := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans hX
  obtain ⟨c1, c2⟩ := abs_le.1 hc
  obtain ⟨d1, d2⟩ := abs_le.1 hs'
  have g2 : P.scale * cornerFoot (1 - τ) ≤ P.scale * 2 := by
    refine mul_le_mul_of_nonneg_left ((cornerFoot_monotone (show 1 - τ ≤ 2 by linarith)).trans ?_)
      ht.le
    rw [cornerFoot_of_le (by norm_num)]
  refine ⟨by linarith, ?_, by linarith, by linarith, fun hq => ?_⟩
  · rcases le_or_gt (2 / 3) τ with h3 | h3
    · rw [cornerAngle_of_ge h3, Real.cos_pi_div_two, mul_zero, add_zero,
        cornerFoot_of_le (by linarith)]
      nlinarith
    · have : P.scale * cornerFoot τ ≤ P.scale * (2 / 3) := by
        refine mul_le_mul_of_nonneg_left ((cornerFoot_monotone h3.le).trans ?_) ht.le
        rw [cornerFoot_of_le (by norm_num)]
      linarith
  · rcases le_or_gt (2 / 3) τ with h3 | h3
    · have : P.scale * cornerFoot (1 - τ) ≤ P.scale * (1 / 3) := by
        refine mul_le_mul_of_nonneg_left
          ((cornerFoot_monotone (show 1 - τ ≤ 1 / 3 by linarith)).trans ?_) ht.le
        rw [cornerFoot_of_le (by norm_num)]
      linarith
    · have : P.scale * cornerFoot τ ≤ P.scale * (2 / 3) := by
        refine mul_le_mul_of_nonneg_left ((cornerFoot_monotone h3.le).trans ?_) ht.le
        rw [cornerFoot_of_le (by norm_num)]
      linarith

/-- After the corner the frame has the phase of `turnPhase`, the fibre is read backwards. -/
theorem cornerModel_after (b : Bool) (t : ℝ) {τ : ℝ} (hτ : 2 / 3 ≤ τ) (h X Y : ℝ) :
    cornerModel b t ((τ : ℂ) + (h : ℂ) * I, (X : ℂ) + (Y : ℂ) * I) =
      (((t * τ : ℝ) : ℂ) + (h : ℂ) * I,
        ((-(t * cornerFoot (1 - τ)) : ℝ) : ℂ) + turnPhase τ * (-(X : ℂ) + (Y : ℂ) * I)) := by
  have hθ := cornerAngle_of_ge hτ
  simp only [cornerModel, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, add_im, mul_im, zero_add, hθ, Real.cos_pi_div_two, Real.sin_pi_div_two,
    cornerFoot_of_le (show 1 / 4 ≤ τ by linarith)]
  refine Prod.ext ?_ ?_ <;> apply Complex.ext <;>
    simp [turnPhase, exp_re, exp_im, Real.cos_neg, Real.sin_neg, Complex.cos_ofReal_re,
      Complex.sin_ofReal_re] <;> ring

/-- **The chart reads the loop on the front.** -/
theorem quadrant_corner (hpq : pq ∈ C.pairs) {R : ℝ} (hR : 8 * R ≤ P.scale) {s X h Y : ℝ}
    (hs : s ∈ Icc (-13 / 64 : ℝ) (51 / 64)) (hX : |X| ≤ R) (hh : |h| ≤ R) (hY : |Y| ≤ R) :
    P.quadrant pq (P.cornerPlaces s X, cornerTwist (C.sign pq) s h Y) =
      P.loop pq ((s : ℂ) + (h : ℂ) * I, cornerPhase * ((X : ℂ) + (Y : ℂ) * I)) := by
  obtain ⟨ht, htr, hL⟩ := P.scale_pos
  obtain ⟨x1, x2⟩ := abs_le.1 hX
  have hR0 : 0 ≤ R := (abs_nonneg X).trans hX
  have hfib : ‖cornerPhase * ((X : ℂ) + (Y : ℂ) * I)‖ < P.scale := by
    rw [norm_mul, norm_cornerPhase, one_mul]
    exact (norm_add_mul_I_le _ _).trans_lt (by linarith)
  have hcp : (starRingEnd ℂ) cornerPhase * (cornerPhase * ((X : ℂ) + (Y : ℂ) * I)) =
      (X : ℂ) + (Y : ℂ) * I := by
    rw [← mul_assoc, conj_cornerPhase_mul, one_mul]
  have hh' : |((s : ℂ) + (h : ℂ) * I).im| < P.scale := by simp; linarith
  have hσ : signValue (C.sign pq) * signValue (C.sign pq) = 1 := signValue_mul_self _
  rcases le_or_gt s (1 / 4) with h4 | h4
  · obtain ⟨g1, g2⟩ := P.stripPos_mem_corner ⟨hs.1, h4⟩
    set pos := stripPos P.scale P.len s with hpos
    have hA : cornerTwist (C.sign pq) s h Y =
        ⟨-(signValue (C.sign pq) * Y), signValue (C.sign pq) * h⟩ := by
      simp [cornerTwist, cornerAngle_of_le (show 4 * s - 2 ≤ 1 / 3 by linarith)]
    rw [P.cornerPlaces_row X h4, hA]
    have hσh : signValue (C.sign pq) * (signValue (C.sign pq) * h) = h := by
      rw [← mul_assoc, hσ, one_mul]
    have hσY : -(signValue (C.sign pq) * -(signValue (C.sign pq) * Y)) = Y := by
      rw [mul_neg, neg_neg, ← mul_assoc, hσ, one_mul]
    rw [quadrant]
    split_ifs with hq
    · have hq' : P.len - pos ≤ 4 * P.scale := hq
      have hs0 : -(1 / 16) < s := by
        by_contra hc
        rw [hpos, stripPos_of_le _ _ (by linarith)] at hq'
        nlinarith [hs.1]
      have hX1 : turnPhase (X / P.scale) = 1 :=
        turnPhase_of_le ((div_le_iff₀ ht).2 (by linarith))
      have hb : ‖((X : ℂ) + ((-(signValue (C.sign pq) * Y) : ℝ) : ℂ) * I)‖ < C.radius :=
        (norm_add_mul_I_le _ _).trans_lt (by rw [abs_neg, abs_mul, abs_signValue, one_mul]; linarith)
      have hn : ‖((-(P.len - pos) : ℝ) : ℂ) + ((signValue (C.sign pq) * h : ℝ) : ℂ) * I‖ <
          8 * P.scale := by
        refine (norm_add_mul_I_le _ _).trans_lt ?_
        rw [abs_neg, abs_mul, abs_signValue, one_mul, abs_of_nonneg (by linarith)]
        linarith
      simp only [hX1, one_mul, ← ofReal_neg]
      rw [P.loop_eq_row hpq (n := 0) (by simp; constructor <;> linarith) hh', rowParam, hcp,
        toFun_box_eq_snd hpq hb (by linarith), ← P.self pq hpq, sheetFlip_add_mul_I,
        sheetFlip_add_mul_I, hσh, ← P.move_snd pq hpq]
      · refine congrArg (C.toFun pq.1.1) (Prod.ext ?_ ?_)
        · simp [← hpos]
          refine congrArg (P.move pq.1.1) ?_
          ring
        · rw [mul_neg, ← mul_assoc, hσ, one_mul]
          simp
      · refine (norm_add_mul_I_le _ _).trans_lt ?_
        rw [abs_neg, abs_of_nonneg (by linarith)]
        linarith
    · simp only [sub_sub_cancel, hσh, hσY]
      rcases le_or_gt 0 s with h0 | h0
      · have hp : 5 / 4 ≤ pos / P.scale := by
          rw [le_div_iff₀ ht]
          linarith [(P.stripPos_mem ⟨h0, h4⟩).1]
        rw [P.loop_eq_row hpq (n := 0) (by simp; constructor <;> linarith) hh', rowParam, hcp,
          turnPhase_of_ge hp]
        simp [← hpos, add_comm]
      · have hp : pos / P.scale = 4 * s + 2 := by
          rw [hpos, stripPos_of_le _ _ (by linarith)]
          field_simp
          ring
        rw [P.loop_eq_box hpq (n := -1) (by simp; constructor <;> linarith [hs.1]) hh' hfib,
          boxParam, hcp, hp]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          add_zero, add_im, mul_im, zero_add]
        rw [cornerModel_after _ _ (by push_cast; linarith [hs.1]),
          cornerFoot_of_nonpos (by push_cast; linarith [hs.1]), Prod.mk_add_mk, mul_zero, neg_zero,
          ofReal_zero, zero_add, zero_add, ← P.move_fst pq hpq]
        · have he : stripPos P.scale P.len s = P.scale * (4 * s + 2) := by
            rw [stripPos_of_le _ _ (by linarith)]
            ring
          have e : 4 * (s - ((-1 : ℤ) : ℝ)) - 2 = 4 * s + 2 := by push_cast; ring
          rw [he, e]
        · refine (norm_add_mul_I_le _ _).trans_lt ?_
          rw [abs_of_nonneg (mul_nonneg ht.le (by push_cast; linarith [hs.1]))]
          push_cast
          nlinarith
  · have hq : (P.cornerPlaces s X).2 ≤ 4 * P.scale := by
      simp only [cornerPlaces, if_pos h4.le]
      have : cornerFoot (1 - (4 * s - 2)) ≤ 2 := by
        refine (cornerFoot_monotone (show 1 - (4 * s - 2) ≤ 2 by linarith)).trans ?_
        rw [cornerFoot_of_le (by norm_num)]
      have h2 : |X * Real.sin (cornerAngle (4 * s - 2))| ≤ R := by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans hX
      nlinarith [(abs_le.1 h2).2]
    rw [quadrant, if_pos hq, P.loop_eq_box hpq (n := 0) (by simp; constructor <;>
      linarith [hs.2]) hh' hfib, boxParam, hcp]
    refine congrArg (fun a => C.toFun pq.1.1 ((pq.1.2, (0 : ℂ)) + a)) ?_
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add, Int.cast_zero, sub_zero]
    rcases le_or_gt (4 * s - 2) (9 / 8) with h8 | h8
    · have hp : turnPhase ((P.cornerPlaces s X).1 / P.scale) = 1 := by
        refine turnPhase_of_le ((div_le_iff₀ ht).2 ?_)
        simp only [cornerPlaces]
        rcases le_or_gt (2 / 3) (4 * s - 2) with h3 | h3
        · rw [cornerAngle_of_ge h3, Real.cos_pi_div_two, mul_zero, add_zero,
            cornerFoot_of_le (by linarith)]
          nlinarith
        · have h5 := cornerFoot_monotone h3.le
          rw [cornerFoot_of_le (show (1 / 4 : ℝ) ≤ 2 / 3 by norm_num)] at h5
          have : |X * Real.cos (cornerAngle (4 * s - 2))| ≤ R := by
            rw [abs_mul]
            exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans hX
          nlinarith [(abs_le.1 this).2]
      rw [hp]
      simp only [cornerPlaces, if_pos h4.le, cornerTwist, cornerModel, cornerTurn_of_le h8,
        add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero,
        add_im, mul_im, zero_add, Real.cos_zero, Real.sin_zero, sub_zero]
      refine Prod.ext ?_ ?_ <;> apply Complex.ext <;> simp <;> ring
    · have h3 : 2 / 3 ≤ 4 * s - 2 := by linarith
      rw [cornerModel_after _ _ h3]
      simp only [cornerPlaces, if_pos h4.le, cornerTwist, cornerAngle_of_ge h3,
        Real.cos_pi_div_two, Real.sin_pi_div_two,
        cornerFoot_of_le (show 1 / 4 ≤ 4 * s - 2 by linarith),
        cornerFoot_of_nonpos (show 1 - (4 * s - 2) ≤ 0 by linarith)]
      refine Prod.ext ?_ ?_
      · apply Complex.ext <;> simp
      · rw [show (P.scale * (4 * s - 2) + X * 0) / P.scale = 4 * s - 2 by
          rw [mul_zero, add_zero]; field_simp]
        simp

/-- The front does not fall with the place across the circle. -/
theorem cornerPlaces_mono (s : ℝ) {X X' : ℝ} (h : X ≤ X') :
    (P.cornerPlaces s X).1 ≤ (P.cornerPlaces s X').1 ∧
      (P.cornerPlaces s X).2 ≤ (P.cornerPlaces s X').2 :=
  ⟨add_le_add le_rfl (mul_le_mul_of_nonneg_right h (cos_cornerAngle_nonneg _)),
    add_le_add le_rfl (mul_le_mul_of_nonneg_right h (sin_cornerAngle_nonneg _))⟩

/-- Up to `5 / 8` its first coordinate rises with it. -/
theorem cornerPlaces_fst_lt {s X X' : ℝ} (h : X < X') (hs : s ≤ 5 / 8) :
    (P.cornerPlaces s X).1 < (P.cornerPlaces s X').1 :=
  add_lt_add_right (mul_lt_mul_of_pos_right h (cos_cornerAngle_pos (by linarith))) _

/-- From `5 / 8` its second coordinate rises with it. -/
theorem cornerPlaces_snd_lt {s X X' : ℝ} (h : X < X') (hs : 5 / 8 < s) :
    (P.cornerPlaces s X).2 < (P.cornerPlaces s X').2 :=
  add_lt_add_right (mul_lt_mul_of_pos_right h (sin_cornerAngle_pos (by linarith))) _

/-- **The fronts rise.** -/
theorem exists_isRising_cornerPlaces :
    ∃ κ > (0 : ℝ), IsRising (Icc (-κ) κ) (Icc (-13 / 64) (51 / 64)) (Iic (5 / 8))
      fun X s => P.cornerPlaces s X := by
  obtain ⟨ht, -, hL⟩ := P.scale_pos
  obtain ⟨K, hK0, hK⟩ := exists_abs_sub_cornerAngle_le
  have hm := strictMono_stripPos ht (by linarith : 5 * P.scale ≤ P.len)
  refine ⟨P.scale / (2 * (K + 1)), by positivity, fun X hX => ?_, fun u _ v _ huv s _ => ?_,
    fun u _ v _ huv s _ => ?_, fun u _ v _ huv s _ hS => ?_, fun u _ v _ huv s _ hS => ?_⟩
  · have hXK : |X| * K ≤ P.scale / 2 := by
      have h1 : |X| ≤ P.scale / (2 * (K + 1)) := abs_le.2 hX
      rw [le_div_iff₀ (by positivity)] at h1
      nlinarith [abs_nonneg X]
    -- the moves along a front, up to half the scale
    have hp : ∀ a b, a ≤ b → P.scale / 2 * (cornerFoot (4 * b - 2) - cornerFoot (4 * a - 2)) ≤
        (P.cornerPlaces b X).1 - (P.cornerPlaces a X).1 := fun a b hab => by
      have hk := (hK (4 * a - 2) (4 * b - 2) (by linarith)).1
      have h0 := sub_nonneg.2 (cornerFoot_monotone (show 4 * a - 2 ≤ 4 * b - 2 by linarith))
      have h1 : |X * (Real.cos (cornerAngle (4 * a - 2)) - Real.cos (cornerAngle (4 * b - 2)))| ≤
          P.scale / 2 * (cornerFoot (4 * b - 2) - cornerFoot (4 * a - 2)) := by
        rw [abs_mul]
        refine (mul_le_mul_of_nonneg_left hk (abs_nonneg _)).trans ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hXK h0
      simp only [cornerPlaces]
      linarith [(abs_le.1 h1).2]
    have hq : ∀ a b, 1 / 4 ≤ a → a ≤ b →
        P.scale / 2 * (cornerFoot (1 - (4 * a - 2)) - cornerFoot (1 - (4 * b - 2))) ≤
          (P.cornerPlaces a X).2 - (P.cornerPlaces b X).2 := fun a b ha hab => by
      have hk := (hK (4 * a - 2) (4 * b - 2) (by linarith)).2
      have h0 := sub_nonneg.2
        (cornerFoot_monotone (show 1 - (4 * b - 2) ≤ 1 - (4 * a - 2) by linarith))
      have h1 : |X * (Real.sin (cornerAngle (4 * a - 2)) - Real.sin (cornerAngle (4 * b - 2)))| ≤
          P.scale / 2 * (cornerFoot (1 - (4 * a - 2)) - cornerFoot (1 - (4 * b - 2))) := by
        rw [abs_mul]
        refine (mul_le_mul_of_nonneg_left hk (abs_nonneg _)).trans ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hXK h0
      simp only [cornerPlaces, if_pos ha, if_pos (ha.trans hab)]
      linarith [(abs_le.1 h1).1]
    have hsnd : ∀ a b, a ≤ b → (P.cornerPlaces b X).2 ≤ (P.cornerPlaces a X).2 ∧
        (a < b → a ≤ 5 / 8 → (P.cornerPlaces b X).2 < (P.cornerPlaces a X).2) := by
      intro a b hab
      rcases le_or_gt b (1 / 4) with hb | hb
      · rw [P.cornerPlaces_row X hb, P.cornerPlaces_row X (hab.trans hb)]
        exact ⟨by linarith [hm.monotone hab], fun h' _ => by linarith [hm h']⟩
      rcases le_or_gt (1 / 4) a with ha | ha
      · have h := hq a b ha hab
        refine ⟨?_, fun h' ha' => ?_⟩
        · nlinarith [cornerFoot_monotone (show 1 - (4 * b - 2) ≤ 1 - (4 * a - 2) by linarith)]
        · nlinarith [cornerFoot_lt (show 1 - (4 * b - 2) < 1 - (4 * a - 2) by linarith)
            (by linarith)]
      · have h := hq (1 / 4) b le_rfl hb.le
        have h1 : (P.cornerPlaces (1 / 4) X).2 < (P.cornerPlaces a X).2 := by
          rw [P.cornerPlaces_row X le_rfl, P.cornerPlaces_row X ha.le]
          linarith [hm ha]
        have h2 := cornerFoot_monotone (show 1 - (4 * b - 2) ≤ 1 - (4 * (1 / 4) - 2) by linarith)
        exact ⟨by nlinarith, fun _ _ => by nlinarith⟩
    exact
      { fst_le := fun a _ b _ hab => by
          nlinarith [hp a b hab, cornerFoot_monotone (show 4 * a - 2 ≤ 4 * b - 2 by linarith)]
        snd_le := fun a _ b _ hab => (hsnd a b hab).1
        fst_lt := fun a _ b _ hab hb => by
          nlinarith [hp a b hab.le, cornerFoot_lt (show 4 * a - 2 < 4 * b - 2 by linarith)
            (by linarith [show 5 / 8 < b from not_le.1 hb])]
        snd_lt := fun a _ b _ hab ha => (hsnd a b hab.le).2 hab ha
        mem_of_le := fun a _ b _ hab hb => hab.trans hb }
  · exact (P.cornerPlaces_mono s huv).1
  · exact (P.cornerPlaces_mono s huv).2
  · exact P.cornerPlaces_fst_lt huv hS
  · exact P.cornerPlaces_snd_lt huv (not_le.1 hS)

/-- **The two ends are glued.** -/
theorem quadrantGlue_corner (pq : (ι × ℂ) × (ι × ℂ)) (X h Y : ℝ) :
    P.QuadrantGlue pq (P.cornerPlaces (51 / 64) X, cornerTwist (C.sign pq) (51 / 64) h Y)
      (P.cornerPlaces (-13 / 64) X, cornerTwist (C.sign pq) (-13 / 64) h Y) := by
  have h1 := cornerAngle_of_ge (show (2 / 3 : ℝ) ≤ 4 * (51 / 64) - 2 by norm_num)
  have h2 := cornerAngle_of_le (show (4 * (-13 / 64) - 2 : ℝ) ≤ 1 / 3 by norm_num)
  have hf := cornerFoot_of_le (show (1 / 4 : ℝ) ≤ 4 * (51 / 64) - 2 by norm_num)
  have hg := cornerFoot_of_nonpos (show (1 - (4 * (51 / 64) - 2) : ℝ) ≤ 0 by norm_num)
  have hb := P.cornerPlaces_row X (show (-13 / 64 : ℝ) ≤ 1 / 4 by norm_num)
  rw [stripPos_of_le _ _ (by norm_num)] at hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [cornerPlaces, middle, h1, hf]; ring
  · rw [hb, middle]; ring
  · rw [hb, cornerPlaces, if_pos (show (1 / 4 : ℝ) ≤ 51 / 64 by norm_num), h1, hg]
    simp
  · apply Complex.ext <;> simp [cornerTwist, h1, h2]

end PlumbedDiscs.CornerPlan

end DiscEmbedding
