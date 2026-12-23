/-
The plane region with three straight arms and the bicollars of its three sides.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The tripod in the plane

Points of the plane are pairs `(y, x)`.  The tripod is the region over the line `y = -1` and under
two bent lines, each straight outside a compact set: its arms go to the left and to the right
with `|y| ≤ 1` and upwards with `|x| ≤ 1`.  The bottom curve is `Tripod.bottom`, the upper ones
`Tripod.right` and `Tripod.left`; the first argument of each is the depth into the region.

## Main results

* `BordismPresentation.Signature.Tripod.exists_width`: for a small depth the three bicollars
  are local diffeomorphisms, injective, disjoint, and on each the depth is positive exactly on
  the inside of the region.
-/

open scoped ContDiff Manifold Topology
open Set Function Real

noncomputable section

namespace BordismPresentation.Signature.Tripod

/-- The smooth sign, constant off `(-1/2, 1/2)`. -/
def sgn (u : ℝ) : ℝ := 2 * smoothTransition (u + 1 / 2) - 1

/-- The smooth absolute value, exact off `(-1/2, 1/2)`. -/
def absS (u : ℝ) : ℝ := u * sgn u

theorem contDiff_sgn : ContDiff ℝ ∞ sgn :=
  ((contDiff_const.mul (smoothTransition.contDiff.comp (contDiff_id.add contDiff_const))).sub
    contDiff_const :)

theorem contDiff_absS : ContDiff ℝ ∞ absS := contDiff_id.mul contDiff_sgn

theorem sgn_of_ge {u : ℝ} (h : 1 / 2 ≤ u) : sgn u = 1 := by
  rw [sgn, smoothTransition.one_of_one_le (by linarith)]
  norm_num

theorem sgn_of_le {u : ℝ} (h : u ≤ -(1 / 2)) : sgn u = -1 := by
  rw [sgn, smoothTransition.zero_of_nonpos (by linarith)]
  norm_num

theorem abs_sgn_le (u : ℝ) : |sgn u| ≤ 1 := by
  rw [abs_le, sgn]
  constructor <;>
    linarith [smoothTransition.nonneg (u + 1 / 2), smoothTransition.le_one (u + 1 / 2)]

theorem absS_of_ge {u : ℝ} (h : 1 / 2 ≤ u) : absS u = u := by rw [absS, sgn_of_ge h, mul_one]

theorem absS_of_le {u : ℝ} (h : u ≤ -(1 / 2)) : absS u = -u := by
  rw [absS, sgn_of_le h, mul_neg_one]

theorem abs_sub_one_le_absS (u : ℝ) : |u| - 1 ≤ absS u := by
  rcases le_or_gt |u| (1 / 2) with h | h
  · have h₁ : |absS u| ≤ |u| := by
      rw [absS, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg u) (abs_sgn_le u)
    linarith [(abs_le.1 h₁).1]
  · rcases le_total 0 u with h' | h'
    · rw [abs_of_nonneg h'] at h ⊢
      linarith [absS_of_ge h.le]
    · rw [abs_of_nonpos h'] at h ⊢
      linarith [absS_of_le (show u ≤ -(1 / 2) by linarith)]

/-- The smooth absolute value is at most one more than the absolute value. -/
theorem absS_le (u : ℝ) : absS u ≤ |u| + 1 := by
  have h₁ : |absS u| ≤ |u| := by
    rw [absS, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg u) (abs_sgn_le u)
  linarith [(abs_le.1 h₁).2]

/-- The slope of the smooth absolute value. -/
def slope (u : ℝ) : ℝ := deriv absS u

theorem contDiff_slope : ContDiff ℝ ∞ slope := (contDiff_infty_iff_deriv.1 contDiff_absS).2

theorem slope_of_gt {u : ℝ} (h : 1 / 2 < u) : slope u = 1 :=
  ((hasDerivAt_id u).congr_of_eventuallyEq (by
    filter_upwards [eventually_gt_nhds h] with v hv using absS_of_ge hv.le)).deriv

theorem slope_of_lt {u : ℝ} (h : u < -(1 / 2)) : slope u = -1 :=
  ((hasDerivAt_neg u).congr_of_eventuallyEq (by
    filter_upwards [eventually_lt_nhds h] with v hv using absS_of_le hv.le)).deriv

/-- One bound for the slope and for its variation. -/
theorem exists_bound : ∃ K : ℝ, 1 ≤ K ∧ (∀ u, |slope u| ≤ K) ∧
    (∀ u v, |slope u - slope v| ≤ K * |u - v|) ∧
    ∀ a b, |absS b - absS a - slope a * (b - a)| ≤ K * |b - a| * |b - a| := by
  obtain ⟨K₁, hK₁⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    contDiff_slope.continuous.continuousOn
  have h₂ := (contDiff_infty_iff_deriv.1 contDiff_slope).2
  obtain ⟨K₂, hK₂⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    h₂.continuous.continuousOn
  set K := max (max K₁ K₂) 1 with hK
  have hb : ∀ u, ‖deriv slope u‖ ≤ K := fun u => by
    by_cases hu : u ∈ Icc (-1 : ℝ) 1
    · exact (hK₂ u hu).trans ((le_max_right K₁ K₂).trans (le_max_left _ _))
    · have h0 : deriv slope u = 0 := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hu
        rcases hu with hu | hu
        · exact ((hasDerivAt_const u (-1 : ℝ)).congr_of_eventuallyEq (by
            filter_upwards [eventually_lt_nhds hu] with v hv using
              slope_of_lt (by linarith))).deriv
        · exact ((hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq (by
            filter_upwards [eventually_gt_nhds hu] with v hv using
              slope_of_gt (by linarith))).deriv
      rw [h0, norm_zero]
      exact le_trans zero_le_one (le_max_right _ _)
  have hlip : ∀ u v, |slope u - slope v| ≤ K * |u - v| := fun u v => by
    simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun x _ => contDiff_slope.differentiable (by simp) x) (fun x _ => hb x) (mem_univ v)
      (mem_univ u)
  refine ⟨K, le_max_right _ _, fun u => ?_, hlip, fun a b => ?_⟩
  · by_cases hu : u ∈ Icc (-1 : ℝ) 1
    · exact (hK₁ u hu).trans ((le_max_left K₁ K₂).trans (le_max_left _ _))
    · rw [mem_Icc, not_and_or, not_le, not_le] at hu
      rcases hu with hu | hu
      · rw [slope_of_lt (by linarith), abs_neg, abs_one]
        exact le_max_right _ _
      · rw [slope_of_gt (by linarith), abs_one]
        exact le_max_right _ _
  · have hd : ∀ x, HasDerivAt (fun x => absS x - slope a * x) (slope x - slope a) x := fun x =>
      ((((contDiff_absS.differentiable (by simp)) x).hasDerivAt).sub
        ((hasDerivAt_id x).const_mul (slope a))).congr_deriv (by simp [slope])
    have h := (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun x => absS x - slope a * x) (C := K * |b - a|) (fun x _ => (hd x).hasDerivWithinAt)
      (fun x hx => by
        rw [Real.norm_eq_abs]
        exact (hlip x a).trans (mul_le_mul_of_nonneg_left
          (abs_sub_left_of_mem_uIcc hx) (le_trans zero_le_one (le_max_right _ _))))
      left_mem_uIcc right_mem_uIcc
    simp only [Real.norm_eq_abs] at h
    calc |absS b - absS a - slope a * (b - a)|
        = |absS b - slope a * b - (absS a - slope a * a)| := by ring_nf
      _ ≤ K * |b - a| * |b - a| := h

/-! ### The three bicollars -/

/-- The bottom line, inwards. -/
def bottom (p : ℝ × ℝ) : ℝ × ℝ := (p.1 - 1, p.2 + 2 * sgn p.2)

/-- The difference and the sum of the coordinates on the right bent line. -/
def bend (p : ℝ × ℝ) : ℝ × ℝ := (p.2 + p.1 * slope p.2, absS p.2 + 2 - p.1)

/-- The right bent line, inwards. -/
def right (p : ℝ × ℝ) : ℝ × ℝ :=
  (((bend (p.1, p.2 + 1)).2 - (bend (p.1, p.2 + 1)).1) / 2,
    ((bend (p.1, p.2 + 1)).2 + (bend (p.1, p.2 + 1)).1) / 2)

/-- The left bent line, inwards: the mirror of the right one. -/
def left (p : ℝ × ℝ) : ℝ × ℝ := ((right (p.1, -p.2)).1, -(right (p.1, -p.2)).2)

/-- The tripod. -/
def region : Set (ℝ × ℝ) :=
  {q | -1 ≤ q.1 ∧ q.2 + q.1 ≤ absS (q.2 - q.1) + 2 ∧ -q.2 + q.1 ≤ absS (-q.2 - q.1) + 2}

theorem isClosed_region : IsClosed region :=
  (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le (continuous_snd.add continuous_fst)
      ((contDiff_absS.continuous.comp (continuous_snd.sub continuous_fst)).add
        continuous_const)).inter
    (isClosed_le (continuous_snd.neg.add continuous_fst)
      ((contDiff_absS.continuous.comp (continuous_snd.neg.sub continuous_fst)).add
        continuous_const)))

theorem bottom_of_le {s t : ℝ} (ht : t ≤ -(1 / 2)) : bottom (s, t) = (s - 1, t - 2) := by
  simp [bottom, sgn_of_le ht]
  ring

theorem bottom_of_ge {s t : ℝ} (ht : 1 / 2 ≤ t) : bottom (s, t) = (s - 1, t + 2) := by
  simp [bottom, sgn_of_ge ht]

theorem right_of_gt {s t : ℝ} (ht : -(1 / 2) < t) : right (s, t) = (1 - s, t + 2) := by
  have h : 1 / 2 < t + 1 := by linarith
  simp only [right, bend, slope_of_gt h, absS_of_ge h.le, Prod.mk.injEq]
  constructor <;> ring

theorem right_of_lt {s t : ℝ} (ht : t < -(3 / 2)) : right (s, t) = (-t, 1 - s) := by
  have h : t + 1 < -(1 / 2) := by linarith
  simp only [right, bend, slope_of_lt h, absS_of_le h.le, Prod.mk.injEq]
  constructor <;> ring

theorem left_of_lt {s t : ℝ} (ht : t < 1 / 2) : left (s, t) = (1 - s, t - 2) := by
  simp only [left, right_of_gt (show -(1 / 2 : ℝ) < -t by linarith), Prod.mk.injEq, true_and]
  ring

theorem left_of_gt {s t : ℝ} (ht : 3 / 2 < t) : left (s, t) = (t, s - 1) := by
  simp only [left, right_of_lt (show -t < -(3 / 2 : ℝ) by linarith), Prod.mk.injEq, neg_neg,
    true_and]
  ring

theorem contDiff_bottom : ContDiff ℝ ∞ bottom :=
  (contDiff_fst.sub contDiff_const).prodMk
    (contDiff_snd.add (contDiff_const.mul (contDiff_sgn.comp contDiff_snd)))

theorem contDiff_bend : ContDiff ℝ ∞ bend :=
  (contDiff_snd.add (contDiff_fst.mul (contDiff_slope.comp contDiff_snd))).prodMk
    (((contDiff_absS.comp contDiff_snd).add contDiff_const).sub contDiff_fst)

/-- The change from the difference and the sum to the coordinates. -/
def unbend : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => ((p.2 - p.1) / 2, (p.2 + p.1) / 2)
      invFun := fun q => (q.2 - q.1, q.2 + q.1)
      map_add' := fun p q => by ext <;> simp <;> ring
      map_smul' := fun c p => by ext <;> simp <;> ring
      left_inv := fun p => by ext <;> simp <;> ring
      right_inv := fun q => by ext <;> simp }

theorem right_eq : right = unbend ∘ bend ∘ fun p : ℝ × ℝ => (p.1, p.2 + 1) := rfl

theorem contDiff_right : ContDiff ℝ ∞ right :=
  unbend.contDiff.comp (contDiff_bend.comp
    (contDiff_fst.prodMk (contDiff_snd.add contDiff_const)))

theorem contDiff_left : ContDiff ℝ ∞ left := by
  have h := contDiff_right.comp
    ((contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).prodMk contDiff_snd.neg)
  exact (contDiff_fst.comp h).prodMk (contDiff_snd.comp h).neg

/-- A smooth map of the plane with injective differential is a local diffeomorphism there. -/
theorem isLocalDiffeomorphAt_of_injective {F : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    (hF : ContDiff ℝ ∞ F) (h : Injective (fderiv ℝ F p)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ F p := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Filter.Eventually.of_forall fun q => hF.contMDiff.contMDiffAt) ?_
  rw [mfderiv_eq_fderiv]
  exact ⟨h, LinearMap.injective_iff_surjective (f := (fderiv ℝ F p).toLinearMap).1 h⟩

theorem isLocalDiffeomorphAt_bottom (p : ℝ × ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ bottom p := by
  refine isLocalDiffeomorphAt_of_injective contDiff_bottom ?_
  have hd : 0 ≤ deriv sgn p.2 := by
    refine Monotone.deriv_nonneg fun a b hab => ?_
    have := smoothTransition.monotone (show a + 1 / 2 ≤ b + 1 / 2 by linarith)
    simp only [sgn]
    linarith
  have hD : HasFDerivAt bottom ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ) + (2 : ℝ) •
        (deriv sgn p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ))) p :=
    (hasFDerivAt_fst.sub_const 1).prodMk (hasFDerivAt_snd.add
      (((contDiff_sgn.differentiable (by simp) p.2).hasDerivAt.comp_hasFDerivAt p
        hasFDerivAt_snd).const_mul 2))
  rw [hD.fderiv, injective_iff_map_eq_zero]
  rintro ⟨a, b⟩ hab
  simp at hab
  have hb : b * (1 + 2 * deriv sgn p.2) = 0 := by linear_combination hab.2
  have : b = 0 := (mul_eq_zero.1 hb).resolve_right (by linarith)
  simp [hab.1, this]

theorem injective_bottom : Injective bottom := by
  rintro ⟨s, t⟩ ⟨s', t'⟩ h
  simp only [bottom, Prod.mk.injEq, sub_left_inj] at h
  have hm : StrictMono fun t => t + 2 * sgn t := fun a b hab => by
    have := smoothTransition.monotone (show a + 1 / 2 ≤ b + 1 / 2 by linarith)
    simp only [sgn]
    linarith
  rw [h.1, hm.injective h.2]

/-- Every point of the bottom line is on the bottom curve. -/
theorem exists_bottom_eq (x : ℝ) : ∃ t, bottom (0, t) = (-1, x) := by
  have hc : Continuous fun t => t + 2 * sgn t :=
    continuous_id.add (continuous_const.mul contDiff_sgn.continuous)
  have hs := intermediate_value_univ (x - 3) (x + 3) hc
  obtain ⟨t, ht⟩ := hs (show x ∈ Icc (x - 3 + 2 * sgn (x - 3)) (x + 3 + 2 * sgn (x + 3)) from
    ⟨by linarith [(abs_le.1 (abs_sgn_le (x - 3))).2], by
      linarith [(abs_le.1 (abs_sgn_le (x + 3))).1]⟩)
  exact ⟨t, by simp [bottom, ht]⟩

/-- The small depth: the bicollars are local diffeomorphisms, injective and disjoint, and the
depth is positive exactly inside the tripod. -/
theorem exists_width : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧
    (∀ p : ℝ × ℝ, |p.1| < δ →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ right p ∧
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ left p) ∧
    InjOn right {p | |p.1| < δ} ∧ InjOn left {p | |p.1| < δ} ∧
    (∀ p p' : ℝ × ℝ, |p.1| < δ → |p'.1| < δ →
      bottom p ≠ right p' ∧ bottom p ≠ left p' ∧ left p ≠ right p') ∧
    ∀ p : ℝ × ℝ, |p.1| < δ → (bottom p ∈ region ↔ 0 ≤ p.1) ∧
      (right p ∈ region ↔ 0 ≤ p.1) ∧ (left p ∈ region ↔ 0 ≤ p.1) := by
  obtain ⟨K, hK, hp, hlip, htay⟩ := exists_bound
  refine ⟨1 / (16 * K ^ 3), by positivity, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [one_le_pow₀ (n := 3) hK]
  have hsmall : ∀ {s : ℝ}, |s| < 1 / (16 * K ^ 3) → |s| * K ^ 3 < 1 / 16 := fun {s} hs => by
    rw [lt_div_iff₀ (by positivity)] at hs
    linarith
  have hK3 : K ≤ K ^ 3 := le_self_pow₀ hK (by norm_num)
  have hs1 : ∀ {s : ℝ}, |s| < 1 / (16 * K ^ 3) → |s| < 1 / 16 ∧ |s| * K < 1 / 16 ∧
      |s| * K * K * K < 1 / 16 := fun {s} hs => by
    have := hsmall hs
    refine ⟨?_, lt_of_le_of_lt (mul_le_mul_of_nonneg_left hK3 (abs_nonneg s)) this, by
      linarith [show |s| * K * K * K = |s| * K ^ 3 by ring]⟩
    exact lt_of_le_of_lt (le_mul_of_one_le_right (abs_nonneg s) (one_le_pow₀ hK)) this
  -- the bend is a local diffeomorphism
  have hbend : ∀ p : ℝ × ℝ, |p.1| < 1 / (16 * K ^ 3) →
      Injective (fderiv ℝ bend p) := by
    intro p hp'
    have hD : HasFDerivAt bend ((ContinuousLinearMap.snd ℝ ℝ ℝ +
        (p.1 • (deriv slope p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) +
          slope p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
        (slope p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
      (hasFDerivAt_snd.add (hasFDerivAt_fst.mul
        ((contDiff_slope.differentiable (by simp) p.2).hasDerivAt.comp_hasFDerivAt p
          hasFDerivAt_snd))).prodMk
        ((((contDiff_absS.differentiable (by simp) p.2).hasDerivAt.comp_hasFDerivAt p
          hasFDerivAt_snd).add_const 2).sub hasFDerivAt_fst)
    have hl : LipschitzWith ⟨K, le_trans zero_le_one hK⟩ slope :=
      LipschitzWith.of_dist_le_mul fun u v => by
        rw [Real.dist_eq, Real.dist_eq]
        exact hlip u v
    have hd : |deriv slope p.2| ≤ K := norm_deriv_le_of_lipschitz hl
    rw [hD.fderiv, injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ hab
    simp at hab
    have ha : a = slope p.2 * b := by linarith [hab.2]
    have hb : b * (1 + slope p.2 * slope p.2 + p.1 * deriv slope p.2) = 0 := by
      linear_combination hab.1 - slope p.2 * ha
    have hne : 0 < 1 + slope p.2 * slope p.2 + p.1 * deriv slope p.2 := by
      have h₁ : |p.1 * deriv slope p.2| ≤ |p.1| * K := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)
      linarith [(abs_le.1 h₁).1, (hs1 hp').2.1, mul_self_nonneg (slope p.2)]
    have : b = 0 := (mul_eq_zero.1 hb).resolve_right hne.ne'
    simp [ha, this]
  have hright : ∀ p : ℝ × ℝ, |p.1| < 1 / (16 * K ^ 3) →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ right p := by
    intro p hp'
    refine isLocalDiffeomorphAt_of_injective contDiff_right ?_
    have hD := (unbend.hasFDerivAt (x := bend (p.1, p.2 + 1))).comp p
      (((contDiff_bend.differentiable (by simp)) (p.1, p.2 + 1)).hasFDerivAt.comp p
        ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).prodMk
          ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).add_const (1 : ℝ))))
    rw [show fderiv ℝ right p = _ from hD.fderiv]
    intro v w hvw
    simp at hvw
    exact hbend (p.1, p.2 + 1) hp' hvw
  have hleft : ∀ p : ℝ × ℝ, |p.1| < 1 / (16 * K ^ 3) →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ left p := by
    let m : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
      (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ)
    intro p hp'
    refine isLocalDiffeomorphAt_of_injective contDiff_left ?_
    have hD := (m.hasFDerivAt (x := right (m p))).comp p
      (((contDiff_right.differentiable (by simp)) (m p)).hasFDerivAt.comp p
        (m.hasFDerivAt (x := p)))
    rw [show fderiv ℝ left p = _ from hD.fderiv]
    intro v w hvw
    simp at hvw
    have hi : Injective (fderiv ℝ right (m p)) := fun u u' huu => by
      have hb := ((hright (m p) hp').mfderivToContinuousLinearEquiv (by simp)).injective
      apply hb
      show mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) right (m p) u =
        mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) right (m p) u'
      rw [mfderiv_eq_fderiv]
      exact huu
    exact m.injective (hi hvw)
  -- injectivity
  have hinj : InjOn right {p : ℝ × ℝ | |p.1| < 1 / (16 * K ^ 3)} := by
    rintro ⟨s, t⟩ hs ⟨s', t'⟩ hs' h
    have h' := congrArg unbend.symm h
    simp only [right_eq, comp_apply, ContinuousLinearEquiv.symm_apply_apply, bend,
      Prod.mk.injEq] at h'
    obtain ⟨h₁, h₂⟩ := h'
    obtain ⟨hs₁, hs₂, hs₃⟩ := hs1 (show |s| < 1 / (16 * K ^ 3) from hs)
    obtain ⟨hs₁', hs₂', hs₃'⟩ := hs1 (show |s'| < 1 / (16 * K ^ 3) from hs')
    set u := t + 1 with hu
    set u' := t' + 1 with hu'
    set d := u' - u with hd
    have hA : |s * slope u| ≤ |s| * K := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hp u) (abs_nonneg s)
    have hB : |s' * slope u'| ≤ |s'| * K := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hp u') (abs_nonneg s')
    have hdle : |d| ≤ |s| * K + |s'| * K := by
      rw [show d = s * slope u - s' * slope u' by simp only [hd]; linarith]
      exact (abs_sub _ _).trans (add_le_add hA hB)
    -- the error of the first order expansion
    set e := absS u' - absS u - slope u * d with he
    set g := slope u' - slope u with hg
    have he' : |e| ≤ K * |d| * |d| := htay u u'
    have hg' : |g| ≤ K * |d| := hlip u' u
    have hs'eq : s' = s + slope u * d + e := by simp only [he]; linarith
    have hmain : d * (1 + slope u * slope u) + slope u * e + s' * g = 0 := by
      linear_combination (-1 : ℝ) * h₁ - slope u * hs'eq + hd + s' * hg
    have hpe : |slope u * e| ≤ K * (K * |d| * |d|) := by
      rw [abs_mul]
      exact mul_le_mul (hp u) he' (abs_nonneg e) (le_trans zero_le_one hK)
    have hsg : |s' * g| ≤ |s'| * (K * |d|) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hg' (abs_nonneg s')
    have habs : |d| * (1 + slope u * slope u) ≤ |d| * (K * K * |d| + |s'| * K) := by
      have h3 : |d * (1 + slope u * slope u)| ≤ |slope u * e| + |s' * g| := by
        rw [show d * (1 + slope u * slope u) = -(slope u * e + s' * g) by linarith, abs_neg]
        exact abs_add_le _ _
      rw [abs_mul, abs_of_pos (show 0 < 1 + slope u * slope u by
        linarith [mul_self_nonneg (slope u)])] at h3
      linarith [show |d| * (K * K * |d| + |s'| * K) =
        K * (K * |d| * |d|) + |s'| * (K * |d|) by ring]
    have hd0 : d = 0 := by
      by_contra hne
      have hcancel := le_of_mul_le_mul_left habs (abs_pos.2 hne)
      have : K * K * |d| ≤ K * K * (|s| * K + |s'| * K) :=
        mul_le_mul_of_nonneg_left hdle (by positivity)
      linarith [mul_self_nonneg (slope u),
        show K * K * (|s| * K + |s'| * K) = |s| * K * K * K + |s'| * K * K * K by ring]
    have htt : t' = t := by simp only [hd, hu, hu'] at hd0; linarith
    subst htt
    have : s = s' := by linarith
    rw [this]
  have hinjl : InjOn left {p : ℝ × ℝ | |p.1| < 1 / (16 * K ^ 3)} := by
    rintro ⟨s, t⟩ hs ⟨s', t'⟩ hs' h
    simp only [left, Prod.mk.injEq, neg_inj] at h
    have := hinj (x₁ := (s, -t)) hs (x₂ := (s', -t')) hs' (Prod.ext h.1 h.2)
    simpa using this
  -- margins of the right line
  have hmar : ∀ p : ℝ × ℝ, |p.1| < 1 / (16 * K ^ 3) →
      1 / 4 < (right p).2 ∧ 1 / 4 < (right p).1 ∧
      (right p).1 - (right p).2 ≤ absS (-(right p).2 - (right p).1) + 2 ∧
      ((right p).2 + (right p).1 ≤ absS ((right p).2 - (right p).1) + 2 ↔ 0 ≤ p.1) := by
    rintro ⟨s, t⟩ hs
    obtain ⟨hs₁, hs₂, hs₃⟩ := hs1 (show |s| < 1 / (16 * K ^ 3) from hs)
    set u := t + 1 with hu
    have hA : |s * slope u| ≤ |s| * K := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hp u) (abs_nonneg s)
    have hA' := abs_le.1 hA
    have hlow := abs_sub_one_le_absS u
    have hsum : (right (s, t)).2 + (right (s, t)).1 = absS u + 2 - s := by
      simp only [right, bend]; ring
    have hdif : (right (s, t)).2 - (right (s, t)).1 = u + s * slope u := by
      simp only [right, bend]; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · linarith [neg_abs_le u, abs_lt.1 hs₁]
    · linarith [le_abs_self u, abs_lt.1 hs₁]
    · have h4 : -(right (s, t)).2 - (right (s, t)).1 = -(absS u + 2 - s) := by linarith
      rw [h4]
      have h5 : absS (-(absS u + 2 - s)) = absS u + 2 - s := by
        rw [absS_of_le (by linarith [abs_lt.1 hs₁, abs_nonneg u]), neg_neg]
      rw [h5]
      linarith [neg_abs_le u, abs_lt.1 hs₁]
    · rw [hsum, hdif]
      set e := absS (u + s * slope u) - absS u - slope u * (s * slope u) with he
      have he' : |e| ≤ K * (|s| * K) * (|s| * K) := by
        have := htay u (u + s * slope u)
        rw [show u + s * slope u - u = s * slope u by ring] at this
        exact this.trans (by gcongr)
      have he2 : |e| ≤ |s| / 16 := by
        refine he'.trans ?_
        rw [show K * (|s| * K) * (|s| * K) = |s| * (|s| * K * K * K) by ring]
        calc |s| * (|s| * K * K * K) ≤ |s| * (1 / 16) :=
              mul_le_mul_of_nonneg_left hs₃.le (abs_nonneg s)
          _ = |s| / 16 := by ring
      have he3 := abs_le.1 he2
      have hkey : absS (u + s * slope u) + 2 - (absS u + 2 - s) =
          s * (1 + slope u * slope u) + e := by simp only [he]; ring
      constructor
      · intro hle
        by_contra hneg
        push Not at hneg
        rw [abs_of_neg hneg] at he3
        have : s * (slope u * slope u) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hneg.le (mul_self_nonneg _)
        linarith [show s * (1 + slope u * slope u) = s + s * (slope u * slope u) by ring]
      · intro hpos
        change 0 ≤ s at hpos
        rw [abs_of_nonneg hpos] at he3
        linarith [mul_nonneg hpos (mul_self_nonneg (slope u)),
          show s * (1 + slope u * slope u) = s + s * (slope u * slope u) by ring]
  refine ⟨fun p hp' => ⟨hright p hp', hleft p hp'⟩, hinj, hinjl, fun p p' hp' hp'' => ?_,
    fun p hp' => ?_⟩
  · obtain ⟨hs₁, -, -⟩ := hs1 hp'
    have hb : (bottom p).1 < 0 := by
      simp only [bottom]
      linarith [abs_lt.1 hs₁]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · linarith [congrArg Prod.fst h, (hmar p' hp'').2.1]
    · have := (hmar (p'.1, -p'.2) hp'').2.1
      have h1 : (bottom p).1 = (right (p'.1, -p'.2)).1 := (congrArg Prod.fst h :)
      linarith
    · have h1 : -(right (p.1, -p.2)).2 = (right p').2 := congrArg Prod.snd h
      linarith [(hmar (p.1, -p.2) hp').1, (hmar p' hp'').1]
  · obtain ⟨hs₁, -, -⟩ := hs1 hp'
    have hs' := abs_lt.1 hs₁
    refine ⟨?_, ?_, ?_⟩
    · set x := p.2 + 2 * sgn p.2
      have hb : bottom p = (p.1 - 1, x) := rfl
      simp only [region, mem_ofPred_eq, hb]
      have h1 := abs_sub_one_le_absS (x - (p.1 - 1))
      have h2 := abs_sub_one_le_absS (-x - (p.1 - 1))
      exact ⟨fun h => by linarith [h.1], fun h => ⟨by linarith,
        by linarith [le_abs_self (x - (p.1 - 1))],
        by linarith [le_abs_self (-x - (p.1 - 1))]⟩⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hmar p hp'
      exact ⟨fun h => h4.1 h.2.1, fun h => ⟨by linarith, h4.2 h, by linarith⟩⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hmar (p.1, -p.2) hp'
      simp only [region, mem_ofPred_eq, left, neg_neg]
      exact ⟨fun h => h4.1 h.2.2, fun h => ⟨by linarith, by linarith, h4.2 h⟩⟩

/-- Outside a square the tripod lies in its three arms. -/
theorem mem_arm {q : ℝ × ℝ} (hq : q ∈ region) :
    |q.1| ≤ 20 ∧ |q.2| ≤ 20 ∨ |q.1| ≤ 1 ∧ 20 < |q.2| ∨ 20 < q.1 ∧ |q.2| ≤ 1 := by
  obtain ⟨y, x⟩ := q
  obtain ⟨hy : -1 ≤ y, hr : x + y ≤ absS (x - y) + 2, hl : -x + y ≤ absS (-x - y) + 2⟩ := hq
  -- off a diagonal band a bent side is straight
  have key : ∀ x : ℝ, x + y ≤ absS (x - y) + 2 → x ≤ 1 ∨ y ≤ 1 ∨ x + y ≤ 5 := by
    intro x hr
    rcases le_or_gt |x - y| (1 / 2) with h | h
    · exact .inr (.inr (by linarith [absS_le (x - y)]))
    · rcases lt_abs.1 h with h | h
      · exact .inr (.inl (by linarith [absS_of_ge h.le]))
      · exact .inl (by linarith [absS_of_le (show x - y ≤ -(1 / 2) by linarith)])
  have h₁ := key x hr
  have h₂ := key (-x) hl
  show |y| ≤ 20 ∧ |x| ≤ 20 ∨ |y| ≤ 1 ∧ 20 < |x| ∨ 20 < y ∧ |x| ≤ 1
  rcases le_or_gt y 20 with hy20 | hy20
  · rcases le_or_gt |x| 20 with hx | hx
    · exact .inl ⟨abs_le.2 ⟨by linarith, hy20⟩, hx⟩
    · refine .inr (.inl ⟨abs_le.2 ⟨hy, ?_⟩, hx⟩)
      rcases lt_abs.1 hx with hx' | hx'
      · rcases h₁ with h | h | h <;> linarith
      · rcases h₂ with h | h | h <;> linarith
  · refine .inr (.inr ⟨hy20, abs_le.2 ⟨?_, ?_⟩⟩)
    · rcases h₂ with h | h | h <;> linarith
    · rcases h₁ with h | h | h <;> linarith

/-- A point of the right curve. -/
theorem exists_right_eq {q : ℝ × ℝ} (h : q.2 + q.1 = absS (q.2 - q.1) + 2) :
    right (0, q.2 - q.1 - 1) = q := by
  simp only [right, bend, zero_mul, add_zero, sub_zero, sub_add_cancel]
  ext <;> simp <;> linarith

/-- A point of the left curve. -/
theorem exists_left_eq {q : ℝ × ℝ} (h : -q.2 + q.1 = absS (-q.2 - q.1) + 2) :
    left (0, q.2 + q.1 + 1) = q := by
  have := exists_right_eq (q := (q.1, -q.2)) h
  simp only [left]
  rw [show -(q.2 + q.1 + 1) = -q.2 - q.1 - 1 by ring, this]
  simp

/-- A frontier point of the tripod lies on one of the three curves. -/
theorem frontier_region_subset : frontier region ⊆
    bottom '' {p | p.1 = 0} ∪ right '' {p | p.1 = 0} ∪ left '' {p | p.1 = 0} := by
  intro q hq
  have hmem : q ∈ region := isClosed_region.frontier_subset hq
  by_cases h1 : -1 = q.1
  · obtain ⟨t, ht⟩ := exists_bottom_eq q.2
    exact .inl (.inl ⟨(0, t), rfl, ht.trans (Prod.ext h1 rfl)⟩)
  by_cases h2 : q.2 + q.1 = absS (q.2 - q.1) + 2
  · exact .inl (.inr ⟨_, rfl, exists_right_eq h2⟩)
  by_cases h3 : -q.2 + q.1 = absS (-q.2 - q.1) + 2
  · exact .inr ⟨_, rfl, exists_left_eq h3⟩
  refine absurd ?_ hq.2
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
      (lt_of_le_of_ne hmem.1 h1),
    (isOpen_lt (continuous_snd.add continuous_fst)
      ((contDiff_absS.continuous.comp (continuous_snd.sub continuous_fst)).add
        continuous_const)).mem_nhds (lt_of_le_of_ne hmem.2.1 h2),
    (isOpen_lt (continuous_snd.neg.add continuous_fst)
      ((contDiff_absS.continuous.comp (continuous_snd.neg.sub continuous_fst)).add
        continuous_const)).mem_nhds (lt_of_le_of_ne hmem.2.2 h3)] with r ha hb hc
  exact ⟨(show (-1 : ℝ) < r.1 from ha).le,
    (show r.2 + r.1 < absS (r.2 - r.1) + 2 from hb).le,
    (show -r.2 + r.1 < absS (-r.2 - r.1) + 2 from hc).le⟩

end BordismPresentation.Signature.Tripod
