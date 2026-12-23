/-
Isotopies that exchange the flat arcs of a closed curve inside a band chart.
-/
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopyExtension
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandSquare
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Exchanging flat arcs in a band chart

Let two embedded loops agree outside two windows of the parameter, and let each of them run in a
window, in the coordinates of a band chart, up one straight side of the band, through the flat
square, and down the other side.  The arcs in the square may cross those of the other loop, but
an arc pushed slightly off the plane of the square, one window to each side, can be moved to
any other such arc without meeting the rest of the loop.  So the two loops are joined by an
ambient isotopy that fixes every closed set missing a thin box around the band.

## Main results

* `Kirby.exists_lift_of_bottomArc`: a flat arc is moved to any other one, lifted off the plane.
* `Kirby.exists_ambientIsotopy_of_flat_arcs`: loops with the same sides are isotopic.
-/

noncomputable section

open Set Filter Function Canon
open scoped Topology ContDiff

namespace Kirby

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- An embedded loop of period one in space. -/
structure IsEmbeddedLoop (γ : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  smooth : ContDiff ℝ ∞ γ
  periodic : Periodic γ 1
  deriv_ne_zero : ∀ t, deriv γ t ≠ 0
  eq_imp : ∀ s t, γ s = γ t → ∃ k : ℤ, t = s + k

/-- An embedded loop as a link of one component. -/
def IsEmbeddedLoop.toLink {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsEmbeddedLoop γ) :
    Canon.Link where
  numComponents := 1
  curve _ := γ
  smooth _ := h.smooth
  periodic _ := h.periodic
  deriv_ne_zero _ := h.deriv_ne_zero
  eq_imp i j s t e := ⟨Subsingleton.elim (α := Fin 1) i j, h.eq_imp s t e⟩

/-- The vector `e₂` of the height. -/
private abbrev zAxis : E3 := EuclideanSpace.single 2 1

/-- A function on a period continued periodically from a window that starts at `a`. -/
def windowExtension {X : Type*} (a : ℝ) (D : ℝ → X) (t : ℝ) : X :=
  D (a + Int.fract (t - a))

/-- The continuation from a window is periodic. -/
theorem periodic_windowExtension {X : Type*} (a : ℝ) (D : ℝ → X) :
    Periodic (windowExtension a D) 1 := fun t => by
  simp only [windowExtension, show t + 1 - a = t - a + 1 by ring, Int.fract_add_one]

/-- On the period that starts at `a` the continuation is the function itself. -/
theorem windowExtension_of_mem {X : Type*} (a : ℝ) (D : ℝ → X) {t : ℝ} (ht : t ∈ Ico a (a + 1)) :
    windowExtension a D t = D t := by
  rw [windowExtension, Int.fract_eq_self.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  ring_nf

/-- A family supported inside a period continues to a smooth periodic family. -/
theorem contDiff_windowExtension {a b : ℝ} (hb : b < a + 1) {D : ℝ → ℝ → E3}
    (hD : ContDiff ℝ ∞ (uncurry D)) {a' : ℝ} (ha : a < a') (h0 : ∀ u t, t ∉ Icc a' b → D u t = 0) :
    ContDiff ℝ ∞ (uncurry fun u => windowExtension a (D u)) := by
  refine contDiff_iff_contDiffAt.2 fun ⟨u, t⟩ => ?_
  set n := ⌊t - a⌋
  have hfr : a + Int.fract (t - a) = t - n := by
    rw [Int.fract]; ring
  rcases (Int.fract_nonneg (t - a)).eq_or_lt with h | h
  · -- near the start of a period everything vanishes
    refine contDiffAt_const (c := (0 : E3)).congr_of_eventuallyEq ?_
    set δ := min (min (a' - a) (a + 1 - b)) 1
    have hδ : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) one_pos
    have hδ1 : δ ≤ 1 := min_le_right _ _
    have hδa : δ ≤ a' - a := (min_le_left _ _).trans (min_le_left _ _)
    have hδb : δ ≤ a + 1 - b := (min_le_left _ _).trans (min_le_right _ _)
    have hn : t - a = n := by rw [Int.fract] at h; linarith
    filter_upwards [(continuous_snd.tendsto (u, t)).eventually
      (Ioo_mem_nhds (show t - δ < t by linarith) (show t < t + δ by linarith))] with q hq
    refine h0 _ _ fun hm => ?_
    have h1 := Int.fract_lt_one (q.2 - a)
    rcases le_or_gt t q.2 with h' | h'
    · rw [Int.fract, show ⌊q.2 - a⌋ = n from Int.floor_eq_iff.2
        ⟨by linarith, by linarith [hq.2]⟩] at hm
      linarith [hm.1, hq.2]
    · rw [Int.fract, show ⌊q.2 - a⌋ = n - 1 from Int.floor_eq_iff.2
        ⟨by push_cast; linarith [hq.1], by push_cast; linarith⟩] at hm
      push_cast at hm
      linarith [hm.2, hq.1]
  · refine ((hD.comp (contDiff_fst.prodMk (contDiff_snd.sub
      (contDiff_const (c := (n : ℝ)))))).contDiffAt).congr_of_eventuallyEq ?_
    have h1 := Int.fract_lt_one (t - a)
    rw [Int.fract] at h h1
    filter_upwards [(continuous_snd.tendsto (u, t)).eventually
      (Ioo_mem_nhds (show (n : ℝ) + a < t by linarith) (show t < n + a + 1 by linarith))] with q hq
    simp only [uncurry, windowExtension, comp_apply]
    rw [Int.fract, show ⌊q.2 - a⌋ = n from Int.floor_eq_iff.2
      ⟨by linarith [hq.1], by linarith [hq.2]⟩]
    ring_nf

/-- The thin box around the square of a band. -/
def thinBandBox (η : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | |q 0| ≤ 2 ∧ |q 1| ≤ 2 + η ∧ |q 2| ≤ η}

/-- The thin box is compact. -/
theorem isCompact_thinBandBox (η : ℝ) : IsCompact (thinBandBox η) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have hc : ∀ k : Fin 3, Continuous fun q : E3 => |q k| := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.abs
    exact ((isClosed_le (hc 0) continuous_const).inter
      ((isClosed_le (hc 1) continuous_const).inter (isClosed_le (hc 2) continuous_const)))
  · refine (Metric.isBounded_closedBall (x := (0 : E3)) (r := 4 + 2 * |η|)).subset fun q hq => ?_
    obtain ⟨h0, h1, h2⟩ := hq
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_three,
      Real.sqrt_le_left (by positivity)]
    have hη := le_abs_self η
    simp only [Real.norm_eq_abs]
    nlinarith [abs_nonneg (q 0), abs_nonneg (q 1), abs_nonneg (q 2), abs_nonneg η]

/-- The path `α` runs in the plane `z = 0` up the side `x = -1` on `[a, t₁]`, inside the square
on `[t₁, t₂]` and down the side `x = 1` on `[t₂, b]`, within distance `η` of the square. -/
structure IsBottomArc (η : ℝ) (α : ℝ → EuclideanSpace ℝ (Fin 3)) (a t₁ t₂ b : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ α
  lt_left : a < t₁
  lt_mid : t₁ < t₂
  lt_right : t₂ < b
  lt_period : b < a + 1
  flat : ∀ t ∈ Icc a b, α t 2 = 0
  left_x : ∀ t ∈ Icc a t₁, α t 0 = -1
  left_deriv : ∀ t ∈ Icc a t₁, 0 < deriv α t 1
  left_y : α t₁ 1 = -2
  left_bound : -(2 + η) ≤ α a 1
  right_x : ∀ t ∈ Icc t₂ b, α t 0 = 1
  right_deriv : ∀ t ∈ Icc t₂ b, deriv α t 1 < 0
  right_y : α t₂ 1 = -2
  right_bound : -(2 + η) ≤ α b 1
  mid : ∀ t ∈ Icc t₁ t₂, |α t 0| ≤ 2 ∧ |α t 1| ≤ 2

/-- A coordinate of the velocity is the slope of the coordinate. -/
theorem hasDerivAt_coordinate {α : ℝ → EuclideanSpace ℝ (Fin 3)} (hα : Differentiable ℝ α)
    (k : Fin 3) (t : ℝ) : HasDerivAt (fun s => α s k) (deriv α t k) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t (hα t).hasDerivAt

namespace IsBottomArc

variable {η : ℝ} {α β : ℝ → EuclideanSpace ℝ (Fin 3)} {a t₁ t₂ b : ℝ}

/-- The height rises along the left side. -/
theorem strictMonoOn_left (h : IsBottomArc η α a t₁ t₂ b) :
    StrictMonoOn (fun t => α t 1) (Icc a t₁) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ fun t ht => ?_
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp_continuousOn
      h.smooth.continuous.continuousOn
  · rw [(hasDerivAt_coordinate (h.smooth.differentiable (by simp)) 1 t).deriv]
    exact h.left_deriv t (interior_subset ht)

/-- The height falls along the right side. -/
theorem strictAntiOn_right (h : IsBottomArc η α a t₁ t₂ b) :
    StrictAntiOn (fun t => α t 1) (Icc t₂ b) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ?_ fun t ht => ?_
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp_continuousOn
      h.smooth.continuous.continuousOn
  · rw [(hasDerivAt_coordinate (h.smooth.differentiable (by simp)) 1 t).deriv]
    exact h.right_deriv t (interior_subset ht)

/-- The arc stays within the bounds of the thin box. -/
theorem bounds (h : IsBottomArc η α a t₁ t₂ b) (hη : 0 ≤ η) {t : ℝ} (ht : t ∈ Icc a b) :
    |α t 0| ≤ 2 ∧ |α t 1| ≤ 2 + η := by
  rcases le_total t t₁ with h1 | h1
  · have hm : t ∈ Icc a t₁ := ⟨ht.1, h1⟩
    refine ⟨by rw [h.left_x t hm]; norm_num, abs_le.2 ⟨?_, ?_⟩⟩
    · exact h.left_bound.trans
        (h.strictMonoOn_left.monotoneOn (left_mem_Icc.2 h.lt_left.le) hm hm.1)
    · have := h.strictMonoOn_left.monotoneOn hm (right_mem_Icc.2 h.lt_left.le) hm.2
      simp only [h.left_y] at this
      linarith
  rcases le_total t t₂ with h2 | h2
  · exact ⟨(h.mid t ⟨h1, h2⟩).1, (h.mid t ⟨h1, h2⟩).2.trans (by linarith)⟩
  · have hm : t ∈ Icc t₂ b := ⟨h2, ht.2⟩
    refine ⟨by rw [h.right_x t hm]; norm_num, abs_le.2 ⟨?_, ?_⟩⟩
    · exact h.right_bound.trans
        (h.strictAntiOn_right.antitoneOn hm (right_mem_Icc.2 h.lt_right.le) hm.2)
    · have := h.strictAntiOn_right.antitoneOn (left_mem_Icc.2 h.lt_right.le) hm hm.1
      simp only [h.right_y] at this
      linarith

/-- On the sides below the square the height is below `-2`. -/
theorem lt_neg_two (h : IsBottomArc η α a t₁ t₂ b) {t : ℝ}
    (ht : t ∈ Ico a t₁ ∨ t ∈ Ioc t₂ b) : α t 1 < -2 := by
  rcases ht with ht | ht
  · simpa [h.left_y] using h.strictMonoOn_left (Ico_subset_Icc_self ht)
      (right_mem_Icc.2 h.lt_left.le) ht.2
  · simpa [h.right_y] using h.strictAntiOn_right (left_mem_Icc.2 h.lt_right.le)
      (Ioc_subset_Icc_self ht) ht.1

end IsBottomArc

/-- A height that is negative on the middle part of the window, strictly monotone with nonzero
slope up to a point `τ` on the right side, and zero near both ends of the window. -/
theorem exists_dip {η a t₁ t₂ b : ℝ} (hη : 0 < η) (h1 : a < t₁) (h3 : t₂ < b) :
    ∃ (h : ℝ → ℝ) (a' τ b' : ℝ), a < a' ∧ a' < t₁ ∧ t₂ < τ ∧ τ < b' ∧ b' < b ∧
      ContDiff ℝ ∞ h ∧ (∀ t, -η ≤ h t ∧ h t ≤ 0) ∧ (∀ t, t ∉ Ioo a' b' → h t = 0) ∧
      (∀ t ∈ Ioc a' τ, h t < 0 ∧ deriv h t < 0) ∧ InjOn h (Ioc a' τ) := by
  obtain ⟨a', ha, ha'⟩ := exists_between h1
  obtain ⟨τ, hτ, hτ'⟩ := exists_between h3
  obtain ⟨b', hb, hb'⟩ := exists_between hτ'
  set c : ℝ → ℝ := fun t => expNegInvGlue (t - a')
  set d : ℝ → ℝ := fun t => Real.smoothTransition ((b' - t) / (b' - τ))
  have hc : ContDiff ℝ ∞ c := expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)
  have hd : ContDiff ℝ ∞ d :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hc1 : ∀ t, c t ≤ 1 := fun t => by
    simp only [c, expNegInvGlue]
    split_ifs with h
    · exact zero_le_one
    · exact Real.exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 (le_of_lt (not_le.1 h))))
  refine ⟨fun t => -η * (c t * d t), a', τ, b', ha, ha', hτ, hb, hb',
    contDiff_const.mul (hc.mul hd), fun t => ?_, fun t ht => ?_, ?_⟩
  · have e0 : 0 ≤ c t * d t := mul_nonneg (expNegInvGlue.nonneg _) (Real.smoothTransition.nonneg _)
    have e1 : c t * d t ≤ 1 :=
      mul_le_one₀ (hc1 t) (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
    constructor <;> nlinarith
  · rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht
    rcases ht with h | h
    · simp [c, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 h)]
    · simp [d, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (by linarith : (0 : ℝ) ≤ b' - τ))]
  · have hd1 : ∀ t ≤ τ, d t = 1 := fun t ht =>
      Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
    -- up to `τ` it is a multiple of `exp (-1 / (t - a'))`
    have heq : ∀ t ∈ Ioc a' τ, -η * (c t * d t) = -η * Real.exp (-(t - a')⁻¹) := fun t ht => by
      rw [hd1 t ht.2, mul_one]
      simp only [c, expNegInvGlue, if_neg (not_le.2 (sub_pos.2 ht.1))]
    have hderiv : ∀ t ∈ Ioc a' τ, 0 < deriv c t := fun t ht => by
      have hp : 0 < t - a' := sub_pos.2 ht.1
      have hev : c =ᶠ[𝓝 t] fun s => Real.exp (-(s - a')⁻¹) := by
        filter_upwards [eventually_gt_nhds ht.1] with s hs
        simp only [c, expNegInvGlue, if_neg (not_le.2 (sub_pos.2 hs))]
      have hd' : HasDerivAt (fun s => Real.exp (-(s - a')⁻¹))
          (Real.exp (-(t - a')⁻¹) * (1 / (t - a') ^ 2)) t := by
        convert ((((hasDerivAt_id' t).sub_const a').fun_inv hp.ne').fun_neg).exp using 1
        rw [neg_div, neg_neg]
      rw [hev.deriv_eq, hd'.deriv]
      positivity
    refine ⟨fun t ht => ⟨?_, ?_⟩, fun s hs t ht e => ?_⟩
    · show -η * (c t * d t) < 0
      rw [heq t ht]
      nlinarith [Real.exp_pos (-(t - a')⁻¹)]
    · have hcd := hderiv t ht
      have hd' : deriv d t = 0 := by
        rcases ht.2.eq_or_lt with rfl | hlt
        · exact IsLocalMax.deriv_eq_zero (Eventually.of_forall fun s => by
            rw [hd1 t le_rfl]; exact Real.smoothTransition.le_one _)
        · rw [EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ))
            ((eventually_lt_nhds hlt).mono fun s hs => hd1 s hs.le)]
          simp
      have hh : HasDerivAt (fun s => -η * (c s * d s))
          (-η * (deriv c t * d t + c t * deriv d t)) t :=
        ((hc.differentiable (by simp) t).hasDerivAt.mul
          (hd.differentiable (by simp) t).hasDerivAt).const_mul _
      rw [hh.deriv, hd', hd1 t ht.2]
      nlinarith
    · simp only at e
      rw [heq s hs, heq t ht] at e
      have := Real.exp_injective (mul_left_cancel₀ (neg_ne_zero.2 hη.ne') e)
      simpa using this

/-- **Lifting a flat arc.** A flat bottom arc of an embedded loop, the rest of which stays on or
above the plane inside the thin box, moves to any other bottom arc with the same sides, pushed
below the plane, by an isotopy that fixes every closed set off the box. -/
theorem exists_lift_of_bottomArc {ψ : E3 → E3} (hψ : IsBandChart ψ) {η : ℝ} {α β : ℝ → E3}
    {a t₁ t₂ b : ℝ} (hα : IsBottomArc η α a t₁ t₂ b) (hβ : IsBottomArc η β a t₁ t₂ b)
    (hsame : ∀ t, t ∉ Ioo t₁ t₂ → β t = α t) {h : ℝ → ℝ} {a' τ b' : ℝ}
    (ha' : a < a') (hτ : t₂ < τ) (hτb : τ ≤ b') (hb' : b' < b) (hat : a' < t₁)
    (hh : ContDiff ℝ ∞ h) (hhb : ∀ t, -η ≤ h t ∧ h t ≤ 0) (hh0 : ∀ t, t ∉ Ioo a' b' → h t = 0)
    (hhd : ∀ t ∈ Ioc a' τ, h t < 0 ∧ deriv h t < 0) (hhi : InjOn h (Ioc a' τ))
    {γ : ℝ → E3} (hγ : IsEmbeddedLoop γ) (hwin : ∀ t ∈ Icc a b, γ t = ψ (α t))
    (hrest : ∀ t ∈ Ioo b (a + 1), ∀ q ∈ thinBandBox η, ψ q = γ t → 0 ≤ q 2)
    {F : Set E3} (hF : IsClosed F) (hFbox : Disjoint F (ψ '' thinBandBox η)) :
    ∃ γ' : ℝ → E3, IsEmbeddedLoop γ' ∧
      (∀ t ∈ Icc a b, γ' t = ψ (β t + h t • zAxis)) ∧ (∀ t ∈ Ioo b (a + 1), γ' t = γ t) ∧
      ∃ Φ : AmbientIsotopy, (∀ t, Φ.toFun 1 (γ t) = γ' t) ∧ ∀ x ∈ F, Φ.toFun 1 x = x := by
  have hη : 0 ≤ η := by linarith [(hhb a).1, (hhb a).2]
  have hab : a < b := hα.lt_left.trans (hα.lt_mid.trans hα.lt_right)
  -- the moving arc
  set σ : ℝ → ℝ → E3 := fun u t => (1 - u) • α t + u • β t
  set P : ℝ → ℝ → E3 := fun u t => σ u t + (u * h t) • zAxis
  have hσs : ContDiff ℝ ∞ (uncurry σ) :=
    ((contDiff_const.sub contDiff_fst).smul (hα.smooth.comp contDiff_snd)).add
      (contDiff_fst.smul (hβ.smooth.comp contDiff_snd))
  have hPs : ContDiff ℝ ∞ (uncurry P) :=
    hσs.add ((contDiff_fst.mul (hh.comp contDiff_snd)).smul contDiff_const)
  have hσα : ∀ u t, t ∉ Ioo t₁ t₂ → σ u t = α t := fun u t ht => by
    simp only [σ, hsame t ht]; module
  have hmidIoo : ∀ {t}, t ∈ Ioo t₁ t₂ → t ∈ Ioo a' b' := fun ht =>
    ⟨hat.trans ht.1, ht.2.trans (hτ.trans_le hτb)⟩
  have hstat : ∀ u t, t ∉ Ioo a' b' → P u t = α t := fun u t ht => by
    simp only [P, hσα u t (fun h' => ht (hmidIoo h')), hh0 t ht, mul_zero, zero_smul, add_zero]
  set D : ℝ → ℝ → E3 := fun u t => ψ (P u t) - ψ (α t)
  have hDs : ContDiff ℝ ∞ (uncurry D) :=
    (hψ.smooth.comp hPs).sub ((hψ.smooth.comp hα.smooth).comp contDiff_snd)
  have hD0 : ∀ u t, t ∉ Icc a' b' → D u t = 0 := fun u t ht => by
    simp only [D, hstat u t fun h' => ht (Ioo_subset_Icc_self h'), sub_self]
  set H : ℝ → ℝ → E3 := fun u t => γ t + windowExtension a (D u) t
  have hHs : ContDiff ℝ ∞ (uncurry H) :=
    (hγ.smooth.comp contDiff_snd).add
      (contDiff_windowExtension (show b' < a + 1 by linarith [hα.lt_period]) hDs ha' hD0)
  have hHp : ∀ u, Periodic (H u) 1 := fun u t => by
    simp only [H, hγ.periodic t, periodic_windowExtension a (D u) t]
  have hHin : ∀ u, ∀ t ∈ Icc a b, H u t = ψ (P u t) := fun u t ht => by
    simp only [H, windowExtension_of_mem a (D u) ⟨ht.1, ht.2.trans_lt hα.lt_period⟩, D,
      hwin t ht, add_sub_cancel]
  have hHout : ∀ u, ∀ t ∈ Ico a (a + 1), t ∉ Ioo a' b' → H u t = γ t := fun u t ht ht' => by
    simp only [H, windowExtension_of_mem a (D u) ht, D, hstat u t ht', sub_self, add_zero]
  -- the coordinates of the moving arc
  have hPk : ∀ u t, P u t 0 = σ u t 0 ∧ P u t 1 = σ u t 1 ∧ P u t 2 = σ u t 2 + u * h t :=
    fun u t => by simp [P, zAxis]
  have hσ2 : ∀ u, ∀ t ∈ Icc a b, σ u t 2 = 0 := fun u t ht => by
    simp [σ, hα.flat t ht, hβ.flat t ht]
  have hσb : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc a b,
      |σ u t 0| ≤ 2 ∧ |σ u t 1| ≤ 2 + η := fun u hu t ht => by
    obtain ⟨a0, a1⟩ := hα.bounds hη ht
    obtain ⟨b0, b1⟩ := hβ.bounds hη ht
    simp only [σ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, abs_le] at *
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [hu.1, hu.2]
  have hbox : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc a b, P u t ∈ thinBandBox η := fun u hu t ht => by
    obtain ⟨e0, e1, e2⟩ := hPk u t
    refine ⟨by rw [e0]; exact (hσb u hu t ht).1, by rw [e1]; exact (hσb u hu t ht).2, ?_⟩
    rw [e2, hσ2 u t ht, zero_add, abs_le]
    constructor <;> nlinarith [hu.1, hu.2, (hhb t).1, (hhb t).2]
  -- two parameters of the moving arc at the same point
  have hsep : ∀ u ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, h s < 0 → P u s = P u t →
      t = s := by
    intro u hu s hs t ht hneg e
    have hz : h t = h s := by
      have e' := congrArg (fun q : E3 => q 2) e
      simp only [(hPk u s).2.2, (hPk u t).2.2, hσ2 u s hs, hσ2 u t ht, zero_add] at e'
      exact (mul_left_cancel₀ hu.1.ne' e').symm
    have hy : σ u s 1 = σ u t 1 := by
      have e' := congrArg (fun q : E3 => q 1) e
      simpa only [(hPk u s).2.1, (hPk u t).2.1] using e'
    have hx : σ u s 0 = σ u t 0 := by
      have e' := congrArg (fun q : E3 => q 0) e
      simpa only [(hPk u s).1, (hPk u t).1] using e'
    have hin : ∀ {r}, h r < 0 → r ∈ Ioo a' b' := fun {r} hr => by
      by_contra hr'
      linarith [hh0 r hr']
    -- a parameter beyond `τ` has no other one at its point
    have key : ∀ p q, p ∈ Icc a b → q ∈ Icc a b → τ < p → σ u p 1 = σ u q 1 →
        σ u p 0 = σ u q 0 → q = p := by
      intro p q hp hq hpτ hy hx
      have hpI : p ∈ Icc t₂ b := ⟨(hτ.trans hpτ).le, hp.2⟩
      rw [hσα u p fun h' => by linarith [h'.2]] at hy hx
      rcases le_total q t₁ with h1 | h1
      · rw [hσα u q fun h' => h'.1.not_ge h1, hα.right_x p hpI, hα.left_x q ⟨hq.1, h1⟩] at hx
        norm_num at hx
      rcases le_total q t₂ with h2 | h2
      · exfalso
        have hlt := hα.lt_neg_two (.inr ⟨hτ.trans hpτ, hp.2⟩)
        have m1 := (abs_le.1 (hα.mid q ⟨h1, h2⟩).2).1
        have m2 := (abs_le.1 (hβ.mid q ⟨h1, h2⟩).2).1
        rw [hy] at hlt
        simp only [σ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hlt
        nlinarith [hu.1, hu.2]
      · rw [hσα u q fun h' => h'.2.not_ge h2] at hy
        exact (hα.strictAntiOn_right.injOn hpI ⟨h2, hq.2⟩ hy).symm
    rcases le_or_gt s τ with h1 | h1
    · rcases le_or_gt t τ with h2 | h2
      · exact hhi ⟨(hin (hz ▸ hneg)).1, h2⟩ ⟨(hin hneg).1, h1⟩ hz
      · exact (key t s ht hs h2 hy.symm hx.symm).symm
    · exact key s t hs ht h1 hy hx
  have hloop : ∀ u ∈ Icc (0 : ℝ) 1, IsEmbeddedLoop (H u) := by
    intro u hu
    rcases hu.1.eq_or_lt with rfl | hu0
    · have hH0 : H 0 = γ := funext fun t => by simp [H, windowExtension, D, P, σ]
      rw [hH0]; exact hγ
    refine ⟨hHs.comp (contDiff_const.prodMk contDiff_id), hHp u, ?_, ?_⟩
    · -- regularity
      have hloc : ∀ t ∈ Ico a (a + 1), deriv (H u) t ≠ 0 := by
        intro t ht
        by_cases hw : t ∈ Icc a' b'
        · have hev : H u =ᶠ[𝓝 t] fun s => ψ (P u s) := by
            filter_upwards [Ioo_mem_nhds (ha'.trans_le hw.1) (hw.2.trans_lt hb')] with s hs
            exact hHin u s (Ioo_subset_Icc_self hs)
          have hPd : HasDerivAt (P u)
              ((1 - u) • deriv α t + u • deriv β t + (u * deriv h t) • zAxis) t :=
            (((hα.smooth.differentiable (by simp) t).hasDerivAt.const_smul (1 - u)).add
              ((hβ.smooth.differentiable (by simp) t).hasDerivAt.const_smul u)).add
              (((hh.differentiable (by simp) t).hasDerivAt.const_mul u).smul_const zAxis)
          rw [hev.deriv_eq, show deriv (fun s => ψ (P u s)) t = _ from
            ((hψ.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hPd).deriv]
          intro h0
          have h0' := hψ.deriv_injective _ (h0.trans (map_zero _).symm)
          have htab : t ∈ Icc a b := ⟨ht.1, hw.2.trans hb'.le⟩
          have hflat : ∀ {g : ℝ → E3}, ContDiff ℝ ∞ g → (∀ r ∈ Icc a b, g r 2 = 0) →
              deriv g t 2 = 0 := fun {g} hg hg0 => by
            rw [← (hasDerivAt_coordinate (hg.differentiable (by simp)) 2 t).deriv,
              EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ))]
            · simp
            · filter_upwards [Ioo_mem_nhds (ha'.trans_le hw.1) (hw.2.trans_lt hb')] with r hr
              exact hg0 r (Ioo_subset_Icc_self hr)
          rcases hw.1.eq_or_lt with rfl | hlt
          · -- at the foot of the lift the side is straight
            have e := congrArg (fun q : E3 => q 1) h0'
            have hb0 : deriv β a' = deriv α a' := EventuallyEq.deriv_eq <| by
              filter_upwards [eventually_lt_nhds hat] with r hr
              exact hsame r fun h' => h'.1.not_ge hr.le
            simp [hb0, zAxis] at e
            nlinarith [hα.left_deriv a' ⟨ha'.le, hat.le⟩]
          rcases le_or_gt t τ with h1 | h1
          · have e := congrArg (fun q : E3 => q 2) h0'
            simp [hflat hα.smooth hα.flat, hflat hβ.smooth hβ.flat, zAxis] at e
            rcases e with e | e
            · exact hu0.ne' e
            · exact (hhd t ⟨hlt, h1⟩).2.ne e
          · have e := congrArg (fun q : E3 => q 1) h0'
            have hb0 : deriv β t = deriv α t := EventuallyEq.deriv_eq <| by
              filter_upwards [eventually_gt_nhds (hτ.trans h1)] with r hr
              exact hsame r fun h' => h'.2.not_ge hr.le
            simp [hb0, zAxis] at e
            nlinarith [hα.right_deriv t ⟨(hτ.trans h1).le, htab.2⟩]
        · have hev : H u =ᶠ[𝓝 t] γ := by
            rcases eq_or_lt_of_le ht.1 with rfl | hlt
            · filter_upwards [Ioo_mem_nhds (show b - 1 < a by linarith [hα.lt_period]) ha']
              with s hs
              rcases le_or_gt a s with h' | h'
              · exact hHout u s ⟨h', by linarith [hs.2, hα.lt_period, hα.lt_mid, hα.lt_right]⟩
                  fun h'' => h''.1.not_gt hs.2
              · rw [← hHp u s, ← hγ.periodic s]
                exact hHout u _ ⟨by linarith [hs.1, hab], by linarith⟩
                  fun h'' => by linarith [h''.2, hs.1]
            · filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hw, Ioo_mem_nhds hlt ht.2]
                with s hs hs'
              exact hHout u s (Ioo_subset_Ico_self hs') fun h'' => hs (Ioo_subset_Icc_self h'')
          rw [hev.deriv_eq]
          exact hγ.deriv_ne_zero t
      intro t
      have hdp : deriv (H u) (t + ((-⌊t - a⌋ : ℤ) : ℝ)) = deriv (H u) t := by
        rw [← deriv_comp_add_const]
        exact congrArg (deriv · t) (funext fun s => by
          simpa using ((hHp u).int_mul (-⌊t - a⌋)) s)
      rw [← hdp]
      push_cast
      exact hloc _ ⟨by linarith [Int.floor_le (t - a)], by linarith [Int.lt_floor_add_one (t - a)]⟩
    · -- no double points
      have hmain : ∀ s ∈ Ico a (a + 1), ∀ t ∈ Ico a (a + 1), H u s = H u t → h s < 0 → t = s := by
        intro s hs t ht e hneg
        have hs' : s ∈ Ioo a' b' := by
          by_contra h'
          linarith [hh0 s h']
        have hsab : s ∈ Icc a b := ⟨ha'.le.trans hs'.1.le, hs'.2.le.trans hb'.le⟩
        rw [hHin u s hsab] at e
        by_cases htw : t ∈ Icc a b
        · rw [hHin u t htw] at e
          exact hsep u ⟨hu0, hu.2⟩ s hsab t htw hneg (hψ.injective e)
        · have hbt : b < t := not_le.1 fun h' => htw ⟨ht.1, h'⟩
          rw [hHout u t ht fun h' => by linarith [h'.2]] at e
          have h2 := hrest t ⟨hbt, ht.2⟩ _ (hbox u hu s hsab) e
          rw [(hPk u s).2.2, hσ2 u s hsab, zero_add] at h2
          nlinarith
      have hzero : ∀ t ∈ Ico a (a + 1), h t = 0 → H u t = γ t := by
        intro t ht h0
        by_cases htw : t ∈ Ioo a' b'
        · have ht' : t ∉ Ioo t₁ t₂ := fun h' => by
            linarith [(hhd t ⟨htw.1, (h'.2.trans hτ).le⟩).1]
          have htab : t ∈ Icc a b := ⟨ht.1, htw.2.le.trans hb'.le⟩
          rw [hHin u t htab, hwin t htab]
          simp only [P, hσα u t ht', h0, mul_zero, zero_smul, add_zero]
        · exact hHout u t ht htw
      intro s t e
      set s' := a + Int.fract (s - a)
      set t' := a + Int.fract (t - a)
      have hs' : s' ∈ Ico a (a + 1) :=
        ⟨by linarith [Int.fract_nonneg (s - a)], by linarith [Int.fract_lt_one (s - a)]⟩
      have ht' : t' ∈ Ico a (a + 1) :=
        ⟨by linarith [Int.fract_nonneg (t - a)], by linarith [Int.fract_lt_one (t - a)]⟩
      have es : s = s' + ⌊s - a⌋ := by simp only [s', Int.fract]; ring
      have et : t = t' + ⌊t - a⌋ := by simp only [t', Int.fract]; ring
      have e' : H u s' = H u t' := by
        have := e
        rw [es, et] at this
        have hp : ∀ (r : ℝ) (n : ℤ), H u (r + n) = H u r := fun r n => by
          simpa using ((hHp u).int_mul n) r
        rwa [hp, hp] at this
      suffices hst : ∃ k : ℤ, t' = s' + k by
        obtain ⟨k, hk⟩ := hst
        exact ⟨k + ⌊t - a⌋ - ⌊s - a⌋, by push_cast; linarith⟩
      rcases (hhb s').2.lt_or_eq with hn | hn
      · exact ⟨0, by simp [hmain s' hs' t' ht' e' hn]⟩
      rcases (hhb t').2.lt_or_eq with hn' | hn'
      · exact ⟨0, by simp [hmain t' ht' s' hs' e'.symm hn']⟩
      rw [hzero s' hs' hn, hzero t' ht' hn'] at e'
      exact hγ.eq_imp _ _ e'
  -- the isotopy
  have hU : IsOpen (ψ '' thinBandBox η)ᶜ :=
    ((isCompact_thinBandBox η).image hψ.smooth.continuous).isClosed.isOpen_compl
  obtain ⟨Φ, hΦ, hΦF⟩ := Canon.Link.exists_ambientIsotopy_of_family_fixing (n := 1)
    (H := fun _ => H) (fun _ => hHs) (a := 0) (b := 1)
    (fun u hu => by
      rw [uIcc_of_le zero_le_one] at hu
      exact ⟨(hloop u hu).toLink, Equiv.refl _, fun _ => rfl⟩)
    hF hU (disjoint_left.1 hFbox) (fun _ u hu t hmem v => by
      rw [uIcc_of_le zero_le_one] at hu
      show H v t = H u t
      set t' := a + Int.fract (t - a)
      have hext : ∀ w, windowExtension a (D w) t = D w t' := fun w => rfl
      by_cases hw : t' ∈ Ioo a' b'
      · exfalso
        refine hmem ⟨P u t', hbox u hu t' ⟨ha'.le.trans hw.1.le, hw.2.le.trans hb'.le⟩, ?_⟩
        have hper : γ t = γ t' := by
          have : t' = t - ⌊t - a⌋ * (1 : ℝ) := by simp only [t', Int.fract]; ring
          rw [this, hγ.periodic.sub_int_mul_eq]
        simp only [H, hext, D, hper,
          hwin t' ⟨ha'.le.trans hw.1.le, hw.2.le.trans hb'.le⟩, add_sub_cancel]
      · simp only [H, hext, D, hstat v t' hw, hstat u t' hw])
  have hH0 : H 0 = γ := funext fun t => by simp [H, windowExtension, D, P, σ]
  refine ⟨H 1, hloop 1 (right_mem_Icc.2 zero_le_one), fun t ht => ?_, fun t ht => ?_, Φ,
    fun t => by rw [← hΦ 0 t, hH0], hΦF⟩
  · rw [hHin 1 t ht]
    simp [P, σ]
  · exact hHout 1 t ⟨hab.le.trans ht.1.le, ht.2⟩ fun h' => by linarith [h'.2, ht.1]

/-- A periodic function is determined by its values on a period cut into pieces. -/
theorem eq_of_eqOn_period {X : Type*} {f g : ℝ → X} (hf : Periodic f 1) (hg : Periodic g 1)
    {a : ℝ} (h : ∀ t ∈ Ico a (a + 1), f t = g t) : f = g := funext fun t => by
  obtain ⟨y, hy, e⟩ := (show Periodic (fun s => (f s, g s)) 1 from fun s => by
    simp only [hf s, hg s]).exists_mem_Ico one_pos t a
  obtain ⟨ef, eg⟩ := Prod.mk.inj e
  rw [ef, eg]
  exact h y hy

/-- **Exchanging flat arcs.** Two embedded loops that agree outside two windows, and in each
window run up one side of the band, through the flat square and down the other side, in the
first window below the square and in the second one above it, are isotopic by an isotopy fixing
every closed set off the thin box. -/
theorem exists_ambientIsotopy_of_flat_arcs {ψ : E3 → E3} (hψ : IsBandChart ψ) {η : ℝ} (hη : 0 < η)
    {a t₁ t₂ b c s₁ s₂ d : ℝ} (hbc : b < c) (hda : d < a + 1) {αA βA αB βB : ℝ → E3}
    (hαA : IsBottomArc η αA a t₁ t₂ b) (hβA : IsBottomArc η βA a t₁ t₂ b)
    (hA : ∀ t, t ∉ Ioo t₁ t₂ → βA t = αA t)
    (hαB : IsBottomArc η αB c s₁ s₂ d) (hβB : IsBottomArc η βB c s₁ s₂ d)
    (hB : ∀ t, t ∉ Ioo s₁ s₂ → βB t = αB t)
    {γ δ : ℝ → E3} (hγ : IsEmbeddedLoop γ) (hδ : IsEmbeddedLoop δ)
    (hγA : ∀ t ∈ Icc a b, γ t = ψ (αA t)) (hγB : ∀ t ∈ Icc c d, γ t = ψ (-αB t))
    (hδA : ∀ t ∈ Icc a b, δ t = ψ (βA t)) (hδB : ∀ t ∈ Icc c d, δ t = ψ (-βB t))
    (hout : ∀ t ∈ Ioo b c ∪ Ioo d (a + 1), δ t = γ t ∧ γ t ∉ ψ '' thinBandBox η)
    {F : Set E3} (hF : IsClosed F) (hFbox : Disjoint F (ψ '' thinBandBox η)) :
    ∃ Φ : AmbientIsotopy, (∀ t, Φ.toFun 1 (γ t) = δ t) ∧ ∀ x ∈ F, Φ.toFun 1 x = x := by
  have hab : a < b := hαA.lt_left.trans (hαA.lt_mid.trans hαA.lt_right)
  have hcd : c < d := hαB.lt_left.trans (hαB.lt_mid.trans hαB.lt_right)
  obtain ⟨h, a', τ, b', e1, e2, e3, e4, e5, hh, hhb, hh0, hhd, hhi⟩ :=
    exists_dip hη hαA.lt_left hαA.lt_right
  obtain ⟨g, c', π', d', f1, f2, f3, f4, f5, hg, hgb, hg0, hgd, hgi⟩ :=
    exists_dip hη hαB.lt_left hαB.lt_right
  set ψ' : E3 → E3 := fun q => ψ (-q)
  have hneg : (fun q : E3 => -q) '' thinBandBox η = thinBandBox η := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      simpa [thinBandBox] using hp
    · exact fun hq => ⟨-q, by simpa [thinBandBox] using hq, neg_neg q⟩
  have hbox' : ψ' '' thinBandBox η = ψ '' thinBandBox η := by
    rw [show ψ' = ψ ∘ fun q : E3 => -q from rfl, image_comp, hneg]
  have hψ' : IsBandChart ψ' := by
    refine ⟨hψ.smooth.comp contDiff_neg, fun p q e => neg_injective (hψ.injective e), fun q => ?_⟩
    have hd : HasFDerivAt ψ' ((fderiv ℝ ψ (-q)).comp (-ContinuousLinearMap.id ℝ E3)) q :=
      (hψ.smooth.differentiable (by simp) _).hasFDerivAt.comp q ((hasFDerivAt_id q).neg)
    rw [hd.fderiv]
    exact (hψ.deriv_injective _).comp neg_injective
  -- the two lifts, starting from either loop
  have step : ∀ {γ : ℝ → E3} {αA αB : ℝ → E3}, IsEmbeddedLoop γ →
      IsBottomArc η αA a t₁ t₂ b → (∀ t, t ∉ Ioo t₁ t₂ → βA t = αA t) →
      IsBottomArc η αB c s₁ s₂ d → (∀ t, t ∉ Ioo s₁ s₂ → βB t = αB t) →
      (∀ t ∈ Icc a b, γ t = ψ (αA t)) → (∀ t ∈ Icc c d, γ t = ψ (-αB t)) →
      (∀ t ∈ Ioo b c ∪ Ioo d (a + 1), γ t ∉ ψ '' thinBandBox η) →
      ∃ ζ : ℝ → E3, Periodic ζ 1 ∧ (∀ t ∈ Icc a b, ζ t = ψ (βA t + h t • zAxis)) ∧
        (∀ t ∈ Icc c d, ζ t = ψ (-(βB t + g t • zAxis))) ∧
        (∀ t ∈ Ioo b c ∪ Ioo d (a + 1), ζ t = γ t) ∧
        ∃ Φ : AmbientIsotopy, (∀ t, Φ.toFun 1 (γ t) = ζ t) ∧ ∀ x ∈ F, Φ.toFun 1 x = x := by
    intro γ αA αB hγ hαA hA hαB hB hγA hγB hout
    obtain ⟨γ₁, l1, w1, r1, Φ₁, i1, fix1⟩ := exists_lift_of_bottomArc hψ hαA hβA hA e1 e3 e4.le e5
      e2 hh hhb hh0 hhd hhi hγ hγA (fun t ht q hq e => by
        rcases lt_or_ge t c with h1 | h1
        · exact absurd ⟨q, hq, e⟩ (hout t (.inl ⟨ht.1, h1⟩))
        rcases le_or_gt t d with h2 | h2
        · rw [hγB t ⟨h1, h2⟩] at e
          rw [hψ.injective e]
          simp [hαB.flat t ⟨h1, h2⟩]
        · exact absurd ⟨q, hq, e⟩ (hout t (.inr ⟨h2, ht.2⟩))) hF hFbox
    obtain ⟨γ₂, l2, w2, r2, Φ₂, i2, fix2⟩ := exists_lift_of_bottomArc hψ' hαB hβB hB f1 f3 f4.le f5
      f2 hg hgb hg0 hgd hgi l1 (fun t ht => by
        rw [r1 t ⟨hbc.trans_le ht.1, ht.2.trans_lt hda⟩]
        exact hγB t ht)
      (fun t ht q hq e => by
        rcases lt_or_ge t (a + 1) with h1 | h1
        · rw [r1 t ⟨hbc.trans (hcd.trans ht.1), h1⟩] at e
          exact absurd (hbox' ▸ ⟨q, hq, e⟩) (hout t (.inr ⟨ht.1, h1⟩))
        rw [← l1.periodic.sub_eq t] at e
        rcases le_or_gt (t - 1) b with h2 | h2
        · have hm : t - 1 ∈ Icc a b := ⟨by linarith, h2⟩
          rw [w1 _ hm] at e
          rw [neg_eq_iff_eq_neg.1 (hψ.injective e)]
          simp [hβA.flat _ hm, zAxis, (hhb (t - 1)).2]
        · rw [r1 (t - 1) ⟨h2, by linarith [ht.2, hda]⟩] at e
          exact absurd (hbox' ▸ ⟨q, hq, e⟩) (hout _ (.inl ⟨h2, by linarith [ht.2]⟩)))
      hF (hbox' ▸ hFbox)
    refine ⟨γ₂, l2.periodic, fun t ht => ?_, w2, fun t ht => ?_, Φ₁.trans Φ₂,
      fun t => ?_, fun x hx => ?_⟩
    · rw [← l2.periodic t, r2 (t + 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩, l1.periodic,
        w1 t ht]
    · rcases ht with ht | ht
      · rw [← l2.periodic t, r2 (t + 1) ⟨by linarith [ht.1, hab], by linarith [ht.2]⟩,
          l1.periodic, r1 t ⟨ht.1, by linarith [ht.2, hcd]⟩]
      · rw [r2 t ⟨ht.1, by linarith [ht.2, hbc, hab]⟩,
          r1 t ⟨by linarith [ht.1, hbc, hcd], ht.2⟩]
    · show Φ₂.toFun 1 (Φ₁.toFun 1 (γ t)) = γ₂ t
      rw [i1, i2]
    · show Φ₂.toFun 1 (Φ₁.toFun 1 x) = x
      rw [fix1 x hx, fix2 x hx]
  obtain ⟨ζ, pζ, A, B, O, Φ, iΦ, fixΦ⟩ :=
    step hγ hαA hA hαB hB hγA hγB fun t ht => (hout t ht).2
  obtain ⟨ζ', pζ', A', B', O', Φ', iΦ', fixΦ'⟩ :=
    step hδ hβA (fun _ _ => rfl) hβB (fun _ _ => rfl) hδA hδB
      fun t ht => by rw [(hout t ht).1]; exact (hout t ht).2
  have hζ : ζ = ζ' := eq_of_eqOn_period pζ pζ' (a := a) fun t ht => by
    rcases le_or_gt t b with h1 | h1
    · rw [A t ⟨ht.1, h1⟩, A' t ⟨ht.1, h1⟩]
    rcases lt_or_ge t c with h2 | h2
    · rw [O t (.inl ⟨h1, h2⟩), O' t (.inl ⟨h1, h2⟩), (hout t (.inl ⟨h1, h2⟩)).1]
    rcases le_or_gt t d with h3 | h3
    · rw [B t ⟨h2, h3⟩, B' t ⟨h2, h3⟩]
    · rw [O t (.inr ⟨h3, ht.2⟩), O' t (.inr ⟨h3, ht.2⟩), (hout t (.inr ⟨h3, ht.2⟩)).1]
  refine ⟨Φ.trans Φ'.symm, fun t => ?_, fun x hx => ?_⟩
  · show Φ'.invFun 1 (Φ.toFun 1 (γ t)) = δ t
    rw [iΦ, hζ, ← iΦ', Φ'.left_inv]
  · show Φ'.invFun 1 (Φ.toFun 1 x) = x
    conv_lhs => rw [fixΦ x hx, ← fixΦ' x hx]
    exact Φ'.left_inv 1 x

end Kirby
