/-
A family of planar flows with a handle slide: its trajectories and flow lines.
-/
import Canon.Lemmas.ComplementaryLemmas.ZPath.HandleSlide.Plane
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The flow of a handle slide

A family of planar fields with two saddles, `(0, 0)` and `(1, 0)`. We compute the descending and the
ascending manifolds of both, and we show that a flow line between them runs only over `b = 0`.
-/

open Set Filter Bundle Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.ZPath.HandleSlide

/-- The trivial plane bundle over the line. -/
abbrev Tot : Type := TotalSpace (Fin 2 → ℝ) (Bundle.Trivial ℝ (Fin 2 → ℝ))

/-- A function with two saddles in each fibre, `(0, 0)` and `(1, 0)`. -/
def f (z : Tot) : ℝ := z.2 0 ^ 3 / 3 - z.2 0 ^ 2 / 2 + (1 - 2 * z.2 0) * z.2 1 ^ 2 / 2

/-- A field along the fibres. Its trajectory from `(0, 0)` runs to `(1, 0)` only over `b = 0`. -/
def ξ (z : Tot) : Fin 2 → ℝ :=
  ![z.2 0 ^ 2 - z.2 0, (1 - 2 * z.2 0) * z.2 1 - z.proj * (z.2 0 - z.2 0 ^ 2)]

/-- The critical locus `(x, y) = (c, 0)`, for `c = 0, 1`. -/
def locus (c : ℝ) : Set Tot := {z | z.2 = ![c, 0]}

theorem hasFDerivAt_fiberRep (b : ℝ) (w : Fin 2 → ℝ) :
    HasFDerivAt (fiberRep f b) (lin (w 0 ^ 2 - w 0 - w 1 ^ 2) ((1 - 2 * w 0) * w 1)) w := by
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) w
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) w
  have h : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 0 ^ 3 * (1 / 3) - w 0 ^ 2 * (1 / 2) +
      (1 - 2 * w 0) * (w 1 ^ 2 * (1 / 2))) _ w :=
    (((h0.pow 3).mul_const (1 / 3)).sub ((h0.pow 2).mul_const (1 / 2))).add
      (((h0.const_mul 2).const_sub 1).mul ((h1.pow 2).mul_const (1 / 2)))
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦ ?_)
  · ext v
    simp [lin]
    ring
  · change v 0 ^ 3 / 3 - v 0 ^ 2 / 2 + (1 - 2 * v 0) * v 1 ^ 2 / 2 = _
    ring

theorem mem_fiberwiseCriticalSet_iff (z : Tot) :
    z ∈ fiberwiseCriticalSet f ↔ z.2 ∈ ({![0, 0], ![1, 0]} : Set (Fin 2 → ℝ)) := by
  obtain ⟨b, w⟩ := z
  change fderiv ℝ (fiberRep f b) w = 0 ↔ w ∈ ({![0, 0], ![1, 0]} : Set (Fin 2 → ℝ))
  rw [(hasFDerivAt_fiberRep b w).fderiv, lin_eq_zero_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨h0, h1⟩
    rcases mul_eq_zero.1 h1 with h1 | h1
    · nlinarith [sq_nonneg (w 1)]
    · rw [h1] at h0
      have : w 0 * (w 0 - 1) = 0 := by linear_combination h0
      rcases mul_eq_zero.1 this with h | h
      · exact .inl (funext (Fin.forall_fin_two.2 ⟨h, h1⟩))
      · exact .inr (funext (Fin.forall_fin_two.2 ⟨sub_eq_zero.1 h, h1⟩))
  · rintro (rfl | rfl) <;> simp

theorem secondDerivInChart_fiberRep (b : ℝ) (w u v : Fin 2 → ℝ) :
    secondDerivInChart 𝓘(ℝ, Fin 2 → ℝ) (fiberRep f b) w u v = (2 * w 0 - 1) * u 0 * v 0 -
      2 * w 1 * (u 0 * v 1 + u 1 * v 0) + (1 - 2 * w 0) * u 1 * v 1 := by
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) w
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) w
  have hP : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 0 ^ 2 - w 0 - w 1 ^ 2) _ w :=
    ((h0.pow 2).sub h0).sub (h1.pow 2)
  have hQ : HasFDerivAt (fun w : Fin 2 → ℝ ↦ (1 - 2 * w 0) * w 1) _ w :=
    ((h0.const_mul 2).const_sub 1).mul h1
  rw [secondDerivInChart_apply (hasFDerivAt_fiberRep b) hP hQ]
  simp
  ring

theorem morseIndex_fiberRep (b : ℝ) {w : Fin 2 → ℝ}
    (hw : w ∈ ({![0, 0], ![1, 0]} : Set (Fin 2 → ℝ))) :
    morseIndex 𝓘(ℝ, Fin 2 → ℝ) (fiberRep f b) w = 1 := by
  rcases hw with rfl | rfl
  · refine morseIndex_eq_one (u := ![1, 0]) (v := ![0, 1]) ?_ (by simp) ?_ <;>
      simp [secondDerivInChart_fiberRep]
  · refine morseIndex_eq_one (u := ![0, 1]) (v := ![1, 0]) ?_ (by simp) ?_ <;>
      norm_num [secondDerivInChart_fiberRep]

/-- A flow line between critical points runs over `0` from `(0, 0)` to `(1, 0)`, and on it the
second coordinate is zero. -/
theorem isFlowLine_iff {σ : PathSegment Tot} (hσ : σ.IsFlowLine ξ) (hlt : σ.lo < σ.hi)
    (h0 : (σ.toFun σ.lo).2 ∈ ({![0, 0], ![1, 0]} : Set (Fin 2 → ℝ)))
    (h1 : (σ.toFun σ.hi).2 ∈ ({![0, 0], ![1, 0]} : Set (Fin 2 → ℝ))) :
    IsLink ξ ![0, 0] ![1, 0] σ ∧ ∀ T ∈ Icc σ.lo σ.hi, σ.toFun T = ⟨0, ![(σ.toFun T).2 0, 0]⟩ := by
  have hσ' := hσ
  obtain ⟨⟨⟨hle, hc, hinj⟩, b, hb⟩, -, hd⟩ := hσ
  have hc2 : ContinuousOn (fun T ↦ (σ.toFun T).2) (Icc σ.lo σ.hi) :=
    continuous_snd.comp_continuousOn hc
  have hc' (i : Fin 2) : ContinuousOn (fun T ↦ (σ.toFun T).2 i) (Icc σ.lo σ.hi) :=
    (continuous_apply i).comp_continuousOn hc2
  have hcoord {w : Fin 2 → ℝ} (hw : w ∈ ({![0, 0], ![1, 0]} : Set (Fin 2 → ℝ))) :
      (w 0 = 0 ∨ w 0 = 1) ∧ w 1 = 0 := by
    rcases hw with rfl | rfl <;> simp
  have hD (T : ℝ) (hT : T ∈ Ioo σ.lo σ.hi) : ∃ C : ℝ, 0 < C ∧
      HasDerivAt (fun T ↦ (σ.toFun T).2 0) (C * ((σ.toFun T).2 0 - (σ.toFun T).2 0 ^ 2)) T ∧
      HasDerivAt (fun T ↦ (σ.toFun T).2 1) (C * ((2 * (σ.toFun T).2 0 - 1) * (σ.toFun T).2 1 +
        b * ((σ.toFun T).2 0 - (σ.toFun T).2 0 ^ 2))) T := by
    obtain ⟨C, hC, hD⟩ := hd T hT
    have hD := hasDerivAt_pi.1 hD
    refine ⟨C, hC, (hD 0).congr_deriv ?_, (hD 1).congr_deriv ?_⟩
    · simp [ξ]
      ring
    · simp [ξ, hb T (Ioo_subset_Icc_self hT)]
      ring
  obtain ⟨e0, e1, rfl, hy⟩ := path_core hlt (hc' 0) (hc' 1) hD
    (fun s hs t ht h h' ↦ hinj hs ht (ext ((hb s hs).trans (hb t ht).symm)
      (funext (Fin.forall_fin_two.2 ⟨h, h'⟩)))) (hcoord h0).1 (hcoord h0).2 (hcoord h1).1
    (hcoord h1).2
  have key {T : ℝ} (hT : T ∈ Icc σ.lo σ.hi) : σ.toFun T = ⟨0, ![(σ.toFun T).2 0, 0]⟩ :=
    ext (hb T hT) (funext (Fin.forall_fin_two.2 ⟨rfl, hy T hT⟩))
  refine ⟨⟨hσ', hlt, ?_, ?_⟩, fun T hT ↦ key hT⟩
  · rw [key (left_mem_Icc.2 hle), e0]
  · rw [key (right_mem_Icc.2 hle), e1]

/-- The flow line over `0` from `(0, 0)` to `(1, 0)`. -/
def link : PathSegment Tot := ⟨0, 1, fun t ↦ ⟨0, ![t, 0]⟩⟩

theorem isLink_link : IsLink ξ ![0, 0] ![1, 0] link := by
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ ↦ ![t, 0]) ![1, 0] t :=
    hasDerivAt_pi.2 (Fin.forall_fin_two.2 ⟨hasDerivAt_id t, hasDerivAt_const t 0⟩)
  have hc : ContDiff ℝ ∞ fun t : ℝ ↦ (![t, 0] : Fin 2 → ℝ) :=
    contDiff_pi.2 (Fin.forall_fin_two.2 ⟨contDiff_id, contDiff_const⟩)
  refine ⟨⟨⟨⟨zero_le_one, ?_, fun s _ t _ h ↦ ?_⟩, 0, fun _ _ ↦ rfl⟩,
    PathSegment.isRegular_of_hasDerivAt hc (fun t _ ↦ hd t) fun _ t _ h ↦ ?_, fun t ht ↦ ?_⟩,
    zero_lt_one, rfl, rfl⟩
  · exact (continuous_mk.comp (continuous_const.prodMk hc.continuous)).continuousOn
  · exact congrFun (congrArg (fun z : Tot ↦ z.2) h) 0
  · simpa using congrFun h 0
  · have ht : 0 < t - t ^ 2 := by
      have h0 : 0 < t := ht.1
      have h1 : t < 1 := ht.2
      nlinarith
    refine ⟨1 / (t - t ^ 2), by positivity, (hd t).congr_deriv (funext
      (Fin.forall_fin_two.2 ⟨?_, ?_⟩))⟩
    · change 1 = -(1 / (t - t ^ 2) * (t ^ 2 - t))
      rw [← mul_neg, neg_sub, one_div_mul_cancel ht.ne']
    · simp [ξ, link]

theorem isSlide : IsSlide f ξ {![0, 0], ![1, 0]} (fun _ ↦ 1) ![0, 0] ![1, 0] where
  countable := (toFinite _).countable
  mem_iff := mem_fiberwiseCriticalSet_iff
  left_mem := mem_insert _ _
  right_mem := mem_insert_of_mem _ rfl
  ne := fun h ↦ zero_ne_one (congrFun h 0)
  ind_le := fun _ _ _ _ _ ↦ le_rfl
  isLink := fun _ hσ hlt h0 h1 _ ↦ (isFlowLine_iff hσ hlt h0 h1).1
  reparam := fun σ τ hσ hτ ↦ by
    have hσ' := (isFlowLine_iff hσ.1 hσ.2.1 (by rw [hσ.2.2.1]; simp) (by rw [hσ.2.2.2]; simp)).2
    have hτ' := (isFlowLine_iff hτ.1 hτ.2.1 (by rw [hτ.2.2.1]; simp) (by rw [hτ.2.2.2]; simp)).2
    have hc : Continuous fun z : Tot ↦ z.2 0 := (continuous_apply 0).comp continuous_snd
    exact reparam_of_injOn (S := {z : Tot | z = ⟨0, ![z.2 0, 0]⟩}) (x := fun z ↦ z.2 0)
      (fun z hz w hw h ↦ by rw [show z = _ from hz, show w = _ from hw]; simp only [h])
      hσ.2.1 hτ.2.1 hσ' hτ' hσ.1.1.1.2.2 hτ.1.1.1.2.2 (hc.comp_continuousOn hσ.1.1.1.2.1)
      (hc.comp_continuousOn hτ.1.1.1.2.1) (hτ.2.2.1.trans hσ.2.2.1.symm)
      (hτ.2.2.2.trans hσ.2.2.2.symm)
  exists_isLink := ⟨link, isLink_link⟩
  le := by norm_num [f]

theorem logistic {x : ℝ → ℝ} (h : ∀ t, HasDerivAt x (x t - x t ^ 2) t) (t : ℝ) :
    0 < 1 - x 0 + x 0 * Real.exp t ∧ x t * (1 - x 0 + x 0 * Real.exp t) = x 0 * Real.exp t := by
  have hc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (h t).continuousAt
  let w : ℝ → ℝ := fun t ↦ Real.exp (∫ s in 0..t, x s)
  have hw (t : ℝ) : HasDerivAt w (w t * x t) t :=
    ((hc.integral_hasStrictDerivAt 0 t).hasDerivAt).exp
  have hw0 : w 0 = 1 := by simp [w]
  have hv (t : ℝ) : x t * w t = x 0 * Real.exp t := by
    have hd (t : ℝ) : HasDerivAt (fun t ↦ x t * w t * Real.exp (-t)) 0 t :=
      (((h t).mul (hw t)).mul (hasDerivAt_neg t).exp).congr_deriv (by
        simp only [Pi.mul_apply]
        ring)
    have := is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt) (fun t ↦ (hd t).deriv) t 0
    simp only [hw0, neg_zero, Real.exp_zero, mul_one] at this
    rw [← this, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have he : w t = 1 - x 0 + x 0 * Real.exp t := by
    have hd (t : ℝ) : HasDerivAt (fun t ↦ w t - x 0 * Real.exp t) 0 t :=
      ((hw t).sub ((Real.hasDerivAt_exp t).const_mul (x 0))).congr_deriv (by
        rw [mul_comm, hv, sub_self])
    have := is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt) (fun t ↦ (hd t).deriv) t 0
    simp only [hw0, Real.exp_zero, mul_one] at this
    linarith
  rw [← he]
  exact ⟨Real.exp_pos _, hv t⟩

theorem logistic_mem {x : ℝ → ℝ} (h : ∀ t, HasDerivAt x (x t - x t ^ 2) t) : x 0 ∈ Icc 0 1 := by
  constructor <;> by_contra! hlt
  · have := (logistic h (Real.log ((1 - x 0) / -x 0))).1
    rw [Real.exp_log (div_pos (by linarith) (by linarith))] at this
    have h0 : x 0 ≠ 0 := hlt.ne
    have e : 1 - x 0 + x 0 * ((1 - x 0) / -x 0) = 0 := by field_simp; ring
    linarith
  · have := (logistic h (Real.log ((x 0 - 1) / x 0))).1
    rw [Real.exp_log (div_pos (by linarith) (by linarith))] at this
    have h0 : x 0 ≠ 0 := by linarith
    have e : 1 - x 0 + x 0 * ((x 0 - 1) / x 0) = 0 := by field_simp; ring
    linarith

theorem trajectory_iff {b : ℝ} {γ : ℝ → Fin 2 → ℝ} :
    IsVerticalTrajectory (E := Bundle.Trivial ℝ (Fin 2 → ℝ)) ξ b γ ↔
      ∀ t, HasDerivAt (γ · 0) (γ t 0 - γ t 0 ^ 2) t ∧
        HasDerivAt (γ · 1) ((2 * γ t 0 - 1) * γ t 1 + b * (γ t 0 - γ t 0 ^ 2)) t := by
  have h0 (t : ℝ) : (-ξ (⟨b, γ t⟩ : Tot)) 0 = γ t 0 - γ t 0 ^ 2 := by simp [ξ]
  have h1 (t : ℝ) : (-ξ (⟨b, γ t⟩ : Tot)) 1 =
      (2 * γ t 0 - 1) * γ t 1 + b * (γ t 0 - γ t 0 ^ 2) := by
    simp [ξ]; ring
  exact ⟨fun h t ↦ (Fin.forall_fin_two.1 (hasDerivAt_pi.1 (h t))).imp (·.congr_deriv (h0 t))
    (·.congr_deriv (h1 t)), fun h t ↦ hasDerivAt_pi.2 (Fin.forall_fin_two.2
    ⟨(h t).1.congr_deriv (h0 t).symm, (h t).2.congr_deriv (h1 t).symm⟩)⟩

theorem exists_tendsto_iff {l : Filter ℝ} {b c : ℝ} {γ : ℝ → Fin 2 → ℝ} :
    (∃ y ∈ locus c, Tendsto (fun t ↦ fiberPoint b (γ t)) l (𝓝 y)) ↔
      Tendsto (γ · 0) l (𝓝 c) ∧ Tendsto (γ · 1) l (𝓝 0) := by
  constructor
  · rintro ⟨y, hy, h⟩
    have h := (continuous_snd.tendsto y).comp h
    rw [show y.2 = ![c, 0] from hy] at h
    exact Fin.forall_fin_two.1 (tendsto_pi_nhds.1 h)
  · intro h
    exact ⟨⟨b, ![c, 0]⟩, rfl, (continuous_mk.tendsto (b, ![c, 0])).comp
      (tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.2 (Fin.forall_fin_two.2 h)))⟩

theorem mem_descendingManifold_iff {b c : ℝ} {w : Fin 2 → ℝ} :
    (⟨b, w⟩ : Tot) ∈ descendingManifold ξ (locus c) ↔
      ∃ γ : ℝ → Fin 2 → ℝ, (∀ t, HasDerivAt (γ · 0) (γ t 0 - γ t 0 ^ 2) t ∧
        HasDerivAt (γ · 1) ((2 * γ t 0 - 1) * γ t 1 + b * (γ t 0 - γ t 0 ^ 2)) t) ∧ γ 0 = w ∧
        Tendsto (γ · 0) atBot (𝓝 c) ∧ Tendsto (γ · 1) atBot (𝓝 0) :=
  exists_congr fun _ ↦ and_congr trajectory_iff (and_congr Iff.rfl exists_tendsto_iff)

theorem mem_ascendingManifold_iff {b c : ℝ} {w : Fin 2 → ℝ} :
    (⟨b, w⟩ : Tot) ∈ ascendingManifold ξ (locus c) ↔
      ∃ γ : ℝ → Fin 2 → ℝ, (∀ t, HasDerivAt (γ · 0) (γ t 0 - γ t 0 ^ 2) t ∧
        HasDerivAt (γ · 1) ((2 * γ t 0 - 1) * γ t 1 + b * (γ t 0 - γ t 0 ^ 2)) t) ∧ γ 0 = w ∧
        Tendsto (γ · 0) atTop (𝓝 c) ∧ Tendsto (γ · 1) atTop (𝓝 0) :=
  exists_congr fun _ ↦ and_congr trajectory_iff (and_congr Iff.rfl exists_tendsto_iff)

theorem logistic_mem' {x : ℝ → ℝ} (h : ∀ t, HasDerivAt x (x t - x t ^ 2) t) (t : ℝ) :
    x t ∈ Icc 0 1 := by
  have := logistic_mem (x := fun s ↦ x (s + t)) fun s ↦ (h (s + t)).comp_add_const s t
  simpa using this

theorem monotone_of_logistic {x : ℝ → ℝ} (h : ∀ t, HasDerivAt x (x t - x t ^ 2) t) : Monotone x :=
  monotone_of_hasDerivAt_nonneg h fun t ↦ by
    change 0 ≤ x t - x t ^ 2
    nlinarith [(logistic_mem' h t).1, (logistic_mem' h t).2]

theorem symm_trajectory {b : ℝ} {γ : ℝ → Fin 2 → ℝ}
    (h : ∀ t, HasDerivAt (γ · 0) (γ t 0 - γ t 0 ^ 2) t ∧
      HasDerivAt (γ · 1) ((2 * γ t 0 - 1) * γ t 1 + b * (γ t 0 - γ t 0 ^ 2)) t) (t : ℝ) :
    HasDerivAt (fun t ↦ 1 - γ (-t) 0) ((1 - γ (-t) 0) - (1 - γ (-t) 0) ^ 2) t ∧
      HasDerivAt (fun t ↦ γ (-t) 1) ((2 * (1 - γ (-t) 0) - 1) * γ (-t) 1 +
        -b * ((1 - γ (-t) 0) - (1 - γ (-t) 0) ^ 2)) t := by
  obtain ⟨h0, h1⟩ := h (-t)
  refine ⟨((h0.comp t (hasDerivAt_neg t)).const_sub 1).congr_deriv (by ring),
    (h1.comp t (hasDerivAt_neg t)).congr_deriv (by ring)⟩

/-- The symmetry that exchanges the two saddles and reverses the field. -/
theorem mem_ascendingManifold_symm {b c : ℝ} {w : Fin 2 → ℝ} :
    (⟨b, w⟩ : Tot) ∈ ascendingManifold ξ (locus c) ↔
      (⟨-b, ![1 - w 0, w 1]⟩ : Tot) ∈ descendingManifold ξ (locus (1 - c)) := by
  rw [mem_ascendingManifold_iff, mem_descendingManifold_iff]
  constructor
  · rintro ⟨γ, h, rfl, h0, h1⟩
    exact ⟨fun t ↦ ![1 - γ (-t) 0, γ (-t) 1], symm_trajectory h, by simp,
      (h0.comp tendsto_neg_atBot_atTop).const_sub 1, h1.comp tendsto_neg_atBot_atTop⟩
  · rintro ⟨γ, h, hw, h0, h1⟩
    have h := symm_trajectory h
    rw [neg_neg] at h
    refine ⟨fun t ↦ ![1 - γ (-t) 0, γ (-t) 1], h, funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩), ?_,
      h1.comp tendsto_neg_atTop_atBot⟩
    · simp [hw]
    · simp [hw]
    · simpa using (h0.comp tendsto_neg_atTop_atBot).const_sub 1

theorem mem_descendingManifold_zero {b : ℝ} {w : Fin 2 → ℝ} :
    (⟨b, w⟩ : Tot) ∈ descendingManifold ξ (locus 0) ↔
      w 0 ∈ Ico 0 1 ∧ 6 * (1 - w 0) * w 1 = b * w 0 * (3 - 2 * w 0) := by
  rw [mem_descendingManifold_iff]
  constructor
  · rintro ⟨γ, h, rfl, h0, h1⟩
    have hM (t : ℝ) : HasDerivAt (fun t ↦ (6 * (1 - γ t 0) * γ t 1 -
        b * (3 * γ t 0 - 2 * γ t 0 ^ 2)) * (1 - γ t 0) * Real.exp t) 0 t := by
      obtain ⟨hx, hy⟩ := h t
      refine ((((((hx.const_sub 1).const_mul 6).mul hy).sub (((hx.const_mul 3).sub
        ((hx.pow 2).const_mul 2)).const_mul b)).mul (hx.const_sub 1)).mul
        (Real.hasDerivAt_exp t)).congr_deriv ?_
      simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
      push_cast
      ring
    have hlt : γ 0 0 < 1 := (logistic_mem fun t ↦ (h t).1).2.lt_of_ne fun h1 ↦ by
      refine zero_ne_one (tendsto_nhds_unique h0 ((tendsto_const_nhds (x := (1 : ℝ))).congr
        fun t ↦ ?_))
      have := (logistic (fun t ↦ (h t).1) t).2
      rw [h1, sub_self, zero_add, one_mul] at this
      exact (mul_right_cancel₀ (Real.exp_pos t).ne' (this.trans (one_mul _).symm)).symm
    have hM0 : (6 * (1 - γ 0 0) * γ 0 1 - b * (3 * γ 0 0 - 2 * γ 0 0 ^ 2)) * (1 - γ 0 0) = 0 := by
      have hl := (((((h0.const_sub 1).const_mul 6).mul h1).sub (((h0.const_mul 3).sub
        ((h0.pow 2).const_mul 2)).const_mul b)).mul (h0.const_sub 1)).mul Real.tendsto_exp_atBot
      rw [mul_zero] at hl
      refine tendsto_nhds_unique (tendsto_const_nhds.congr fun t ↦ ?_) hl
      have := is_const_of_deriv_eq_zero (fun t ↦ (hM t).differentiableAt) (fun t ↦ (hM t).deriv) 0 t
      simpa using this
    refine ⟨⟨(logistic_mem fun t ↦ (h t).1).1, hlt⟩, ?_⟩
    have := (mul_eq_zero.1 hM0).resolve_right (by linarith)
    linear_combination this
  · rintro ⟨⟨h0, h1⟩, hy⟩
    have hW (t : ℝ) : 0 < 1 - w 0 + w 0 * Real.exp t :=
      add_pos_of_pos_of_nonneg (sub_pos.2 h1) (mul_nonneg h0 (Real.exp_pos t).le)
    let x : ℝ → ℝ := fun t ↦ w 0 * Real.exp t / (1 - w 0 + w 0 * Real.exp t)
    have hx (t : ℝ) : HasDerivAt x (x t - x t ^ 2) t := by
      have he := (Real.hasDerivAt_exp t).const_mul (w 0)
      refine (he.div (he.const_add (1 - w 0)) (hW t).ne').congr_deriv ?_
      have := (hW t).ne'
      simp only [x]
      field_simp
    have hx1 (t : ℝ) : 1 - x t ≠ 0 := by
      have : 1 - x t = (1 - w 0) / (1 - w 0 + w 0 * Real.exp t) := by
        have := (hW t).ne'
        simp only [x]
        field_simp
        ring
      rw [this]
      exact (div_pos (sub_pos.2 h1) (hW t)).ne'
    have hl : Tendsto x atBot (𝓝 0) := by
      have he := Real.tendsto_exp_atBot.const_mul (w 0)
      have := he.div (he.const_add (1 - w 0)) (by simpa using (sub_pos.2 h1).ne')
      rw [mul_zero, zero_div] at this
      exact this
    refine ⟨fun t ↦ ![x t, b * (3 * x t - 2 * x t ^ 2) / (6 * (1 - x t))], fun t ↦ ⟨hx t, ?_⟩,
      funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩), hl, ?_⟩
    · refine (((((hx t).const_mul 3).sub (((hx t).pow 2).const_mul 2)).const_mul b).div
        (((hx t).const_sub 1).const_mul 6) (mul_ne_zero (by norm_num) (hx1 t))).congr_deriv ?_
      have := hx1 t
      simp
      field_simp
      ring
    · simp [x]
    · have e : x 0 = w 0 := by simp [x]
      change b * (3 * x 0 - 2 * x 0 ^ 2) / (6 * (1 - x 0)) = w 1
      rw [div_eq_iff (mul_ne_zero (by norm_num) (hx1 0)), e]
      linear_combination -hy
    · have := (((hl.const_mul 3).sub ((hl.pow 2).const_mul 2)).const_mul b).div
        ((hl.const_sub 1).const_mul 6) (by norm_num)
      rw [show b * (3 * 0 - 2 * 0 ^ 2) / (6 * (1 - 0)) = 0 by ring] at this
      exact this

theorem mem_ascendingManifold_zero {b : ℝ} {w : Fin 2 → ℝ} :
    (⟨b, w⟩ : Tot) ∈ ascendingManifold ξ (locus 0) ↔ w 0 = 0 := by
  rw [mem_ascendingManifold_iff]
  constructor
  · rintro ⟨γ, h, rfl, h0, -⟩
    have hx (t : ℝ) : HasDerivAt (γ · 0) (γ t 0 - γ t 0 ^ 2) t := (h t).1
    exact le_antisymm (ge_of_tendsto h0 ((eventually_ge_atTop 0).mono fun t ht ↦
      monotone_of_logistic hx ht)) (logistic_mem hx).1
  · intro h
    refine ⟨fun t ↦ ![0, w 1 * Real.exp (-t)], fun t ↦ ⟨?_, ?_⟩,
      funext (Fin.forall_fin_two.2 ⟨by simp [h], by simp⟩), tendsto_const_nhds, ?_⟩
    · simpa using hasDerivAt_const t (0 : ℝ)
    · refine ((hasDerivAt_neg t).exp.const_mul (w 1)).congr_deriv ?_
      simp
    · simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (w 1)

theorem mem_descendingManifold_one {b : ℝ} {w : Fin 2 → ℝ} :
    (⟨b, w⟩ : Tot) ∈ descendingManifold ξ (locus 1) ↔ w 0 = 1 := by
  have := mem_ascendingManifold_symm (b := -b) (c := 0) (w := ![1 - w 0, w 1])
  rw [mem_ascendingManifold_zero, neg_neg, sub_zero] at this
  have e : ![1 - ![1 - w 0, w 1] 0, ![1 - w 0, w 1] 1] = w :=
    funext (Fin.forall_fin_two.2 ⟨by simp, by simp⟩)
  rw [e] at this
  rw [← this]
  change 1 - w 0 = 0 ↔ w 0 = 1
  constructor <;> intro h <;> linarith

theorem mem_ascendingManifold_one {b : ℝ} {w : Fin 2 → ℝ} :
    (⟨b, w⟩ : Tot) ∈ ascendingManifold ξ (locus 1) ↔
      w 0 ∈ Ioc 0 1 ∧ 6 * w 0 * w 1 = -(b * (1 - w 0) * (1 + 2 * w 0)) := by
  rw [mem_ascendingManifold_symm, sub_self, mem_descendingManifold_zero]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  refine and_congr ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
    fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩ ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    linear_combination h

theorem isCriticalLocus_iff_locus {p : Set Tot} :
    IsCriticalLocus f p ↔ p = locus 0 ∨ p = locus 1 := by
  rw [isCriticalLocus_iff isSlide.countable isSlide.mem_iff]
  simp [locus]

theorem isIIPoint_iff {t : ℝ} {w : Fin 2 → ℝ} {p q : Set Tot} {i : ℕ} :
    IsIIPoint f ξ α t w p q i ↔
      t = 0 ∧ w 0 ∈ Ioo 0 1 ∧ w 1 = 0 ∧ p = locus 0 ∧ q = locus 1 ∧ i = 1 := by
  have hind {c : ℝ} (hc : c = 0 ∨ c = 1) (x : Tot) (hx : x ∈ locus c) :
      morseIndex 𝓘(ℝ, Fin 2 → ℝ) (fiberRep f x.proj) (trivializationCoord x) = 1 := by
    refine morseIndex_fiberRep _ ?_
    rw [show trivializationCoord x = ![c, 0] from hx]
    rcases hc with rfl | rfl <;> simp
  constructor
  · rintro ⟨-, hp, hq, hi, -, ⟨hD, hA⟩, hn⟩
    change (⟨t, w⟩ : Tot) ∈ _ at hD
    change (⟨t, w⟩ : Tot) ∈ _ at hA
    change (⟨t, w⟩ : Tot) ∉ _ at hn
    rw [mem_fiberwiseCriticalSet_iff] at hn
    rw [isCriticalLocus_iff_locus] at hp hq
    have hi1 : i = 1 := by
      rcases hp with rfl | rfl
      exacts [(hi ⟨0, ![0, 0]⟩ rfl).symm.trans (hind (.inl rfl) _ rfl),
        (hi ⟨0, ![1, 0]⟩ rfl).symm.trans (hind (.inr rfl) _ rfl)]
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · rw [mem_descendingManifold_zero] at hD
      rw [mem_ascendingManifold_zero] at hA
      refine absurd (.inl (funext (Fin.forall_fin_two.2 ⟨hA, ?_⟩))) hn
      have := hD.2
      rw [hA] at this
      simpa using this
    · rw [mem_descendingManifold_zero] at hD
      rw [mem_ascendingManifold_one] at hA
      obtain ⟨⟨-, h1⟩, hD⟩ := hD
      obtain ⟨⟨h0, -⟩, hA⟩ := hA
      have ht : t = 0 := by linear_combination (-w 0) * hD + (1 - w 0) * hA
      refine ⟨ht, ⟨h0, h1⟩, ?_, rfl, rfl, hi1⟩
      rw [ht] at hA
      simpa [h0.ne'] using hA
    · rw [mem_descendingManifold_one] at hD
      rw [mem_ascendingManifold_zero] at hA
      exact absurd (hA.symm.trans hD) zero_ne_one
    · rw [mem_descendingManifold_one] at hD
      rw [mem_ascendingManifold_one] at hA
      refine absurd (.inr (funext (Fin.forall_fin_two.2 ⟨hD, ?_⟩))) hn
      have := hA.2
      rw [hD] at this
      simpa using this
  · rintro ⟨rfl, ⟨h0, h1⟩, hy, rfl, rfl, rfl⟩
    refine ⟨by norm_num [α], isCriticalLocus_iff_locus.2 (.inl rfl),
      isCriticalLocus_iff_locus.2 (.inr rfl), hind (.inl rfl), hind (.inr rfl),
      ⟨mem_descendingManifold_zero.2 ⟨⟨h0.le, h1⟩, by simp [hy, α]⟩,
        mem_ascendingManifold_one.2 ⟨⟨h0, h1.le⟩, by simp [hy, α]⟩⟩, fun h ↦ ?_⟩
    rcases (mem_fiberwiseCriticalSet_iff _).1 h with h | h
    · exact h0.ne' (congrFun h 0)
    · exact h1.ne (congrFun h 0)

end ComplementaryLemmas.ZPath.HandleSlide
