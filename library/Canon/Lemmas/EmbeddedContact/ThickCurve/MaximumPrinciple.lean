/-
The maximum principle for thick holomorphic curves.
-/
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Lemmas.EmbeddedContact.ThickCurve.Bounds
import Canon.Lemmas.EmbeddedContact.ThickCurve.Monotone
import Canon.Lemmas.EmbeddedContact.ThickCurve.WedgePairing
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# The maximum principle for thick curves

A function that is strictly plurisubharmonic for an almost complex structure has no maximum on a
holomorphic curve. For thick curves this holds with a bound: near each point of the curve there is
another one where the function is larger by a fixed amount. For the proof we integrate the form of
the curve against the Levi form of a convex function of the given one.

## Main definitions

* `EmbeddedContact.IsPlurisubharmonicOn`: strictly plurisubharmonic functions with bounds.
* `EmbeddedContact.turnedDeriv`: the one-form whose exterior derivative is the Levi form.

## Main result

* `EmbeddedContact.exists_add_le_of_isThickCurve`: the maximum principle.
-/

open Complex MeasureTheory Metric Set
open scoped ContDiff

namespace EmbeddedContact

/-- The function `g` is strictly plurisubharmonic on `U` for the almost complex structure `J`, up to
the factor `l`. The constants `c` and `K` are bounds from below and above. -/
structure IsPlurisubharmonicOn (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (l : ℂ × ℂ → ℝ) (c K : ℝ)
    (U : Set (ℂ × ℂ)) (g : ℂ × ℂ → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ 2 g U
  contDiffOn_smul : ContDiffOn ℝ 1 (fun p => l p • J p) U
  nonneg (p : ℂ × ℂ) (hp : p ∈ U) : 0 ≤ l p
  norm_le (p : ℂ × ℂ) (hp : p ∈ U) : ‖l p • J p‖ ≤ K ∧ ‖fderiv ℝ (fun p => l p • J p) p‖ ≤ K
  norm_fderiv_le (p : ℂ × ℂ) (hp : p ∈ U) : ‖fderiv ℝ g p‖ ≤ K ∧ ‖fderiv ℝ (fderiv ℝ g) p‖ ≤ K
  mul_sq_le (p : ℂ × ℂ) (hp : p ∈ U) (x : ℂ × ℂ) : c * ‖x‖ ^ 2 ≤
    l p * (fderiv ℝ (fderiv ℝ g) p x x + fderiv ℝ (fderiv ℝ g) p (J p x) (J p x)) +
      fderiv ℝ g p (fderiv ℝ (fun p => l p • J p) p (J p x) x -
        fderiv ℝ (fun p => l p • J p) p x (J p x))

variable {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {l : ℂ × ℂ → ℝ} {c K ε : ℝ} {g : ℂ × ℂ → ℝ}
  {U Z : Set (ℂ × ℂ)} {τ : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {p : ℂ × ℂ}

/-- The second derivative of the square of the euclidean norm. -/
theorem fderiv_fderiv_euclid (p x y : ℂ × ℂ) :
    fderiv ℝ (fderiv ℝ fun x : ℂ × ℂ => euclid x x) p x y = 2 * euclid x y := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ fun x : ℂ × ℂ => euclid x x) p :=
    ((contDiff_euclid (n := 2)).fderiv_right (m := 1) le_rfl).differentiable one_ne_zero p
  have h2 : fderiv ℝ (fun q => fderiv ℝ (fun x : ℂ × ℂ => euclid x x) q y) p x =
      fderiv ℝ (fderiv ℝ fun x : ℂ × ℂ => euclid x x) p x y := by
    rw [fderiv_clm_apply h1 (differentiableAt_const y)]
    simp
  have h3 : (fun q => fderiv ℝ (fun x : ℂ × ℂ => euclid x x) q y) =
      ((2 : ℝ) • euclid.flip y).toContinuousLinearMap := funext fun q => fderiv_euclid q y
  rw [← h2, h3, ContinuousLinearMap.fderiv]
  rfl

/-- Subtract a small multiple of the square of the distance. -/
theorem IsPlurisubharmonicOn.sub_euclid (h : IsPlurisubharmonicOn J l c K (ball 0 1) g)
    (hJ : IsNearlyStandard J K (ball 0 1)) {a b : ℝ} (ha : 0 ≤ a) (ha' : 40 * a * (K + 1) ≤ c)
    (ha1 : 40 * a ≤ 1) :
    IsPlurisubharmonicOn J l (c / 2) (K + 1) (ball 0 1) fun p => g p + b - a * euclid p p := by
  have h1 : ∀ p ∈ ball (0 : ℂ × ℂ) 1, fderiv ℝ (fun p => g p + b - a * euclid p p) p =
      fderiv ℝ g p - a • fderiv ℝ (fun p => euclid p p) p := fun p hp =>
    (((((h.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hp)).differentiableAt
      two_ne_zero).hasFDerivAt.add_const b).sub
        (((contDiff_euclid (n := 1)).differentiable one_ne_zero p).hasFDerivAt.const_mul a))).fderiv
  have h2 : ∀ p ∈ ball (0 : ℂ × ℂ) 1, fderiv ℝ (fderiv ℝ fun p => g p + b - a * euclid p p) p =
      fderiv ℝ (fderiv ℝ g) p - a • fderiv ℝ (fderiv ℝ fun p => euclid p p) p := fun p hp => by
    have k1 : fderiv ℝ (fun p => g p + b - a * euclid p p) =ᶠ[nhds p] fun p =>
        fderiv ℝ g p - a • fderiv ℝ (fun p => euclid p p) p :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hp) h1
    have k2 := ((h.contDiffOn.fderiv_of_isOpen isOpen_ball (m := 1) le_rfl).contDiffAt
      (isOpen_ball.mem_nhds hp)).differentiableAt one_ne_zero
    have k3 := ((contDiff_euclid (n := 2)).fderiv_right (m := 1) le_rfl).differentiable
      one_ne_zero p
    rw [k1.fderiv_eq]
    exact (k2.hasFDerivAt.sub (k3.hasFDerivAt.const_smul a)).fderiv
  have h3 : ∀ p ∈ ball (0 : ℂ × ℂ) 1, ‖a • fderiv ℝ (fun p : ℂ × ℂ => euclid p p) p‖ ≤ 1 :=
    fun p hp => by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
      have k1 := abs_euclid_le p v
      have k2 := mul_le_mul_of_nonneg_right (mem_ball_zero_iff.1 hp).le (norm_nonneg v)
      rw [smul_apply, fderiv_euclid, smul_eq_mul, norm_mul, norm_mul, Real.norm_of_nonneg ha,
        Real.norm_two, Real.norm_eq_abs]
      nlinarith [norm_nonneg v]
  have h4 : ∀ p ∈ ball (0 : ℂ × ℂ) 1,
      ‖a • fderiv ℝ (fderiv ℝ fun p : ℂ × ℂ => euclid p p) p‖ ≤ 1 := fun p hp => by
    refine ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun v w => ?_
    have k1 := abs_euclid_le v w
    rw [smul_apply, smul_apply, fderiv_fderiv_euclid, smul_eq_mul, norm_mul, norm_mul,
      Real.norm_of_nonneg ha, Real.norm_two, Real.norm_eq_abs]
    nlinarith [mul_nonneg (norm_nonneg v) (norm_nonneg w)]
  refine ⟨(h.contDiffOn.add contDiffOn_const).sub (contDiff_const.mul contDiff_euclid).contDiffOn,
    h.contDiffOn_smul, h.nonneg, fun p hp => ?_, fun p hp => ?_, fun p hp x => ?_⟩
  · obtain ⟨k1, k2⟩ := h.norm_le p hp
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨k1, k2⟩ := h.norm_fderiv_le p hp
    rw [h1 p hp, h2 p hp]
    exact ⟨(norm_sub_le _ _).trans (add_le_add k1 (h3 p hp)),
      (norm_sub_le (fderiv ℝ (fderiv ℝ g) p) _).trans (add_le_add k2 (h4 p hp))⟩
  · have k1 := h.mul_sq_le p hp x
    obtain ⟨k2, k3⟩ := h.norm_le p hp
    set M := fun p => l p • J p
    have hx : ‖J p x‖ ≤ 9 / 8 * ‖x‖ := hJ.norm_apply_le hp x
    have hl := h.nonneg p hp
    have hK : 0 ≤ K := (norm_nonneg _).trans k2
    have k4 : l p * ‖x‖ ≤ K * (9 / 8 * ‖x‖) := by
      have := (M p).le_of_opNorm_le_of_le k2 hx
      rwa [smul_apply, hJ.apply_apply p hp, norm_smul, norm_neg, Real.norm_of_nonneg hl] at this
    have k5 : l p * ‖J p x‖ ≤ K * ‖x‖ := by
      have := (M p).le_of_opNorm_le k2 x
      rwa [smul_apply, norm_smul, Real.norm_of_nonneg hl] at this
    have k6 : ‖fderiv ℝ M p (J p x) x - fderiv ℝ M p x (J p x)‖ ≤ K * (9 / 4 * ‖x‖ ^ 2) := by
      have e1 := (fderiv ℝ M p).le_of_opNorm₂_le_of_le k3 hx (le_refl ‖x‖)
      have e2 := (fderiv ℝ M p).le_of_opNorm₂_le_of_le k3 (le_refl ‖x‖) hx
      exact (norm_sub_le _ _).trans (by linarith)
    have k7 : |euclid p (fderiv ℝ M p (J p x) x - fderiv ℝ M p x (J p x))| ≤
        2 * (K * (9 / 4 * ‖x‖ ^ 2)) := by
      refine (abs_euclid_le _ _).trans ?_
      have := mul_le_mul (mem_ball_zero_iff.1 hp).le k6 (norm_nonneg _) zero_le_one
      linarith
    have k8 : l p * (euclid x x + euclid (J p x) (J p x)) ≤ K * (9 / 2 * ‖x‖ ^ 2) := by
      have e1 := mul_le_mul_of_nonneg_left (add_le_add (euclid_le x) (euclid_le (J p x))) hl
      have e2 := mul_le_mul_of_nonneg_right k4 (norm_nonneg x)
      have e3 := mul_le_mul k5 hx (norm_nonneg _) (by positivity)
      linarith
    have k9 : 20 * (a * K) * ‖x‖ ^ 2 ≤ c / 2 * ‖x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have k10 := mul_le_mul_of_nonneg_left (le_of_abs_le k7) ha
    have k11 := mul_le_mul_of_nonneg_left k8 ha
    rw [h1 p hp, h2 p hp]
    simp only [sub_apply, smul_apply, fderiv_fderiv_euclid, fderiv_euclid, smul_eq_mul]
    have k12 : 0 ≤ a * K * ‖x‖ ^ 2 := by positivity
    linarith

/-- Plurisubharmonic functions with a larger constant. -/
theorem IsPlurisubharmonicOn.of_le (h : IsPlurisubharmonicOn J l c K U g) {K' : ℝ} (hK : K ≤ K') :
    IsPlurisubharmonicOn J l c K' U g where
  contDiffOn := h.contDiffOn
  contDiffOn_smul := h.contDiffOn_smul
  nonneg := h.nonneg
  norm_le p hp := ⟨(h.norm_le p hp).1.trans hK, (h.norm_le p hp).2.trans hK⟩
  norm_fderiv_le p hp := ⟨(h.norm_fderiv_le p hp).1.trans hK, (h.norm_fderiv_le p hp).2.trans hK⟩
  mul_sq_le := h.mul_sq_le

/-- Plurisubharmonic functions in other linear coordinates. -/
theorem IsPlurisubharmonicOn.comp_affine (h : IsPlurisubharmonicOn J l c K U g) (hU : IsOpen U)
    (hc : 0 ≤ c) {J' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {V : Set (ℂ × ℂ)} (hV : IsOpen V) {q : ℂ × ℂ}
    {T : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ} {B : ℝ} (hB : 1 ≤ B) (hT : ∀ x, ‖T x‖ ≤ B * ‖x‖)
    (hT' : ∀ x, ‖x‖ ≤ B * ‖T x‖) (hVU : ∀ p ∈ V, q + T p ∈ U)
    (hJ : ∀ p ∈ V, ∀ x, T (J' p x) = J (q + T p) (T x)) :
    IsPlurisubharmonicOn J' (fun p => l (q + T p)) (c / B ^ 2) (K * B ^ 3) V
      fun p => g (q + T p) := by
  have hB0 : 0 < B := one_pos.trans_le hB
  have hS (x) : ‖T.symm x‖ ≤ B * ‖x‖ := by simpa using hT' (T.symm x)
  let L : ℂ × ℂ →L[ℝ] ℂ × ℂ := T
  have hφ (p) : HasFDerivAt (fun p => q + T p) L p := L.hasFDerivAt.const_add q
  have hφ' : ContDiffOn ℝ 2 (fun p => q + T p) V := (contDiff_const.add T.contDiff).contDiffOn
  have e1 : ∀ p ∈ V, l (q + T p) • J' p =
      (T.symm : ℂ × ℂ →L[ℝ] ℂ × ℂ).comp ((l (q + T p) • J (q + T p)).comp L) :=
    fun p hp => ContinuousLinearMap.ext fun x => by
      change l (q + T p) • J' p x = T.symm (l (q + T p) • J (q + T p) (T x))
      rw [← hJ p hp, map_smul, T.symm_apply_apply]
  have e2 : ∀ p ∈ V, ∀ y x, fderiv ℝ (fun p => l (q + T p) • J' p) p y x =
      T.symm (fderiv ℝ (fun p => l p • J p) (q + T p) (T y) (T x)) := fun p hp y x => by
    have k1 : HasFDerivAt (fun p => l (q + T p) • J (q + T p)) _ p :=
      ((h.contDiffOn_smul.contDiffAt (hU.mem_nhds (hVU p hp))).differentiableAt
        one_ne_zero).hasFDerivAt.comp p (hφ p)
    rw [Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hV.mem_nhds hp) e1),
      ((hasFDerivAt_const _ p).clm_comp (k1.clm_comp (hasFDerivAt_const L p))).fderiv]
    simp [L]
  have e3 : ∀ p ∈ V, fderiv ℝ (fun p => g (q + T p)) p = (fderiv ℝ g (q + T p)).comp L :=
    fun p hp => (((h.contDiffOn.contDiffAt (hU.mem_nhds (hVU p hp))).differentiableAt
      two_ne_zero).hasFDerivAt.comp p (hφ p)).fderiv
  have e4 : ∀ p ∈ V, ∀ y x, fderiv ℝ (fderiv ℝ fun p => g (q + T p)) p y x =
      fderiv ℝ (fderiv ℝ g) (q + T p) (T y) (T x) := fun p hp y x => by
    have k1 : HasFDerivAt (fun p => fderiv ℝ g (q + T p)) _ p :=
      (((h.contDiffOn.fderiv_of_isOpen hU (m := 1) le_rfl).contDiffAt
        (hU.mem_nhds (hVU p hp))).differentiableAt one_ne_zero).hasFDerivAt.comp p (hφ p)
    rw [Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hV.mem_nhds hp) e3),
      (k1.clm_comp (hasFDerivAt_const L p)).fderiv]
    simp [L]
  refine ⟨h.contDiffOn.comp hφ' hVU, ?_, fun p hp => h.nonneg _ (hVU p hp), fun p hp => ?_,
    fun p hp => ?_, fun p hp x => ?_⟩
  · exact (contDiffOn_const.clm_comp ((h.contDiffOn_smul.comp (hφ'.of_le one_le_two) hVU).clm_comp
      contDiffOn_const)).congr e1
  · obtain ⟨k1, k2⟩ := h.norm_le _ (hVU p hp)
    have hK : 0 ≤ K := (norm_nonneg _).trans k1
    constructor
    · rw [e1 p hp]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
      refine (hS _).trans ((mul_le_mul_of_nonneg_left ((l (q + T p) •
        J (q + T p)).le_of_opNorm_le_of_le k1 (hT x)) hB0.le).trans ?_)
      calc _ = K * B ^ 2 * ‖x‖ := by ring
        _ ≤ _ := by gcongr; norm_num
    · refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun y x => ?_
      rw [e2 p hp]
      exact (hS _).trans ((mul_le_mul_of_nonneg_left ((fderiv ℝ (fun p => l p • J p)
        (q + T p)).le_of_opNorm₂_le_of_le k2 (hT y) (hT x)) hB0.le).trans_eq (by ring))
  · obtain ⟨k1, k2⟩ := h.norm_fderiv_le _ (hVU p hp)
    have hK : 0 ≤ K := (norm_nonneg _).trans k1
    constructor
    · rw [e3 p hp]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
      refine ((fderiv ℝ g (q + T p)).le_of_opNorm_le_of_le k1 (hT x)).trans ?_
      rw [← mul_assoc]
      gcongr
      exact le_self_pow₀ hB three_ne_zero
    · refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun y x => ?_
      rw [e4 p hp]
      refine ((fderiv ℝ (fderiv ℝ g) (q + T p)).le_of_opNorm₂_le_of_le k2 (hT y) (hT x)).trans ?_
      calc _ = K * B ^ 2 * ‖y‖ * ‖x‖ := by ring
        _ ≤ _ := by gcongr; norm_num
  · have k1 := h.mul_sq_le _ (hVU p hp) (T x)
    rw [e4 p hp, e4 p hp, e3 p hp, map_sub, e2 p hp, e2 p hp, hJ p hp]
    simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      T.apply_symm_apply, ← map_sub]
    refine le_trans ?_ k1
    rw [div_mul_eq_mul_div, mul_div_assoc]
    gcongr
    rw [div_le_iff₀ (by positivity), mul_comm, ← mul_pow]
    gcongr
    exact hT' x

/-- The derivative of a convex function of `g`, turned by `l J`. Its exterior derivative is the Levi
form of this function. -/
noncomputable def turnedDeriv (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (l g : ℂ × ℂ → ℝ) (p : ℂ × ℂ) :
    ℂ × ℂ →L[ℝ] ℝ :=
  -(Real.smoothTransition (g p) • (fderiv ℝ g p).comp (l p • J p))

namespace IsPlurisubharmonicOn

/-- The one-form is smooth. -/
theorem contDiffOn_turnedDeriv (h : IsPlurisubharmonicOn J l c K U g) (hU : IsOpen U) :
    ContDiffOn ℝ 1 (turnedDeriv J l g) U :=
  (((Real.smoothTransition.contDiff.comp_contDiffOn (h.contDiffOn.of_le one_le_two)).smul
    ((h.contDiffOn.fderiv_of_isOpen hU le_rfl).clm_comp h.contDiffOn_smul))).neg

/-- The derivative of the one-form. -/
theorem fderiv_turnedDeriv (h : IsPlurisubharmonicOn J l c K U g) (hU : IsOpen U) (hp : p ∈ U)
    (x y : ℂ × ℂ) : fderiv ℝ (turnedDeriv J l g) p x y =
      -(deriv Real.smoothTransition (g p) * fderiv ℝ g p x * fderiv ℝ g p (l p • J p y) +
        Real.smoothTransition (g p) * (fderiv ℝ (fderiv ℝ g) p x (l p • J p y) +
          fderiv ℝ g p (fderiv ℝ (fun p => l p • J p) p x y))) := by
  have h1 : HasFDerivAt g _ p := ((h.contDiffOn.contDiffAt (hU.mem_nhds hp)).differentiableAt
    two_ne_zero).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ g) _ p := (((h.contDiffOn.fderiv_of_isOpen hU (m := 1)
    le_rfl).contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
  have h3 : HasFDerivAt (fun p => l p • J p) _ p := ((h.contDiffOn_smul.contDiffAt
    (hU.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
  have h4 := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    (g p)).hasDerivAt.comp_hasFDerivAt p h1
  have h5 : fderiv ℝ (turnedDeriv J l g) p = _ := ((h4.smul (h2.clm_comp h3)).neg).fderiv
  rw [h5]
  simp
  ring

/-- The exterior product with the form of a thick curve is nearly positive. -/
theorem mul_norm_le_wedgePairing (h : IsPlurisubharmonicOn J l c K U g) (hU : IsOpen U)
    (hc : 0 ≤ c) (hJ : IsNearlyStandard J K U) (hε : 0 < ε) (hτ : IsThickCurve J K ε U Z τ)
    (hp : p ∈ U) : c * Real.smoothTransition (g p) * ‖τ p‖ ≤ 160 * (wedgePairing
      (fun x y => fderiv ℝ (turnedDeriv J l g) p x y - fderiv ℝ (turnedDeriv J l g) p y x)
      (fun x y => τ p ![x, y]) + 40 * (K / ε) * (5 * K ^ 3 + 5 * K ^ 2)) := by
  let L := (fderiv ℝ (turnedDeriv J l g) p).toLinearMap₁₂
  let T : LinearMap.BilinForm ℝ (ℂ × ℂ) := L - L.flip
  have hT (x y : ℂ × ℂ) : T x y =
    fderiv ℝ (turnedDeriv J l g) p x y - fderiv ℝ (turnedDeriv J l g) p y x := rfl
  have hK : 0 ≤ K := (norm_nonneg _).trans (h.norm_le p hp).1
  have hl := h.nonneg p hp
  have t0 := Real.smoothTransition.nonneg (g p)
  have t1 := Real.smoothTransition.le_one (g p)
  have t2 := Real.deriv_smoothTransition_nonneg (g p)
  have t3 := Real.deriv_smoothTransition_le_two (g p)
  have h1 := mul_abs_le_wedgePairing (S := twoForm (τ p)) (T := T) (k := K / ε)
    (c := c * Real.smoothTransition (g p)) (N := 5 * K ^ 3 + 5 * K ^ 2) (twoForm_swap _)
    (fun x y => by rw [hT, hT]; ring) (hJ.apply_apply p hp) (hJ.norm_sub_smul_le p hp)
    (by positivity) (by positivity) (hτ.neg_le p hp) (hτ.abs_sub_le p hp) (fun x => ?_)
    fun x y => ?_
  · set B := 160 * (wedgePairing (fun x y => T x y) (fun x y => twoForm (τ p) x y) +
      40 * (K / ε) * (5 * K ^ 3 + 5 * K ^ 2))
    have n₁ : ‖((1, 0) : ℂ × ℂ)‖ = 1 := by simp
    have hB : 0 ≤ B := by
      have := h1 (1, 0) (1, 0)
      rw [n₁, mul_one, mul_one] at this
      exact le_trans (by positivity) this
    rcases (mul_nonneg hc t0).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]
      exact hB
    · rw [← le_div_iff₀' h0]
      refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun m => ?_
      have e : m = ![m 0, m 1] := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
      rw [Fin.prod_univ_two, div_mul_eq_mul_div, le_div_iff₀' h0]
      conv_lhs => rw [e]
      exact h1 (m 0) (m 1)
  · have h2 := mul_le_mul_of_nonneg_left (h.mul_sq_le p hp x) t0
    have h3 : 0 ≤ deriv Real.smoothTransition (g p) *
        (l p * (fderiv ℝ g p x ^ 2 + fderiv ℝ g p (J p x) ^ 2)) := by positivity
    rw [hT, h.fderiv_turnedDeriv hU hp, h.fderiv_turnedDeriv hU hp, hJ.apply_apply p hp]
    simp only [map_sub, map_smul, map_neg, smul_neg, smul_eq_mul] at h2 ⊢
    linarith
  · have h2 (x y : ℂ × ℂ) : |fderiv ℝ (turnedDeriv J l g) p x y| ≤
        (2 * K ^ 3 + 2 * K ^ 2) * ‖x‖ * ‖y‖ := by
      obtain ⟨k1, k2⟩ := h.norm_le p hp
      obtain ⟨k3, k4⟩ := h.norm_fderiv_le p hp
      have k5 : ‖l p • J p y‖ ≤ K * ‖y‖ := (l p • J p).le_of_opNorm_le k1 y
      have k6 := (fderiv ℝ g p).le_of_opNorm_le k3 x
      have k7 := (fderiv ℝ g p).le_of_opNorm_le_of_le k3 k5
      have k8 := (fderiv ℝ (fderiv ℝ g) p).le_of_opNorm₂_le_of_le k4 (le_refl ‖x‖) k5
      have k9 := (fderiv ℝ g p).le_of_opNorm_le_of_le k3
        ((fderiv ℝ (fun p => l p • J p) p).le_of_opNorm₂_le_of_le k2 (le_refl ‖x‖) (le_refl ‖y‖))
      rw [Real.norm_eq_abs] at k6 k7 k8 k9
      have m1 := mul_le_mul (mul_le_mul t3 k6 (abs_nonneg _) zero_le_two) k7 (abs_nonneg _)
        (by positivity)
      have m2 := mul_le_mul t1 ((abs_add_le _ _).trans (add_le_add k8 k9)) (abs_nonneg _)
        zero_le_one
      rw [h.fderiv_turnedDeriv hU hp, abs_neg]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg t2, abs_of_nonneg t0]
      linarith
    rw [hT]
    refine (abs_sub _ _).trans ?_
    have := h2 x y
    have := h2 y x
    have : 0 ≤ (K ^ 3 + K ^ 2) * (‖x‖ * ‖y‖) := by positivity
    linarith

end IsPlurisubharmonicOn

/-- The exterior product with the form of a thick curve has the integral zero, if the function is
negative at the points of the curve far from the centre. -/
theorem integral_wedgePairing_eq_zero (h : IsPlurisubharmonicOn J l c K (ball 0 1) g)
    (hτ : ContDiffOn ℝ ∞ τ (ball 0 1)) (hd : ∀ p ∈ ball 0 1, extDeriv τ p = 0)
    (h0 : ∀ p ∈ ball 0 1, 1 / 2 ≤ ‖p‖ → τ p ≠ 0 → g p < 0) :
    IntegrableOn (fun p => wedgePairing (fun x y => fderiv ℝ (turnedDeriv J l g) p x y -
        fderiv ℝ (turnedDeriv J l g) p y x) fun x y => τ p ![x, y]) (ball 0 (1 / 2)) ∧
      ∫ p in ball 0 (1 / 2), wedgePairing (fun x y => fderiv ℝ (turnedDeriv J l g) p x y -
        fderiv ℝ (turnedDeriv J l g) p y x) (fun x y => τ p ![x, y]) = 0 := by
  let ρ : ContDiffBump (0 : ℂ × ℂ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  have hρ : tsupport ρ ⊆ ball 0 1 :=
    ρ.tsupport_eq.trans_subset (closedBall_subset_ball (by norm_num))
  have h1 := integral_wedgePairing isOpen_ball (hτ.of_le (by simp)) hd ρ.contDiff
    ρ.hasCompactSupport hρ (h.contDiffOn_turnedDeriv isOpen_ball)
  have h2 : ∀ p ∈ ball (0 : ℂ × ℂ) (1 / 2), wedgePairing (fun x y => ρ p *
      (fderiv ℝ (turnedDeriv J l g) p x y - fderiv ℝ (turnedDeriv J l g) p y x) +
        (fderiv ℝ ρ p x * turnedDeriv J l g p y - fderiv ℝ ρ p y * turnedDeriv J l g p x))
      (fun x y => τ p ![x, y]) = wedgePairing (fun x y => fderiv ℝ (turnedDeriv J l g) p x y -
        fderiv ℝ (turnedDeriv J l g) p y x) (fun x y => τ p ![x, y]) := fun p hp => by
    have k1 : ρ =ᶠ[nhds p] fun _ => 1 := Filter.eventually_of_mem (isOpen_ball.mem_nhds hp)
      fun q hq => ρ.one_of_mem_closedBall (ball_subset_closedBall hq)
    have k2 : fderiv ℝ ρ p = 0 := by rw [k1.fderiv_eq, fderiv_const_apply]
    simp only [k1.self_of_nhds, k2, one_mul, zero_apply, zero_mul, sub_zero, add_zero]
  have h3 : ∀ p ∉ ball (0 : ℂ × ℂ) (1 / 2), wedgePairing (fun x y => ρ p *
      (fderiv ℝ (turnedDeriv J l g) p x y - fderiv ℝ (turnedDeriv J l g) p y x) +
        (fderiv ℝ ρ p x * turnedDeriv J l g p y - fderiv ℝ ρ p y * turnedDeriv J l g p x))
      (fun x y => τ p ![x, y]) = 0 := fun p hp => by
    by_cases hp1 : p ∈ ball (0 : ℂ × ℂ) 1
    · by_cases hp0 : τ p = 0
      · simp [wedgePairing, hp0]
      · have k1 := h0 p hp1 (by simpa using hp) hp0
        have k2 : turnedDeriv J l g =ᶠ[nhds p] fun _ => 0 := by
          filter_upwards [(h.contDiffOn.continuousOn.continuousAt
            (isOpen_ball.mem_nhds hp1)).eventually_lt_const k1] with q hq
          rw [turnedDeriv, Real.smoothTransition.zero_of_nonpos hq.le, zero_smul, neg_zero]
        have k3 : fderiv ℝ (turnedDeriv J l g) p = 0 := by rw [k2.fderiv_eq, fderiv_const_apply]
        simp [wedgePairing, k2.self_of_nhds, k3]
    · have k1 : p ∉ tsupport ρ := fun h => hp1 (hρ h)
      have k2 : fderiv ℝ ρ p = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        k1 (tsupport_fderiv_subset ℝ h)
      simp [wedgePairing, image_eq_zero_of_notMem_tsupport k1, k2]
  refine ⟨(h1.1.integrableOn).congr_fun h2 measurableSet_ball, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_ball h2, setIntegral_eq_integral_of_forall_compl_eq_zero
    h3, h1.2]

/-- **The maximum principle for thick curves**: near each point of the curve there is another one
where a strictly plurisubharmonic function is larger by a fixed amount. -/
theorem exists_add_le_of_isThickCurve (K : ℝ) (hc : 0 < c) : ∃ δ : ℝ, 0 < δ ∧ ∀ {J l ε g Z τ},
    0 < ε → ε ≤ δ → IsNearlyStandard J K (ball 0 1) → IsThickCurve J K ε (ball 0 1) Z τ →
      IsPlurisubharmonicOn J l c K (ball 0 1) g → ∫ p in ball 0 1, ‖τ p‖ ≤ K → 0 ∈ Z →
        ∃ q ∈ Z ∩ ball 0 1, g 0 + δ ≤ g q := by
  obtain ⟨C₁, hC₁⟩ := exists_volume_le K
  obtain ⟨C₂, hC₂, hm⟩ := exists_sq_le_integral_norm K
  -- the constants
  set B := |K| + 1
  have hB : 0 < B := by positivity
  set a := min c 1 / (40 * B)
  have ha : 0 < a := div_pos (lt_min hc one_pos) (by positivity)
  have haB : 40 * a * B ≤ min c 1 := le_of_eq (by simp only [a]; field_simp)
  have ha1 : 40 * a ≤ 1 := by
    have : 40 * a * 1 ≤ 40 * a * B := by
      gcongr
      exact le_add_of_nonneg_left (abs_nonneg K)
    linarith [min_le_right c 1]
  set N := 5 * B ^ 3 + 5 * B ^ 2
  have hN : 0 < N := by positivity
  set s := min (a / 32 / B) (min C₂⁻¹ (1 / 4))
  have hs : 0 < s := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  set σ := Real.smoothTransition (a / 32)
  have hσ : 0 < σ := Real.smoothTransition.pos_of_pos (by positivity)
  set E := 40 * B * N * (|C₁| * |K|) + 1
  have hE : 0 < E := by positivity
  refine ⟨min (a / 16) (min (s / C₂) (min (1 / (4 * (|C₁| + 1)))
    (c / 2 / 160 * (σ * (s ^ 2 / C₂)) / (2 * E)))), by positivity, ?_⟩
  intro J l ε g Z τ hε hε' hJ hτ h hK hZ
  by_contra! hg
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (h.norm_le 0 (mem_ball_self one_pos)).1
  have hKB : K + 1 = B := by rw [← abs_of_nonneg hK0]
  have e₁ := hε'.trans (min_le_left _ _)
  have e₂ := hε'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e₃ := hε'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have e₄ := hε'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have s₁ : s ≤ a / 32 / B := min_le_left _ _
  have s₂ : s ≤ C₂⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
  have s₃ : s ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  -- the function minus a small multiple of the square of the distance
  let G : ℂ × ℂ → ℝ := fun p => g p + (a / 16 - g 0) - a * euclid p p
  have hG : IsPlurisubharmonicOn J l (c / 2) B (ball 0 1) G := hKB ▸ h.sub_euclid hJ ha.le
    (by rw [hKB]; exact haB.trans (min_le_left _ _)) ha1
  have hneg : ∀ p ∈ ball 0 1, 1 / 2 ≤ ‖p‖ → τ p ≠ 0 → G p < 0 := fun p hp hp1 hp0 => by
    have h1 := hg p ⟨by_contra fun hpZ => hp0 (hτ.eq_zero p hp hpZ), hp⟩
    have h2 : 1 / 4 ≤ euclid p p := by nlinarith [sq_norm_le_euclid p]
    have h3 := h1.trans_le (add_le_add_right (min_le_left (a / 16) _) (g 0))
    change g p + (a / 16 - g 0) - a * euclid p p < 0
    nlinarith
  obtain ⟨i₁, i₂⟩ := integral_wedgePairing_eq_zero hG hτ.contDiffOn hτ.extDeriv_eq_zero hneg
  set F := fun p => wedgePairing (fun x y => fderiv ℝ (turnedDeriv J l G) p x y -
    fderiv ℝ (turnedDeriv J l G) p y x) fun x y => τ p ![x, y]
  set S := ball (0 : ℂ × ℂ) 1 ∩ τ ⁻¹' {0}ᶜ
  have hS : MeasurableSet S := (hτ.contDiffOn.continuousOn.isOpen_inter_preimage isOpen_ball
    isOpen_compl_singleton).measurableSet
  have low : ∀ p ∈ ball (0 : ℂ × ℂ) (1 / 2), c / 2 / 160 * (Real.smoothTransition (G p) * ‖τ p‖) ≤
      F p + S.indicator (fun _ => 40 * (B / ε) * N) p := fun p hp => by
    have hp1 : p ∈ ball (0 : ℂ × ℂ) 1 := ball_subset_ball (by norm_num) hp
    by_cases hp0 : τ p = 0
    · have h1 : F p = 0 := by simp [F, wedgePairing, hp0]
      rw [h1, hp0, norm_zero, mul_zero, mul_zero, zero_add]
      exact indicator_nonneg (fun _ _ => by positivity) p
    · have hpS : p ∈ S := ⟨hp1, hp0⟩
      rw [indicator_of_mem hpS]
      have h1 := hG.mul_norm_le_wedgePairing isOpen_ball (by positivity) (hJ.of_le (by linarith)) hε
        (hτ.of_le hε (by linarith)) hp1
      linarith
  -- the upper bound of the integral
  have hi₁ : IntegrableOn (fun p => ‖τ p‖) (ball 0 1) :=
    (IntegrableOn.of_bound measure_ball_lt_top
      (hτ.contDiffOn.continuousOn.aestronglyMeasurable measurableSet_ball) _
      (ae_restrict_of_forall_mem measurableSet_ball hτ.norm_le)).norm
  have hc₁ : closedBall (0 : ℂ × ℂ) (1 / 2 + C₁ * ε) ⊆ ball 0 1 := by
    refine closedBall_subset_ball ?_
    have h1 := (le_div_iff₀ (by positivity)).1 e₃
    nlinarith [le_abs_self C₁, abs_nonneg C₁]
  have hv : volume.real (ball (0 : ℂ × ℂ) (1 / 2) ∩ S) ≤ |C₁| * ε ^ 2 * K := by
    have h1 := hC₁ J ε (ball 0 1) Z τ hε hτ 0 (1 / 2) (by norm_num) hc₁
    have h2 : ∫ q in ball 0 (1 / 2 + C₁ * ε), ‖τ q‖ ≤ K :=
      (setIntegral_mono_set hi₁ (ae_of_all _ fun _ => norm_nonneg _)
        (ball_subset_closedBall.trans hc₁).eventuallyLE).trans hK
    refine (measureReal_mono ?_ ?_).trans (h1.trans ?_)
    · exact fun p hp => ⟨by_contra fun hpZ => hp.2.2 (hτ.eq_zero p hp.2.1 hpZ), hp.1⟩
    · exact (measure_mono inter_subset_right |>.trans_lt measure_ball_lt_top).ne
    · have h3 : 0 ≤ ∫ q in ball 0 (1 / 2 + C₁ * ε), ‖τ q‖ := integral_nonneg fun _ => norm_nonneg _
      calc _ ≤ |C₁| * ε ^ 2 * ∫ q in ball 0 (1 / 2 + C₁ * ε), ‖τ q‖ := by
            gcongr
            exact le_abs_self C₁
        _ ≤ _ := by gcongr
  have hi : IntegrableOn (fun p => Real.smoothTransition (G p) * ‖τ p‖) (ball 0 (1 / 2)) :=
    (((Real.smoothTransition.continuous.comp_continuousOn hG.contDiffOn.continuousOn).mul
      hτ.contDiffOn.continuousOn.norm).mono (closedBall_subset_ball
        (by norm_num))).integrableOn_compact (isCompact_closedBall 0 (1 / 2)) |>.mono_set
          ball_subset_closedBall
  have up := setIntegral_mono_on (hi.const_mul _) (i₁.add ((integrableOn_const
    measure_ball_lt_top.ne).indicator hS)) measurableSet_ball low
  rw [integral_const_mul, integral_add' i₁ ((integrableOn_const
    measure_ball_lt_top.ne).indicator hS), i₂, zero_add, setIntegral_indicator hS,
    setIntegral_const, smul_eq_mul] at up
  -- the lower bound
  have hl : σ * (s ^ 2 / C₂) ≤ ∫ p in ball 0 (1 / 2), Real.smoothTransition (G p) * ‖τ p‖ := by
    have h1 := hm J ε (ball 0 1) Z τ hε hJ hτ 0 hZ s ((le_div_iff₀' hC₂).1 e₂) s₂
      (closedBall_subset_ball (by linarith))
    have h2 : ball (0 : ℂ × ℂ) s ⊆ ball 0 (1 / 2) := ball_subset_ball (by linarith)
    have h3 : ∀ p ∈ ball (0 : ℂ × ℂ) s, σ * ‖τ p‖ ≤ Real.smoothTransition (G p) * ‖τ p‖ :=
      fun p hp => by
        have h4 := (convex_ball (0 : ℂ × ℂ) 1).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
          (fun q hq => (hG.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hq)).differentiableAt
            two_ne_zero) (fun q hq => (hG.norm_fderiv_le q hq).1) (mem_ball_self one_pos)
          (ball_subset_ball (by linarith) hp)
        have h5 : G 0 = a / 16 := by simp [G]
        have h6 := (mem_ball_zero_iff.1 hp).le.trans s₁
        rw [le_div_iff₀' hB] at h6
        rw [sub_zero, h5, Real.norm_eq_abs] at h4
        gcongr
        exact Real.smoothTransition.monotone (by linarith [abs_le.1 h4])
    calc _ ≤ σ * ∫ p in ball 0 s, ‖τ p‖ := by
          gcongr
          exact (div_le_iff₀' hC₂).2 h1
      _ = ∫ p in ball 0 s, σ * ‖τ p‖ := (integral_const_mul _ _).symm
      _ ≤ ∫ p in ball 0 s, Real.smoothTransition (G p) * ‖τ p‖ := setIntegral_mono_on
          ((hi₁.mono_set (ball_subset_ball (by linarith))).const_mul σ) (hi.mono_set h2)
          measurableSet_ball h3
      _ ≤ _ := setIntegral_mono_set hi (ae_of_all _ fun p => mul_nonneg
          (Real.smoothTransition.nonneg _) (norm_nonneg _)) h2.eventuallyLE
  have h1 : c / 2 / 160 * (σ * (s ^ 2 / C₂)) ≤ E * ε := by
    refine (mul_le_mul_of_nonneg_left hl (by positivity)).trans (up.trans ?_)
    calc _ ≤ |C₁| * ε ^ 2 * K * (40 * (B / ε) * N) := by gcongr
      _ = 40 * B * N * (|C₁| * |K|) * ε := by
        rw [abs_of_nonneg hK0]
        field_simp
      _ ≤ _ := by
        gcongr
        exact le_add_of_nonneg_right zero_le_one
  have h2 := (le_div_iff₀ (by positivity)).1 e₄
  have h3 : 0 < c / 2 / 160 * (σ * (s ^ 2 / C₂)) := by positivity
  linarith

end EmbeddedContact
