/-
The weighted a priori inequality of a first order system with a simple pole in a normal variable.
-/
import Canon.Lemmas.Analysis.DiracSystem.Garding
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# A weighted inequality at a simple pole

Let `t` be a linear coordinate, `e` a vector with `t e = 1`, `v i` vectors with `t (v i) = 0`, and
`P u = ∂ₑ u + t⁻¹ A u + ∑ i, a i (∂ᵢ u)` a system on `t > 0`.  Let `A` be constant and symmetric,
with `μ ‖p‖ ≤ ‖A p‖`, and let all the products `A ∘ a i` be symmetric.  Pairing `P u` with
`t ^ (-2 λ) A u` and integrating by parts in every direction leaves
`t ^ (-2 λ - 1) (‖A u‖² + λ ⟪u, A u⟫)` and a term without derivatives.  For `|λ| < μ` this bounds
`u` by `P u` with the weight of one power less, without Fourier analysis and for both signs of `A`,
so it serves equally for the formal adjoint.

## Main results

* `NahmPole.integral_pairing_eq`: the identity.
* `NahmPole.integral_weight_norm_sq_le`: the inequality for supports close to the boundary.
-/

open MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace NahmPole

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {ι : Type*} [Fintype ι]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A function that vanishes where `u` does near a point and is differentiable over `t > 0` is
differentiable everywhere, for `u` with support in `t > 0`. -/
theorem contDiff_of_support {F : Type*} [Zero F] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {t : E →L[ℝ] ℝ}
    {u : E → F} (ht : ∀ x ∈ tsupport u, 0 < t x) {g : E → G}
    (hg : ∀ x, 0 < t x → ContDiffAt ℝ 1 g x) (h0 : ∀ x, u x = 0 → g x = 0) :
    ContDiff ℝ 1 g := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ tsupport u
  · exact hg x (ht x hx)
  · refine (contDiffAt_const (c := (0 : G))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
    exact h0 y hy

omit [FiniteDimensional ℝ E] in
/-- A function that is continuous on `t > 0` and vanishes where `u` does is integrable, for `u`
with compact support in `t > 0`. -/
theorem integrable_of_support {F : Type*} [Zero F] {t : E →L[ℝ] ℝ} {u : E → F} (hs : HasCompactSupport u)
    (ht : ∀ x ∈ tsupport u, 0 < t x) {g : E → ℝ} (hg : ∀ x, 0 < t x → ContinuousAt g x)
    (h0 : ∀ x ∉ tsupport u, g x = 0) : Integrable g μ := by
  refine Continuous.integrable_of_hasCompactSupport (continuous_iff_continuousAt.2 fun x => ?_)
    (HasCompactSupport.intro hs h0)
  by_cases hx : x ∈ tsupport u
  · exact hg x (ht x hx)
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [(isClosed_tsupport u).isOpen_compl.mem_nhds hx] with y hy
    exact (h0 y hy).symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Powers of the normal coordinate are differentiable where it is positive. -/
theorem hasFDerivAt_weight (t : E →L[ℝ] ℝ) (p : ℝ) {x : E} (hx : 0 < t x) :
    HasFDerivAt (fun y => t y ^ p) ((p * t x ^ (p - 1)) • t) x :=
  (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).comp_hasFDerivAt x t.hasFDerivAt

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Powers of the normal coordinate are continuously differentiable where it is positive. -/
theorem contDiffAt_weight (t : E →L[ℝ] ℝ) (p : ℝ) {x : E} (hx : 0 < t x) {n : ℕ∞} :
    ContDiffAt ℝ n (fun y => t y ^ p) x :=
  (Real.contDiffAt_rpow_const_of_ne hx.ne').comp x t.contDiff.contDiffAt

/-- A weighted symmetric form in `u` has derivatives of integral zero. -/
theorem integral_fderiv_form_eq_zero {t : E →L[ℝ] ℝ} {u : E → F} (hu : ContDiff ℝ 1 u)
    (hs : HasCompactSupport u) (ht : ∀ x ∈ tsupport u, 0 < t x) {B : E → F →L[ℝ] F}
    (hB : ContDiff ℝ 1 B) (hBs : ∀ x p q, ⟪B x p, q⟫ = ⟪p, B x q⟫) (c : ℝ) (w : E) :
    ∫ x, (c * t x ^ (c - 1) * t w * ⟪u x, B x (u x)⟫ +
      t x ^ c * (2 * ⟪fderiv ℝ u x w, B x (u x)⟫ + ⟪u x, fderiv ℝ B x w (u x)⟫)) ∂μ = 0 := by
  set h : E → ℝ := fun x => t x ^ c * ⟪u x, B x (u x)⟫ with hh
  have hhs : HasCompactSupport h := hs.mono fun x hx => by
    contrapose! hx
    simp [hh, Function.notMem_support.1 hx]
  have hh1 : ContDiff ℝ 1 h := contDiff_of_support ht
    (fun x hx => (contDiffAt_weight t c hx).mul (hu.inner ℝ (hB.clm_apply hu)).contDiffAt)
    fun x hx => by simp [hh, hx]
  rw [← DiracSystem.integral_fderiv_apply_eq_zero (μ := μ) hh1 hhs w]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ tsupport u
  · have d := (hasFDerivAt_weight t c (ht x hx)).mul
      ((hu.differentiable one_ne_zero x).hasFDerivAt.inner ℝ
        ((hB.differentiable one_ne_zero x).hasFDerivAt.clm_apply
          (hu.differentiable one_ne_zero x).hasFDerivAt))
    have e : ⟪u x, B x (fderiv ℝ u x w)⟫ = ⟪fderiv ℝ u x w, B x (u x)⟫ := by
      rw [← hBs, real_inner_comm]
    show _ = fderiv ℝ h x w
    rw [hh, show fderiv ℝ (fun y => t y ^ c * ⟪u y, B y (u y)⟫) x = _ from d.fderiv]
    simp [inner_add_right, e]
    ring
  · have hev := notMem_tsupport_iff_eventuallyEq.1 hx
    have h0 : h =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [hev] with y hy
      simp [hh, hy]
    show _ = fderiv ℝ h x w
    rw [h0.fderiv_eq]
    simp [image_eq_zero_of_notMem_tsupport hx]

variable {t : E →L[ℝ] ℝ} {e : E} {v : ι → E} {A : F →L[ℝ] F} {a : ι → E → F →L[ℝ] F}

/-- The principal part with a pole, `∂ₑ u + t⁻¹ A u + ∑ i, a i (∂ᵢ u)`, at a point. -/
def poleSystem (t : E →L[ℝ] ℝ) (e : E) (v : ι → E) (A : F →L[ℝ] F) (a : ι → E → F →L[ℝ] F)
    (u : E → F) (x : E) : F :=
  fderiv ℝ u x e + (t x)⁻¹ • A (u x) + ∑ i, a i x (fderiv ℝ u x (v i))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The image of a continuously differentiable function under the system is continuous where the
normal coordinate is positive. -/
theorem continuousAt_poleSystem {u : E → F} (hu : ContDiff ℝ 1 u) (ha : ∀ i, ContDiff ℝ 1 (a i))
    {x : E} (hx : 0 < t x) : ContinuousAt (poleSystem t e v A a u) x := by
  unfold poleSystem
  refine ((((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousAt).add
    ((t.continuous.continuousAt.inv₀ hx.ne').smul
      (A.continuous.comp hu.continuous).continuousAt)).add ?_
  exact (continuous_finsetSum _ fun i _ => (ha i).continuous.clm_apply
    ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const)).continuousAt

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The system of a function vanishes outside the support. -/
theorem poleSystem_eq_zero {u : E → F} {x : E} (hx : x ∉ tsupport u) :
    poleSystem t e v A a u x = 0 := by
  simp [poleSystem, fderiv_of_notMem_tsupport ℝ hx, image_eq_zero_of_notMem_tsupport hx]

/-- **The identity at a pole.**  The pairing of the system with `t ^ (-2 lam) A u` has no term
with a derivative of `u`. -/
theorem integral_pairing_eq (hte : t e = 1) (htv : ∀ i, t (v i) = 0)
    (hA : ∀ p q, ⟪A p, q⟫ = ⟪p, A q⟫) (ha : ∀ i, ContDiff ℝ 1 (a i))
    (haA : ∀ i x p q, ⟪A (a i x p), q⟫ = ⟪p, A (a i x q)⟫) {u : E → F} (hu : ContDiff ℝ 1 u)
    (hs : HasCompactSupport u) (ht : ∀ x ∈ tsupport u, 0 < t x) (lam : ℝ) :
    ∫ x, t x ^ (-2 * lam) * ⟪poleSystem t e v A a u x, A (u x)⟫ ∂μ =
      ∫ x, (t x ^ (-2 * lam - 1) * (‖A (u x)‖ ^ 2 + lam * ⟪u x, A (u x)⟫) -
        t x ^ (-2 * lam) * (1 / 2) * ∑ i, ⟪u x, A (fderiv ℝ (a i) x (v i) (u x))⟫) ∂μ := by
  set c := -2 * lam with hc
  set Ai : ι → E → F →L[ℝ] F := fun i x => A ∘L a i x with hAi
  have hAiC : ∀ i, ContDiff ℝ 1 (Ai i) := fun i => contDiff_const.clm_comp (ha i)
  have hAid : ∀ i x w p, fderiv ℝ (Ai i) x w p = A (fderiv ℝ (a i) x w p) := fun i x w p => by
    have d := (hasFDerivAt_const (A : F →L[ℝ] F) x).clm_comp
      ((ha i).differentiable one_ne_zero x).hasFDerivAt
    rw [hAi, d.fderiv]
    simp
  set g₀ : E → ℝ := fun x => c * t x ^ (c - 1) * t e * ⟪u x, A (u x)⟫ +
    t x ^ c * (2 * ⟪fderiv ℝ u x e, A (u x)⟫ + ⟪u x, fderiv ℝ (fun _ : E => A) x e (u x)⟫)
  set g : ι → E → ℝ := fun i x => c * t x ^ (c - 1) * t (v i) * ⟪u x, Ai i x (u x)⟫ +
    t x ^ c * (2 * ⟪fderiv ℝ u x (v i), Ai i x (u x)⟫ + ⟪u x, fderiv ℝ (Ai i) x (v i) (u x)⟫)
  have z₀ : ∫ x, g₀ x ∂μ = 0 :=
    integral_fderiv_form_eq_zero hu hs ht contDiff_const (fun _ => hA) c e
  have z : ∀ i, ∫ x, g i x ∂μ = 0 := fun i =>
    integral_fderiv_form_eq_zero hu hs ht (hAiC i) (haA i) c (v i)
  have cu := hu.continuous
  have cw : ∀ r : ℝ, ∀ x, 0 < t x → ContinuousAt (fun y => t y ^ r) x := fun r x hx =>
    (hasFDerivAt_weight t r hx).continuousAt
  have cd : ∀ w, Continuous fun x => fderiv ℝ u x w := fun w =>
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have cda : ∀ i, Continuous fun x => fderiv ℝ (a i) x (v i) := fun i =>
    ((ha i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have i₀ : Integrable g₀ μ := integrable_of_support hs ht
    (fun x hx => (((continuousAt_const.mul (cw _ x hx)).mul continuousAt_const).mul
      (cu.inner (A.continuous.comp cu)).continuousAt).add ((cw _ x hx).mul
        ((continuous_const.mul ((cd e).inner (A.continuous.comp cu))).add
          (cu.inner (by simpa using continuous_const (y := (0 : F))))).continuousAt))
    fun x hx => by simp [g₀, image_eq_zero_of_notMem_tsupport hx]
  have ig : ∀ i, Integrable (g i) μ := fun i => integrable_of_support hs ht
    (fun x hx => (((continuousAt_const.mul (cw _ x hx)).mul continuousAt_const).mul
      (cu.inner ((hAiC i).continuous.clm_apply cu)).continuousAt).add ((cw _ x hx).mul
        ((continuous_const.mul ((cd (v i)).inner ((hAiC i).continuous.clm_apply cu))).add
          (cu.inner ((((hAiC i).continuous_fderiv one_ne_zero).clm_apply
            continuous_const).clm_apply cu))).continuousAt))
    fun x hx => by simp [g, image_eq_zero_of_notMem_tsupport hx]
  set R : E → ℝ := fun x => t x ^ (c - 1) * (‖A (u x)‖ ^ 2 + lam * ⟪u x, A (u x)⟫) -
    t x ^ c * (1 / 2) * ∑ i, ⟪u x, A (fderiv ℝ (a i) x (v i) (u x))⟫ with hR
  have iR : Integrable R μ := integrable_of_support hs ht
    (fun x hx => ((cw _ x hx).mul ((((A.continuous.comp cu).norm.pow 2).add
      (continuous_const.mul (cu.inner (A.continuous.comp cu)))).continuousAt)).sub
      (((cw _ x hx).mul continuousAt_const).mul (continuous_finsetSum _ fun i _ =>
        cu.inner (A.continuous.comp ((cda i).clm_apply cu))).continuousAt))
    fun x hx => by simp [hR, image_eq_zero_of_notMem_tsupport hx]
  have hsum : Integrable (fun x => ∑ i, g i x) μ := integrable_finsetSum _ fun i _ => ig i
  have key : ∀ x, t x ^ c * ⟪poleSystem t e v A a u x, A (u x)⟫ =
      R x + (1 / 2) * g₀ x + (1 / 2) * ∑ i, g i x := by
    intro x
    by_cases hx : x ∈ tsupport u
    · have hT := ht x hx
      have ea : ∀ i, ⟪fderiv ℝ u x (v i), Ai i x (u x)⟫ =
          ⟪a i x (fderiv ℝ u x (v i)), A (u x)⟫ := fun i => by
        rw [hAi, ← hA]
        exact (haA i x _ _).symm
      have en : ‖A (u x)‖ ^ 2 = ⟪A (u x), A (u x)⟫ := (real_inner_self_eq_norm_sq _).symm
      have ep : t x ^ (c - 1) = t x ^ c * (t x)⁻¹ := by
        rw [Real.rpow_sub hT, Real.rpow_one, div_eq_mul_inv]
      simp only [g₀, g, hR, ea, hAid, hte, htv, ep, poleSystem, inner_add_left, sum_inner,
        real_inner_smul_left, en]
      simp only [fderiv_const_apply, _root_.zero_apply, inner_zero_right, mul_zero,
        zero_mul, zero_add, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      have e2 : ∀ r s : ℝ, (1 / 2 : ℝ) * (r * (2 * s)) = r * s := fun r s => by ring
      simp only [e2, mul_assoc]
      rw [hc]
      ring_nf
    · simp [g₀, g, hR, poleSystem_eq_zero hx, image_eq_zero_of_notMem_tsupport hx]
  simp_rw [key]
  rw [integral_add (f := fun x => R x + 1 / 2 * g₀ x) (iR.add (i₀.const_mul _))
      (hsum.const_mul _), integral_add iR (i₀.const_mul _), integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun i _ => ig i, z₀, Finset.sum_eq_zero fun i _ => z i]
  simp [hR]

/-- The inequality between the integrands at one point. -/
theorem pointwise_pole_le {T δ U K M η m lam p q S X f k : ℝ} (hT : 0 < T) (hTd : T ≤ δ)
    (hU : 0 ≤ U) (hK : 0 ≤ K) (hM : 0 ≤ M) (hlam : |lam| ≤ m) (hp : m * U ≤ p)
    (hq : |q| ≤ U * p) (hS : |S| ≤ K * M * U ^ 2) (hX : X ≤ (f + η * T⁻¹ * U) * (K * U))
    (hk : k = m * (m - |lam|) - K * (M * δ + η)) (hk0 : 0 < k) :
    k / 2 * U ^ 2 + T * X - ((p ^ 2 + lam * q) - T * (1 / 2) * S) ≤
      K ^ 2 / (2 * k) * (T * f) ^ 2 := by
  have hp0 : 0 ≤ p := le_trans (mul_nonneg ((abs_nonneg _).trans hlam) hU) hp
  have h1 : m * (m - |lam|) * U ^ 2 ≤ p ^ 2 + lam * q := by
    have e1 : -(|lam| * (U * p)) ≤ lam * q := by
      have : |lam * q| ≤ |lam| * (U * p) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hq (abs_nonneg _)
      linarith [neg_abs_le (lam * q)]
    have e2 : |lam| * (U * p) ≤ m * (U * p) :=
      mul_le_mul_of_nonneg_right hlam (mul_nonneg hU hp0)
    have e3 : 0 ≤ (p - m * U) * (p - |lam| * U) :=
      mul_nonneg (sub_nonneg.2 hp)
        (sub_nonneg.2 ((mul_le_mul_of_nonneg_right hlam hU).trans hp))
    have e4 : 0 ≤ (m - |lam|) * (U * (p - m * U)) :=
      mul_nonneg (sub_nonneg.2 hlam) (mul_nonneg hU (sub_nonneg.2 hp))
    nlinarith
  have h2 : T * X ≤ T * f * (K * U) + η * K * U ^ 2 := by
    refine (mul_le_mul_of_nonneg_left hX hT.le).trans (le_of_eq ?_)
    field_simp
  have h3 : T * (1 / 2) * S ≤ K * M * δ * U ^ 2 := by
    have e1 : T * S ≤ T * (K * M * U ^ 2) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hS) hT.le
    have e2 : T * (K * M * U ^ 2) ≤ δ * (K * M * U ^ 2) :=
      mul_le_mul_of_nonneg_right hTd (by positivity)
    have e3 : 0 ≤ δ * (K * M * U ^ 2) := mul_nonneg (hT.le.trans hTd) (by positivity)
    linarith
  have young : T * f * (K * U) ≤ k / 2 * U ^ 2 + K ^ 2 / (2 * k) * (T * f) ^ 2 := by
    have e : k / 2 * U ^ 2 + K ^ 2 / (2 * k) * (T * f) ^ 2 - T * f * (K * U) =
        (k * U - K * (T * f)) ^ 2 / (2 * k) := by field_simp; ring
    have : 0 ≤ (k * U - K * (T * f)) ^ 2 / (2 * k) := by positivity
    linarith
  subst hk
  linarith

/-- **The inequality at a pole.**  For `|lam| < m` and supports close enough to `t = 0`, the
square of `u` in `t ^ (-2 lam - 1)` is bounded by that of `f` in `t ^ (-2 lam + 1)`, where `f`
differs from the system by at most `η t⁻¹ ‖u‖` with a small `η`. -/
theorem integral_weight_norm_sq_le (hte : t e = 1) (htv : ∀ i, t (v i) = 0)
    (hA : ∀ p q, ⟪A p, q⟫ = ⟪p, A q⟫) (ha : ∀ i, ContDiff ℝ 1 (a i))
    (haA : ∀ i x p q, ⟪A (a i x p), q⟫ = ⟪p, A (a i x q)⟫) {u : E → F} (hu : ContDiff ℝ 1 u)
    (hs : HasCompactSupport u) (ht : ∀ x ∈ tsupport u, 0 < t x)
    {m M δ η lam : ℝ} (hm : ∀ p, m * ‖p‖ ≤ ‖A p‖) (hlam : |lam| ≤ m) (hM0 : 0 ≤ M)
    (hδ : ∀ x ∈ tsupport u, t x ≤ δ)
    (hM : ∀ x ∈ tsupport u, ∑ i, ‖fderiv ℝ (a i) x (v i)‖ ≤ M)
    (hsmall : ‖A‖ * (M * δ + η) < m * (m - |lam|)) {f : E → F}
    (hf : ∀ x, 0 < t x → ContinuousAt f x) (hf0 : ∀ x ∉ tsupport u, f x = 0)
    (hfu : ∀ x ∈ tsupport u, ‖f x - poleSystem t e v A a u x‖ ≤ η * (t x)⁻¹ * ‖u x‖) :
    ∫ x, t x ^ (-2 * lam - 1) * ‖u x‖ ^ 2 ∂μ ≤
      (‖A‖ / (m * (m - |lam|) - ‖A‖ * (M * δ + η))) ^ 2 *
        ∫ x, t x ^ (-2 * lam + 1) * ‖f x‖ ^ 2 ∂μ := by
  set c := -2 * lam
  set k := m * (m - |lam|) - ‖A‖ * (M * δ + η) with hk
  have hk0 : 0 < k := by linarith
  have cu := hu.continuous
  have cw : ∀ r : ℝ, ∀ x, 0 < t x → ContinuousAt (fun y => t y ^ r) x := fun r x hx =>
    (hasFDerivAt_weight t r hx).continuousAt
  have cda : ∀ i, Continuous fun x => fderiv ℝ (a i) x (v i) := fun i =>
    ((ha i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  set N : E → ℝ := fun x => t x ^ (c - 1) * ‖u x‖ ^ 2
  set Q : E → ℝ := fun x => t x ^ (c + 1) * ‖f x‖ ^ 2
  set P : E → ℝ := fun x => t x ^ c * ⟪poleSystem t e v A a u x, A (u x)⟫
  set R : E → ℝ := fun x => t x ^ (c - 1) * (‖A (u x)‖ ^ 2 + lam * ⟪u x, A (u x)⟫) -
    t x ^ c * (1 / 2) * ∑ i, ⟪u x, A (fderiv ℝ (a i) x (v i) (u x))⟫
  have iN : Integrable N μ := integrable_of_support hs ht
    (fun x hx => (cw _ x hx).mul (cu.norm.pow 2).continuousAt)
    fun x hx => by simp [N, image_eq_zero_of_notMem_tsupport hx]
  have iQ : Integrable Q μ := integrable_of_support hs ht
    (fun x hx => (cw _ x hx).mul ((hf x hx).norm.pow 2)) fun x hx => by simp [Q, hf0 x hx]
  have iP : Integrable P μ := integrable_of_support hs ht
    (fun x hx => (cw _ x hx).mul ((continuousAt_poleSystem hu ha hx).inner
      (A.continuous.comp cu).continuousAt))
    fun x hx => by simp [P, image_eq_zero_of_notMem_tsupport hx]
  have iR : Integrable R μ := integrable_of_support hs ht
    (fun x hx => ((cw _ x hx).mul ((((A.continuous.comp cu).norm.pow 2).add
      (continuous_const.mul (cu.inner (A.continuous.comp cu)))).continuousAt)).sub
      (((cw _ x hx).mul continuousAt_const).mul (continuous_finsetSum _ fun i _ =>
        cu.inner (A.continuous.comp ((cda i).clm_apply cu))).continuousAt))
    fun x hx => by simp [R, image_eq_zero_of_notMem_tsupport hx]
  have hid : ∫ x, P x ∂μ = ∫ x, R x ∂μ := integral_pairing_eq hte htv hA ha haA hu hs ht lam
  have hpt : ∀ x, k / 2 * N x + P x - R x ≤ ‖A‖ ^ 2 / (2 * k) * Q x := by
    intro x
    by_cases hx : x ∈ tsupport u
    · have hT := ht x hx
      have w1 : t x ^ c = t x ^ (c - 1) * t x := by
        rw [← Real.rpow_add_one hT.ne']; ring_nf
      have w2 : t x ^ (c + 1) = t x ^ (c - 1) * t x * t x := by
        rw [Real.rpow_add_one hT.ne', w1]
      have hS : |∑ i, ⟪u x, A (fderiv ℝ (a i) x (v i) (u x))⟫| ≤ ‖A‖ * M * ‖u x‖ ^ 2 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ i, |⟪u x, A (fderiv ℝ (a i) x (v i) (u x))⟫|
            ≤ ∑ i, ‖u x‖ * (‖A‖ * (‖fderiv ℝ (a i) x (v i)‖ * ‖u x‖)) :=
              Finset.sum_le_sum fun i _ => (abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left
                  ((fderiv ℝ (a i) x (v i)).le_opNorm _) (norm_nonneg _))) (norm_nonneg _))
          _ = ‖A‖ * (∑ i, ‖fderiv ℝ (a i) x (v i)‖) * ‖u x‖ ^ 2 := by
              rw [Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ => by ring
          _ ≤ _ := by gcongr; exact hM x hx
      have hd : ‖poleSystem t e v A a u x‖ ≤ ‖f x‖ + η * (t x)⁻¹ * ‖u x‖ :=
        (norm_le_norm_add_norm_sub' _ _).trans
          (add_le_add_right (le_of_eq_of_le (norm_sub_rev _ _) (hfu x hx)) _)
      have hX : ⟪poleSystem t e v A a u x, A (u x)⟫ ≤
          (‖f x‖ + η * (t x)⁻¹ * ‖u x‖) * (‖A‖ * ‖u x‖) :=
        (real_inner_le_norm _ _).trans
          (mul_le_mul hd (A.le_opNorm _) (norm_nonneg _) ((norm_nonneg _).trans hd))
      have main := pointwise_pole_le hT (hδ x hx) (norm_nonneg (u x)) (norm_nonneg A) hM0 hlam
        (hm (u x)) (abs_real_inner_le_norm (u x) (A (u x))) hS hX (f := ‖f x‖) hk hk0
      have := mul_le_mul_of_nonneg_left main (Real.rpow_pos_of_pos hT (c - 1)).le
      simp only [N, P, R, Q, w1, w2]
      linarith [this]
    · simp [N, P, R, Q, poleSystem_eq_zero hx, image_eq_zero_of_notMem_tsupport hx, hf0 x hx]
  have key := integral_mono (((iN.const_mul (k / 2)).add iP).sub iR)
    (iQ.const_mul (‖A‖ ^ 2 / (2 * k))) hpt
  simp only [Pi.sub_apply, Pi.add_apply] at key
  rw [integral_sub (f := fun x => k / 2 * N x + P x) ((iN.const_mul (k / 2)).add iP) iR,
    integral_add (iN.const_mul (k / 2)) iP,
    integral_const_mul, integral_const_mul, hid, add_sub_cancel_right] at key
  calc ∫ x, N x ∂μ = 2 / k * (k / 2 * ∫ x, N x ∂μ) := by field_simp
    _ ≤ 2 / k * (‖A‖ ^ 2 / (2 * k) * ∫ x, Q x ∂μ) := by gcongr
    _ = _ := by field_simp

end NahmPole
