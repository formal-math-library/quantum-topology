import Canon.Lemmas.DiscEmbedding.Grope.Basic
import Canon.Lemmas.DiscEmbedding.Proofs.Dual.TwistModel
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.SmoothDomain
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Collars along a framed circle, turned

The coordinates `(s + i ρ, v)` of a collar wrap about the circle: the point `(1 - ρ) e^(2 π i s)`
of the plane with the normal `v`. In a framed circle `C` the straight collar is `Im z = Im w = 0`;
the turned collar turns `w` by `j s`. The rim model is a thickened annulus which is the turned
collar for small `ρ` and is the straight collar with turned fibre above a given height.

## Main definitions and results

* `DiscEmbedding.turnCircle j C`: the framed circle `C` turned `j` times.
* `DiscEmbedding.rimModel j ε C`: the model.
* `DiscEmbedding.IsTube.isLocalDiffeomorphAt_rimModel`: it is a local diffeomorphism along the
  punctured plane.
-/

open Set Filter Function Metric Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

/-- The framed circle turned `j` times. -/
def turnCircle {M : Type*} (j : ℤ) (C : ℂ × ℂ → M) (p : ℂ × ℂ) : M :=
  C (p.1, Complex.exp ((2 * Real.pi * (j * p.1.re) : ℝ) * Complex.I) * p.2)

/-- The circle turned no times is the circle. -/
@[simp]
theorem turnCircle_zero {M : Type*} (C : ℂ × ℂ → M) : turnCircle 0 C = C :=
  funext fun p => by simp [turnCircle]

/-- The exchange of the height of a collar with the first normal coordinate. -/
def collarSwap : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (⟨p.1.re, p.2.re⟩, ⟨p.1.im, p.2.im⟩)
      invFun := fun p => (⟨p.1.re, p.2.re⟩, ⟨p.1.im, p.2.im⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun c p => Prod.ext (Complex.ext (by simp) (by simp))
        (Complex.ext (by simp) (by simp))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

@[simp] theorem collarCoord_apply (p : ℂ × ℂ) :
    collarSwap p = (⟨p.1.re, p.2.re⟩, ⟨p.1.im, p.2.im⟩) := rfl

/-- The wrapping of collar coordinates about the circle. -/
def rimExp (p : ℂ × ℂ) : ℂ × ℂ :=
  (((1 - p.1.im : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * p.1.re : ℝ) * Complex.I), p.2)

/-- A map of collar coordinates read about the circle. -/
def rimMap {M : Type*} (Γ : ℂ × ℂ → M) (z : ℂ × ℂ) : M :=
  Γ (⟨Complex.arg z.1 / (2 * Real.pi), 1 - ‖z.1‖⟩, z.2)

/-- The turn of collar coordinates, tilting from the height to the fibre. -/
def rimTwist (j : ℤ) : ℝ → ℂ × ℂ → ℂ × ℂ := angleTwist fun s => 2 * Real.pi * (j * s)

/-- The rim model. -/
def rimModel {M : Type*} (j : ℤ) (ε : ℝ) (C : ℂ × ℂ → M) : ℂ × ℂ → M :=
  rimMap fun p => C (collarSwap (rimTwist j ε p))

/-- The turn of the fibre which the rim model makes above the height. -/
def rimPhase (j : ℤ) (x : ℂ) : ℂ := (x / (‖x‖ : ℂ)) ^ (-j)

theorem contDiff_rimAngle (j : ℤ) : ContDiff ℝ ∞ fun s : ℝ => 2 * Real.pi * (j * s) := by fun_prop

theorem contDiff_rimExp : ContDiff ℝ ∞ rimExp := by
  have him : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1.im := Complex.imCLM.contDiff.comp contDiff_fst
  have hre : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub him)).mul
    ((Complex.contDiff_exp (𝕜 := ℝ)).comp ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul hre)).mul contDiff_const))).prodMk contDiff_snd

theorem rimTwist_add_one (j : ℤ) (ε : ℝ) (p : ℂ × ℂ) :
    rimTwist j ε (p.1 + 1, p.2) = ((rimTwist j ε p).1 + 1, (rimTwist j ε p).2) := by
  have h1 : Real.cos (2 * Real.pi * (j * (p.1.re + 1))) = Real.cos (2 * Real.pi * (j * p.1.re)) := by
    rw [show 2 * Real.pi * (j * (p.1.re + 1)) = 2 * Real.pi * (j * p.1.re) + j * (2 * Real.pi) by
      ring, Real.cos_add_int_mul_two_pi]
  have h2 : Real.sin (2 * Real.pi * (j * (p.1.re + 1))) = Real.sin (2 * Real.pi * (j * p.1.re)) := by
    rw [show 2 * Real.pi * (j * (p.1.re + 1)) = 2 * Real.pi * (j * p.1.re) + j * (2 * Real.pi) by
      ring, Real.sin_add_int_mul_two_pi]
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
    simp [rimTwist, angleTwist, tiltedTurn, h1, h2]

/-- Below a third of the height the turn is that of the framed circle. -/
theorem rimTwist_of_le (j : ℤ) {ε : ℝ} (hε : 0 < ε) {p : ℂ × ℂ} (hp : p.1.im ≤ ε / 3) :
    rimTwist j ε p = collarSwap ((collarSwap p).1,
      Complex.exp ((2 * Real.pi * (j * p.1.re) : ℝ) * Complex.I) * (collarSwap p).2) := by
  simp only [rimTwist, angleTwist, tiltedTurn, twistTilt_eq_zero hε hp, Real.cos_zero,
    Real.sin_zero, collarCoord_apply]
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
    simp [Complex.exp_re, Complex.exp_im, add_comm]

/-- Above the height only the fibre is turned. -/
theorem rimTwist_of_ge (j : ℤ) {ε : ℝ} (hε : 0 < ε) {p : ℂ × ℂ} (hp : 2 * ε / 3 ≤ p.1.im) :
    rimTwist j ε p =
      (p.1, Complex.exp ((-(2 * Real.pi * (j * p.1.re)) : ℝ) * Complex.I) * p.2) := by
  have hφ : twistTilt ε p.1.im = Real.pi / 2 := by
    rw [twistTilt, Real.smoothTransition.one_of_one_le, mul_one]
    rw [le_sub_iff_add_le, le_div_iff₀ hε]
    linarith
  simp only [rimTwist, angleTwist, tiltedTurn, hφ, Real.cos_pi_div_two, Real.sin_pi_div_two]
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
    simp [Complex.exp_re, Complex.exp_im] <;> ring

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

namespace IsTube

variable {C : ℂ × ℂ → M}

theorem periodic (hC : IsTube J circlePeriods C) (p : ℂ × ℂ) : C (p.1 + 1, p.2) = C p :=
  (hC.eq_iff _ _).2 ⟨rfl, by
    simp only [circlePeriods, AddSubgroup.mem_zmultiples_iff]
    exact ⟨-1, by simp⟩⟩

/-- The collar coordinates of the model are periodic. -/
theorem periodic_rimTwist (hC : IsTube J circlePeriods C) (j : ℤ) (ε : ℝ) (p : ℂ × ℂ) :
    C (collarSwap (rimTwist j ε (p.1 + 1, p.2))) = C (collarSwap (rimTwist j ε p)) := by
  rw [rimTwist_add_one]
  refine Eq.trans (congrArg C ?_) (hC.periodic (collarSwap (rimTwist j ε p)))
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp

end IsTube

variable {Γ : ℂ × ℂ → M}

omit [TopologicalSpace M] [ChartedSpace HM M] in
/-- Periodicity by whole numbers. -/
theorem apply_add_intCast (hΓ : ∀ p, Γ (p.1 + 1, p.2) = Γ p) (n : ℤ) (p : ℂ × ℂ) :
    Γ (p.1 + n, p.2) = Γ p := by
  have h : Periodic (fun u : ℂ => Γ (u, p.2)) 1 := fun u => hΓ (u, p.2)
  simpa using h.int_mul n p.1

omit [TopologicalSpace M] [ChartedSpace HM M] in
/-- Reading about the circle undoes wrapping. -/
theorem rimMap_rimExp (hΓ : ∀ p, Γ (p.1 + 1, p.2) = Γ p) {p : ℂ × ℂ} (hp : p.1.im < 1) :
    rimMap Γ (rimExp p) = Γ p := by
  have hr : 0 < 1 - p.1.im := by linarith
  have hn : ‖((1 - p.1.im : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * p.1.re : ℝ) * Complex.I)‖ =
      1 - p.1.im := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
  simp only [rimMap, rimExp, hn, Complex.arg_real_mul _ hr, Complex.arg_exp_mul_I]
  obtain ⟨n, hn'⟩ : ∃ n : ℤ, toIocMod Real.two_pi_pos (-Real.pi) (2 * Real.pi * p.1.re) =
      2 * Real.pi * p.1.re + n * (2 * Real.pi) :=
    ⟨-toIocDiv Real.two_pi_pos (-Real.pi) (2 * Real.pi * p.1.re), by
      rw [← self_sub_toIocDiv_zsmul, zsmul_eq_mul]; push_cast; ring⟩
  rw [hn', ← apply_add_intCast hΓ n p]
  refine congrArg Γ (Prod.ext (Complex.ext ?_ ?_) rfl)
  · simp only [Complex.add_re, Complex.intCast_re]
    field_simp
  · simp

/-- A branch of the collar coordinates about a point off the axis. -/
theorem exists_rimBranch {z : ℂ × ℂ} (hz : z.1 ≠ 0) :
    ∃ κ : ℂ × ℂ → ℂ × ℂ, (∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ κ y) ∧
      (κ z).1.im < 1 ∧ ∀ᶠ y in 𝓝 z, rimExp (κ y) = y ∧ (κ y).1.im < 1 := by
  set s₀ := Complex.arg z.1 / (2 * Real.pi) with hs₀
  set κ : ℂ × ℂ → ℂ × ℂ := fun y =>
    (Complex.equivRealProdCLM.symm
      (s₀ + (Complex.log (y.1 / z.1)).im / (2 * Real.pi), 1 - ‖y.1‖), y.2) with hκ
  have hev : ∀ᶠ y in 𝓝 z, y.1 ≠ 0 ∧ y.1 / z.1 ∈ Complex.slitPlane := by
    have h1 : Tendsto (fun y : ℂ × ℂ => y.1 / z.1) (𝓝 z) (𝓝 1) :=
      (continuous_fst.div_const z.1).tendsto' _ _ (div_self hz)
    exact (continuous_fst.continuousAt.eventually_ne hz).and
      (h1.eventually (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane))
  have him : ∀ y : ℂ × ℂ, (κ y).1.im = 1 - ‖y.1‖ := fun y => by simp [hκ]
  refine ⟨κ, hev.mono fun y hy => ?_, by rw [him]; simpa using hz, hev.mono fun y hy =>
    ⟨?_, by rw [him]; simpa using hy.1⟩⟩
  · refine ContDiffAt.prodMk (Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp y ?_)
      contDiffAt_snd
    exact (contDiffAt_const.add ((Complex.imCLM.contDiff.contDiffAt.comp y
      (((Complex.contDiffAt_log (n := ∞) hy.2).restrict_scalars ℝ).comp y
        (contDiffAt_fst.div_const _))).div_const _)).prodMk
      (contDiffAt_const.sub (contDiffAt_fst.norm ℝ hy.1))
  · have hn : (‖y.1‖ : ℂ) = ((1 - (κ y).1.im : ℝ) : ℂ) := by rw [him]; norm_num
    refine Prod.ext ?_ rfl
    show ((1 - (κ y).1.im : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * (κ y).1.re : ℝ) * Complex.I) = y.1
    rw [← hn, show (2 * Real.pi * (κ y).1.re : ℝ) = Complex.arg z.1 + Complex.arg (y.1 / z.1) by
      simp [hκ, hs₀, Complex.log_im]; field_simp,
      Complex.ofReal_add, add_mul, Complex.exp_add]
    have h1 := Complex.norm_mul_exp_arg_mul_I z.1
    have h2 := Complex.norm_mul_exp_arg_mul_I (y.1 / z.1)
    calc (‖y.1‖ : ℂ) * (Complex.exp ((Complex.arg z.1 : ℂ) * Complex.I) *
          Complex.exp ((Complex.arg (y.1 / z.1) : ℂ) * Complex.I))
        = ((‖z.1‖ : ℂ) * Complex.exp ((Complex.arg z.1 : ℂ) * Complex.I)) *
          ((‖y.1 / z.1‖ : ℂ) * Complex.exp ((Complex.arg (y.1 / z.1) : ℂ) * Complex.I)) := by
          have : (‖z.1‖ : ℂ) ≠ 0 := by simpa using hz
          rw [norm_div, Complex.ofReal_div]
          field_simp
      _ = y.1 := by rw [h1, h2, mul_div_cancel₀ _ hz]

/-- Read about the circle a periodic map is smooth off the axis. -/
theorem contMDiffAt_rimMap (hΓ : ∀ p, Γ (p.1 + 1, p.2) = Γ p)
    (hs : ∀ p, ContMDiffAt 𝓘(ℝ, ℂ × ℂ) J ∞ Γ p) {z : ℂ × ℂ} (hz : z.1 ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ) J ∞ (rimMap Γ) z := by
  obtain ⟨κ, hκ, -, hexp⟩ := exists_rimBranch hz
  refine ((hs (κ z)).comp z hκ.self_of_nhds.contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hexp] with y hy
  conv_lhs => rw [← hy.1, rimMap_rimExp hΓ hy.2]
  rfl

/-- Read about the circle a periodic map keeps a bijective differential. -/
theorem bijective_mfderiv_rimMap [FiniteDimensional ℝ EM] (hdim : finrank ℝ EM = 4)
    (hΓ : ∀ p, Γ (p.1 + 1, p.2) = Γ p) (hs : ∀ p, ContMDiffAt 𝓘(ℝ, ℂ × ℂ) J ∞ Γ p)
    {p : ℂ × ℂ} (hp : p.1.im < 1) (hb : Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) J Γ p)) :
    Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) J (rimMap Γ) (rimExp p)) := by
  have hne : (rimExp p).1 ≠ 0 := mul_ne_zero (by
    simp only [ne_eq, Complex.ofReal_eq_zero]; linarith) (Complex.exp_ne_zero _)
  have hev : Γ =ᶠ[𝓝 p] rimMap Γ ∘ rimExp := by
    filter_upwards [(Complex.continuous_im.comp continuous_fst).continuousAt.preimage_mem_nhds
      (isOpen_Iio.mem_nhds hp)] with q hq using (rimMap_rimExp hΓ hq).symm
  rw [hev.mfderiv_eq, mfderiv_comp p
    ((contMDiffAt_rimMap hΓ hs hne).mdifferentiableAt (by simp))
    (contDiff_rimExp.differentiable (by simp) p).mdifferentiableAt] at hb
  have hsurj : Surjective (mfderiv 𝓘(ℝ, ℂ × ℂ) J (rimMap Γ) (rimExp p)) :=
    Surjective.of_comp hb.2
  refine ⟨?_, hsurj⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [hdim, Complex.finrank_real_complex])
    (f := ((show (ℂ × ℂ) →L[ℝ] EM from mfderiv 𝓘(ℝ, ℂ × ℂ) J (rimMap Γ) (rimExp p)) :
      (ℂ × ℂ) →ₗ[ℝ] EM))).2 hsurj

theorem rimTwist_zero (ε : ℝ) (p : ℂ × ℂ) : rimTwist 0 ε p = p := by
  have h1 := Real.sin_sq_add_cos_sq (twistTilt ε p.1.im)
  simp only [rimTwist, angleTwist, tiltedTurn, Int.cast_zero, zero_mul, mul_zero, Real.cos_zero,
    Real.sin_zero]
  refine Prod.ext (Complex.ext rfl ?_) (Complex.ext ?_ ?_)
  · linear_combination p.1.im * h1
  · linear_combination p.2.re * h1
  · ring

/-- At the origin the turn is the identity to first order. -/
theorem fderiv_rimTwist_zero (j : ℤ) {ε : ℝ} (hε : 0 < ε) :
    fderiv ℝ (rimTwist j ε) 0 = ContinuousLinearMap.id ℝ (ℂ × ℂ) := by
  set e : ℂ × ℂ → ℂ := fun p => Complex.exp ((2 * Real.pi * (j * p.1.re) : ℝ) * Complex.I)
  have he : ContDiff ℝ ∞ e := (Complex.contDiff_exp (𝕜 := ℝ)).comp
    ((Complex.ofRealCLM.contDiff.comp ((contDiff_rimAngle j).comp
      (Complex.reCLM.contDiff.comp contDiff_fst))).mul contDiff_const)
  have h1 : HasFDerivAt (fun p : ℂ × ℂ => (p.1, e p * p.2))
      (ContinuousLinearMap.id ℝ (ℂ × ℂ)) 0 := by
    refine ((hasFDerivAt_fst (𝕜 := ℝ)).prodMk (((he.differentiable (by simp)) 0).hasFDerivAt.mul
      (hasFDerivAt_snd (𝕜 := ℝ)))).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp [e]
  set P : ℂ × ℂ →L[ℝ] ℂ × ℂ := (collarSwap : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ).toContinuousLinearMap with hP
  have h2 : HasFDerivAt (fun p => P (((P p).1), e (P p) * (P p).2))
      (P.comp ((ContinuousLinearMap.id ℝ (ℂ × ℂ)).comp P)) 0 := by
    refine P.hasFDerivAt.comp _ (HasFDerivAt.comp (g := fun p : ℂ × ℂ => (p.1, e p * p.2)) _ ?_
      P.hasFDerivAt)
    rw [map_zero]
    exact h1
  refine (h2.congr_of_eventuallyEq ?_).fderiv.trans ?_
  · filter_upwards [(Complex.continuous_im.comp continuous_fst).continuousAt.preimage_mem_nhds
      (isOpen_Iio.mem_nhds (show ((0 : ℂ × ℂ).1).im < ε / 3 by simp; linarith))] with p hp
    rw [rimTwist_of_le j hε (le_of_lt hp)]
    simp [hP, e]
  · exact ContinuousLinearMap.ext fun v => by simp [hP]

/-- The wrapping preserves every orientation of the coordinates at the origin. -/
theorem preservesAt_rimExp (ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν) rimExp 0 := by
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos ν ?_
  set L : ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun u => ((2 * Real.pi * u.re : ℝ) : ℂ) * Complex.I - (u.im : ℂ)
      map_add' := fun a b => by simp; ring
      map_smul' := fun c a => by simp; ring }
  have h1 : HasFDerivAt
      (fun u : ℂ => ((1 - u.im : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * u.re : ℝ) * Complex.I))
      L.toContinuousLinearMap 0 := by
    refine (((Complex.ofRealCLM.hasFDerivAt.comp (0 : ℂ)
      (Complex.imCLM.hasFDerivAt.const_sub 1)).mul
      (((Complex.ofRealCLM.hasFDerivAt.comp (0 : ℂ)
        (Complex.reCLM.hasFDerivAt.const_mul (2 * Real.pi))).mul_const Complex.I).cexp))
        ).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun u => ?_
    simp [L]
    ring
  have h2 : fderiv ℝ rimExp 0 = L.toContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ ℂ) :=
    (HasFDerivAt.prodMap (0 : ℂ × ℂ) h1 (hasFDerivAt_id (0 : ℂ))).fderiv
  rw [h2]
  show 0 < LinearMap.det (L.prodMap (LinearMap.id : ℂ →ₗ[ℝ] ℂ))
  rw [LinearMap.det_prodMap, LinearMap.det_id, mul_one,
    ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, L, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
    Real.pi_pos]

namespace IsTube

variable {C : ℂ × ℂ → M}

theorem rimModel_rimExp (hC : IsTube J circlePeriods C) (j : ℤ) (ε : ℝ) {p : ℂ × ℂ}
    (hp : p.1.im < 1) : rimModel j ε C (rimExp p) = C (collarSwap (rimTwist j ε p)) :=
  rimMap_rimExp (Γ := fun p => C (collarSwap (rimTwist j ε p)))
    (hC.periodic_rimTwist j ε) hp

/-- Below a third of the height the model is the turned circle. -/
theorem rimModel_of_le (hC : IsTube J circlePeriods C) (j : ℤ) {ε : ℝ} (hε : 0 < ε) {p : ℂ × ℂ}
    (hp : p.1.im ≤ ε / 3) (hp1 : p.1.im < 1) :
    rimModel j ε C (rimExp p) = turnCircle j C (collarSwap p) := by
  rw [hC.rimModel_rimExp j ε hp1, rimTwist_of_le j hε hp]
  rfl

omit [TopologicalSpace M] in
/-- Above the height the model is the straight collar with turned fibre. -/
theorem rimModel_of_ge (j : ℤ) {ε : ℝ} (hε : 0 < ε) {z : ℂ × ℂ} (hz : z.1 ≠ 0)
    (hh : 2 * ε / 3 ≤ 1 - ‖z.1‖) :
    rimModel j ε C z = rimModel 0 ε C (z.1, rimPhase j z.1 * z.2) := by
  simp only [rimModel, rimMap, rimTwist_zero]
  rw [rimTwist_of_ge j hε hh]
  have h1 : z.1 / (‖z.1‖ : ℂ) = Complex.exp ((Complex.arg z.1 : ℂ) * Complex.I) := by
    rw [div_eq_iff (by simpa using hz), mul_comm, Complex.norm_mul_exp_arg_mul_I]
  refine congrArg (fun v => C (collarSwap (_, v * z.2))) ?_
  rw [rimPhase, h1, ← Complex.exp_int_mul]
  refine congrArg Complex.exp ?_
  push_cast
  field_simp

omit [TopologicalSpace M] in
/-- The core of the model stays as far from the circle as it is high. -/
theorem rimModel_core (j : ℤ) (ε : ℝ) (x : ℂ) :
    ∃ q : ℂ × ℂ, rimModel j ε C (x, 0) = C q ∧
      q.1.re = Complex.arg x / (2 * Real.pi) ∧ |q.1.im| ≤ |1 - ‖x‖| ∧ ‖q.2‖ ≤ |1 - ‖x‖| := by
  set p : ℂ × ℂ := (⟨Complex.arg x / (2 * Real.pi), 1 - ‖x‖⟩, 0)
  refine ⟨collarSwap (rimTwist j ε p), rfl, rfl, ?_⟩
  have h := sq_add_normSq_angleTwist (fun s => 2 * Real.pi * (j * s)) ε p
  set y := angleTwist (fun s => 2 * Real.pi * (j * s)) ε p with hy
  simp only [p, Complex.normSq_apply, map_zero, add_zero] at h
  constructor
  · refine sq_le_sq.1 ?_
    show y.2.re ^ 2 ≤ _
    nlinarith [sq_nonneg y.1.im, mul_self_nonneg y.2.im]
  · rw [← abs_norm]
    refine sq_le_sq.1 ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    show y.1.im * y.1.im + y.2.im * y.2.im ≤ _
    nlinarith [mul_self_nonneg y.2.re]

variable (hC : IsTube J circlePeriods C)
include hC

theorem contMDiffAt_collar (j : ℤ) (ε : ℝ) (p : ℂ × ℂ) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ) J ∞ (fun p => C (collarSwap (rimTwist j ε p))) p :=
  hC.contMDiff.contMDiffAt.comp p
    (collarSwap.contDiff.comp (contDiff_angleTwist (contDiff_rimAngle j) ε)).contMDiff.contMDiffAt

theorem contMDiffAt_rimModel (j : ℤ) (ε : ℝ) {z : ℂ × ℂ} (hz : z.1 ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ) J ∞ (rimModel j ε C) z :=
  contMDiffAt_rimMap (hC.periodic_rimTwist j ε) (hC.contMDiffAt_collar j ε) hz

variable [FiniteDimensional ℝ EM] [IsManifold J ∞ M] (hdim : finrank ℝ EM = 4) {j : ℤ} {ε : ℝ} (hε : 0 < ε)
include hdim hε

/-- The model is a local diffeomorphism along the punctured plane. -/
theorem isLocalDiffeomorphAt_rimModel {x : ℂ} (hx : x ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ (rimModel j ε C) (x, 0) := by
  obtain ⟨κ, -, hκ, hexp⟩ := exists_rimBranch (z := ((x, 0) : ℂ × ℂ)) hx
  obtain ⟨he, -⟩ := hexp.self_of_nhds
  have h0 : (κ (x, 0)).2 = 0 := congrArg Prod.snd he
  set Q : ℂ × ℂ → ℂ × ℂ := fun p => collarSwap (rimTwist j ε p)
  have hQ : Bijective (fderiv ℝ Q (κ (x, 0))) := by
    rw [show Q = collarSwap ∘ rimTwist j ε from rfl, collarSwap.comp_fderiv,
      show κ (x, 0) = ((κ (x, 0)).1, 0) from Prod.ext rfl h0]
    have hi := injective_fderiv_angleTwist (α := fun s => 2 * Real.pi * (j * s)) hε
      (contDiff_rimAngle j) (κ (x, 0)).1
    exact collarSwap.bijective.comp ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
  have hb : Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) J (C ∘ Q) (κ (x, 0))) := by
    have hQd : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) Q (κ (x, 0)) :=
      ((collarSwap.contDiff.comp (contDiff_angleTwist (contDiff_rimAngle j) ε)).differentiable
        (by simp) _).mdifferentiableAt
    rw [mfderiv_comp _ (hC.contMDiff.mdifferentiableAt (by simp)) hQd, mfderiv_eq_fderiv]
    exact (hC.bijective_mfderiv _).comp hQ
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ ?_
  · filter_upwards [(continuous_fst.continuousAt.eventually_ne hx :
      ∀ᶠ y : ℂ × ℂ in 𝓝 (x, 0), y.1 ≠ 0)] with y hy
    exact hC.contMDiffAt_rimModel j ε hy
  · have := bijective_mfderiv_rimMap (J := J) hdim (hC.periodic_rimTwist j ε)
      (hC.contMDiffAt_collar j ε) hκ hb
    rwa [he] at this

/-- The model has the sign of the straight collar. -/
theorem preservesAt_rimModel (o : Manifold.Orientation J M)
    {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))}
    (hpos : (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o (C ∘ collarSwap) 0)
    {x : ℂ} (hx : x ≠ 0) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o (rimModel j ε C) (x, 0) := by
  have hconn : IsPreconnected ({(0 : ℂ)}ᶜ ×ˢ ({0} : Set ℂ)) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex]) 0
      ).isPreconnected.prod isPreconnected_singleton
  refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
    (n := ∞) (by simp) hconn (fun z hz => ?_) (x₀ := ((1 : ℂ), (0 : ℂ)))
    ⟨one_ne_zero, rfl⟩ ?_ ⟨hx, rfl⟩
  · rw [show z = (z.1, 0) from Prod.ext rfl hz.2]
    exact hC.isLocalDiffeomorphAt_rimModel hdim hε hz.1
  set Q : ℂ × ℂ → ℂ × ℂ := rimTwist j ε
  have hQd : DifferentiableAt ℝ Q 0 :=
    (contDiff_angleTwist (contDiff_rimAngle j) ε).differentiable (by simp) 0
  have hQ0 : Q 0 = 0 := by simp [Q, rimTwist, angleTwist, tiltedTurn]; rfl
  have hΓ : (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o
      ((C ∘ collarSwap) ∘ Q) 0 := by
    refine Manifold.Orientation.PreservesAt.comp (by rwa [hQ0])
      (Manifold.Orientation.preservesAt_ofModel_of_det_pos ν ?_) ?_ hQd.mdifferentiableAt
    · rw [fderiv_rimTwist_zero j hε]
      show 0 < LinearMap.det LinearMap.id
      simp
    · exact ((hC.contMDiff.comp collarSwap.contDiff.contMDiff).mdifferentiable (by simp)) _
  have hE : rimExp 0 = ((1 : ℂ), (0 : ℂ)) := by simp [rimExp]
  rw [← hE]
  refine Manifold.Orientation.PreservesAt.of_comp_right (preservesAt_rimExp ν) ?_ ?_
    (contDiff_rimExp.differentiable (by simp) 0).mdifferentiableAt
  · refine hΓ.congr_of_eventuallyEq ?_
    filter_upwards [(Complex.continuous_im.comp continuous_fst).continuousAt.preimage_mem_nhds
      (isOpen_Iio.mem_nhds (show ((0 : ℂ × ℂ).1).im < (1 : ℝ) by simp))] with p hp
    exact (hC.rimModel_rimExp j ε hp).symm
  · exact (hC.contMDiffAt_rimModel j ε (by simp [hE])).mdifferentiableAt (by simp)

end IsTube

end DiscEmbedding
