/-
A field on the plane along which a saddle function increases and that is flat at the saddle.
-/
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A flat field at a saddle

The function `saddle x = x₁² - x₀²` on the plane increases along the field `crossing` at every point
but the origin, where both the field and its derivative vanish.  The points that flow to the origin
along `-crossing` contain the two crossing lines `x₀ = x₁ / 2` and `x₀ = -x₁ / 2`, so they are no
curve.  Hence a field along which a Morse function increases need not be gradient-like.
-/

open Filter Topology
open scoped ContDiff

noncomputable section

namespace ComplementaryLemmas.CrossingField

/-- The saddle function `x₁² - x₀²` on the plane. -/
def saddle (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x 1 ^ 2 - x 0 ^ 2

/-- The factor that makes the orbits of the field on the lines `x₀ = ± x₁ / 2` complete. -/
def damp (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 - expNegInvGlue (4 / 5 * (x 0 ^ 2 + x 1 ^ 2))

/-- A field on the plane along which `saddle` increases and that is flat at the origin. -/
def crossing (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (4 / 7 * damp x) • !₂[3 * x 1 ^ 2 * x 0 - 5 * x 0 ^ 3, x 1 ^ 3 + 3 * x 1 * x 0 ^ 2]

@[fun_prop]
private theorem contDiff_coord (i : Fin 2) :
    ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => x i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

theorem contDiff_saddle : ContDiff ℝ ∞ saddle := by
  unfold saddle
  fun_prop

theorem contDiff_damp : ContDiff ℝ ∞ damp :=
  contDiff_const.sub (expNegInvGlue.contDiff.comp (by fun_prop))

theorem contDiff_crossing : ContDiff ℝ ∞ crossing := by
  refine (contDiff_const.mul contDiff_damp).smul (contDiff_euclidean.2 fun i => ?_)
  fin_cases i
  · show ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => 3 * x 1 ^ 2 * x 0 - 5 * x 0 ^ 3
    fun_prop
  · show ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => x 1 ^ 3 + 3 * x 1 * x 0 ^ 2
    fun_prop

theorem damp_pos (x : EuclideanSpace ℝ (Fin 2)) : 0 < damp x := by
  rw [damp, sub_pos]
  rcases le_or_gt (4 / 5 * (x 0 ^ 2 + x 1 ^ 2)) 0 with h | h
  · rw [expNegInvGlue.zero_of_nonpos h]
    exact one_pos
  · rw [expNegInvGlue, if_neg h.not_ge, Real.exp_lt_one_iff]
    exact neg_neg_of_pos (inv_pos.2 h)

theorem hasFDerivAt_saddle (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt saddle ((2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) -
      (2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x := by
  have h (i : Fin 2) : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => x i ^ 2)
      ((2 * x i) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
    simpa using (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.pow 2
  exact (h 1).sub (h 0)

/-- The origin is the only critical point of the saddle function. -/
theorem fderiv_saddle_eq_zero_iff (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ saddle x = 0 ↔ x = 0 := by
  rw [(hasFDerivAt_saddle x).fderiv]
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  have h0 := DFunLike.congr_fun h (EuclideanSpace.single 0 1)
  have h1 := DFunLike.congr_fun h (EuclideanSpace.single 1 1)
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1

/-- The saddle function increases along the field off the origin. -/
theorem fderiv_saddle_crossing_pos {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    0 < fderiv ℝ saddle x (crossing x) := by
  have h : fderiv ℝ saddle x (crossing x) = 8 / 7 * damp x * (x 1 ^ 4 + 5 * x 0 ^ 4) := by
    rw [(hasFDerivAt_saddle x).fderiv]
    simp [crossing]
    ring
  rw [h]
  have hx' : 0 < x 1 ^ 4 + 5 * x 0 ^ 4 := by
    by_contra! h
    have h0 : 0 ≤ x 0 ^ 4 := by positivity
    have h1 : 0 ≤ x 1 ^ 4 := by positivity
    have h0' : x 0 = 0 := pow_eq_zero_iff four_ne_zero |>.1 (le_antisymm (by linarith) h0)
    have h1' : x 1 = 0 := pow_eq_zero_iff four_ne_zero |>.1 (le_antisymm (by linarith) h1)
    exact hx (PiLp.ext fun i => by fin_cases i; exacts [h0', h1'])
  have := damp_pos x
  positivity

/-- The field vanishes at the origin. -/
theorem crossing_zero : crossing 0 = 0 := by
  ext i
  fin_cases i <;> simp [crossing]

/-- The derivative of the field vanishes at the origin. -/
theorem hasFDerivAt_crossing_zero :
    HasFDerivAt crossing (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) 0 := by
  have hd := (contDiff_crossing.differentiable (by simp) 0).hasFDerivAt
  suffices h : fderiv ℝ crossing 0 = 0 by rwa [h] at hd
  ext1 v
  have h1 : HasDerivAt (fun t : ℝ => crossing (t • v)) (fderiv ℝ crossing 0 v) 0 := by
    have h2 : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    exact HasFDerivAt.comp_hasDerivAt_of_eq 0 hd h2 (by simp)
  have h3 : (fun t : ℝ => crossing (t • v)) = fun t : ℝ => t • t • t • (4 / 7 * damp (t • v)) •
      !₂[3 * v 1 ^ 2 * v 0 - 5 * v 0 ^ 3, v 1 ^ 3 + 3 * v 1 * v 0 ^ 2] := by
    funext t
    ext i
    fin_cases i <;> simp [crossing] <;> ring
  have h4 : DifferentiableAt ℝ (fun t : ℝ => t • t • (4 / 7 * damp (t • v)) •
      !₂[3 * v 1 ^ 2 * v 0 - 5 * v 0 ^ 3, v 1 ^ 3 + 3 * v 1 * v 0 ^ 2]) 0 := by
    have : Differentiable ℝ damp := contDiff_damp.differentiable (by simp)
    fun_prop
  have h5 := (hasDerivAt_id (0 : ℝ)).smul h4.hasDerivAt
  rw [h3] at h1
  simpa using h1.unique h5

/-- The positive solutions of `s' = -s³ (1 - exp (-1 / s²))`. -/
def orbit (c t : ℝ) : ℝ := (√(Real.log (1 + Real.exp (2 * t + c))))⁻¹

private theorem log_pos' (c t : ℝ) : 0 < Real.log (1 + Real.exp (2 * t + c)) :=
  Real.log_pos (by linarith [Real.exp_pos (2 * t + c)])

theorem orbit_pos (c t : ℝ) : 0 < orbit c t := inv_pos.2 (Real.sqrt_pos.2 (log_pos' c t))

theorem hasDerivAt_orbit (c t : ℝ) : HasDerivAt (orbit c)
    (-(orbit c t ^ 3 * (1 - Real.exp (-(orbit c t ^ 2)⁻¹)))) t := by
  set L := Real.log (1 + Real.exp (2 * t + c)) with hL
  have h0 : 0 < L := log_pos' c t
  have he : 0 < 1 + Real.exp (2 * t + c) := by positivity
  have hs : √L ^ 2 = L := Real.sq_sqrt h0.le
  have h1 : HasDerivAt (fun t => Real.log (1 + Real.exp (2 * t + c)))
      (Real.exp (2 * t + c) * 2 / (1 + Real.exp (2 * t + c))) t := by
    have h2 : HasDerivAt (fun t : ℝ => 2 * t + c) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).add_const c
    exact (h2.exp.const_add 1).log he.ne'
  have h3 := (h1.sqrt h0.ne').inv (Real.sqrt_pos.2 h0).ne'
  refine h3.congr_deriv ?_
  have h4 : Real.exp (-(orbit c t ^ 2)⁻¹) = (1 + Real.exp (2 * t + c))⁻¹ := by
    rw [orbit, ← hL, inv_pow, inv_inv, hs, Real.exp_neg, hL, Real.exp_log he]
  have h5 : √L ≠ 0 := (Real.sqrt_pos.2 h0).ne'
  rw [h4, orbit, ← hL]
  field_simp
  ring

theorem tendsto_orbit (c : ℝ) : Tendsto (orbit c) atTop (𝓝 0) := by
  refine tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp ?_))
  refine tendsto_atTop_add_const_left _ 1 (Real.tendsto_exp_atTop.comp ?_)
  exact tendsto_atTop_add_const_right _ c (tendsto_id.const_mul_atTop two_pos)

theorem exists_orbit_zero {s : ℝ} (hs : 0 < s) : ∃ c, orbit c 0 = s := by
  have h : 0 < Real.exp (s ^ 2)⁻¹ - 1 := by
    rw [sub_pos, Real.one_lt_exp_iff]
    positivity
  refine ⟨Real.log (Real.exp (s ^ 2)⁻¹ - 1), ?_⟩
  rw [orbit, mul_zero, zero_add, Real.exp_log h, add_sub_cancel, Real.log_exp, Real.sqrt_inv,
    inv_inv, Real.sqrt_sq hs.le]

/-- On the two lines `x₀ = ± x₁ / 2` the field is radial. -/
theorem crossing_eq_smul {x : EuclideanSpace ℝ (Fin 2)} (hx : x 0 = x 1 / 2 ∨ x 0 = -(x 1 / 2))
    (h1 : x 1 ≠ 0) :
    crossing x = (x 1 ^ 2 * (1 - Real.exp (-(x 1 ^ 2)⁻¹))) • x := by
  have hd : damp x = 1 - Real.exp (-(x 1 ^ 2)⁻¹) := by
    have h : 4 / 5 * (x 0 ^ 2 + x 1 ^ 2) = x 1 ^ 2 := by
      rcases hx with hx | hx <;> rw [hx] <;> ring
    rw [damp, h, expNegInvGlue, if_neg (show 0 < x 1 ^ 2 by positivity).not_ge]
  rw [crossing, hd]
  ext i
  fin_cases i
  · simp
    rcases hx with hx | hx <;> rw [hx] <;> ring
  · simp
    rcases hx with hx | hx <;> rw [hx] <;> ring

/-- **Two crossing lines flow into the saddle.**  Each point of the lines `x₀ = ± x₁ / 2` lies on a
complete orbit of `-crossing` that tends to the origin. -/
theorem exists_orbit_tendsto {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 0 = x 1 / 2 ∨ x 0 = -(x 1 / 2)) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2), (∀ t, HasDerivAt γ (-crossing (γ t)) t) ∧ γ 0 = x ∧
      Tendsto γ atTop (𝓝 0) := by
  by_cases h1 : x 1 = 0
  · have h0 : x = 0 := PiLp.ext fun i => by
      fin_cases i
      · rcases hx with hx | hx <;> simpa [h1] using hx
      · exact h1
    exact ⟨fun _ => 0, fun t => by simpa [crossing_zero] using hasDerivAt_const t 0, h0.symm,
      tendsto_const_nhds⟩
  have hs : 0 < |x 1| := abs_pos.2 h1
  obtain ⟨c, hc⟩ := exists_orbit_zero hs
  refine ⟨fun t => (orbit c t / |x 1|) • x, fun t => ?_, ?_, ?_⟩
  · have ho := orbit_pos c t
    have hy1 : ((orbit c t / |x 1|) • x) 1 ^ 2 = orbit c t ^ 2 := by
      rw [PiLp.smul_apply, smul_eq_mul, mul_pow, div_pow, sq_abs]
      field_simp
    have hy : ((orbit c t / |x 1|) • x) 1 ≠ 0 := by
      rw [PiLp.smul_apply, smul_eq_mul]
      positivity
    have hl : ((orbit c t / |x 1|) • x) 0 = ((orbit c t / |x 1|) • x) 1 / 2 ∨
        ((orbit c t / |x 1|) • x) 0 = -(((orbit c t / |x 1|) • x) 1 / 2) := by
      simp only [PiLp.smul_apply, smul_eq_mul]
      exact hx.imp (fun h => by rw [h]; ring) fun h => by rw [h]; ring
    refine (((hasDerivAt_orbit c t).div_const |x 1|).smul_const x).congr_deriv ?_
    rw [crossing_eq_smul hl hy, hy1, smul_smul, ← neg_smul]
    congr 1
    ring
  · simp only [hc, div_self hs.ne', one_smul]
  · simpa using ((tendsto_orbit c).div_const |x 1|).smul_const x

end ComplementaryLemmas.CrossingField
