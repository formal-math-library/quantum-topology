/-
The coordinates `(z, θ)` and `(s, θ)` of the three-sphere.
-/
import Canon.Lemmas.BranchedCover.ThreeFold.Lifted
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.SphereIsometry
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The axis coordinates of the three-sphere

`axisPoint` is a smooth covering of the complement of the circle `z₂ = 0` by `ℂ × ℝ`, of period
`2π` in the angle; on a strip of width `2π` it is a chart with an explicit inverse.  In the
coordinates `(s, θ)` with `z = 2 cos s` the box `0 < Re s < π`, `|θ| < π / 2` is embedded.

## Main definitions

* `BranchedCover.axisCoords θ₀`: the chart `axisPoint` on `|θ - θ₀| < π`.
* `BranchedCover.coordBox`: the box `0 < Re s < π`, `|θ| < π / 2`.

## Main results

* `BranchedCover.axisPoint_eq_iff`, `BranchedCover.exists_axisPoint_eq`,
  `BranchedCover.isLocalDiffeomorph_axisPoint`.
* `BranchedCover.isLocalDiffeomorphAt_cosPoint`, `BranchedCover.injOn_cosPoint`,
  `BranchedCover.isOpen_image_cosPoint`, `BranchedCover.bijective_mfderiv_cosPoint`.
-/

open Metric Set Function Knot.OpenBook
open scoped Manifold ContDiff

noncomputable section

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

namespace BranchedCover

/-! ### The coordinates `(z, θ)` -/

/-- The length of `(z, e^{iθ})`. -/
theorem pairLength_exp (z : ℂ) (θ : ℝ) :
    pairLength z (Complex.exp (θ * Complex.I)) = Real.sqrt (1 + ‖z‖ ^ 2) := by
  rw [pairLength, Complex.norm_exp_ofReal_mul_I, one_pow, add_comm]

/-- The first complex coordinate in the axis coordinates. -/
theorem z₁_axisPoint (q : ℂ × ℝ) :
    z₁ (axisPoint q).1 = ((Real.sqrt (1 + ‖q.1‖ ^ 2))⁻¹ : ℝ) * q.1 := by
  rw [← pairLength_exp q.1 q.2]
  apply Complex.ext <;> simp [axisPoint, unitPoint, pt]

/-- The second complex coordinate in the axis coordinates. -/
theorem z₂_axisPoint (q : ℂ × ℝ) :
    z₂ (axisPoint q).1 =
      ((Real.sqrt (1 + ‖q.1‖ ^ 2))⁻¹ : ℝ) * Complex.exp (q.2 * Complex.I) := by
  rw [← pairLength_exp q.1 q.2]
  apply Complex.ext <;> simp [axisPoint, unitPoint, pt]

/-- The modulus of the second complex coordinate in the axis coordinates. -/
theorem norm_z₂_axisPoint (q : ℂ × ℝ) :
    ‖z₂ (axisPoint q).1‖ = (Real.sqrt (1 + ‖q.1‖ ^ 2))⁻¹ := by
  rw [z₂_axisPoint, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]

/-- The axis coordinates avoid the circle `z₂ = 0`. -/
theorem z₂_axisPoint_ne_zero (q : ℂ × ℝ) : z₂ (axisPoint q).1 ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_z₂_axisPoint]
  positivity

/-- The coordinate `z` is the quotient of `z₁` by `|z₂|`. -/
theorem z₁_div_norm_z₂_axisPoint (q : ℂ × ℝ) :
    z₁ (axisPoint q).1 / (‖z₂ (axisPoint q).1‖ : ℂ) = q.1 := by
  rw [norm_z₂_axisPoint, z₁_axisPoint, mul_comm, mul_div_assoc, div_self, mul_one]
  exact Complex.ofReal_ne_zero.2 (by positivity)

/-- The direction of `z₂` is the angle. -/
theorem z₂_div_norm_z₂_axisPoint (q : ℂ × ℝ) :
    z₂ (axisPoint q).1 / (‖z₂ (axisPoint q).1‖ : ℂ) = Complex.exp (q.2 * Complex.I) := by
  rw [norm_z₂_axisPoint, z₂_axisPoint, mul_comm, mul_div_assoc, div_self, mul_one]
  exact Complex.ofReal_ne_zero.2 (by positivity)

/-- Two axis coordinates of one point differ by a period of the angle. -/
theorem axisPoint_eq_iff {q q' : ℂ × ℝ} :
    axisPoint q = axisPoint q' ↔ q.1 = q'.1 ∧ ∃ k : ℤ, q'.2 = q.2 + k * (2 * Real.pi) := by
  constructor
  · intro h
    refine ⟨by rw [← z₁_div_norm_z₂_axisPoint q, h, z₁_div_norm_z₂_axisPoint], ?_⟩
    have he : Complex.exp ((q'.2 : ℂ) * Complex.I) = Complex.exp (q.2 * Complex.I) := by
      rw [← z₂_div_norm_z₂_axisPoint q, h, z₂_div_norm_z₂_axisPoint]
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
    refine ⟨k, ?_⟩
    have := congrArg Complex.im hk
    simpa using this
  · rintro ⟨h1, k, hk⟩
    have he : Complex.exp ((q'.2 : ℂ) * Complex.I) = Complex.exp (q.2 * Complex.I) :=
      Complex.exp_eq_exp_iff_exists_int.2 ⟨k, by rw [hk]; push_cast; ring⟩
    obtain ⟨z, θ⟩ := q
    obtain ⟨z', θ'⟩ := q'
    obtain rfl : z = z' := h1
    simp only [axisPoint]
    congr 1
    exact he.symm

/-- The angle has the period `2π`. -/
theorem axisPoint_add_int_mul_two_pi (z : ℂ) (θ : ℝ) (k : ℤ) :
    axisPoint (z, θ + k * (2 * Real.pi)) = axisPoint (z, θ) :=
  (axisPoint_eq_iff (q := (z, θ)) (q' := (z, θ + k * (2 * Real.pi))).2 ⟨rfl, k, rfl⟩).symm

/-- The axis coordinates are smooth. -/
theorem contMDiff_axisPoint : ContMDiff 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ axisPoint := by
  have hden : ContDiff ℝ ∞ fun q : ℂ × ℝ => (Real.sqrt (1 + ‖q.1‖ ^ 2))⁻¹ :=
    ((contDiff_const.add (contDiff_fst.norm_sq ℂ)).sqrt (fun q => by positivity)).inv
      fun q => by positivity
  have hexp : ContDiff ℝ ∞ fun q : ℂ × ℝ => Complex.exp ((q.2 : ℂ) * Complex.I) :=
    (Complex.contDiff_exp (𝕜 := ℝ)).comp
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
  have hf : ContDiff ℝ ∞ fun q : ℂ × ℝ => (axisPoint q).1 := by
    have heq : (fun q : ℂ × ℝ => (axisPoint q).1) = fun q : ℂ × ℝ =>
        (Real.sqrt (1 + ‖q.1‖ ^ 2))⁻¹ • pt q.1 (Complex.exp (q.2 * Complex.I)) := by
      funext q
      simp only [axisPoint, unitPoint, pairLength_exp]
    rw [heq]
    refine hden.smul (contDiff_euclidean.2 fun i => ?_)
    fin_cases i <;> simp only [pt] <;> simp
    · exact Complex.reCLM.contDiff.comp contDiff_fst
    · exact Complex.imCLM.contDiff.comp contDiff_fst
    · exact Real.contDiff_cos.comp contDiff_snd
    · exact Real.contDiff_sin.comp contDiff_snd
  exact hf.contMDiff.codRestrict_sphere fun q => (axisPoint q).2

/-- The axis coordinates are continuous. -/
theorem continuous_axisPoint : Continuous axisPoint :=
  contMDiff_axisPoint.continuous

/-- The inverse of the axis coordinates around the angle `θ₀`. -/
def axisInv (θ₀ : ℝ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℂ × ℝ :=
  (z₁ x.1 / (‖z₂ x.1‖ : ℂ), θ₀ + (z₂ x.1 * Complex.exp (-(θ₀ * Complex.I))).arg)

/-- The complex coordinates of the sphere are smooth. -/
theorem contMDiff_z₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞
    fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => z₁ x.1 := by
  refine ContMDiff.comp (g := z₁) ?_ (contMDiff_coe_sphere (n := 3) (E := EuclideanSpace ℝ (Fin 4)))
  refine ContDiff.contMDiff ?_
  unfold z₁
  exact ((Complex.ofRealCLM.contDiff.comp (contDiff_euclidean.1 contDiff_id 0)).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_euclidean.1 contDiff_id 1)).mul contDiff_const))

/-- The second complex coordinate of the sphere is smooth. -/
theorem contMDiff_z₂ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞
    fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => z₂ x.1 := by
  refine ContMDiff.comp (g := z₂) ?_ (contMDiff_coe_sphere (n := 3) (E := EuclideanSpace ℝ (Fin 4)))
  refine ContDiff.contMDiff ?_
  unfold z₂
  exact ((Complex.ofRealCLM.contDiff.comp (contDiff_euclidean.1 contDiff_id 2)).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_euclidean.1 contDiff_id 3)).mul contDiff_const))

/-- The chart `axisPoint` on the angles within `π` of `θ₀`. -/
def axisCoords (θ₀ : ℝ) : PartialDiffeomorph 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (ℂ × ℝ)
    (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞ where
  toFun := axisPoint
  invFun := axisInv θ₀
  source := univ ×ˢ Ioo (θ₀ - Real.pi) (θ₀ + Real.pi)
  target := {x | z₂ x.1 * Complex.exp (-(θ₀ * Complex.I)) ∈ Complex.slitPlane}
  map_source' := by
    rintro ⟨z, θ⟩ ⟨-, h1, h2⟩
    simp only [mem_ofPred_eq]
    rw [z₂_axisPoint, mul_assoc, ← Complex.exp_add]
    set c := (Real.sqrt (1 + ‖(z, θ).1‖ ^ 2))⁻¹
    have hc : 0 < c := by positivity
    refine Complex.mem_slitPlane_iff_arg.2 ⟨?_, by simp [hc.ne']⟩
    rw [Complex.arg_real_mul _ hc, show (θ : ℂ) * Complex.I + -((θ₀ : ℂ) * Complex.I) =
      ((θ - θ₀ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.arg_exp_mul_I,
      toIocMod_eq_self Real.two_pi_pos |>.2 ⟨by linarith, by linarith⟩]
    intro h
    linarith
  map_target' := by
    intro x hx
    refine ⟨mem_univ _, ?_⟩
    obtain ⟨h1, -⟩ := Complex.mem_slitPlane_iff_arg.1 hx
    have h2 := Complex.neg_pi_lt_arg (z₂ x.1 * Complex.exp (-(θ₀ * Complex.I)))
    have h3 := lt_of_le_of_ne (Complex.arg_le_pi _) h1
    simp only [axisInv, mem_Ioo]
    constructor <;> linarith
  left_inv' := by
    rintro ⟨z, θ⟩ ⟨-, h1, h2⟩
    refine Prod.ext (z₁_div_norm_z₂_axisPoint _) ?_
    simp only [axisInv]
    rw [z₂_axisPoint, mul_assoc, ← Complex.exp_add]
    set c := (Real.sqrt (1 + ‖(z, θ).1‖ ^ 2))⁻¹
    have hc : 0 < c := by positivity
    rw [Complex.arg_real_mul _ hc, show ((z, θ).2 : ℂ) * Complex.I + -((θ₀ : ℂ) * Complex.I) =
      ((θ - θ₀ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.arg_exp_mul_I,
      toIocMod_eq_self Real.two_pi_pos |>.2 ⟨by linarith, by linarith⟩]
    ring
  right_inv' := by
    intro x hx
    set w := z₂ x.1 * Complex.exp (-(θ₀ * Complex.I)) with hw
    have hz : z₂ x.1 ≠ 0 := fun h => Complex.slitPlane_ne_zero hx (by simp [h])
    set r := ‖z₂ x.1‖ with hr
    have hr0 : 0 < r := norm_pos_iff.2 hz
    have hwn : ‖w‖ = r := by
      rw [hw, norm_mul, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hexp : Complex.exp ((θ₀ + w.arg : ℝ) * Complex.I) = z₂ x.1 / r := by
      rw [eq_div_iff (Complex.ofReal_ne_zero.2 hr0.ne'), show ((θ₀ + w.arg : ℝ) : ℂ) * Complex.I =
        θ₀ * Complex.I + w.arg * Complex.I by push_cast; ring, Complex.exp_add, mul_assoc,
        ← hwn, mul_comm (Complex.exp (w.arg * Complex.I)), Complex.norm_mul_exp_arg_mul_I, hw,
        mul_left_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    have hlen : Real.sqrt (1 + ‖z₁ x.1 / (r : ℂ)‖ ^ 2) = r⁻¹ := by
      have hs := sq_add_sq_of_mem_sphere x
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      rw [show 1 + (‖z₁ x.1‖ / r) ^ 2 = r⁻¹ ^ 2 by
        rw [div_pow, inv_pow, eq_comm, inv_eq_one_div, div_eq_iff (by positivity)]
        field_simp
        rw [hr]
        linarith]
      exact Real.sqrt_sq (by positivity)
    refine Subtype.ext (Eq.trans ?_ (pt_z₁_z₂ x.1))
    show (pairLength _ _)⁻¹ • pt (z₁ x.1 / (r : ℂ)) (Complex.exp ((θ₀ + w.arg : ℝ) * Complex.I)) =
      _
    show (pairLength (z₁ x.1 / (r : ℂ)) _)⁻¹ • _ = _
    rw [pairLength_exp, hlen, inv_inv, hexp]
    ext i
    fin_cases i <;> simp [pt] <;> field_simp
  open_source := isOpen_univ.prod isOpen_Ioo
  open_target := Complex.isOpen_slitPlane.preimage
    (contMDiff_z₂.continuous.mul continuous_const)
  contMDiffOn_toFun := contMDiff_axisPoint.contMDiffOn
  contMDiffOn_invFun := by
    intro x hx
    refine ContMDiffAt.contMDiffWithinAt (ContMDiffAt.prodMk_space ?_ ?_)
    · have hz : z₂ x.1 ≠ 0 := fun h => Complex.slitPlane_ne_zero hx (by simp [h])
      refine (ContDiffAt.contMDiffAt ?_).comp x
        ((contMDiff_z₁ x).prodMk_space (contMDiff_z₂ x))
        (g := fun p : ℂ × ℂ => p.1 / (‖p.2‖ : ℂ))
      have hd : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => (‖p.2‖ : ℂ)) (z₁ x.1, z₂ x.1) :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp (z₁ x.1, z₂ x.1)
          (f := fun p : ℂ × ℂ => ‖p.2‖) (contDiffAt_snd.norm ℂ hz)
      simp only [div_eq_mul_inv]
      exact contDiffAt_fst.mul (hd.inv (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)))
    · refine (ContDiffAt.contMDiffAt ?_).comp x (contMDiff_z₂ x)
        (g := fun v : ℂ => θ₀ + (v * Complex.exp (-(θ₀ * Complex.I))).arg)
      refine contDiffAt_const.add ?_
      have h : (fun v : ℂ => (v * Complex.exp (-(θ₀ * Complex.I))).arg) =
          fun v : ℂ => (Complex.log (v * Complex.exp (-(θ₀ * Complex.I)))).im := by
        funext v
        rw [Complex.log_im]
      rw [h]
      exact Complex.imCLM.contDiff.contDiffAt.comp (z₂ x.1)
        (((Complex.contDiffAt_log hx).restrict_scalars ℝ).comp (z₂ x.1)
          (f := fun v : ℂ => v * Complex.exp (-(θ₀ * Complex.I)))
          (contDiffAt_id.mul contDiffAt_const))

/-- The axis coordinates are a local diffeomorphism. -/
theorem isLocalDiffeomorph_axisPoint : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ axisPoint :=
  fun q => ⟨axisCoords q.2, ⟨mem_univ _, by simp [Real.pi_pos]⟩, eqOn_refl _ _⟩

/-- The axis coordinates reach all points off the circle `z₂ = 0`. -/
theorem exists_axisPoint_eq {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : z₂ x.1 ≠ 0) :
    ∃ q, axisPoint q = x := by
  refine ⟨axisInv (z₂ x.1).arg x, (axisCoords (z₂ x.1).arg).right_inv' ?_⟩
  show z₂ x.1 * Complex.exp (-((z₂ x.1).arg * Complex.I)) ∈ Complex.slitPlane
  have h : z₂ x.1 * Complex.exp (-((z₂ x.1).arg * Complex.I)) = (‖z₂ x.1‖ : ℂ) := by
    nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I (z₂ x.1)]
    rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  rw [h]
  exact Complex.ofReal_mem_slitPlane.2 (norm_pos_iff.2 hx)

/-! ### The coordinates `(s, θ)` -/

/-- The box `0 < Re s < π`, `|θ| < π / 2`. -/
def coordBox : Set (ℂ × ℝ) :=
  {q | q.1.re ∈ Ioo 0 Real.pi ∧ q.2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)}

/-- The box is open. -/
theorem isOpen_coordBox : IsOpen coordBox :=
  (isOpen_Ioo.preimage (Complex.continuous_re.comp continuous_fst)).inter
    (isOpen_Ioo.preimage continuous_snd)

/-- The box is convex. -/
theorem convex_coordBox : Convex ℝ coordBox :=
  ((convex_Ioo 0 Real.pi).linear_preimage
      (Complex.reLm.comp (LinearMap.fst ℝ ℂ ℝ))).inter
    ((convex_Ioo _ _).linear_preimage (LinearMap.snd ℝ ℂ ℝ))

/-- The coordinates `(s, θ)` are continuous. -/
theorem continuous_cosPoint : Continuous cosPoint :=
  continuous_axisPoint.comp ((continuous_const.mul (Complex.continuous_cos.comp continuous_fst)
    ).prodMk continuous_snd)

/-- The coordinates `(s, θ)` are smooth. -/
theorem contMDiff_cosPoint : ContMDiff 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ cosPoint :=
  contMDiff_axisPoint.comp (((contDiff_const.mul
    (((Complex.contDiff_cos (n := ∞)).restrict_scalars ℝ).comp contDiff_fst)).prodMk
      contDiff_snd).contMDiff)

/-- The sine does not vanish in the strip `0 < Re s < π`. -/
theorem sin_ne_zero_of_re_mem {s : ℂ} (hs : s.re ∈ Ioo 0 Real.pi) : Complex.sin s ≠ 0 := by
  rw [Complex.sin_ne_zero_iff]
  intro k hk
  have h : s.re = k * Real.pi := by rw [hk]; simp
  obtain ⟨h1, h2⟩ := hs
  rw [h] at h1 h2
  have h3 : (0 : ℝ) < k := pos_of_mul_pos_left h1 Real.pi_pos.le
  have h4 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
  norm_cast at h3 h4
  omega

/-- The cosine is injective in the strip `0 < Re s < π`. -/
theorem injOn_cos_strip : InjOn Complex.cos {s : ℂ | s.re ∈ Ioo 0 Real.pi} := by
  intro s hs t ht h
  obtain ⟨k, hk⟩ := Complex.cos_eq_cos_iff.1 h
  obtain ⟨hs1, hs2⟩ := hs
  obtain ⟨ht1, ht2⟩ := ht
  rcases hk with hk | hk
  · have h1 : t.re = 2 * k * Real.pi + s.re := by rw [hk]; simp
    have h2 : ((k : ℝ)) < 1 := by nlinarith [Real.pi_pos]
    have h3 : (-1 : ℝ) < k := by nlinarith [Real.pi_pos]
    norm_cast at h2 h3
    obtain rfl : k = 0 := by omega
    simpa using hk.symm
  · have h1 : t.re = 2 * k * Real.pi - s.re := by rw [hk]; simp
    have h2 : ((k : ℝ)) < 1 := by nlinarith [Real.pi_pos]
    have h3 : (0 : ℝ) < k := by nlinarith [Real.pi_pos]
    norm_cast at h2 h3
    omega

/-- Off the zeros of the sine the coordinates `(s, θ)` are a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_cosPoint {q : ℂ × ℝ} (hq : Complex.sin q.1 ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ cosPoint q := by
  set T : ℂ × ℝ → ℂ × ℝ := fun q => (2 * Complex.cos q.1, q.2) with hT
  have hTd : ContDiff ℝ ∞ T :=
    (contDiff_const.mul (((Complex.contDiff_cos (n := ∞)).restrict_scalars ℝ).comp contDiff_fst)).prodMk
      contDiff_snd
  have hd : HasFDerivAt T
      (((-(2 * Complex.sin q.1)) • (1 : ℂ →L[ℝ] ℂ)).prodMap (ContinuousLinearMap.id ℝ ℝ)) q := by
    have h1 : HasFDerivAt (fun s : ℂ => 2 * Complex.cos s)
        ((-(2 * Complex.sin q.1)) • (1 : ℂ →L[ℝ] ℂ)) q.1 := by
      have := ((Complex.hasDerivAt_cos q.1).const_mul 2).complexToReal_fderiv
      rwa [mul_neg] at this
    exact (h1.comp q hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have hbij : Bijective (mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) T q) := by
    rw [mfderiv_eq_fderiv, hd.fderiv]
    have h0 : (-(2 * Complex.sin q.1)) ≠ 0 := neg_ne_zero.2 (mul_ne_zero two_ne_zero hq)
    refine ⟨fun a b hab => ?_, fun b => ⟨((-(2 * Complex.sin q.1))⁻¹ * b.1, b.2), ?_⟩⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hab
      exact Prod.ext (mul_left_cancel₀ h0 h1) h2
    · refine Prod.ext ?_ rfl
      show (-(2 * Complex.sin q.1)) * ((-(2 * Complex.sin q.1))⁻¹ * b.1) = b.1
      rw [mul_inv_cancel_left₀ h0]
  have h2 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ T q :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Filter.Eventually.of_forall fun y => hTd.contMDiff y) hbij
  exact IsLocalDiffeomorphAt.comp (hg := isLocalDiffeomorph_axisPoint (T q)) (hf := h2)

/-- The coordinates `(s, θ)` are injective on the box, also with a longer interval of angles. -/
theorem injOn_cosPoint {a : ℝ} :
    InjOn cosPoint ({s : ℂ | s.re ∈ Ioo 0 Real.pi} ×ˢ Ioo (a - Real.pi) (a + Real.pi)) := by
  rintro ⟨s, θ⟩ ⟨hs, hθ⟩ ⟨t, φ⟩ ⟨ht, hφ⟩ h
  obtain ⟨h1, k, hk⟩ := axisPoint_eq_iff.1 h
  obtain ⟨hθ1, hθ2⟩ := hθ
  obtain ⟨hφ1, hφ2⟩ := hφ
  simp only at hk h1 hθ1 hθ2 hφ1 hφ2
  have h2 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
  have h3 : (-1 : ℝ) < k := by nlinarith [Real.pi_pos]
  norm_cast at h2 h3
  obtain rfl : k = 0 := by omega
  exact Prod.ext (injOn_cos_strip hs ht (mul_left_cancel₀ two_ne_zero h1))
    (by simpa using hk.symm)

/-- The coordinates `(s, θ)` are injective on the box. -/
theorem injOn_cosPoint_coordBox : InjOn cosPoint coordBox :=
  (injOn_cosPoint (a := 0)).mono fun q hq => mem_prod.2 ⟨hq.1, mem_Ioo.2
    ⟨by linarith [hq.2.1, Real.pi_pos], by linarith [hq.2.2, Real.pi_pos]⟩⟩

/-- The coordinates `(s, θ)` are a local diffeomorphism on the box. -/
theorem isLocalDiffeomorphAt_cosPoint_of_mem {q : ℂ × ℝ} (hq : q ∈ coordBox) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ cosPoint q :=
  isLocalDiffeomorphAt_cosPoint (sin_ne_zero_of_re_mem hq.1)

/-- The differential of the coordinates `(s, θ)` is bijective in the box. -/
theorem bijective_mfderiv_cosPoint {q : ℂ × ℝ} (hq : q ∈ coordBox) :
    Bijective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) cosPoint q) :=
  ((isLocalDiffeomorphAt_cosPoint_of_mem hq).mfderivToContinuousLinearEquiv
    (by simp)).bijective

/-- Open sets of the box have open images. -/
theorem isOpen_image_cosPoint {U : Set (ℂ × ℝ)} (hU : IsOpen U) (hUB : U ⊆ coordBox) :
    IsOpen (cosPoint '' U) :=
  isOpen_iff_mem_nhds.2 fun _ ⟨q, hq, hqy⟩ => hqy ▸ by
    obtain ⟨Φ, hΦ, heq⟩ := isLocalDiffeomorphAt_cosPoint_of_mem (hUB hq)
    rw [heq hΦ]
    refine Filter.mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_source_inter hU).mem_nhds
      ⟨q, ⟨hΦ, hq⟩, rfl⟩) ?_
    rintro _ ⟨x, ⟨hx, hxU⟩, rfl⟩
    exact ⟨x, hxU, heq hx⟩

end BranchedCover
