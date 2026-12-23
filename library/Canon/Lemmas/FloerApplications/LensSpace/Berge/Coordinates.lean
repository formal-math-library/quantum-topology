/-
Torus coordinates on a lens space.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Berge.Curve
import Canon.Lemmas.Knot.TubeOrientation
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.RadialCollar
import Canon.Lemmas.Manifold3.LensSpace.Oriented
import Canon.Manifold3.OrientedLensSpace

/-!
# Torus coordinates on a lens space

A point of the unit sphere of `ℂ²` off the two circles `z = 0`, `w = 0` is
`(√((1+v)/2) e^{iA}, √((1-v)/2) e^{iB})` with `v = |z|² - |w|²` in `(-1, 1)`.  Composed with the
projection onto `L(p, q)` two triples give the same point exactly when they differ by a translation
`(0, 2π M/p, 2π (q M + p c)/p)`.

## Main definitions

* `FarFloer.LensBerge.point`: the point of the sphere with given coordinates.
* `FarFloer.LensBerge.hgt`: the function `|z|² - |w|²`.
* `FarFloer.LensBerge.Projection`: an orientation preserving projection of the real sphere onto
  `L(p, q)`.

## Main results

* `FarFloer.LensBerge.Projection.eq_iff_exists`: when two triples give the same point.
* `FarFloer.LensBerge.preservesAt_point_comp`: a map given in these coordinates preserves
  orientation where its Jacobian is positive.
-/

open Set Metric Real
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.LensBerge

attribute [local instance] Manifold3.finrank_real_complexPlane_eq_three_add_one

/-- The real unit sphere of dimension three. -/
abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The first complex coordinate. -/
def zc (x : EuclideanSpace ℝ (Fin 4)) : ℂ := ⟨x 0, x 1⟩

/-- The second complex coordinate. -/
def wc (x : EuclideanSpace ℝ (Fin 4)) : ℂ := ⟨x 2, x 3⟩

/-- The first complex coordinate is continuous. -/
theorem continuous_zc : Continuous zc :=
  Complex.equivRealProdCLM.symm.continuous.comp
    ((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 4) => x 0).prodMk (by fun_prop))

/-- The second complex coordinate is continuous. -/
theorem continuous_wc : Continuous wc :=
  Complex.equivRealProdCLM.symm.continuous.comp
    ((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 4) => x 2).prodMk (by fun_prop))

/-- The two complex coordinates determine the point. -/
theorem ext_zc_wc {x y : S3} (hz : zc x = zc y) (hw : wc x = wc y) : x = y := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  · exact congrArg Complex.re hz
  · exact congrArg Complex.im hz
  · exact congrArg Complex.re hw
  · exact congrArg Complex.im hw

/-- On the sphere the squares of the moduli of the two coordinates add up to one. -/
theorem normSq_zc_add (x : S3) : Complex.normSq (zc x) + Complex.normSq (wc x) = 1 := by
  have h : ‖(x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere x, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  simp only [zc, wc, Complex.normSq_mk]
  linarith [h, sq ((x : EuclideanSpace ℝ (Fin 4)) 0), sq ((x : EuclideanSpace ℝ (Fin 4)) 1),
    sq ((x : EuclideanSpace ℝ (Fin 4)) 2), sq ((x : EuclideanSpace ℝ (Fin 4)) 3)]

/-- The function `|z|² - |w|²` on the sphere. -/
def hgt (x : S3) : ℝ := Complex.normSq (zc x) - Complex.normSq (wc x)

/-- The height is smooth. -/
theorem contMDiff_hgt : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ hgt := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 4) =>
      y 0 * y 0 + y 1 * y 1 - (y 2 * y 2 + y 3 * y 3) := by fun_prop
  have he : hgt = (fun y : EuclideanSpace ℝ (Fin 4) =>
      y 0 * y 0 + y 1 * y 1 - (y 2 * y 2 + y 3 * y 3)) ∘ Subtype.val := by
    funext x
    simp [hgt, zc, wc, Complex.normSq_mk]
  rw [he]
  exact h.contMDiff.comp contMDiff_coe_sphere

/-- The modulus of the first coordinate at the height `v`. -/
def radiusZ (v : ℝ) : ℝ := √((1 + v) / 2)

/-- The modulus of the second coordinate at the height `v`. -/
def radiusW (v : ℝ) : ℝ := √((1 - v) / 2)

/-- The square of the first modulus. -/
theorem sq_radiusZ {v : ℝ} (hv : -1 ≤ v) : radiusZ v ^ 2 = (1 + v) / 2 :=
  Real.sq_sqrt (by linarith)

/-- The square of the second modulus. -/
theorem sq_radiusW {v : ℝ} (hv : v ≤ 1) : radiusW v ^ 2 = (1 - v) / 2 :=
  Real.sq_sqrt (by linarith)

/-- The first modulus grows with the height. -/
theorem hasDerivAt_radiusZ {v : ℝ} (hv : -1 < v) :
    HasDerivAt radiusZ (1 / (4 * radiusZ v)) v := by
  have h : HasDerivAt (fun t : ℝ => (1 + t) / 2) (1 / 2) v :=
    ((hasDerivAt_id v).const_add 1).div_const 2
  have := h.sqrt (by linarith : (0 : ℝ) < (1 + v) / 2).ne'
  rwa [show 1 / (4 * radiusZ v) = 1 / 2 / (2 * √((1 + v) / 2)) by rw [radiusZ]; ring]

/-- The second modulus falls with the height. -/
theorem hasDerivAt_radiusW {v : ℝ} (hv : v < 1) :
    HasDerivAt radiusW (-1 / (4 * radiusW v)) v := by
  have h : HasDerivAt (fun t : ℝ => (1 - t) / 2) (-1 / 2) v :=
    ((hasDerivAt_id v).const_sub 1).div_const 2
  have := h.sqrt (by linarith : (0 : ℝ) < (1 - v) / 2).ne'
  rwa [show -1 / (4 * radiusW v) = -1 / 2 / (2 * √((1 - v) / 2)) by rw [radiusW]; ring]

/-- The vector with given coordinates. -/
def pointVec (v A B : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[radiusZ v * cos A, radiusZ v * sin A, radiusW v * cos B, radiusW v * sin B]

/-- The point of the sphere with given coordinates; outside `-1 ≤ v ≤ 1` its radial projection. -/
def point (v A B : ℝ) : S3 := Schoenflies.sphereRetraction 3 (pointVec v A B)

/-- The vector with given coordinates is never zero. -/
theorem pointVec_ne_zero (v A B : ℝ) : pointVec v A B ≠ 0 := by
  intro h
  have h' : ∀ i, pointVec v A B i = 0 := fun i => by rw [h]; rfl
  have h0 := h' 0
  have h1 := h' 1
  have h2 := h' 2
  have h3 := h' 3
  simp [pointVec] at h0 h1 h2 h3
  have hz : radiusZ v = 0 := by
    rcases h0 with h0 | h0
    · exact h0
    rcases h1 with h1 | h1
    · exact h1
    nlinarith [sin_sq_add_cos_sq A, h0, h1]
  have hw : radiusW v = 0 := by
    rcases h2 with h2 | h2
    · exact h2
    rcases h3 with h3 | h3
    · exact h3
    nlinarith [sin_sq_add_cos_sq B, h2, h3]
  rw [radiusZ, Real.sqrt_eq_zero'] at hz
  rw [radiusW, Real.sqrt_eq_zero'] at hw
  linarith

/-- Inside `-1 ≤ v ≤ 1` the vector with given coordinates is a unit vector. -/
theorem coe_point {v : ℝ} (hv : v ∈ Icc (-1) 1) (A B : ℝ) :
    (point v A B : EuclideanSpace ℝ (Fin 4)) = pointVec v A B := by
  have hn : ‖pointVec v A B‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs, pointVec]
    simp [mul_pow, sq_radiusZ hv.1, sq_radiusW hv.2]
    linear_combination (1 + v) / 2 * sin_sq_add_cos_sq A + (1 - v) / 2 * sin_sq_add_cos_sq B
  rw [point, Schoenflies.coe_sphereRetraction (pointVec_ne_zero v A B), hn, inv_one, one_smul]

/-- The first coordinate of the point with given coordinates. -/
theorem zc_point {v : ℝ} (hv : v ∈ Icc (-1) 1) (A B : ℝ) :
    zc (point v A B) = (radiusZ v : ℂ) * Complex.exp (A * Complex.I) := by
  rw [coe_point hv]
  apply Complex.ext <;> simp [zc, pointVec, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- The second coordinate of the point with given coordinates. -/
theorem wc_point {v : ℝ} (hv : v ∈ Icc (-1) 1) (A B : ℝ) :
    wc (point v A B) = (radiusW v : ℂ) * Complex.exp (B * Complex.I) := by
  rw [coe_point hv]
  apply Complex.ext <;> simp [wc, pointVec, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- The height of the point with given coordinates. -/
theorem hgt_point {v : ℝ} (hv : v ∈ Icc (-1) 1) (A B : ℝ) : hgt (point v A B) = v := by
  rw [hgt, zc_point hv, wc_point hv]
  simp [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, sq_radiusZ hv.1,
    sq_radiusW hv.2]
  ring

/-- The height lies between `-1` and `1`. -/
theorem hgt_mem (x : S3) : hgt x ∈ Icc (-1) 1 := by
  have := normSq_zc_add x
  constructor <;>
    linarith [Complex.normSq_nonneg (zc x), Complex.normSq_nonneg (wc x),
      show hgt x = Complex.normSq (zc x) - Complex.normSq (wc x) from rfl]

/-- Every point of the sphere has coordinates. -/
theorem exists_point (x : S3) : ∃ A B, point (hgt x) A B = x := by
  have hv := hgt_mem x
  have h1 := normSq_zc_add x
  refine ⟨(zc x).arg, (wc x).arg, ext_zc_wc ?_ ?_⟩
  · rw [zc_point hv, radiusZ]
    rw [show (1 + hgt x) / 2 = Complex.normSq (zc x) by rw [hgt]; linarith, ← Complex.norm_def]
    exact Complex.norm_mul_exp_arg_mul_I _
  · rw [wc_point hv, radiusW]
    rw [show (1 - hgt x) / 2 = Complex.normSq (wc x) by rw [hgt]; linarith, ← Complex.norm_def]
    exact Complex.norm_mul_exp_arg_mul_I _

/-- The point with given coordinates depends continuously on them. -/
theorem continuous_point : Continuous fun c : ℝ × ℝ × ℝ => point c.1 c.2.1 c.2.2 := by
  refine continuous_iff_continuousAt.2 fun c => ?_
  have hcont : Continuous fun c : ℝ × ℝ × ℝ => pointVec c.1 c.2.1 c.2.2 := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp [radiusZ, radiusW] <;> fun_prop
  exact ContinuousAt.comp (g := Schoenflies.sphereRetraction 3)
    (f := fun c : ℝ × ℝ × ℝ => pointVec c.1 c.2.1 c.2.2)
    (Manifold.contMDiffAt_sphereRetraction (pointVec_ne_zero c.1 c.2.1 c.2.2)).continuousAt
    hcont.continuousAt

/-- Inside `-1 < v < 1` the vector with given coordinates depends smoothly on them. -/
theorem contDiffAt_pointVec {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g h : X → ℝ} {x : X} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (hh : ContDiffAt ℝ ∞ h x) (hv : f x ∈ Ioo (-1) 1) :
    ContDiffAt ℝ ∞ (fun y => pointVec (f y) (g y) (h y)) x := by
  have hz : ContDiffAt ℝ ∞ (fun y => radiusZ (f y)) x :=
    ((contDiffAt_const.add hf).div_const 2).sqrt (by linarith [hv.1])
  have hw : ContDiffAt ℝ ∞ (fun y => radiusW (f y)) x :=
    ((contDiffAt_const.sub hf).div_const 2).sqrt (by linarith [hv.2])
  refine contDiffAt_piLp' 2 fun i => ?_
  fin_cases i
  · exact hz.mul (contDiff_cos.contDiffAt.comp x hg)
  · exact hz.mul (contDiff_sin.contDiffAt.comp x hg)
  · exact hw.mul (contDiff_cos.contDiffAt.comp x hh)
  · exact hw.mul (contDiff_sin.contDiffAt.comp x hh)

/-- A map into the sphere given by smooth coordinates is smooth. -/
theorem contMDiffAt_point {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g h : X → ℝ} {x : X} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (hh : ContDiffAt ℝ ∞ h x) (hv : f x ∈ Ioo (-1) 1) :
    ContMDiffAt 𝓘(ℝ, X) (𝓡 3) ∞ (fun y => point (f y) (g y) (h y)) x :=
  ContMDiffAt.comp (g := Schoenflies.sphereRetraction 3) x
    (Manifold.contMDiffAt_sphereRetraction (pointVec_ne_zero _ _ _))
    (contDiffAt_pointVec hf hg hh hv).contMDiffAt

/-- When two triples give the same point of the sphere. -/
theorem point_eq_point_iff {v v' A A' B B' : ℝ} (hv : v ∈ Ioo (-1) 1) (hv' : v' ∈ Ioo (-1) 1) :
    point v A B = point v' A' B' ↔
      v = v' ∧ ∃ m n : ℤ, A' = A + 2 * π * m ∧ B' = B + 2 * π * n := by
  have hI : v ∈ Icc (-1) 1 := Ioo_subset_Icc_self hv
  have hI' : v' ∈ Icc (-1) 1 := Ioo_subset_Icc_self hv'
  constructor
  · intro h
    have hvv : v = v' := by
      have := congrArg hgt h
      rwa [hgt_point hI, hgt_point hI'] at this
    subst hvv
    have hz := congrArg (fun x : S3 => zc x) h
    have hw := congrArg (fun x : S3 => wc x) h
    simp only [zc_point hI, wc_point hI] at hz hw
    have e1 : (radiusZ v : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (by linarith [hv.1] : (0 : ℝ) < (1 + v) / 2)).ne'
    have e2 : (radiusW v : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (by linarith [hv.2] : (0 : ℝ) < (1 - v) / 2)).ne'
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ e1 hz)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ e2 hw)
    have hm' := congrArg Complex.im hm
    have hn' := congrArg Complex.im hn
    simp at hm' hn'
    exact ⟨rfl, -m, -n, by push_cast; linarith, by push_cast; linarith⟩
  · rintro ⟨rfl, m, n, rfl, rfl⟩
    apply ext_zc_wc
    · rw [zc_point hI, zc_point hI]
      congr 1
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨-m, by push_cast; ring⟩
    · rw [wc_point hI, wc_point hI]
      congr 1
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨-n, by push_cast; ring⟩

/-! ### The projection -/

/-- An orientation preserving projection of the real sphere onto the lens space `L(p, q)`. -/
structure Projection (p : ℕ) (q : ℤ) {L : Type} [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L] [IsManifold (𝓡 3) ∞ L]
    (oL : Manifold.Orientation (𝓡 3) L) where
  /-- The projection. -/
  toFun : S3 → L
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ toFun
  surjective : Function.Surjective toFun
  eq_iff : ∀ x y : S3, toFun x = toFun y ↔ ∃ m : ℤ,
    zc y = Complex.exp (((2 * π * m / p : ℝ) : ℂ) * Complex.I) * zc x ∧
      wc y = Complex.exp (((2 * π * (q * m) / p : ℝ) : ℂ) * Complex.I) * wc x
  preserves : (Manifold.sphereOrientation 3).Preserves oL toFun

variable {p : ℕ} {q : ℤ} {L : Type} [TopologicalSpace L]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L] [IsManifold (𝓡 3) ∞ L]
  {oL : Manifold.Orientation (𝓡 3) L}

/-- An oriented lens space has such a projection. -/
theorem nonempty_projection (hL : Manifold3.IsOrientedLensSpace p q oL) :
    Nonempty (Projection p q oL) := by
  obtain ⟨-, π', hπ, ho⟩ := hL
  have ec : Manifold3.complexCoordinates = Manifold3.coordSphere :=
    funext fun x => Subtype.ext rfl
  refine ⟨⟨π', fun y => ?_, hπ.2.1.of_comp, fun x y => ?_, ho⟩⟩
  · have h1 := (Manifold3.coordSphere.symm.isLocalDiffeomorph y).comp (𝓡 3) L
      (hπ.1 (Manifold3.coordSphere.symm y))
    rwa [ec, Function.comp_assoc, show
      (Manifold3.coordSphere : _ → S3) ∘ Manifold3.coordSphere.symm = id from
      funext Manifold3.coordSphere.apply_symm_apply, Function.comp_id] at h1
  · obtain ⟨x', rfl⟩ := Manifold3.coordSphere.surjective x
    obtain ⟨y', rfl⟩ := Manifold3.coordSphere.surjective y
    have h := hπ.eq_iff_exists_zpow x' y'
    rw [ec] at h
    refine h.trans (exists_congr fun m => ?_)
    have hz : ∀ u, zc (Manifold3.coordSphere u : S3) =
        (u : EuclideanSpace ℂ (Fin 2)) 0 := fun u => by
      apply Complex.ext <;> simp [zc, Manifold3.coe_coordSphere]
    have hw : ∀ u, wc (Manifold3.coordSphere u : S3) =
        (u : EuclideanSpace ℂ (Fin 2)) 1 := fun u => by
      apply Complex.ext <;> simp [wc, Manifold3.coe_coordSphere]
    have he : ∀ k : ℤ, ((Circle.exp (2 * π / p) ^ k : Circle) : ℂ) =
        Complex.exp (((2 * π * k / p : ℝ) : ℂ) * Complex.I) := fun k => by
      rw [← Circle.exp_zsmul, Circle.coe_exp]
      congr 2
      push_cast
      ring
    change _ ↔ zc (Manifold3.coordSphere y' : S3) = _ * zc (Manifold3.coordSphere x' : S3) ∧
      wc (Manifold3.coordSphere y' : S3) = _ * wc (Manifold3.coordSphere x' : S3)
    rw [hz, hz, hw, hw]
    rw [← he, ← Int.cast_mul, ← he]

namespace Projection

instance : CoeFun (Projection p q oL) fun _ => S3 → L := ⟨toFun⟩

variable (π' : Projection p q oL)

/-- A projection is continuous. -/
theorem continuous : Continuous π' := π'.isLocalDiffeomorph.contMDiff.continuous

/-- A projection is open. -/
theorem isOpenMap : IsOpenMap π' := π'.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap

/-- The height is invariant under the group. -/
theorem hgt_eq_of_eq {x y : S3} (h : π' x = π' y) : hgt x = hgt y := by
  obtain ⟨m, hz, hw⟩ := (π'.eq_iff x y).1 h
  simp [hgt, hz, hw, Complex.normSq_eq_norm_sq, -Complex.ofReal_div, -Complex.ofReal_mul,
    Complex.norm_exp_ofReal_mul_I]

/-- When two triples give the same point of the lens space. -/
theorem eq_iff_exists (hp : 0 < p) {v v' A A' B B' : ℝ} (hv : v ∈ Ioo (-1) 1)
    (hv' : v' ∈ Ioo (-1) 1) :
    π' (point v A B) = π' (point v' A' B') ↔
      v = v' ∧ ∃ M c : ℤ, A' = A + 2 * π * M / p ∧ B' = B + 2 * π * (q * M + p * c) / p := by
  have hI : v ∈ Icc (-1) 1 := Ioo_subset_Icc_self hv
  have hp' : (p : ℝ) ≠ 0 := by positivity
  have key : ∀ m : ℤ, (zc (point v' A' B') =
        Complex.exp (((2 * π * m / p : ℝ) : ℂ) * Complex.I) * zc (point v A B) ∧
      wc (point v' A' B') =
        Complex.exp (((2 * π * (q * m) / p : ℝ) : ℂ) * Complex.I) * wc (point v A B)) ↔
      point v (A + 2 * π * m / p) (B + 2 * π * (q * m) / p) = point v' A' B' := by
    intro m
    have ez : zc (point v (A + 2 * π * m / p) (B + 2 * π * (q * m) / p)) =
        Complex.exp (((2 * π * m / p : ℝ) : ℂ) * Complex.I) * zc (point v A B) := by
      rw [zc_point hI, zc_point hI, mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    have ew : wc (point v (A + 2 * π * m / p) (B + 2 * π * (q * m) / p)) =
        Complex.exp (((2 * π * (q * m) / p : ℝ) : ℂ) * Complex.I) * wc (point v A B) := by
      rw [wc_point hI, wc_point hI, mul_left_comm _ (radiusW v : ℂ), ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [← ez, ← ew]
    exact ⟨fun h => ext_zc_wc h.1.symm h.2.symm, fun h => h ▸ ⟨rfl, rfl⟩⟩
  rw [π'.eq_iff]
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨rfl, b, c, hA, hB⟩ := (point_eq_point_iff hv hv').1 ((key m).1 hm)
    refine ⟨rfl, m + p * b, c - q * b, ?_, ?_⟩
    · rw [hA]; push_cast; field_simp; ring
    · rw [hB]; push_cast; field_simp; ring
  · rintro ⟨rfl, M, c, rfl, rfl⟩
    refine ⟨M, (key M).2 ((point_eq_point_iff hv hv').2 ⟨rfl, 0, c, ?_, ?_⟩)⟩
    · simp
    · field_simp
      ring

end Projection

/-! ### Orientation in coordinates -/

/-- The determinant of the frame of the sphere in three directions with given velocities of the
coordinates is a multiple of the Jacobian of the velocities. -/
theorem det_frame (r s r' s' cA sA cB sB a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : ℝ) :
    (!![r * cA, r * sA, s * cB, s * sB;
      a₁ * r' * cA - b₁ * r * sA, a₁ * r' * sA + b₁ * r * cA,
        a₁ * s' * cB - c₁ * s * sB, a₁ * s' * sB + c₁ * s * cB;
      a₂ * r' * cA - b₂ * r * sA, a₂ * r' * sA + b₂ * r * cA,
        a₂ * s' * cB - c₂ * s * sB, a₂ * s' * sB + c₂ * s * cB;
      a₃ * r' * cA - b₃ * r * sA, a₃ * r' * sA + b₃ * r * cA,
        a₃ * s' * cB - c₃ * s * sB, a₃ * s' * sB + c₃ * s * cB]).det =
      (r' * s - r * s') * (r * s) * (cA ^ 2 + sA ^ 2) * (cB ^ 2 + sB ^ 2) *
        (!![a₁, b₁, c₁; a₂, b₂, c₂; a₃, b₃, c₃]).det := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- A map given in torus coordinates preserves orientation where its Jacobian is positive. -/
theorem preservesAt_point_comp {f g h : ℝ × ℂ → ℝ} {x : ℝ × ℂ} (hf : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g x) (hh : ContDiffAt ℝ ∞ h x) (hv : f x ∈ Ioo (-1) 1)
    (hdet : 0 < (!![fderiv ℝ f x (1, 0), fderiv ℝ g x (1, 0), fderiv ℝ h x (1, 0);
      fderiv ℝ f x (0, 1), fderiv ℝ g x (0, 1), fderiv ℝ h x (0, 1);
      fderiv ℝ f x (0, Complex.I), fderiv ℝ g x (0, Complex.I),
        fderiv ℝ h x (0, Complex.I)]).det) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (Manifold.sphereOrientation 3) (fun y => point (f y) (g y) (h y)) x := by
  rw [Manifold.preservesAt_stdOrientationRealComplex_sphereOrientation_iff
    ((contMDiffAt_point hf hg hh hv).mdifferentiableAt (by simp))]
  have hfd := (hf.differentiableAt (by simp)).hasFDerivAt
  have hgd := (hg.differentiableAt (by simp)).hasFDerivAt
  have hhd := (hh.differentiableAt (by simp)).hasFDerivAt
  have hev : (fun y => (point (f y) (g y) (h y) : EuclideanSpace ℝ (Fin 4))) =ᶠ[nhds x]
      fun y => pointVec (f y) (g y) (h y) := by
    filter_upwards [hf.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hv)] with y hy
    exact coe_point (Ioo_subset_Icc_self hy) _ _
  rw [hev.fderiv_eq, coe_point (Ioo_subset_Icc_self hv)]
  set u := f x
  have h1 : 0 < (1 + u) / 2 := by linarith [hv.1]
  have h2 : 0 < (1 - u) / 2 := by linarith [hv.2]
  have hrz := (hasDerivAt_radiusZ hv.1).comp_hasFDerivAt x hfd
  have hrw := (hasDerivAt_radiusW hv.2).comp_hasFDerivAt x hfd
  have hcomp : ∀ (i : Fin 4) (D : ℝ × ℂ →L[ℝ] ℝ) (e : ℝ × ℂ),
      HasFDerivAt (fun y => pointVec (f y) (g y) (h y) i) D x →
      fderiv ℝ (fun y => pointVec (f y) (g y) (h y)) x e i = D e := by
    intro i D e hD
    have hd := ((contDiffAt_pointVec hf hg hh hv).differentiableAt (by simp)).hasFDerivAt
    have := (PiLp.proj 2 (fun _ : Fin 4 => ℝ) i).hasFDerivAt.comp x hd
    rw [← this.unique hD]
    rfl
  have hrow : ∀ e, fderiv ℝ (fun y => pointVec (f y) (g y) (h y)) x e =
      !₂[fderiv ℝ f x e * (1 / (4 * radiusZ u)) * cos (g x) -
          fderiv ℝ g x e * radiusZ u * sin (g x),
        fderiv ℝ f x e * (1 / (4 * radiusZ u)) * sin (g x) +
          fderiv ℝ g x e * radiusZ u * cos (g x),
        fderiv ℝ f x e * (-1 / (4 * radiusW u)) * cos (h x) -
          fderiv ℝ h x e * radiusW u * sin (h x),
        fderiv ℝ f x e * (-1 / (4 * radiusW u)) * sin (h x) +
          fderiv ℝ h x e * radiusW u * cos (h x)] := by
    intro e
    refine PiLp.ext fun i => ?_
    fin_cases i
    · refine (hcomp 0 _ e (hrz.mul hgd.cos)).trans ?_
      simp [u]
      ring
    · refine (hcomp 1 _ e (hrz.mul hgd.sin)).trans ?_
      simp [u]
      ring
    · refine (hcomp 2 _ e (hrw.mul hhd.cos)).trans ?_
      simp [u]
      ring
    · refine (hcomp 3 _ e (hrw.mul hhd.sin)).trans ?_
      simp [u]
      ring
  have p1 : 0 < radiusZ u := Real.sqrt_pos.2 (by linarith [hv.1])
  have p2 : 0 < radiusW u := Real.sqrt_pos.2 (by linarith [hv.2])
  have hpos := mul_pos (mul_pos
    (show 0 < 1 / (4 * radiusZ u) * radiusW u - radiusZ u * (-1 / (4 * radiusW u)) by
      rw [neg_div, mul_neg, sub_neg_eq_add]; positivity) (mul_pos p1 p2)) hdet
  have hone := det_frame (radiusZ u) (radiusW u) (1 / (4 * radiusZ u)) (-1 / (4 * radiusW u))
    (cos (g x)) (sin (g x)) (cos (h x)) (sin (h x))
    (fderiv ℝ f x (1, 0)) (fderiv ℝ g x (1, 0)) (fderiv ℝ h x (1, 0))
    (fderiv ℝ f x (0, 1)) (fderiv ℝ g x (0, 1)) (fderiv ℝ h x (0, 1))
    (fderiv ℝ f x (0, Complex.I)) (fderiv ℝ g x (0, Complex.I)) (fderiv ℝ h x (0, Complex.I))
  rw [cos_sq_add_sin_sq, cos_sq_add_sin_sq, mul_one, mul_one] at hone
  refine lt_of_lt_of_eq (lt_of_lt_of_eq hpos hone.symm) (congrArg Matrix.det ?_)
  ext a b
  rw [hrow, hrow, hrow]
  fin_cases a <;> fin_cases b <;> simp [pointVec]

end FarFloer.LensBerge

end
