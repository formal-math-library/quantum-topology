/-
The coordinates in which the crossings of the two parts of the library are one.
-/
import Canon.Skein.Module
import Canon.Lemmas.Skein.GridAnalysis
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy

/-!
# The cube of a crossing

The crossing of the stated tangles is drawn in the cube `(-1, 1)³` with a bump on the upper
strand, the standard crossing of marked links in the ball `[-3, 3]³` with two hills.  A bijection
of space scales the plane by `k` and moves the height, affinely near the plane: it carries the
cores of the standard crossing onto the strands with a bump and the standard ball onto the cube
of half side `3 k`.

## Main definitions and results

* `Skein.MarkedBridge.cubeMap`, with `bijective_cubeMap`, `isPositiveEmbedding_cubeMap` and
  `cubeMap_image_standardBall`.
* `Skein.MarkedBridge.cubeMap_over`, `cubeMap_under`, `cubeMap_plane`: the cores and the plane.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

open Canon Canon.Skein

/-- The gate between the middle heights and the heights near the top and bottom of the ball. -/
def cubeGate (Z : ℝ) : ℝ := Real.smoothTransition (Z * Z - 2)

/-- The shift of height of the middle. -/
def cubeShift (k X Y : ℝ) : ℝ := hill X - 32 * bend ((k * X) ^ 2) - hill Y + 1

/-- The change of height over the point `(X, Y)`. -/
def cubeHeight (k X Y Z : ℝ) : ℝ :=
  (1 - cubeGate Z) * ((Z - cubeShift k X Y) / 32) + cubeGate Z * (k * Z)

/-- The change of coordinates from the standard ball to the cube. -/
def cubeMap (k : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[k * p 0, k * p 1, cubeHeight k (p 0) (p 1) (p 2)]

theorem cubeGate_of_le {Z : ℝ} (h : |Z| ≤ 1) : cubeGate Z = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith [abs_mul_abs_self Z, abs_nonneg Z])

theorem cubeGate_of_ge {Z : ℝ} (h : 2 ≤ |Z|) : cubeGate Z = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith [abs_mul_abs_self Z])

theorem abs_cubeShift_le (k X Y : ℝ) : |cubeShift k X Y| ≤ 2 := by
  have := bend_nonneg ((k * X) ^ 2)
  have := bend_le ((k * X) ^ 2)
  rw [cubeShift, abs_le]
  constructor <;> linarith [hill_nonneg X, hill_le_one X, hill_nonneg Y, hill_le_one Y]

theorem cubeHeight_of_le {k X Y Z : ℝ} (h : |Z| ≤ 1) :
    cubeHeight k X Y Z = (Z - cubeShift k X Y) / 32 := by
  simp [cubeHeight, cubeGate_of_le h]

theorem cubeHeight_of_ge {k X Y Z : ℝ} (h : 2 ≤ |Z|) : cubeHeight k X Y Z = k * Z := by
  simp [cubeHeight, cubeGate_of_ge h]

@[fun_prop]
theorem contDiff_cubeShift (k : ℝ) : ContDiff ℝ ∞ fun q : ℝ × ℝ => cubeShift k q.1 q.2 := by
  have := contDiff_hill
  have := Canon.Skein.contDiff_bend
  unfold cubeShift
  fun_prop

@[fun_prop]
theorem contDiff_cubeGate : ContDiff ℝ ∞ cubeGate :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.mul contDiff_id).sub contDiff_const)

/-- The change of height increases. -/
theorem exists_hasDerivAt_cubeHeight {k : ℝ} (hk : 1 / 8 ≤ k) (X Y Z : ℝ) :
    ∃ d, 0 < d ∧ HasDerivAt (cubeHeight k X Y) d Z := by
  set b := cubeShift k X Y
  have hst := Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
  have hg : HasDerivAt cubeGate (deriv Real.smoothTransition (Z * Z - 2) * (1 * Z + Z * 1)) Z :=
    ((hst.differentiable (by simp)) _).hasDerivAt.comp Z
      (((hasDerivAt_id Z).mul (hasDerivAt_id Z)).sub_const 2)
  refine ⟨_, ?_, ((hg.const_sub 1).mul (((hasDerivAt_id Z).sub_const b).div_const 32)).add
    (hg.mul ((hasDerivAt_id Z).const_mul k))⟩
  simp only [id_eq]
  set μ := cubeGate Z with hμ
  set D := deriv Real.smoothTransition (Z * Z - 2) with hD
  have hD0 : 0 ≤ D := Real.smoothTransition.monotone.deriv_nonneg
  have hμ0 : 0 ≤ μ := Real.smoothTransition.nonneg _
  have hμ1 : μ ≤ 1 := Real.smoothTransition.le_one _
  have hb := abs_cubeShift_le k X Y
  have key : 0 ≤ D * (2 * Z) * (k * Z - (Z - b) / 32) := by
    rcases le_or_gt |Z| 1 with hZ | hZ
    · have : D = 0 := by
        have hlt : Z * Z - 2 < 0 := by nlinarith [abs_mul_abs_self Z, abs_nonneg Z]
        have he : Real.smoothTransition =ᶠ[𝓝 (Z * Z - 2)] fun _ => (0 : ℝ) := by
          filter_upwards [Iio_mem_nhds hlt] with x hx
          exact Real.smoothTransition.zero_of_nonpos hx.le
        rw [hD, he.deriv_eq, deriv_const]
      simp [this]
    · have h1 : 0 ≤ (k - 1 / 32) * (Z * Z) + Z * b / 32 := by
        rw [abs_le] at hb
        rcases lt_abs.1 hZ with hZ' | hZ' <;> nlinarith
      nlinarith [mul_nonneg hD0 h1]
  have : 0 < (1 - μ) * (1 / 32) + μ * k := by
    rcases hμ1.eq_or_lt with h | h
    · rw [h]; linarith
    · nlinarith
  nlinarith

theorem strictMono_cubeHeight {k : ℝ} (hk : 1 / 8 ≤ k) (X Y : ℝ) :
    StrictMono (cubeHeight k X Y) := by
  refine strictMono_of_deriv_pos fun Z => ?_
  obtain ⟨d, hd, h⟩ := exists_hasDerivAt_cubeHeight hk X Y Z
  rwa [h.deriv]

/-- The change of height is onto. -/
theorem surjective_cubeHeight {k : ℝ} (hk : 1 / 8 ≤ k) (X Y : ℝ) :
    Surjective (cubeHeight k X Y) := by
  have hc : Continuous (cubeHeight k X Y) := continuous_iff_continuousAt.2 fun Z => by
    obtain ⟨d, -, h⟩ := exists_hasDerivAt_cubeHeight hk X Y Z
    exact h.continuousAt
  have hk0 : 0 < k := by linarith
  intro v
  obtain ⟨Z, -, hZ⟩ := intermediate_value_Icc (show -(|v| / k + 2) ≤ |v| / k + 2 by
      linarith [div_nonneg (abs_nonneg v) hk0.le]) hc.continuousOn (show v ∈ Icc _ _ by
    have h2 : 2 ≤ |v| / k + 2 := by linarith [div_nonneg (abs_nonneg v) hk0.le]
    rw [cubeHeight_of_ge (by rwa [abs_neg, abs_of_nonneg (by linarith)]),
      cubeHeight_of_ge (by rwa [abs_of_nonneg (by linarith)])]
    have e : k * (|v| / k + 2) = |v| + 2 * k := by field_simp
    constructor <;> linarith [le_abs_self v, neg_abs_le v, mul_neg k (|v| / k + 2)])
  exact ⟨Z, hZ⟩

@[simp] theorem cubeMap_zero_apply (k : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    cubeMap k p 0 = k * p 0 := rfl

@[simp] theorem cubeMap_one_apply (k : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    cubeMap k p 1 = k * p 1 := rfl

@[simp] theorem cubeMap_two_apply (k : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    cubeMap k p 2 = cubeHeight k (p 0) (p 1) (p 2) := rfl

/-- The change of coordinates is a bijection of space. -/
theorem bijective_cubeMap {k : ℝ} (hk : 1 / 8 ≤ k) : Bijective (cubeMap k) := by
  have hk0 : k ≠ 0 := by linarith
  constructor
  · intro p q h
    have h0 : p 0 = q 0 := mul_left_cancel₀ hk0 (congrArg (fun v => v 0) h)
    have h1 : p 1 = q 1 := mul_left_cancel₀ hk0 (congrArg (fun v => v 1) h)
    have h2 : cubeHeight k (p 0) (p 1) (p 2) = cubeHeight k (q 0) (q 1) (q 2) :=
      congrArg (fun v => v 2) h
    rw [h0, h1] at h2
    ext i
    fin_cases i
    exacts [h0, h1, (strictMono_cubeHeight hk _ _).injective h2]
  · intro v
    obtain ⟨Z, hZ⟩ := surjective_cubeHeight hk (v 0 / k) (v 1 / k) (v 2)
    refine ⟨!₂[v 0 / k, v 1 / k, Z], ?_⟩
    ext i
    fin_cases i <;> simp [mul_div_cancel₀ _ hk0, hZ]

/-- The change of coordinates is smooth. -/
theorem contDiff_cubeMap (k : ℝ) : ContDiff ℝ ∞ (cubeMap k) := by
  have h : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have h01 := (h 0).prodMk (h 1)
  have hg : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => cubeGate (p 2) :=
    contDiff_cubeGate.comp (h 2)
  refine (PiLp.contDiff_toLp (p := 2)).comp (contDiff_pi.2 fun i => ?_)
  fin_cases i
  · exact contDiff_const.mul (h 0)
  · exact contDiff_const.mul (h 1)
  · exact ((contDiff_const.sub hg).mul
      (((h 2).sub ((contDiff_cubeShift k).comp h01)).div_const 32)).add
      (hg.mul (contDiff_const.mul (h 2)))

/-- The derivative carries the vertical to a positive multiple of itself. -/
theorem exists_fderiv_cubeMap_vertical {k : ℝ} (hk : 1 / 8 ≤ k) (p : EuclideanSpace ℝ (Fin 3)) :
    ∃ d : ℝ, 0 < d ∧ fderiv ℝ (cubeMap k) p vertical = d • vertical := by
  obtain ⟨d, hd, h⟩ := exists_hasDerivAt_cubeHeight hk (p 0) (p 1) (p 2)
  refine ⟨d, hd, ?_⟩
  have hline : HasDerivAt (fun r : ℝ => p + r • vertical) vertical 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const vertical).const_add p
  have hl : HasDerivAt (fun r : ℝ => cubeMap k (p + r • vertical)) (d • vertical) 0 := by
    have e : (fun r : ℝ => cubeMap k (p + r • vertical)) = fun r => cubeMap k p +
        (cubeHeight k (p 0) (p 1) (p 2 + r) - cubeHeight k (p 0) (p 1) (p 2)) • vertical := by
      funext r
      ext i
      fin_cases i <;> simp [vertical]
    rw [e]
    have h' : HasDerivAt (fun r : ℝ => cubeHeight k (p 0) (p 1) (p 2 + r)) d 0 :=
      HasDerivAt.comp_const_add (p 2) 0 (by simpa using h)
    exact ((h'.sub_const _).smul_const vertical).const_add _
  exact (((contDiff_cubeMap k).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq 0
    hline (by simp)).unique hl

/-- The Jacobian determinant is positive. -/
theorem det_fderiv_cubeMap_pos {k : ℝ} (hk : 1 / 8 ≤ k) (p : EuclideanSpace ℝ (Fin 3)) :
    0 < LinearMap.det (fderiv ℝ (cubeMap k) p).toLinearMap := by
  have hrow : ∀ i : Fin 3, i ≠ 2 → ∀ v, fderiv ℝ (cubeMap k) p v i = k * v i := by
    intro i hi v
    have h1 := ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp p
      ((contDiff_cubeMap k).differentiable (by simp) p).hasFDerivAt).fderiv
    have h2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => cubeMap k q i)
        (k • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) p := by
      have e : (fun q : EuclideanSpace ℝ (Fin 3) => cubeMap k q i) = fun q => k * q i := by
        funext q
        fin_cases i <;> simp [cubeMap] at hi ⊢
      rw [e]
      exact ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt).const_mul k
    exact DFunLike.congr_fun (h1.symm.trans h2.fderiv) v
  obtain ⟨d, hd, hv⟩ := exists_fderiv_cubeMap_vertical hk p
  rw [vertical] at hv
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, hrow, hv]
  nlinarith [mul_pos (show 0 < k by linarith) (show 0 < k by linarith)]

/-- The change of coordinates is a positive embedding of space in itself. -/
theorem isPositiveEmbedding_cubeMap {k : ℝ} (hk : 1 / 8 ≤ k) :
    IsPositiveEmbedding (standardOrientation 3) (cubeMap k) := by
  refine isPositiveEmbedding_of_isOrientationPreserving (contDiff_cubeMap k).contMDiff
    (bijective_cubeMap hk).1 fun p => ?_
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  have : differential (𝓡 3) (𝓡 3) (cubeMap k) p = fderiv ℝ (cubeMap k) p := mfderiv_eq_fderiv
  rw [this]
  exact det_fderiv_cubeMap_pos hk p

/-- The standard ball goes onto the cube of half side `3 k`. -/
theorem cubeMap_image_standardBall {k : ℝ} (hk : 1 / 8 ≤ k) :
    cubeMap k '' standardBall = {p | ∀ i, |p i| ≤ 3 * k} := by
  have hk0 : 0 < k := by linarith
  ext v
  obtain ⟨p, rfl⟩ := (bijective_cubeMap hk).2 v
  rw [(bijective_cubeMap hk).1.mem_set_image]
  have key : |cubeHeight k (p 0) (p 1) (p 2)| ≤ 3 * k ↔ |p 2| ≤ 3 := by
    have hm := strictMono_cubeHeight hk (p 0) (p 1)
    rw [abs_le, abs_le, mul_comm 3 k, ← mul_neg,
      ← cubeHeight_of_ge (k := k) (X := p 0) (Y := p 1) (Z := 3) (by norm_num),
      ← cubeHeight_of_ge (k := k) (X := p 0) (Y := p 1) (Z := -3) (by norm_num),
      hm.le_iff_le, hm.le_iff_le]
  have hs : ∀ x : ℝ, |k * x| ≤ 3 * k ↔ |x| ≤ 3 := fun x => by
    rw [abs_mul, abs_of_pos hk0, mul_comm 3 k, mul_le_mul_iff_right₀ hk0]
  constructor
  · intro h i
    fin_cases i
    exacts [(hs _).2 (h 0), (hs _).2 (h 1), key.2 (h 2)]
  · intro h i
    fin_cases i
    exacts [(hs _).1 (h 0), (hs _).1 (h 1), key.1 (h 2)]

/-- The core of the upper band goes onto the strand with the bump. -/
theorem cubeMap_over (k X : ℝ) :
    cubeMap k (overStrip (X, 0)) = !₂[k * X, 0, bend ((k * X) ^ 2)] := by
  have hX : |hill X| ≤ 1 := by
    rw [abs_of_nonneg (hill_nonneg X)]
    exact hill_le_one X
  ext i
  fin_cases i
  · simp [cubeMap, overStrip]
  · simp [cubeMap, overStrip]
  · simp [cubeMap, overStrip, cubeHeight_of_le hX, cubeShift, hill_zero]

/-- The core of the lower band goes onto the flat strand. -/
theorem cubeMap_under (k Y : ℝ) : cubeMap k (underStrip (Y, 0)) = !₂[0, k * Y, 0] := by
  have hY : |(-hill Y)| ≤ 1 := by
    rw [abs_neg, abs_of_nonneg (hill_nonneg Y)]
    exact hill_le_one Y
  have hb : bend 0 = 1 / 16 := by simp [bend, Real.smoothTransition.one_of_one_le]
  ext i
  fin_cases i
  · simp [cubeMap, underStrip]
  · simp [cubeMap, underStrip]
  · simp [cubeMap, underStrip, cubeHeight_of_le hY, cubeShift, hill_zero, hb]
    ring

/-- The plane of the smoothings is carried onto a graph over the plane. -/
theorem cubeMap_plane (k X Y : ℝ) :
    cubeMap k !₂[X, Y, 0] = !₂[k * X, k * Y, -cubeShift k X Y / 32] := by
  ext i
  fin_cases i
  · simp [cubeMap]
  · simp [cubeMap]
  · simp [cubeMap, cubeHeight_of_le (show |(0 : ℝ)| ≤ 1 by simp)]

end Skein.MarkedBridge
