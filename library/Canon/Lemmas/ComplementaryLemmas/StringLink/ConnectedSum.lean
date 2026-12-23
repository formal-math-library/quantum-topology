import Canon.Geometry.Manifold.StringLink.Borromean
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The connected sum of an ellipsoid with a plane

`ComplementaryLemmas.BorromeanRings.sumPoint` runs over the ellipsoid, through a tube and over the plane.
It is a smooth embedding (`contDiff_sumPoint`, `sumPoint_injective`), and `sumNormal` is nowhere
tangent to it (`eq_zero_of_fderiv_sumPoint`). So in every affine placement it is a framed embedding
(`summand`).
-/

open Metric Set ContDiff

noncomputable section

namespace ComplementaryLemmas.BorromeanRings

variable {m n p : ℕ}

theorem coordSeq_succ (t : ℝ) (x : EuclideanSpace ℝ (Fin p)) {k : ℕ} (h : k < p) :
    coordSeq t x (k + 1) = x ⟨k, h⟩ := dif_pos h

theorem coordSeq_add (t t' : ℝ) (x x' : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    coordSeq (t + t') (x + x') k = coordSeq t x k + coordSeq t' x' k := by
  cases k with
  | zero => rfl
  | succ k =>
    by_cases h : k < p
    · simp [coordSeq_succ _ _ h]
    · simp [coordSeq, h]

theorem coordSeq_smul (r t : ℝ) (x : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    coordSeq (r * t) (r • x) k = r * coordSeq t x k := by
  cases k with
  | zero => rfl
  | succ k =>
    by_cases h : k < p
    · simp [coordSeq_succ _ _ h]
    · simp [coordSeq, h]

/-- `joinCoords` as a linear map. -/
def joinL (m n p : ℕ) : ℝ × EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m) ×
    EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => joinCoords m n z.1 z.2
      map_add' := fun z z' => by
        refine Prod.ext ?_ ?_ <;> ext k <;> simp [joinCoords, coordSeq_add]
      map_smul' := fun r z => by
        refine Prod.ext ?_ ?_ <;> ext k <;> simp [joinCoords, coordSeq_smul] }

theorem joinL_apply (z : ℝ × EuclideanSpace ℝ (Fin p)) :
    joinL m n p z = joinCoords m n z.1 z.2 := rfl

/-- For `m + n = p + 1` the identification `ℝ × ℝᵖ = ℝᵐ × ℝⁿ` is isometric. -/
theorem norm_sq_joinCoords (h : m + n = p + 1) (t : ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    ‖(joinCoords m n t x).1‖ ^ 2 + ‖(joinCoords m n t x).2‖ ^ 2 = t ^ 2 + ‖x‖ ^ 2 := by
  have h1 : ‖(joinCoords m n t x).1‖ ^ 2 = ∑ k ∈ Finset.range m, coordSeq t x k ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_range]
    simp [joinCoords]
  have h2 : ‖(joinCoords m n t x).2‖ ^ 2 = ∑ k ∈ Finset.range n, coordSeq t x (m + k) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_range]
    simp [joinCoords]
  have h3 : ∑ k ∈ Finset.range p, coordSeq t x (k + 1) ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_range]
    exact Finset.sum_congr rfl fun k _ => by rw [coordSeq_succ _ _ k.2]
  rw [h1, h2, ← Finset.sum_range_add, h, Finset.sum_range_succ', h3, add_comm]
  rfl

theorem joinL_injective (h : m + n = p + 1) : Function.Injective (joinL m n p) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  have h0 := norm_sq_joinCoords h z.1 z.2
  rw [← joinL_apply, hz] at h0
  simp only [Prod.fst_zero, norm_zero, Prod.snd_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero] at h0
  have h1 : z.1 ^ 2 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg ‖z.2‖]
  have h2 : ‖z.2‖ ^ 2 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg ‖z.2‖]
  exact Prod.ext (pow_eq_zero_iff (two_ne_zero) |>.1 h1)
    (norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 h2))

/-- The weight of the tube: `0` on the ring, `1` on the plane, as a function of `q = |x|²`. -/
def cut (q : ℝ) : ℝ := Real.smoothTransition (q - 4)

/-- The first coordinate of the connected sum, as a function of `q = |x|²`. -/
def height (q : ℝ) : ℝ := (1 - cut q) * (2 * ((1 - q) / (1 + q))) - 4 * cut q

/-- The factor of the other coordinates of the connected sum, as a function of `q = |x|²`; `c` is
the half axis of the ellipsoid in that direction. -/
def weight (c q : ℝ) : ℝ := (1 - cut q) * (2 * c / (1 + q)) + cut q

/-- The first coordinate of the normal, as a function of `q = |x|²`. -/
def normalHeight (q : ℝ) : ℝ := (1 - cut q) * ((1 - q) / (1 + q)) + cut q

/-- The factor of the other coordinates of the normal, as a function of `q = |x|²`. -/
def normalWeight (q : ℝ) : ℝ := (1 - cut q) * (2 / (1 + q))

/-- The half axes of the ellipsoid `|u|²/4 + |v|² = 1` in the coordinates after the first. -/
def axis (m : ℕ) {p : ℕ} (k : Fin p) : ℝ := if (k : ℕ) + 1 < m then 2 else 1

/-- The connected sum as a surface of revolution, up to the half axes. -/
def profile (m : ℕ) {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) : ℝ × EuclideanSpace ℝ (Fin p) :=
  (height (‖x‖ ^ 2), (EuclideanSpace.equiv (Fin p) ℝ).symm fun k =>
    weight (axis m k) (‖x‖ ^ 2) * x k)

theorem sumPoint_eq (hm : 0 < m) (x : EuclideanSpace ℝ (Fin p)) :
    sumPoint m n x = joinL m n p (profile m x) := by
  refine Prod.ext ?_ ?_ <;> ext k
  · obtain ⟨k, hk⟩ := k
    rcases k with _ | k
    · simp [sumPoint, stereo, AffineMap.lineMap_apply, joinL_apply, joinCoords, coordSeq, profile,
        height, cut]
      ring
    · by_cases h : k < p
      · simp [sumPoint, stereo, AffineMap.lineMap_apply, joinL_apply, joinCoords,
          coordSeq_succ _ _ h, profile, weight, cut, axis, hk]
        ring
      · simp [sumPoint, stereo, AffineMap.lineMap_apply, joinL_apply, joinCoords, coordSeq, h]
  · obtain ⟨k, hk⟩ := k
    obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
    have hl : l + 1 + k = (l + k) + 1 := by ring
    by_cases h : l + k < p
    · simp [sumPoint, stereo, AffineMap.lineMap_apply, joinL_apply, joinCoords, hl,
        coordSeq_succ _ _ h, profile, weight, cut, axis]
      ring
    · simp [sumPoint, stereo, AffineMap.lineMap_apply, joinL_apply, joinCoords, hl, coordSeq, h]

theorem sumNormal_eq (x : EuclideanSpace ℝ (Fin p)) : sumNormal m n x =
    joinL m n p (normalHeight (‖x‖ ^ 2), normalWeight (‖x‖ ^ 2) • x) := by
  have h : ∀ k, coordSeq 1 (0 : EuclideanSpace ℝ (Fin p)) k = if k = 0 then 1 else 0 := by
    intro k
    cases k <;> simp [coordSeq]
  have key : ∀ k, (1 - cut (‖x‖ ^ 2)) * ((1 + ‖x‖ ^ 2)⁻¹ *
      coordSeq (1 - ‖x‖ ^ 2) ((2 : ℝ) • x) k) + cut (‖x‖ ^ 2) * coordSeq 1 (0 :
          EuclideanSpace ℝ (Fin p)) k =
      coordSeq (normalHeight (‖x‖ ^ 2)) (normalWeight (‖x‖ ^ 2) • x) k := by
    intro k
    rcases k with _ | k
    · simp only [coordSeq, normalHeight]; ring
    · by_cases hk : k < p
      · rw [coordSeq_succ _ _ hk, coordSeq_succ _ _ hk, coordSeq_succ _ _ hk]
        simp [normalWeight]; ring
      · simp [coordSeq, hk]
  refine Prod.ext ?_ ?_ <;> ext k
  · simp only [sumNormal, AffineMap.lineMap_apply_module, stereo, joinL_apply, joinCoords]
    simpa [cut] using key k
  · simp only [sumNormal, AffineMap.lineMap_apply_module, stereo, joinL_apply, joinCoords]
    simpa [cut] using key (m + k)

/-! ### Smoothness and the derivative -/

theorem contDiff_cut : ContDiff ℝ ∞ cut :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem cut_nonneg (q : ℝ) : 0 ≤ cut q := Real.smoothTransition.nonneg _

theorem cut_le_one (q : ℝ) : cut q ≤ 1 := Real.smoothTransition.le_one _

theorem cut_monotone : Monotone cut :=
  fun _ _ h => Real.smoothTransition.monotone (sub_le_sub_right h 4)

theorem cut_eq_zero {q : ℝ} (h : q ≤ 4) : cut q = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem cut_eq_one {q : ℝ} (h : 5 ≤ q) : cut q = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem cut_lt_one {q : ℝ} (h : q < 5) : cut q < 1 :=
  Real.smoothTransition.lt_one_of_lt_one (by linarith)

theorem hasDerivAt_cut (q : ℝ) : HasDerivAt cut (deriv cut q) q :=
  (contDiff_cut.differentiable (by simp)).differentiableAt.hasDerivAt

theorem deriv_cut_nonneg (q : ℝ) : 0 ≤ deriv cut q := cut_monotone.deriv_nonneg

theorem deriv_cut_eq_zero {q : ℝ} (h : q < 4 ∨ 5 < q) : deriv cut q = 0 := by
  rcases h with h | h
  · have : cut =ᶠ[nhds q] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with r hr using cut_eq_zero (le_of_lt hr)
    rw [this.deriv_eq, deriv_const]
  · have : cut =ᶠ[nhds q] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds h] with r hr using cut_eq_one (le_of_lt hr)
    rw [this.deriv_eq, deriv_const]

theorem hasDerivAt_height {q : ℝ} (hq : 0 ≤ q) : HasDerivAt height
    (-deriv cut q * (2 * ((1 - q) / (1 + q))) - (1 - cut q) * (4 / (1 + q) ^ 2) -
      4 * deriv cut q) q := by
  have h1 : (1 + q) ≠ 0 := by positivity
  have hd : HasDerivAt (fun q : ℝ => (1 - q) / (1 + q)) (-2 / (1 + q) ^ 2) q :=
    (((hasDerivAt_id' q).const_sub 1).div ((hasDerivAt_id' q).const_add 1) h1).congr_deriv
      (by ring)
  exact ((((hasDerivAt_cut q).const_sub 1).mul (hd.const_mul 2)).sub
    ((hasDerivAt_cut q).const_mul 4)).congr_deriv (by ring)

theorem hasDerivAt_weight (c : ℝ) {q : ℝ} (hq : 0 ≤ q) : HasDerivAt (weight c)
    (deriv cut q * (1 - 2 * c / (1 + q)) - (1 - cut q) * (2 * c / (1 + q) ^ 2)) q := by
  have h1 : (1 + q) ≠ 0 := by positivity
  have hd : HasDerivAt (fun q : ℝ => 2 * c / (1 + q)) (-(2 * c) / (1 + q) ^ 2) q :=
    ((hasDerivAt_const q (2 * c)).div ((hasDerivAt_id' q).const_add 1) h1).congr_deriv (by ring)
  exact ((((hasDerivAt_cut q).const_sub 1).mul hd).add (hasDerivAt_cut q)).congr_deriv (by ring)

theorem contDiff_height : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin p) => height (‖x‖ ^ 2) := by
  have hq : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin p) => ‖x‖ ^ 2 := contDiff_norm_sq ℝ
  exact ((contDiff_const.sub (contDiff_cut.comp hq)).mul (contDiff_const.mul
    ((contDiff_const.sub hq).div (contDiff_const.add hq) fun x => by positivity))).sub
    (contDiff_const.mul (contDiff_cut.comp hq))

theorem contDiff_weight (c : ℝ) : ContDiff ℝ ∞ fun x :
    EuclideanSpace ℝ (Fin p) => weight c (‖x‖ ^ 2) := by
  have hq : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin p) => ‖x‖ ^ 2 := contDiff_norm_sq ℝ
  exact ((contDiff_const.sub (contDiff_cut.comp hq)).mul
    (contDiff_const.div (contDiff_const.add hq) fun x => by positivity)).add (contDiff_cut.comp hq)

theorem contDiff_normal : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin p) =>
    (normalHeight (‖x‖ ^ 2), normalWeight (‖x‖ ^ 2) • x) := by
  have hq : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin p) => ‖x‖ ^ 2 := contDiff_norm_sq ℝ
  have hc := contDiff_cut.comp hq
  exact (((contDiff_const.sub hc).mul ((contDiff_const.sub hq).div (contDiff_const.add hq)
    fun x => by positivity)).add hc).prodMk
    (((contDiff_const.sub hc).mul (contDiff_const.div (contDiff_const.add hq)
    fun x => by positivity)).smul contDiff_id)

theorem contDiff_profile : ContDiff ℝ ∞ (profile m (p := p)) := by
  refine contDiff_height.prodMk (contDiff_euclidean.2 fun k => ?_)
  exact (contDiff_weight (axis m k)).mul
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ).contDiff

theorem fderiv_profile_fst (x v : EuclideanSpace ℝ (Fin p)) : (fderiv ℝ (profile m) x v).1 =
    (-deriv cut (‖x‖ ^ 2) * (2 * ((1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2))) -
      (1 - cut (‖x‖ ^ 2)) * (4 / (1 + ‖x‖ ^ 2) ^ 2) - 4 * deriv cut (‖x‖ ^ 2)) *
      (2 * inner ℝ x v) := by
  have h1 := (contDiff_profile (m := m) (p := p)).differentiable (by simp) x |>.hasFDerivAt.fst
  have h2 := (hasDerivAt_height (sq_nonneg ‖x‖)).comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h := congrArg (fun D : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ => D v) (h1.unique h2)
  simpa using h

theorem fderiv_profile_snd (x v : EuclideanSpace ℝ (Fin p)) (k : Fin p) :
    (fderiv ℝ (profile m) x v).2 k =
    (deriv cut (‖x‖ ^ 2) * (1 - 2 * axis m k / (1 + ‖x‖ ^ 2)) -
      (1 - cut (‖x‖ ^ 2)) * (2 * axis m k / (1 + ‖x‖ ^ 2) ^ 2)) * (2 * inner ℝ x v) * x k +
      weight (axis m k) (‖x‖ ^ 2) * v k := by
  have h1 := (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ).hasFDerivAt.comp x
    ((contDiff_profile (m := m) (p := p)).differentiable (by simp) x |>.hasFDerivAt.snd)
  have h2 := ((hasDerivAt_weight (axis m k) (sq_nonneg ‖x‖)).comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt).mul
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ).hasFDerivAt
  have h := congrArg (fun D : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ => D v) (h1.unique h2)
  simp at h
  rw [h]; ring

/-! ### The normal is transversal to the connected sum -/

/-- A quadratic form in the weights `s`, `T` of the ring and the plane is positive on the tube. -/
theorem tube_form_pos {q s T c : ℝ} (h4 : 4 ≤ q) (h5 : q ≤ 5) (hs : 0 ≤ s) (hsT : s + T = 1)
    (hc : c = 1 ∨ c = 2) :
    0 < (s * (1 - q) + T * (1 + q)) * (2 * c * s * (1 - q) + T * (1 + q) ^ 2) + 16 * q * s ^ 2 := by
  obtain rfl : T = 1 - s := by linarith
  have h45 := mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 h5)
  have hd : 0 < 4 * (1 + q) ^ 3 * (2 * c * (1 - q) ^ 2 + 16 * q) -
      ((q - 1) * (1 + q) * (1 + q + 2 * c)) ^ 2 := by
    have h1 : 0 < 4 * (1 + q) * (2 * c * (1 - q) ^ 2 + 16 * q) -
        ((q - 1) * (1 + q + 2 * c)) ^ 2 := by
      rcases hc with rfl | rfl <;> nlinarith [mul_nonneg h45 (sub_nonneg.2 h4)]
    nlinarith [mul_pos (pow_pos (show 0 < 1 + q by linarith) 2) h1]
  have key : 4 * (1 + q) ^ 3 * ((s * (1 - q) + (1 - s) * (1 + q)) *
      (2 * c * s * (1 - q) + (1 - s) * (1 + q) ^ 2) + 16 * q * s ^ 2) =
      (2 * (1 + q) ^ 3 * (1 - s) - (q - 1) * (1 + q) * (1 + q + 2 * c) * s) ^ 2 +
      (4 * (1 + q) ^ 3 * (2 * c * (1 - q) ^ 2 + 16 * q) -
      ((q - 1) * (1 + q) * (1 + q + 2 * c)) ^ 2) * s ^ 2 := by ring
  refine (mul_pos_iff_of_pos_left (show 0 < 4 * (1 + q) ^ 3 by positivity)).1 ?_
  rw [key]
  rcases hs.eq_or_lt with rfl | hs
  · have : 0 < (2 * (1 + q) ^ 3) ^ 2 := by positivity
    simpa using this
  · have := mul_pos hd (pow_pos hs 2)
    positivity

/-- The determinant that measures transversality in the direction of a half axis `c`. -/
theorem bracket_pos {q c : ℝ} (hq : 0 ≤ q) (hc : c = 1 ∨ c = 2) :
    0 < normalHeight q * (weight c q + 2 * q * (deriv cut q * (1 - 2 * c / (1 + q)) -
      (1 - cut q) * (2 * c / (1 + q) ^ 2))) - 2 * q * normalWeight q *
      (-deriv cut q * (2 * ((1 - q) / (1 + q))) - (1 - cut q) * (4 / (1 + q) ^ 2) -
        4 * deriv cut q) := by
  have hr : 0 < 1 + q := by positivity
  set T := cut q
  set T' := deriv cut q
  have hT0 : 0 ≤ T := cut_nonneg q
  have hT1 : T ≤ 1 := cut_le_one q
  have hT' : 0 ≤ T' := deriv_cut_nonneg q
  have key : (1 + q) ^ 3 * (normalHeight q * (weight c q + 2 * q * (T' * (1 - 2 * c / (1 + q)) -
      (1 - T) * (2 * c / (1 + q) ^ 2))) - 2 * q * normalWeight q *
      (-T' * (2 * ((1 - q) / (1 + q))) - (1 - T) * (4 / (1 + q) ^ 2) - 4 * T')) =
      ((1 - T) * (1 - q) + T * (1 + q)) * (2 * c * (1 - T) * (1 - q) + T * (1 + q) ^ 2) +
        16 * q * (1 - T) ^ 2 + T' * (2 * q * (1 + q) * (((1 - T) * (1 - q) + T * (1 + q)) *
        (1 + q - 2 * c) + (1 - T) * (4 * (1 - q) + 8 * (1 + q)))) := by
    simp only [normalHeight, weight, normalWeight]
    change (1 + q) ^ 3 * (((1 - T) * ((1 - q) / (1 + q)) + T) * (((1 - T) * (2 * c / (1 + q)) + T) +
      2 * q * (T' * (1 - 2 * c / (1 + q)) - (1 - T) * (2 * c / (1 + q) ^ 2))) -
      2 * q * ((1 - T) * (2 / (1 + q))) * (-T' * (2 * ((1 - q) / (1 + q))) -
      (1 - T) * (4 / (1 + q) ^ 2) - 4 * T')) = _
    field_simp
    ring
  refine (mul_pos_iff_of_pos_left (pow_pos hr 3)).1 ?_
  rw [key]
  rcases lt_or_ge q 4 with h4 | h4
  · have h0 : T = 0 := cut_eq_zero h4.le
    have h0' : T' = 0 := deriv_cut_eq_zero (.inl h4)
    rw [h0, h0']
    rcases hc with rfl | rfl <;> nlinarith [sq_nonneg (1 - q)]
  · rcases lt_or_ge 5 q with h5 | h5
    · have h0 : T = 1 := cut_eq_one h5.le
      have h0' : T' = 0 := deriv_cut_eq_zero (.inr h5)
      rw [h0, h0']
      have := pow_pos hr 3
      linarith
    · have h1 := tube_form_pos h4 h5 (sub_nonneg.2 hT1) (sub_add_cancel 1 T) hc
      have h2 : 0 ≤ ((1 - T) * (1 - q) + T * (1 + q)) * (1 + q - 2 * c) +
          (1 - T) * (4 * (1 - q) + 8 * (1 + q)) := by
        have h3 : 0 ≤ (1 - q) * (1 + q - 2 * c) + (4 * (1 - q) + 8 * (1 + q)) := by
          rcases hc with rfl | rfl <;> nlinarith
        have h4 : 0 ≤ 1 + q - 2 * c := by rcases hc with rfl | rfl <;> linarith
        have h5 := mul_nonneg (mul_nonneg hT0 hr.le) h4
        nlinarith [mul_nonneg (sub_nonneg.2 hT1) h3]
      have h3 := mul_nonneg hT' (mul_nonneg (show 0 ≤ 2 * q * (1 + q) by positivity) h2)
      linarith

theorem weight_pos {c q : ℝ} (hq : 0 ≤ q) (hc : 0 < c) : 0 < weight c q := by
  have h1 := cut_nonneg q
  have h2 := cut_le_one q
  have h3 : 0 < 2 * c / (1 + q) := by positivity
  rcases h1.eq_or_lt with h | h
  · rw [weight, ← h]; simpa using h3
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 h2) h3.le) h

theorem axis_eq (m : ℕ) (k : Fin p) : axis m k = 1 ∨ axis m k = 2 := by
  unfold axis
  split_ifs <;> simp

theorem axis_pos (m : ℕ) (k : Fin p) : 0 < axis m k := by
  rcases axis_eq m k with h | h <;> rw [h] <;> norm_num

/-- The derivative of the connected sum and its normal are linearly independent. -/
theorem eq_zero_of_fderiv_profile (x v : EuclideanSpace ℝ (Fin p)) (t : ℝ)
    (h : fderiv ℝ (profile m) x v +
    t • (normalHeight (‖x‖ ^ 2), normalWeight (‖x‖ ^ 2) • x) = 0) : v = 0 ∧ t = 0 := by
  set q := ‖x‖ ^ 2 with hq
  have hq0 : 0 ≤ q := sq_nonneg _
  set H' := -deriv cut q * (2 * ((1 - q) / (1 + q))) - (1 - cut q) * (4 / (1 + q) ^ 2) -
    4 * deriv cut q with hH'
  set W' : Fin p → ℝ := fun k => deriv cut q * (1 - 2 * axis m k / (1 + q)) -
    (1 - cut q) * (2 * axis m k / (1 + q) ^ 2) with hW'
  set e := 2 * inner ℝ x v with he
  have hW : ∀ k : Fin p, 0 < weight (axis m k) q := fun k => weight_pos hq0 (axis_pos m k)
  have h1 : H' * e + t * normalHeight q = 0 := by
    have := congrArg Prod.fst h
    simpa [fderiv_profile_fst, ← hq, hH', he] using this
  have h2 : ∀ k, W' k * e * x k + weight (axis m k) q * v k + t * (normalWeight q * x k) = 0 := by
    intro k
    have := congrArg (fun z : ℝ × EuclideanSpace ℝ (Fin p) => z.2 k) h
    simpa [fderiv_profile_snd, ← hq, hW', he] using this
  have hsum : q = ∑ k, x k ^ 2 := EuclideanSpace.real_norm_sq_eq x
  have hinner : e = 2 * ∑ k, x k * v k := by
    rw [he, PiLp.inner_apply]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]
  -- the `2 × 2` system for `e` and `t`
  have h3 : e * (1 + 2 * ∑ k, W' k * x k ^ 2 / weight (axis m k) q) +
      t * (2 * normalWeight q * ∑ k, x k ^ 2 / weight (axis m k) q) = 0 := by
    have h4 : ∀ k, x k * v k = -(e * (W' k * x k ^ 2 / weight (axis m k) q) +
        t * normalWeight q * (x k ^ 2 / weight (axis m k) q)) := by
      intro k
      have := (hW k).ne'
      field_simp
      linear_combination x k * h2 k
    have h5 : ∑ k, x k * v k = -(e * ∑ k, W' k * x k ^ 2 / weight (axis m k) q +
        t * normalWeight q * ∑ k, x k ^ 2 / weight (axis m k) q) := by
      rw [Finset.sum_congr rfl fun k _ => h4 k, Finset.sum_neg_distrib, Finset.sum_add_distrib,
        Finset.mul_sum, Finset.mul_sum]
    rw [h5] at hinner
    linear_combination hinner
  have hD : 0 < normalHeight q * (1 + 2 * ∑ k, W' k * x k ^ 2 / weight (axis m k) q) -
      H' * (2 * normalWeight q * ∑ k, x k ^ 2 / weight (axis m k) q) := by
    rcases hq0.eq_or_lt with h0 | h0
    · have hx : x = 0 := by
        rw [hq] at h0
        exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0.symm)
      rw [← h0, hx]
      simp [normalHeight, cut_eq_zero (show (0 : ℝ) ≤ 4 by norm_num)]
    · refine (mul_pos_iff_of_pos_left h0).1 ?_
      have h6 : q * (normalHeight q * (1 + 2 * ∑ k, W' k * x k ^ 2 / weight (axis m k) q) -
          H' * (2 * normalWeight q * ∑ k, x k ^ 2 / weight (axis m k) q)) =
          ∑ k, x k ^ 2 / weight (axis m k) q * (normalHeight q * (weight (axis m k) q +
            2 * q * W' k) - 2 * q * normalWeight q * H') := by
        have h7 : ∀ k, x k ^ 2 / weight (axis m k) q * (normalHeight q * (weight (axis m k) q +
            2 * q * W' k) - 2 * q * normalWeight q * H') = normalHeight q * x k ^ 2 +
            2 * q * normalHeight q * (W' k * x k ^ 2 / weight (axis m k) q) -
            2 * q * normalWeight q * H' * (x k ^ 2 / weight (axis m k) q) := by
          intro k
          have := (hW k).ne'
          field_simp
        rw [Finset.sum_congr rfl fun k _ => h7 k, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← hsum]
        ring
      rw [h6]
      have hb : ∀ k, 0 < normalHeight q * (weight (axis m k) q + 2 * q * W' k) -
          2 * q * normalWeight q * H' := fun k => bracket_pos hq0 (axis_eq m k)
      obtain ⟨k, -, hk⟩ : ∃ k ∈ Finset.univ, 0 < x k ^ 2 :=
        Finset.exists_lt_of_sum_lt (by simpa [← hsum] using h0)
      exact Finset.sum_pos' (fun k _ => mul_nonneg (div_nonneg (sq_nonneg _) (hW k).le) (hb k).le)
        ⟨k, Finset.mem_univ k, mul_pos (div_pos hk (hW k)) (hb k)⟩
  have he0 : e = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_right hD.ne'
    linear_combination normalHeight q * h3 -
      (2 * normalWeight q * ∑ k, x k ^ 2 / weight (axis m k) q) * h1
  have ht0 : t = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_right hD.ne'
    linear_combination (1 + 2 * ∑ k, W' k * x k ^ 2 / weight (axis m k) q) * h1 - H' * h3
  refine ⟨?_, ht0⟩
  ext k
  have := h2 k
  rw [he0, ht0] at this
  simpa [(hW k).ne'] using this

/-! ### The connected sum is embedded -/

theorem height_lt {q q' : ℝ} (hq : 0 ≤ q) (h : q < q') (hc : cut q < 1) :
    height q' < height q := by
  have hr : 0 < 1 + q := by positivity
  have hr' : 0 < 1 + q' := by linarith
  have h1 : (1 - q') / (1 + q') < (1 - q) / (1 + q) := by
    rw [div_lt_div_iff₀ hr' hr]; nlinarith
  have h2 : -1 < (1 - q') / (1 + q') := by
    rw [lt_div_iff₀ hr']; linarith
  have h3 := cut_monotone h.le
  unfold height
  nlinarith [mul_pos (sub_pos.2 hc) (sub_pos.2 h1), mul_nonneg (sub_nonneg.2 h3)
    (show 0 ≤ 2 * ((1 - q') / (1 + q')) + 4 by linarith)]

theorem profile_injective (m : ℕ) : Function.Injective (profile m (p := p)) := by
  have key : ∀ x y : EuclideanSpace ℝ (Fin p),
      ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 → profile m x = profile m y → x = y := by
    intro x y hxy h
    have h1 : height (‖x‖ ^ 2) = height (‖y‖ ^ 2) := congrArg Prod.fst h
    have h2 : ∀ k, weight (axis m k) (‖x‖ ^ 2) * x k = weight (axis m k) (‖y‖ ^ 2) * y k :=
      fun k => congrArg (fun z : ℝ × EuclideanSpace ℝ (Fin p) => z.2 k) h
    have h3 : ∀ k : Fin p, weight (axis m k) (‖x‖ ^ 2) = weight (axis m k) (‖y‖ ^ 2) := by
      intro k
      rcases hxy.eq_or_lt with hq | hq
      · rw [hq]
      · have h4 : 5 ≤ ‖x‖ ^ 2 := by
          by_contra h5
          exact (height_lt (sq_nonneg _) hq (cut_lt_one (not_le.1 h5))).ne h1.symm
        rw [weight, weight, cut_eq_one h4, cut_eq_one (h4.trans hxy)]; ring
    ext k
    have h4 := h2 k
    rw [h3 k] at h4
    exact mul_left_cancel₀ (weight_pos (sq_nonneg _) (axis_pos m k)).ne' h4
  intro x y h
  rcases le_total (‖x‖ ^ 2) (‖y‖ ^ 2) with hxy | hxy
  · exact key x y hxy h
  · exact (key y x hxy h.symm).symm

theorem sumPoint_injective (hm : 0 < m) (h : m + n = p + 1) :
    Function.Injective (sumPoint m n (p := p)) := by
  intro x y hxy
  rw [sumPoint_eq hm, sumPoint_eq hm] at hxy
  exact profile_injective m (joinL_injective h hxy)

theorem contDiff_sumPoint (hm : 0 < m) : ContDiff ℝ ∞ (sumPoint m n (p := p)) := by
  rw [show (sumPoint m n (p := p)) = joinL m n p ∘ profile m from
    funext (sumPoint_eq hm)]
  exact (joinL m n p).contDiff.comp contDiff_profile

theorem contDiff_sumNormal : ContDiff ℝ ∞ (sumNormal m n (p := p)) := by
  rw [show (sumNormal m n (p := p)) = joinL m n p ∘ fun x =>
    (normalHeight (‖x‖ ^ 2), normalWeight (‖x‖ ^ 2) • x) from funext sumNormal_eq]
  exact (joinL m n p).contDiff.comp contDiff_normal

/-- The derivative of the connected sum and its normal are linearly independent. -/
theorem eq_zero_of_fderiv_sumPoint (hm : 0 < m) (h : m + n = p + 1) (x v : EuclideanSpace ℝ (Fin p))
    (t : ℝ)
    (h0 : fderiv ℝ (sumPoint m n) x v + t • sumNormal m n x = 0) : v = 0 ∧ t = 0 := by
  refine eq_zero_of_fderiv_profile (m := m) x v t (joinL_injective h ?_)
  have h1 : fderiv ℝ (sumPoint m n (p := p)) x =
      (joinL m n p).comp (fderiv ℝ (profile m) x) := by
    rw [show (sumPoint m n (p := p)) = joinL m n p ∘ profile m from
      funext (sumPoint_eq hm)]
    exact ((joinL m n p).hasFDerivAt.comp x
      (contDiff_profile.differentiable (by simp) x).hasFDerivAt).fderiv
  rw [map_add, map_smul, map_zero, ← sumNormal_eq, ← h0, h1]
  rfl

end ComplementaryLemmas.BorromeanRings

namespace ComplementaryLemmas

/-- The framed embedding of `s ⊆ ℝᵖ` in `ℝᵈ` that is the restriction of a smooth map with a smooth
normal frame. -/
def framedEmbedding {p d : ℕ} (s : Set (EuclideanSpace ℝ (Fin p))) (hs : UniqueDiffOn ℝ s)
    (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d))
    (ν : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin (d - p)) →L[ℝ] EuclideanSpace ℝ (Fin d))
        (hf : ContDiff ℝ ∞ f) (hν : ContDiff ℝ ∞ ν)
    (hinj : Function.Injective f) (hbij : ∀ x, Function.Bijective ((fderiv ℝ f x).coprod (ν x))) :
    FramedEmbedding s d where
  toFun x := f x
  frame x := ν x
  contDiffOn_toFun := hf.contDiffOn.congr fun y hy =>
    Subtype.val_injective.extend_apply (fun x : s => f x) 0 ⟨y, hy⟩
  contDiffOn_frame := hν.contDiffOn.congr fun y hy =>
    Subtype.val_injective.extend_apply (fun x : s => ν x) 0 ⟨y, hy⟩
  injective _ _ h := Subtype.ext (hinj h)
  bijective x := by
    have heq : EqOn (Function.extend Subtype.val (fun x : s => f x) 0) f s :=
      fun y hy => Subtype.val_injective.extend_apply (fun x : s => f x) 0 ⟨y, hy⟩
    rw [fderivWithin_congr' heq x.2,
      (hf.differentiable (by simp) x).fderivWithin (hs x x.2)]
    exact hbij x

namespace BorromeanRings

open _root_.BorromeanRings

variable {m n p : ℕ}

theorem normalCoords_injective {k l : ℕ} (hl : l = k + 1) :
    Function.Injective (normalCoords k l) := by
  subst hl
  refine (injective_iff_map_eq_zero _).2 fun ν h => ?_
  ext j
  rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
  · have := congrArg (fun z : EuclideanSpace ℝ (Fin k) × ℝ => z.1 i) h
    simp only [normalCoords, ContinuousLinearMap.prod_apply] at this
    simp at this
    exact this
  · have := congrArg Prod.snd h
    simp [normalCoords] at this
    exact this

/-- The normal frame of the connected sum: the coordinate directions of `ℝᵏ`, then the normal in
`ℝᵐ × ℝⁿ`. -/
def sumFrame (m n k l : ℕ) {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin l) →L[ℝ] Ambient k m n :=
  ((ContinuousLinearMap.fst ℝ _ ℝ).prod
    ((ContinuousLinearMap.snd ℝ _ ℝ).smulRight (sumNormal m n ((3 : ℝ) • x)))).comp
    (normalCoords k l)

theorem sumFrame_apply (k l : ℕ) (x : EuclideanSpace ℝ (Fin p)) (ν : EuclideanSpace ℝ (Fin l)) :
    sumFrame m n k l x ν =
    ((normalCoords k l ν).1, (normalCoords k l ν).2 • sumNormal m n ((3 : ℝ) • x)) := rfl

theorem contDiff_sumFrame (k l : ℕ) :
    ContDiff ℝ ∞ (sumFrame m n k l (p := p)) := by
  have h : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin p) => sumNormal m n ((3 : ℝ) • x) :=
    contDiff_sumNormal.comp (contDiff_id.const_smul (3 : ℝ))
  refine contDiff_clm_apply_iff.2 fun ν => ?_
  simp only [sumFrame_apply]
  exact contDiff_const.prodMk (h.const_smul (normalCoords k l ν).2)

/-- The linear part of an affine placement, as a continuous linear map. -/
def linearPart {d k : ℕ} (P : Ambient k m n ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) :
    Ambient k m n →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap (P.linear : Ambient k m n →ₗ[ℝ] EuclideanSpace ℝ (Fin d))

theorem hasFDerivAt_place {d k : ℕ} (P : Ambient k m n ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (z : Ambient k m n) :
    HasFDerivAt P (linearPart P) z := by
  have h : (P : Ambient k m n → EuclideanSpace ℝ (Fin d)) = fun z => linearPart P z + P 0 := by
    funext z
    have := P.map_vadd 0 z
    simp only [vadd_eq_add, add_zero] at this
    exact this
  rw [h]
  exact (linearPart P).hasFDerivAt.add_const _

theorem hasFDerivAt_summand {d k : ℕ} (P : Ambient k m n ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (hm : 0 < m) (x : EuclideanSpace ℝ (Fin p)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin p) => P (0, sumPoint m n ((3 : ℝ) • x)))
      ((linearPart P).comp ((0 : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin k)).prod
          ((fderiv ℝ (sumPoint m n) ((3 : ℝ) • x)).comp
        ((3 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p)))))) x := by
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin p) => (3 : ℝ) • x)
      ((3 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p))) x :=
    ((3 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p))).hasFDerivAt
  have h2 := ((contDiff_sumPoint (n := n) (p := p) hm).differentiable (by simp)
    ((3 : ℝ) • x)).hasFDerivAt.comp x h1
  exact (hasFDerivAt_place P _).comp x
      ((hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin k)) x).prodMk h2)

/-- One component of the long Borromean rings, for an affine placement `P` of `ℝᵏ × ℝᵐ × ℝⁿ` in
`ℝᵈ`: the framed embedding `x ↦ P (0, sumPoint (3x))`. -/
def summand {d k : ℕ} (s : Set (EuclideanSpace ℝ (Fin p))) (hs : UniqueDiffOn ℝ s)
    (P : Ambient k m n ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) (hm : 0 < m) (h : m + n = p + 1) :
    FramedEmbedding s d :=
  framedEmbedding s hs (fun x => P (0, sumPoint m n ((3 : ℝ) • x)))
    (fun x => (linearPart P).comp (sumFrame m n k (d - p) x))
    ((⟨P.toAffineMap, P.continuous_of_finiteDimensional⟩ :
      Ambient k m n →ᴬ[ℝ] EuclideanSpace ℝ (Fin d)).contDiff.comp (contDiff_const.prodMk
        ((contDiff_sumPoint hm).comp (contDiff_id.const_smul (3 : ℝ)))))
    (contDiff_const.clm_comp (contDiff_sumFrame k (d - p)))
    (fun x y hxy => by
      have h1 := sumPoint_injective hm h (congrArg Prod.snd (P.injective hxy))
      exact smul_right_injective (EuclideanSpace ℝ (Fin p)) (three_ne_zero : (3 : ℝ) ≠ 0) h1)
    (fun x => by
      have hd : d = k + (m + n) := by
        have := LinearEquiv.finrank_eq P.linear
        simpa using this.symm
      obtain rfl : d = p + (k + 1) := by omega
      have hl : p + (k + 1) - p = k + 1 := by omega
      rw [(hasFDerivAt_summand P hm x).fderiv]
      have hinj : Function.Injective (((linearPart P).comp
          ((0 : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin k)).prod
          ((fderiv ℝ (sumPoint m n) ((3 : ℝ) • x)).comp
          ((3 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p)))))).coprod
          ((linearPart P).comp (sumFrame m n k (p + (k + 1) - p) x))) := by
        refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
        obtain ⟨v, ν⟩ := z
        have h1 : ((0 : EuclideanSpace ℝ (Fin k)),
            fderiv ℝ (sumPoint m n) ((3 : ℝ) • x) ((3 : ℝ) • v)) +
            sumFrame m n k (p + (k + 1) - p) x ν = 0 := by
          refine P.linear.injective ?_
          rw [map_add, map_zero]
          exact hz
        rw [sumFrame_apply] at h1
        have h2 := congrArg Prod.fst h1
        have h3 := congrArg Prod.snd h1
        simp only [Prod.fst_add, zero_add, Prod.fst_zero] at h2
        obtain ⟨h4, h5⟩ := eq_zero_of_fderiv_sumPoint hm h _ _ _ h3
        have h6 : normalCoords k (p + (k + 1) - p) ν = 0 := Prod.ext h2 h5
        exact Prod.ext ((smul_eq_zero.1 h4).resolve_left three_ne_zero)
          (normalCoords_injective hl (h6.trans (map_zero _).symm))
      refine ⟨hinj, ?_⟩
      refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (((linearPart P).comp ((0 : EuclideanSpace ℝ (Fin p) →L[ℝ]
            EuclideanSpace ℝ (Fin k)).prod
          ((fderiv ℝ (sumPoint m n) ((3 : ℝ) • x)).comp
          ((3 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p)))))).coprod
          ((linearPart P).comp (sumFrame m n k (p + (k + 1) - p) x)) :
          EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin (p + (k + 1) - p)) →ₗ[ℝ]
              EuclideanSpace ℝ (Fin (p + (k + 1))))) ?_).1 hinj
      simp)

end BorromeanRings

end ComplementaryLemmas
