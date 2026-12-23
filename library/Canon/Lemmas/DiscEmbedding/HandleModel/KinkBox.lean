/-
The box at a self-plumbing, orbit by orbit.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.OrbitLift
import Canon.Lemmas.DiscEmbedding.HandleModel.StagePattern
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The box at a self-plumbing

The orbit space of a bidisc under the diagonal circle action is a cylinder, with coordinates the
height `Y` and the fibre `w`.  Its ends are the two attaching regions, where `a` or `b` is a
phase.  A bay at `w < 0` holds the orbit `0` and is bounded by a face and a part of the side of
the cylinder.  The face with the disc on the side gives the map of a child handle, homogeneous
in both coordinates; the rest of the cylinder receives a twisted strip of the stage.

## Main definitions

* `DiscEmbedding.StageHandle.boxPoint`: the point over a height and a fibre.
* `DiscEmbedding.StageHandle.boxChild`: the map of the child.

## Main results

* `DiscEmbedding.StageHandle.continuousOn_boxChild`, `DiscEmbedding.StageHandle.injOn_boxChild`.
* `DiscEmbedding.StageHandle.eq_of_boxPoint_eq_boxChild`: the rest meets the child in the face.
-/

open Set ComplexConjugate Topology Metric

namespace DiscEmbedding

namespace StageHandle

noncomputable section

/-- The radius of the fibres of the box. -/
def boxWidth : ℝ := 1 / 8

/-- The height in the box of the coordinate across the square. -/
def boxHeight (y : ℝ) : ℝ := Real.arctan (4 * y) / Real.arctan 4

/-- The height of the face of the bay. -/
def faceLevel (Y : ℝ) : ℝ := 1 / 2 - 3 / 2 * |Y|

/-- The fibre of a point of the square. -/
def boxFibre (v : ℝ × ℝ) : ℂ := boxWidth • (-Complex.I * round v)

/-- The orbit over a height and a point of the square. -/
def boxOrbit (Y : ℝ) (v : ℝ × ℝ) : ℝ × ℂ := (Y * (1 - ‖boxFibre v‖ ^ 2), boxFibre v)

/-- The weight of the first radius in the section at a height. -/
def boxWeight (Y : ℝ) : ℝ := Real.smoothTransition (Y + 1 / 2)

/-- The point of the box over a height and a point of the square, in the section. -/
def boxPoint (Y : ℝ) (v : ℝ × ℝ) : ℂ × ℂ :=
  orbitLift (boxWeight Y) (1 - boxWeight Y) (boxOrbit Y v)

/-- How deep an orbit is beyond the face. -/
def boxDepth (q : ℝ × ℂ) : ℝ :=
  (square ((boxWidth⁻¹ : ℝ) • (Complex.I * q.2))).1 - 1 / 2 + 3 / 2 * (|q.1| / (1 - ‖q.2‖ ^ 2))

/-- The point of the face over a point of the disc. -/
def facePoint (z : ℂ) : ℂ × ℂ :=
  let v := square (Complex.I * z)
  boxPoint (boxHeight v.1) (faceLevel (boxHeight v.1), v.2)

/-- The point of the square over a point of the disc on the side of the bay. -/
def sideSquare (Y U : ℝ) : ℝ × ℝ :=
  (-1 + 3 / 2 * max 0 ((2 - |Y|) * |U| - 1), max (-1) (min 1 ((2 - |Y|) * U)))

/-- The orbit over a point of the disc on the side of the bay. -/
def sideOrbit (z : ℂ) : ℝ × ℂ :=
  let v := square (Complex.I * conj z)
  boxOrbit (boxHeight v.1) (sideSquare (boxHeight v.1) v.2)

/-- The combination fixing the phase on the side. -/
def sidePhase (z : ℂ) : ℂ :=
  ((1 - ‖z‖ : ℝ) : ℂ) + z * ((facePoint (conj z)).1 - (facePoint (conj z)).2)

/-- The point of the side of the bay over a point of the disc. -/
def sidePoint (z : ℂ) : ℂ × ℂ :=
  (‖sidePhase z‖⁻¹ • sidePhase z * (orbitLift 1 (-1) (sideOrbit z)).1,
    ‖sidePhase z‖⁻¹ • sidePhase z * (orbitLift 1 (-1) (sideOrbit z)).2)

/-- The map of the child into the box. -/
def boxChild (p : ℂ × ℂ) : ℂ × ℂ :=
  if ‖p.2‖ ≤ ‖p.1‖ then (p.1 * (facePoint (p.2 / p.1)).1, p.1 * (facePoint (p.2 / p.1)).2)
  else (p.2 * (sidePoint (p.1 / p.2)).1, p.2 * (sidePoint (p.1 / p.2)).2)

/-! ### Squares and fibres -/

theorem square_smul_of_nonneg {s : ℝ} (hs : 0 ≤ s) (z : ℂ) : square (s • z) = s • square z := by
  rcases hs.eq_or_lt with rfl | hs
  · simp [square, rescale_zero]
  · simp only [square, rescale, map_smul, norm_smul, Real.norm_of_nonneg hs.le, smul_smul,
      mul_div_mul_left _ _ hs.ne']
    rw [mul_comm]

theorem boxWidth_pos : 0 < boxWidth := by norm_num [boxWidth]

theorem norm_boxFibre (v : ℝ × ℝ) : ‖boxFibre v‖ = boxWidth * ‖v‖ := by
  rw [boxFibre, norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_round,
    Real.norm_of_nonneg boxWidth_pos.le]

theorem boxFibre_injective : Function.Injective boxFibre := fun v v' h => by
  have h' := mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero)
    (smul_right_injective ℂ boxWidth_pos.ne' h)
  rw [← square_round v, h', square_round]

theorem boxFibre_re_im (v : ℝ × ℝ) :
    ∃ κ : ℝ, 0 ≤ κ ∧ (boxFibre v).re = κ * v.1 ∧ (boxFibre v).im = -(κ * v.2) := by
  obtain ⟨κ, hκ, h⟩ := exists_round_eq_smul v
  refine ⟨boxWidth * κ, mul_nonneg boxWidth_pos.le hκ, ?_, ?_⟩ <;>
    simp [boxFibre, h] <;> ring

theorem norm_sq_boxFibre_lt {v : ℝ × ℝ} (hv : ‖v‖ ≤ 1) : ‖boxFibre v‖ ^ 2 < 1 := by
  rw [norm_boxFibre, boxWidth]
  nlinarith [norm_nonneg v]

theorem norm_pair_le {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : ‖((a, b) : ℝ × ℝ)‖ ≤ 1 :=
  max_le ha hb

theorem boxDepth_boxOrbit (Y : ℝ) {v : ℝ × ℝ} (hv : ‖v‖ ≤ 1) :
    boxDepth (boxOrbit Y v) = v.1 - faceLevel Y := by
  have h1 := norm_sq_boxFibre_lt hv
  have h : (boxWidth⁻¹ : ℝ) • (Complex.I * boxFibre v) = round v := by
    rw [boxFibre, mul_smul_comm, inv_smul_smul₀ boxWidth_pos.ne', ← mul_assoc, mul_neg,
      Complex.I_mul_I, neg_neg, one_mul]
  rw [boxDepth, boxOrbit, h, square_round, abs_mul,
    abs_of_pos (by linarith : 0 < 1 - ‖boxFibre v‖ ^ 2),
    mul_div_assoc, div_self (by linarith), mul_one, faceLevel]
  ring

theorem boxOrbit_inj {Y Y' : ℝ} {v v' : ℝ × ℝ} (hv : ‖v‖ ≤ 1) (h : boxOrbit Y v = boxOrbit Y' v') :
    Y = Y' ∧ v = v' := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  simp only [boxOrbit] at h1 h2
  rw [h2] at h1
  refine ⟨mul_right_cancel₀ ?_ h1, boxFibre_injective h2⟩
  have := norm_sq_boxFibre_lt hv
  rw [h2] at this
  exact ne_of_gt (by linarith)

/-! ### Heights and weights -/

theorem arctan_four_pos : 0 < Real.arctan 4 := Real.arctan_pos.2 (by norm_num)

theorem boxHeight_injective : Function.Injective boxHeight := fun _ _ h =>
  mul_left_cancel₀ (four_ne_zero (α := ℝ))
    (Real.arctan_injective ((div_left_inj' arctan_four_pos.ne').1 h))

theorem abs_boxHeight_le {y : ℝ} (hy : |y| ≤ 1) : |boxHeight y| ≤ 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hy
  rw [boxHeight, abs_div, abs_of_pos arctan_four_pos, div_le_one arctan_four_pos, abs_le,
    ← Real.arctan_neg]
  exact ⟨Real.arctan_mono (by linarith), Real.arctan_mono (by linarith)⟩

theorem boxHeight_one : boxHeight 1 = 1 := by
  rw [boxHeight, mul_one, div_self arctan_four_pos.ne']

theorem boxHeight_neg (y : ℝ) : boxHeight (-y) = -boxHeight y := by
  rw [boxHeight, boxHeight, mul_neg, Real.arctan_neg, neg_div]

theorem boxHeight_zero : boxHeight 0 = 0 := by simp [boxHeight]

theorem abs_boxHeight_eq_one_iff {y : ℝ} : |boxHeight y| = 1 ↔ |y| = 1 := by
  constructor <;> intro h <;> rcases (abs_eq zero_le_one).1 h with e | e
  · rw [boxHeight_injective (e.trans boxHeight_one.symm), abs_one]
  · rw [boxHeight_injective (e.trans (by rw [boxHeight_neg, boxHeight_one] : -1 = boxHeight (-1))),
      abs_neg, abs_one]
  · rw [e, boxHeight_one, abs_one]
  · rw [e, boxHeight_neg, boxHeight_one, abs_neg, abs_one]

theorem boxHeight_mul_nonneg (y : ℝ) : 0 ≤ y * boxHeight y := by
  rw [boxHeight, mul_div_assoc']
  refine div_nonneg ?_ arctan_four_pos.le
  rcases le_total 0 y with h | h
  · exact mul_nonneg h (Real.arctan_nonneg.2 (by linarith))
  · refine mul_nonneg_of_nonpos_of_nonpos h ?_
    rw [← Real.arctan_zero]
    exact Real.arctan_mono (by linarith)

theorem faceLevel_mem {Y : ℝ} (h : |Y| ≤ 1) : faceLevel Y ∈ Icc (-1 : ℝ) 1 := by
  simp only [faceLevel, mem_Icc]
  constructor <;> linarith [abs_nonneg Y]

theorem faceLevel_eq_neg_one {Y : ℝ} (h : |Y| = 1) : faceLevel Y = -1 := by
  rw [faceLevel, h]
  norm_num

theorem boxWeight_mem (Y : ℝ) : boxWeight Y ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem boxWeight_zero : boxWeight 0 = 1 / 2 := by
  have h : 0 < expNegInvGlue (1 / 2 : ℝ) := expNegInvGlue.pos_of_pos (by norm_num)
  rw [boxWeight, zero_add, Real.smoothTransition, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  field_simp
  ring

theorem boxWeight_sub_half_mul (Y : ℝ) : 0 ≤ (2 * boxWeight Y - 1) * Y := by
  rcases le_total 0 Y with h | h
  · have := Real.smoothTransition.monotone (show (0 : ℝ) + 1 / 2 ≤ Y + 1 / 2 by linarith)
    rw [show Real.smoothTransition ((0 : ℝ) + 1 / 2) = boxWeight 0 from rfl, boxWeight_zero] at this
    exact mul_nonneg (by simp only [boxWeight]; linarith) h
  · have := Real.smoothTransition.monotone (show Y + 1 / 2 ≤ (0 : ℝ) + 1 / 2 by linarith)
    rw [show Real.smoothTransition ((0 : ℝ) + 1 / 2) = boxWeight 0 from rfl, boxWeight_zero] at this
    exact mul_nonneg_of_nonpos_of_nonpos (by simp only [boxWeight]; linarith) h

theorem boxWeight_one : boxWeight 1 = 1 :=
  Real.smoothTransition.one_of_one_le (by norm_num)

theorem boxWeight_neg_one : boxWeight (-1) = 0 :=
  Real.smoothTransition.zero_of_nonpos (by norm_num)

/-! ### The section on the box -/

theorem orbitSq_bounds (q : ℝ × ℂ) : 0 ≤ orbitSq q ∧ 0 ≤ orbitSq q - q.1 ∧
    2 * |q.2.re| ≤ orbitSq q + (orbitSq q - q.1) ∧ orbitSq q * (orbitSq q - q.1) = ‖q.2‖ ^ 2 := by
  obtain ⟨p, rfl⟩ := exists_orbit_eq q
  rw [orbitSq_orbit]
  simp only [orbit, sub_sub_cancel, norm_mul, Complex.norm_conj]
  refine ⟨sq_nonneg _, sq_nonneg _, ?_, by ring⟩
  have h := Complex.abs_re_le_norm (p.1 * conj p.2)
  rw [norm_mul, Complex.norm_conj] at h
  nlinarith [sq_nonneg (‖p.1‖ - ‖p.2‖)]

theorem orbitNorm_boxOrbit_pos {Y : ℝ} {v : ℝ × ℝ} (hv : ‖v‖ ≤ 1)
    (h : Y ≠ 0 ∨ v.2 ≠ 0 ∨ 0 < v.1) :
    0 < orbitNorm (boxWeight Y) (1 - boxWeight Y) (boxOrbit Y v) := by
  obtain ⟨hA, hB, -, -⟩ := orbitSq_bounds (boxOrbit Y v)
  obtain ⟨hμ0, hμ1⟩ := boxWeight_mem Y
  have hfib : 0 < 1 - ‖boxFibre v‖ ^ 2 := by linarith [norm_sq_boxFibre_lt hv]
  have hY := boxWeight_sub_half_mul Y
  set μ := boxWeight Y
  set A := orbitSq (boxOrbit Y v)
  apply orbitNorm_pos
  rcases lt_trichotomy Y 0 with hneg | rfl | hpos
  · left
    have hd : (boxOrbit Y v).1 < 0 := mul_neg_of_neg_of_pos hneg hfib
    have h1 : 2 * μ ≤ 1 := by nlinarith
    intro e
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ (1 - μ) ^ 2 - μ ^ 2 by nlinarith) hA,
      mul_pos (show (0 : ℝ) < (1 - μ) ^ 2 by nlinarith) (neg_pos.2 hd)]
  · right
    rw [show μ = 1 / 2 from boxWeight_zero]
    have hne : -‖boxFibre v‖ < (boxFibre v).re := by
      refine lt_of_le_of_ne (abs_le.1 (Complex.abs_re_le_norm _)).1 fun e => ?_
      have h0 : (boxFibre v).im = 0 := by
        have := Complex.sq_norm (boxFibre v)
        rw [Complex.normSq_apply, ← neg_sq, e] at this
        nlinarith
      obtain ⟨κ, hκ, hre, him⟩ := boxFibre_re_im v
      have hv0 : v ≠ 0 := by
        rintro rfl
        rcases h with h | h | h <;> simp at h
      have hn : boxFibre v ≠ 0 := by
        rw [← norm_pos_iff, norm_boxFibre]
        exact mul_pos boxWidth_pos (norm_pos_iff.2 hv0)
      have hκ0 : κ ≠ 0 := fun e' => hn (Complex.ext (by simp [hre, e']) (by simp [him, e']))
      rw [him, neg_eq_zero, mul_eq_zero, or_iff_right hκ0] at h0
      have h1 : 0 < v.1 := by
        rcases h with h | h | h
        · exact absurd rfl h
        · exact absurd h0 h
        · exact h
      nlinarith [norm_nonneg (boxFibre v), mul_pos (lt_of_le_of_ne hκ (Ne.symm hκ0)) h1]
    simp only [boxOrbit]
    norm_num
    linarith
  · left
    have hd : 0 < (boxOrbit Y v).1 := mul_pos hpos hfib
    have h1 : 1 ≤ 2 * μ := by nlinarith
    intro e
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ μ ^ 2 - (1 - μ) ^ 2 by nlinarith) hB,
      mul_pos (show (0 : ℝ) < μ ^ 2 by nlinarith) hd]

theorem orbit_boxPoint {Y : ℝ} {v : ℝ × ℝ} (hv : ‖v‖ ≤ 1) (h : Y ≠ 0 ∨ v.2 ≠ 0 ∨ 0 < v.1) :
    orbit (boxPoint Y v) = boxOrbit Y v :=
  orbit_orbitLift (orbitNorm_boxOrbit_pos hv h)

theorem ne_zero_of_faceLevel_le {Y : ℝ} {v : ℝ × ℝ} (h : faceLevel Y ≤ v.1) :
    Y ≠ 0 ∨ v.2 ≠ 0 ∨ 0 < v.1 := by
  rcases eq_or_ne Y 0 with rfl | hY
  · refine Or.inr (Or.inr ?_)
    rw [faceLevel, abs_zero] at h
    linarith
  · exact Or.inl hY

theorem continuous_boxFibre : Continuous boxFibre := by
  unfold boxFibre
  have := continuous_round
  fun_prop

theorem continuous_boxOrbit : Continuous fun p : ℝ × ℝ × ℝ => boxOrbit p.1 p.2 := by
  have := continuous_boxFibre
  unfold boxOrbit
  fun_prop

theorem continuous_boxWeight : Continuous boxWeight :=
  Real.smoothTransition.continuous.comp (continuous_id.add continuous_const)

theorem continuousOn_boxPoint : ContinuousOn (fun p : ℝ × ℝ × ℝ => boxPoint p.1 p.2)
    {p | ‖p.2‖ ≤ 1 ∧ faceLevel p.1 ≤ p.2.1} := by
  refine continuousOn_orbitLift.comp (f := fun p : ℝ × ℝ × ℝ =>
    ((boxWeight p.1, 1 - boxWeight p.1), boxOrbit p.1 p.2)) ?_ fun p hp =>
      orbitNorm_boxOrbit_pos hp.1 (ne_zero_of_faceLevel_le hp.2)
  have := continuous_boxWeight
  have := continuous_boxOrbit
  exact (Continuous.prodMk (by fun_prop) (by fun_prop)).continuousOn

/-! ### The face -/

theorem continuous_boxHeight : Continuous boxHeight := by
  unfold boxHeight
  fun_prop

theorem face_bounds {z : ℂ} (hz : ‖z‖ ≤ 1) :
    |(square (Complex.I * z)).1| ≤ 1 ∧ |(square (Complex.I * z)).2| ≤ 1 ∧
      ‖((faceLevel (boxHeight (square (Complex.I * z)).1), (square (Complex.I * z)).2) : ℝ × ℝ)‖
        ≤ 1 := by
  have h : ‖Complex.I * z‖ ≤ 1 := by rwa [norm_mul, Complex.norm_I, one_mul]
  obtain ⟨h1, h2⟩ := abs_square_le h
  exact ⟨h1, h2, norm_pair_le (abs_le.2 (faceLevel_mem (abs_boxHeight_le h1))) h2⟩

theorem continuousOn_facePoint : ContinuousOn facePoint (closedBall 0 1) := by
  have hs : Continuous fun z : ℂ => square (Complex.I * z) := by
    have := continuous_square
    fun_prop
  have hY : Continuous fun z : ℂ => boxHeight (square (Complex.I * z)).1 :=
    continuous_boxHeight.comp hs.fst
  have hk : Continuous faceLevel := by unfold faceLevel; fun_prop
  refine continuousOn_boxPoint.comp (f := fun z : ℂ => (boxHeight (square (Complex.I * z)).1,
    faceLevel (boxHeight (square (Complex.I * z)).1), (square (Complex.I * z)).2)) ?_ fun z hz => ?_
  · exact (hY.prodMk ((hk.comp hY).prodMk hs.snd)).continuousOn
  · exact ⟨(face_bounds (mem_closedBall_zero_iff.1 hz)).2.2, le_rfl⟩

/-- The boundary of the bay. -/
def bayBoundary : Set (ℝ × ℂ) :=
  {q | ‖q.2‖ ≤ boxWidth ∧ boxDepth q ≤ 0 ∧ (boxDepth q = 0 ∨ ‖q.2‖ = boxWidth)}

theorem orbit_facePoint {z : ℂ} (hz : ‖z‖ ≤ 1) : orbit (facePoint z) =
    boxOrbit (boxHeight (square (Complex.I * z)).1)
      (faceLevel (boxHeight (square (Complex.I * z)).1), (square (Complex.I * z)).2) :=
  orbit_boxPoint (face_bounds hz).2.2 (ne_zero_of_faceLevel_le le_rfl)

theorem orbit_facePoint_mem {z : ℂ} (hz : ‖z‖ ≤ 1) : orbit (facePoint z) ∈ bayBoundary ∧
    boxDepth (orbit (facePoint z)) = 0 := by
  obtain ⟨-, -, h⟩ := face_bounds hz
  have hd : boxDepth (orbit (facePoint z)) = 0 := by
    rw [orbit_facePoint hz, boxDepth_boxOrbit _ h, sub_self]
  refine ⟨⟨?_, hd.le, Or.inl hd⟩, hd⟩
  rw [orbit_facePoint hz, boxOrbit, norm_boxFibre]
  exact mul_le_of_le_one_right boxWidth_pos.le h

theorem eq_of_orbit_facePoint_eq {z z' : ℂ} (hz : ‖z‖ ≤ 1) (hz' : ‖z'‖ ≤ 1)
    (h : orbit (facePoint z) = orbit (facePoint z')) : z = z' := by
  rw [orbit_facePoint hz, orbit_facePoint hz'] at h
  obtain ⟨h1, h2⟩ := boxOrbit_inj (face_bounds hz).2.2 h
  simp only [Prod.mk.injEq] at h2
  refine mul_left_cancel₀ Complex.I_ne_zero ?_
  rw [← round_square (Complex.I * z), ← round_square (Complex.I * z'),
    Prod.ext (boxHeight_injective h1) h2.2]

/-! ### The side -/

theorem side_bounds {z : ℂ} (hz : ‖z‖ ≤ 1) :
    |(square (Complex.I * conj z)).1| ≤ 1 ∧ |(square (Complex.I * conj z)).2| ≤ 1 := by
  obtain ⟨h1, h2, -⟩ := face_bounds (z := conj z) (by rwa [Complex.norm_conj])
  exact ⟨h1, h2⟩

theorem sideSquare_spec {Y U : ℝ} (hY : |Y| ≤ 1) (hU : |U| ≤ 1) :
    ‖sideSquare Y U‖ = 1 ∧ (sideSquare Y U).1 ≤ faceLevel Y ∧
      ((sideSquare Y U).1 = faceLevel Y ↔ |Y| = 1 ∨ |U| = 1) ∧
      (|Y| = 1 ∨ |U| = 1 → (sideSquare Y U).2 = U) ∧
      ((sideSquare Y U).2 = 0 → (sideSquare Y U).1 = -1) := by
  have hs : 1 ≤ 2 - |Y| := by linarith
  have hsU : (2 - |Y|) * |U| ≤ 2 - |Y| := mul_le_of_le_one_right (by linarith) hU
  have habs : |(2 - |Y|) * U| = (2 - |Y|) * |U| := by rw [abs_mul, abs_of_pos (by linarith)]
  obtain ⟨f1, f2⟩ : (sideSquare Y U).1 = -1 + 3 / 2 * max 0 ((2 - |Y|) * |U| - 1) ∧
      (sideSquare Y U).2 = max (-1) (min 1 ((2 - |Y|) * U)) := ⟨rfl, rfl⟩
  have hm : -1 ≤ (sideSquare Y U).1 ∧ (sideSquare Y U).1 ≤ faceLevel Y := by
    rw [f1, faceLevel]
    refine ⟨by linarith [le_max_left (0 : ℝ) ((2 - |Y|) * |U| - 1)], ?_⟩
    have : max 0 ((2 - |Y|) * |U| - 1) ≤ 1 - |Y| := max_le (by linarith) (by linarith)
    linarith
  have h2 : |(sideSquare Y U).2| ≤ 1 :=
    abs_le.2 ⟨f2 ▸ le_max_left _ _, f2 ▸ max_le (by norm_num) (min_le_left _ _)⟩
  have h1 : |(sideSquare Y U).1| ≤ 1 :=
    abs_le.2 ⟨hm.1, hm.2.trans (faceLevel_mem hY).2⟩
  have hclamp : 1 ≤ (2 - |Y|) * |U| → |(sideSquare Y U).2| = 1 := fun h => by
    rw [f2]
    rcases le_total 0 U with hU0 | hU0
    · rw [abs_of_nonneg hU0] at h
      rw [min_eq_left h, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1), abs_one]
    · rw [abs_of_nonpos hU0] at h
      rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_neg, abs_one]
  refine ⟨le_antisymm (max_le h1 h2) ?_, hm.2, ?_, ?_, fun h => ?_⟩
  · rcases le_total ((2 - |Y|) * |U|) 1 with h | h
    · refine le_trans ?_ (le_max_left _ _)
      rw [f1, max_eq_left (by linarith)]
      norm_num
    · exact (hclamp h).symm.le.trans (le_max_right _ _)
  · rw [f1, faceLevel]
    constructor
    · intro h
      rcases le_total ((2 - |Y|) * |U|) 1 with h' | h'
      · rw [max_eq_left (by linarith)] at h
        left
        linarith
      · rw [max_eq_right (by linarith)] at h
        right
        have : (2 - |Y|) * (|U| - 1) = 0 := by linarith
        linarith [(mul_eq_zero.1 this).resolve_left (by linarith)]
    · rintro (h | h)
      · rw [h, max_eq_left (by linarith)]
        norm_num
      · rw [h, max_eq_right (by linarith)]
        ring
  · rintro (h | h) <;> rw [f2]
    · rw [h, show (2 - 1) * U = U by ring, min_eq_right (abs_le.1 hU).2,
        max_eq_right (abs_le.1 hU).1]
    · rcases (abs_eq zero_le_one).1 h with rfl | rfl
      · rw [mul_one, min_eq_left hs, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
      · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  · rw [f1, max_eq_left]
    · norm_num
    by_contra hlt
    have := hclamp (by linarith)
    rw [h, abs_zero] at this
    norm_num at this

theorem sideSquare_inj {Y U U' : ℝ} (hY : |Y| ≤ 1) (h : sideSquare Y U = sideSquare Y U') :
    U = U' := by
  have hs : 0 < 2 - |Y| := by linarith
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  simp only [sideSquare] at h1 h2
  have hrec : ∀ t : ℝ, t = max (-1) (min 1 t) + max (-1) (min 1 t) * max 0 (|t| - 1) := by
    intro t
    rcases le_total |t| 1 with a | a
    · rw [max_eq_left (by linarith : |t| - 1 ≤ 0), mul_zero, add_zero, min_eq_right (abs_le.1 a).2,
        max_eq_right (abs_le.1 a).1]
    · rw [max_eq_right (by linarith : 0 ≤ |t| - 1)]
      rcases le_abs.1 a with b | b
      · rw [abs_of_nonneg (by linarith : 0 ≤ t), min_eq_left b,
          max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
        ring
      · rw [abs_of_nonpos (by linarith : t ≤ 0), min_eq_right (by linarith),
          max_eq_left (by linarith)]
        ring
  have key : ∀ s t : ℝ, max (-1) (min 1 s) = max (-1) (min 1 t) →
      max 0 (|s| - 1) = max 0 (|t| - 1) → s = t := fun s t e e' => by
    rw [hrec s, hrec t, e, e']
  have habs : ∀ U, (2 - |Y|) * |U| = |(2 - |Y|) * U| := fun U => by rw [abs_mul, abs_of_pos hs]
  rw [habs, habs] at h1
  exact mul_left_cancel₀ hs.ne' (key _ _ h2 (by linarith))

theorem sideOrbit_mem {z : ℂ} (hz : ‖z‖ ≤ 1) : sideOrbit z ∈ bayBoundary := by
  obtain ⟨h1, h2⟩ := side_bounds hz
  obtain ⟨hn, hle, -⟩ := sideSquare_spec (abs_boxHeight_le h1) h2
  refine ⟨?_, ?_, Or.inr ?_⟩
  · rw [sideOrbit, boxOrbit, norm_boxFibre, hn, mul_one]
  · rw [sideOrbit, boxDepth_boxOrbit _ hn.le]
    linarith
  · rw [sideOrbit, boxOrbit, norm_boxFibre, hn, mul_one]

theorem eq_of_sideOrbit_eq {z z' : ℂ} (hz : ‖z‖ ≤ 1)
    (h : sideOrbit z = sideOrbit z') : z = z' := by
  obtain ⟨hn, -⟩ := sideSquare_spec (abs_boxHeight_le (side_bounds hz).1) (side_bounds hz).2
  obtain ⟨h1, h2⟩ := boxOrbit_inj hn.le h
  rw [← h1] at h2
  have hU := sideSquare_inj (abs_boxHeight_le (side_bounds hz).1) h2
  refine (starRingEnd ℂ).injective (mul_left_cancel₀ Complex.I_ne_zero ?_)
  rw [← round_square (Complex.I * conj z), ← round_square (Complex.I * conj z'),
    Prod.ext (boxHeight_injective h1) hU]

theorem norm_square_eq_one_iff {v : ℝ × ℝ} (h1 : |v.1| ≤ 1) (h2 : |v.2| ≤ 1) :
    ‖v‖ = 1 ↔ |v.1| = 1 ∨ |v.2| = 1 := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  refine ⟨fun h => ?_, fun h => le_antisymm (max_le h1 h2) ?_⟩
  · rcases max_choice |v.1| |v.2| with e | e <;> rw [e] at h
    · exact Or.inl h
    · exact Or.inr h
  · rcases h with h | h
    · exact h.symm.le.trans (le_max_left _ _)
    · exact h.symm.le.trans (le_max_right _ _)

/-- The side meets the face only over the rim. -/
theorem norm_eq_one_of_boxDepth_sideOrbit {z : ℂ} (hz : ‖z‖ ≤ 1) :
    boxDepth (sideOrbit z) = 0 ↔ ‖z‖ = 1 := by
  obtain ⟨h1, h2⟩ := side_bounds hz
  obtain ⟨hn, -, heq, -⟩ := sideSquare_spec (abs_boxHeight_le h1) h2
  rw [sideOrbit, boxDepth_boxOrbit _ hn.le, sub_eq_zero, heq, abs_boxHeight_eq_one_iff,
    ← norm_square_eq_one_iff h1 h2, norm_square, norm_mul, Complex.norm_I, Complex.norm_conj,
    one_mul]

theorem sideOrbit_eq_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    sideOrbit z = orbit (facePoint (conj z)) := by
  obtain ⟨h1, h2⟩ := side_bounds hz.le
  obtain ⟨hn, -, heq, hU, -⟩ := sideSquare_spec (abs_boxHeight_le h1) h2
  have hb : |boxHeight (square (Complex.I * conj z)).1| = 1 ∨
      |(square (Complex.I * conj z)).2| = 1 := by
    rw [abs_boxHeight_eq_one_iff, ← norm_square_eq_one_iff h1 h2, norm_square, norm_mul,
      Complex.norm_I, Complex.norm_conj, one_mul, hz]
  rw [orbit_facePoint (by rw [Complex.norm_conj, hz]), sideOrbit, ← heq.2 hb]
  congr 1
  exact Prod.ext rfl (hU hb)

theorem orbitNorm_sideOrbit_pos {z : ℂ} (hz : ‖z‖ ≤ 1) : 0 < orbitNorm 1 (-1) (sideOrbit z) := by
  obtain ⟨h1, h2⟩ := side_bounds hz
  set Y := boxHeight (square (Complex.I * conj z)).1
  set U := (square (Complex.I * conj z)).2
  obtain ⟨hn, -, -, -, h0⟩ := sideSquare_spec (abs_boxHeight_le h1) h2
  apply orbitNorm_pos
  rcases eq_or_ne Y 0 with hY | hY
  · right
    obtain ⟨κ, hκ, hre, him⟩ := boxFibre_re_im (sideSquare Y U)
    have hb : 0 < ‖boxFibre (sideSquare Y U)‖ := by
      rw [norm_boxFibre, hn, mul_one]; exact boxWidth_pos
    show -|1 * -1| * ‖boxFibre (sideSquare Y U)‖ < 1 * -1 * (boxFibre (sideSquare Y U)).re
    norm_num
    refine lt_of_le_of_ne (Complex.re_le_norm _) fun e => ?_
    have hu : (boxFibre (sideSquare Y U)).im = 0 := by
      have := Complex.sq_norm (boxFibre (sideSquare Y U))
      rw [Complex.normSq_apply, ← e] at this
      nlinarith
    have hκ0 : κ ≠ 0 := fun e' => by
      rw [e', zero_mul] at hre
      rw [← e, hre] at hb
      exact lt_irrefl _ hb
    rw [him, neg_eq_zero, mul_eq_zero, or_iff_right hκ0] at hu
    rw [← e, hre, h0 hu] at hb
    linarith
  · left
    intro e
    have : (sideOrbit z).1 = 0 := by linarith
    rcases mul_eq_zero.1 (show Y * (1 - ‖boxFibre (sideSquare Y U)‖ ^ 2) = 0 from this) with h | h
    · exact hY h
    · linarith [norm_sq_boxFibre_lt hn.le]

/-- The phase of the side turns towards the face. -/
theorem re_mul_facePoint_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 ≤ (z * ((facePoint (conj z)).1 - (facePoint (conj z)).2)).re := by
  obtain ⟨κ, hκ, hz'⟩ := exists_round_eq_smul (square (Complex.I * conj z))
  rw [round_square] at hz'
  set Y₀ := (square (Complex.I * conj z)).1
  set U := (square (Complex.I * conj z)).2
  have hzre : z.re = κ * Y₀ := by
    have := congrArg Complex.im hz'
    simpa using this
  have hzim : z.im = κ * U := by
    have := congrArg Complex.re hz'
    simpa using this
  set Y := boxHeight Y₀
  obtain ⟨κ', hκ', -, him⟩ := boxFibre_re_im (faceLevel Y, U)
  simp only at him
  set w := boxFibre (faceLevel Y, U) with hw
  set q := boxOrbit Y (faceLevel Y, U) with hq
  obtain ⟨hA, hB, hAB, -⟩ := orbitSq_bounds q
  obtain ⟨hμ0, hμ1⟩ := boxWeight_mem Y
  set μ := boxWeight Y
  set r := (Real.sqrt (orbitNorm μ (1 - μ) q))⁻¹
  have hd : (facePoint (conj z)).1 - (facePoint (conj z)).2 =
      r • ((((μ * orbitSq q : ℝ) : ℂ) + ((1 - μ : ℝ) : ℂ) * w) -
        ((μ : ℂ) * conj w + (((1 - μ) * (orbitSq q - q.1) : ℝ) : ℂ))) := by
    rw [smul_sub]
    rfl
  rw [hd, mul_smul_comm, Complex.smul_re, smul_eq_mul]
  refine mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) ?_
  simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.conj_re, Complex.conj_im, hzre,
    hzim, him]
  have hq1 : q.1 = Y * (1 - ‖w‖ ^ 2) := rfl
  have hpos : 0 ≤ 1 - ‖w‖ ^ 2 := by
    have := norm_sq_boxFibre_lt (face_bounds (z := conj z) (by rwa [Complex.norm_conj])).2.2
    linarith
  have hYY : 0 ≤ Y₀ * Y := boxHeight_mul_nonneg Y₀
  have hYμ : 0 ≤ Y₀ * (2 * μ - 1) := by
    rcases eq_or_ne Y 0 with h | h
    · rw [show μ = 1 / 2 by rw [show μ = boxWeight Y from rfl, h, boxWeight_zero]]
      norm_num
    · have h2 := mul_nonneg hYY (boxWeight_sub_half_mul Y)
      nlinarith [mul_self_pos.2 h]
  have hm : w.re ≤ (orbitSq q + (orbitSq q - q.1)) / 2 := by
    have : |w.re| * 2 ≤ orbitSq q + (orbitSq q - q.1) := by
      have := hAB; rw [hq] at this ⊢; simp only [boxOrbit] at this ⊢; linarith
    linarith [le_abs_self w.re]
  have e1 : 0 ≤ κ * (Y₀ * q.1) := by
    rw [hq1, ← mul_assoc Y₀]
    exact mul_nonneg hκ (mul_nonneg hYY hpos)
  have e2 : 0 ≤ κ * ((Y₀ * (2 * μ - 1)) * ((orbitSq q + (orbitSq q - q.1)) / 2 - w.re)) :=
    mul_nonneg hκ (mul_nonneg hYμ (by linarith))
  have e3 : 0 ≤ κ * κ' * (U * U) := mul_nonneg (mul_nonneg hκ hκ') (mul_self_nonneg U)
  nlinarith

theorem facePoint_sub_ne_zero {z : ℂ} (hz : ‖z‖ = 1) :
    (facePoint z).1 - (facePoint z).2 ≠ 0 := by
  intro e
  have ho := orbit_facePoint hz.le
  obtain ⟨h1, h2, hv⟩ := face_bounds hz.le
  simp only [orbit, sub_eq_zero.1 e, sub_self, boxOrbit, Prod.mk.injEq] at ho
  obtain ⟨hY, hw⟩ := ho
  have hY0 : (square (Complex.I * z)).1 = 0 := boxHeight_injective (by
    rw [boxHeight_zero]
    exact (mul_eq_zero.1 hY.symm).resolve_right (by linarith [norm_sq_boxFibre_lt hv]))
  obtain ⟨κ, hκ, hre, him⟩ := boxFibre_re_im
    (faceLevel (boxHeight (square (Complex.I * z)).1), (square (Complex.I * z)).2)
  simp only at hre him
  have hU : |(square (Complex.I * z)).2| = 1 := by
    refine ((norm_square_eq_one_iff h1 h2).1 ?_).resolve_left (by rw [hY0]; norm_num)
    rw [norm_square, norm_mul, Complex.norm_I, hz, one_mul]
  have hκ0 : κ = 0 := by
    rw [← hw] at him
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at him
    rcases (abs_eq zero_le_one).1 hU with u | u <;> rw [u] at him <;> linarith
  rw [hκ0, zero_mul, hY0, boxHeight_zero, faceLevel, abs_zero] at hre
  have hw0 : boxFibre (faceLevel (boxHeight (square (Complex.I * z)).1),
      (square (Complex.I * z)).2) = 0 := by
    refine Complex.ext ?_ (by simp [him, hκ0])
    rw [hY0, boxHeight_zero, faceLevel, abs_zero, hre]
    rfl
  have := norm_boxFibre (faceLevel (boxHeight (square (Complex.I * z)).1),
      (square (Complex.I * z)).2)
  rw [hw0, norm_zero, eq_comm, mul_eq_zero, or_iff_right boxWidth_pos.ne', norm_eq_zero,
    Prod.mk_eq_zero] at this
  rw [this.2, abs_zero] at hU
  exact zero_ne_one hU

theorem sidePhase_ne_zero {z : ℂ} (hz : ‖z‖ ≤ 1) : sidePhase z ≠ 0 := by
  intro e
  have h := congrArg Complex.re e
  rw [sidePhase, Complex.add_re, Complex.ofReal_re, Complex.zero_re] at h
  have h1 : ‖z‖ = 1 := by linarith [re_mul_facePoint_nonneg hz]
  rw [sidePhase, h1, sub_self, Complex.ofReal_zero, zero_add] at e
  exact facePoint_sub_ne_zero (z := conj z) (by rwa [Complex.norm_conj])
    ((mul_eq_zero.1 e).resolve_left (norm_ne_zero_iff.1 (by rw [h1]; norm_num)))

theorem norm_sideUnit {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖‖sidePhase z‖⁻¹ • sidePhase z‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (sidePhase_ne_zero hz))]

theorem orbit_sidePoint {z : ℂ} (hz : ‖z‖ ≤ 1) : orbit (sidePoint z) = sideOrbit z := by
  rw [sidePoint, orbit_mul, orbit_orbitLift (orbitNorm_sideOrbit_pos hz), norm_sideUnit hz,
    one_pow, one_smul]

theorem continuousOn_sidePoint : ContinuousOn sidePoint (closedBall 0 1) := by
  have hc : Continuous fun z : ℂ => square (Complex.I * conj z) := by
    have := continuous_square
    fun_prop
  have ho : Continuous sideOrbit := by
    have := continuous_boxFibre
    have := continuous_boxHeight
    unfold sideOrbit sideSquare boxOrbit
    fun_prop
  have hp : ContinuousOn sidePhase (closedBall 0 1) :=
    (Continuous.continuousOn (by fun_prop)).add (continuousOn_id.mul (ContinuousOn.comp
      (g := fun z => (facePoint z).1 - (facePoint z).2)
      (continuousOn_facePoint.fst.sub continuousOn_facePoint.snd)
      Complex.continuous_conj.continuousOn fun z hz => by
        rwa [mem_closedBall_zero_iff, Complex.norm_conj, ← mem_closedBall_zero_iff]))
  have hu : ContinuousOn (fun z => ‖sidePhase z‖⁻¹ • sidePhase z) (closedBall 0 1) :=
    (hp.norm.inv₀ fun z hz => norm_ne_zero_iff.2
      (sidePhase_ne_zero (mem_closedBall_zero_iff.1 hz))).smul hp
  have hl : ContinuousOn (fun z => orbitLift 1 (-1) (sideOrbit z)) (closedBall 0 1) :=
    continuousOn_orbitLift.comp (f := fun z => (((1 : ℝ), (-1 : ℝ)), sideOrbit z))
      (Continuous.continuousOn (by fun_prop)) fun z hz =>
        orbitNorm_sideOrbit_pos (mem_closedBall_zero_iff.1 hz)
  exact (hu.mul hl.fst).prodMk (hu.mul hl.snd)

/-- Over the rim the side continues the face. -/
theorem sidePoint_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    sidePoint z = (z * (facePoint (conj z)).1, z * (facePoint (conj z)).2) := by
  set v := facePoint (conj z)
  have hv : v.1 - v.2 ≠ 0 := facePoint_sub_ne_zero (by rwa [Complex.norm_conj])
  have hp : sidePhase z = z * (v.1 - v.2) := by
    rw [sidePhase, hz, sub_self, Complex.ofReal_zero, zero_add]
  have key : ∀ x : ℂ, ‖z * (v.1 - v.2)‖⁻¹ • (z * (v.1 - v.2)) *
      (‖((1 : ℝ) : ℂ) * v.1 + ((-1 : ℝ) : ℂ) * v.2‖⁻¹ •
        conj (((1 : ℝ) : ℂ) * v.1 + ((-1 : ℝ) : ℂ) * v.2) * x) = z * x := by
    intro x
    simp only [Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_mul, ← sub_eq_add_neg,
      norm_mul, hz, Complex.real_smul, Complex.ofReal_inv]
    have : (‖v.1 - v.2‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hv)
    field_simp
    rw [← Complex.mul_conj']
    ring
  rw [sidePoint, sideOrbit_eq_of_norm_eq_one hz, orbitLift_orbit, hp, key, key]

/-! ### The child -/

theorem exists_bay_eq (p : ℂ × ℂ) : ∃ q ∈ bayBoundary,
    orbit (boxChild p) = ‖p‖ ^ 2 • q ∧
      (‖p.2‖ ≤ ‖p.1‖ → q = orbit (facePoint (p.2 / p.1))) ∧
      (‖p.1‖ < ‖p.2‖ → q = sideOrbit (p.1 / p.2)) := by
  rw [boxChild]
  split_ifs with h
  · have hz : ‖p.2 / p.1‖ ≤ 1 := by rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)
    refine ⟨_, (orbit_facePoint_mem hz).1, ?_, fun _ => rfl, fun h' => absurd h' (not_lt.2 h)⟩
    rw [orbit_mul, Prod.norm_def, max_eq_left h]
  · have h' := not_le.1 h
    have hz : ‖p.1 / p.2‖ ≤ 1 := by rw [norm_div]; exact div_le_one_of_le₀ h'.le (norm_nonneg _)
    refine ⟨_, sideOrbit_mem hz, ?_, fun h'' => absurd h'' h, fun _ => rfl⟩
    rw [orbit_mul, orbit_sidePoint hz, Prod.norm_def, max_eq_right h'.le]

/-- The bay is star-shaped about `0`. -/
theorem bay_smul {q : ℝ × ℂ} (hq : q ∈ bayBoundary) {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1) :
    boxDepth (s • q) < 0 ∧ ‖(s • q).2‖ < boxWidth := by
  obtain ⟨hw, hd, -⟩ := hq
  have hw1 : 0 < 1 - ‖q.2‖ ^ 2 := by
    rw [boxWidth] at hw
    nlinarith [norm_nonneg q.2]
  have hn : ‖(s • q).2‖ = s * ‖q.2‖ := by
    rw [Prod.smul_snd, norm_smul, Real.norm_of_nonneg hs]
  refine ⟨?_, ?_⟩
  · have hfrac : |(s • q).1| / (1 - ‖(s • q).2‖ ^ 2) ≤ s * (|q.1| / (1 - ‖q.2‖ ^ 2)) := by
      rw [hn, Prod.smul_fst, smul_eq_mul, abs_mul, abs_of_nonneg hs, ← mul_div_assoc]
      have : s * ‖q.2‖ ≤ ‖q.2‖ := mul_le_of_le_one_left (norm_nonneg _) hs1.le
      exact div_le_div_of_nonneg_left (mul_nonneg hs (abs_nonneg _)) hw1 (by
        nlinarith [norm_nonneg q.2, mul_nonneg hs (norm_nonneg q.2)])
    simp only [boxDepth] at hd
    simp only [boxDepth, Prod.smul_snd, mul_smul_comm, smul_comm (boxWidth⁻¹) s,
      square_smul_of_nonneg hs, Prod.smul_fst, smul_eq_mul]
    simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul] at hfrac
    nlinarith
  · rw [hn]
    rcases hs.eq_or_lt with rfl | hs0
    · rw [zero_mul]; exact boxWidth_pos
    · calc s * ‖q.2‖ ≤ s * boxWidth := mul_le_mul_of_nonneg_left hw hs
        _ < boxWidth := mul_lt_of_lt_one_left boxWidth_pos hs1

theorem bay_eq_of_smul_eq {q q' : ℝ × ℂ} (hq : q ∈ bayBoundary) (hq' : q' ∈ bayBoundary)
    {s s' : ℝ} (hs : 0 < s) (hs' : 0 < s') (h : s • q = s' • q') : s = s' ∧ q = q' := by
  have key : ∀ {a b : ℝ × ℂ} {t t' : ℝ}, a ∈ bayBoundary → b ∈ bayBoundary → 0 < t' → 0 ≤ t →
      t < t' → t • a ≠ t' • b := by
    intro a b t t' ha hb ht' ht hlt e
    obtain ⟨h1, h2⟩ := bay_smul ha (div_nonneg ht ht'.le) ((div_lt_one ht').2 hlt)
    rw [div_eq_inv_mul, mul_smul, e, inv_smul_smul₀ ht'.ne'] at h1 h2
    rcases hb.2.2 with h | h
    · exact h1.ne h
    · exact h2.ne h
  rcases lt_trichotomy s s' with hlt | rfl | hlt
  · exact absurd h (key hq hq' hs' hs.le hlt)
  · exact ⟨rfl, smul_right_injective _ hs.ne' h⟩
  · exact absurd h.symm (key hq' hq hs hs'.le hlt)

theorem boxChild_eq_zero_iff {p : ℂ × ℂ} : boxChild p = 0 ↔ p = 0 := by
  constructor
  · intro h
    by_contra hp
    obtain ⟨q, ⟨-, -, hq⟩, he, -⟩ := exists_bay_eq p
    have h0 : ‖p‖ ^ 2 • q = 0 := by
      rw [← he, h]
      simp [orbit]
    rcases smul_eq_zero.1 h0 with e | rfl
    · exact hp (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 e))
    · rcases hq with h | h
      · simp [boxDepth, square, rescale_zero] at h
      · rw [Prod.snd_zero, norm_zero] at h
        exact boxWidth_pos.ne h
  · rintro rfl
    simp [boxChild]

/-- **The map of the child is injective.** -/
theorem injOn_boxChild : InjOn boxChild (closedBall 0 1) := by
  intro p _ p' _ h
  rcases eq_or_ne p 0 with rfl | hp
  · exact (boxChild_eq_zero_iff.1 (h.symm.trans (boxChild_eq_zero_iff.2 rfl))).symm
  have hp' : p' ≠ 0 := fun e => hp (boxChild_eq_zero_iff.1 (h.trans (boxChild_eq_zero_iff.2 e)))
  obtain ⟨q, hq, he, hf, hs⟩ := exists_bay_eq p
  obtain ⟨q', hq', he', hf', hs'⟩ := exists_bay_eq p'
  obtain ⟨hnn, rfl⟩ := bay_eq_of_smul_eq hq hq' (pow_pos (norm_pos_iff.2 hp) 2)
    (pow_pos (norm_pos_iff.2 hp') 2) (by rw [← he, h, he'])
  have hne : ∀ {v : ℂ × ℂ} {x x' : ℂ}, orbit v ∈ bayBoundary →
      (x * v.1, x * v.2) = (x' * v.1, x' * v.2) → x = x' := by
    intro v x x' hv e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    by_contra hx
    have a1 : v.1 = 0 := by
      by_contra a; exact hx (mul_right_cancel₀ a e1)
    have a2 : v.2 = 0 := by
      by_contra a; exact hx (mul_right_cancel₀ a e2)
    rw [show v = 0 from Prod.ext a1 a2] at hv
    rcases hv.2.2 with h | h
    · simp [boxDepth, orbit, square, rescale_zero] at h
    · simp [orbit] at h
      exact boxWidth_pos.ne h
  have hdiv : ∀ {a b : ℂ}, ‖a‖ ≤ ‖b‖ → ‖a / b‖ ≤ 1 := fun h => by
    rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)
  have hne0 : ∀ {r : ℂ × ℂ}, r ≠ 0 → ‖r.2‖ ≤ ‖r.1‖ → r.1 ≠ 0 := fun hr hl e => hr (Prod.ext e
    (norm_le_zero_iff.1 (by simpa [e] using hl)))
  -- a point of the side is not one of the face
  have hmix : ∀ {r r' : ℂ × ℂ}, ‖r.2‖ ≤ ‖r.1‖ → ‖r'.1‖ < ‖r'.2‖ →
      orbit (facePoint (r.2 / r.1)) = sideOrbit (r'.1 / r'.2) → False := by
    intro r r' hr hr' e
    have h0 := (orbit_facePoint_mem (hdiv hr)).2
    rw [e, norm_eq_one_of_boxDepth_sideOrbit (hdiv hr'.le), norm_div] at h0
    exact hr'.ne ((div_eq_one_iff_eq (norm_ne_zero_iff.2 fun e' => by
      rw [e', norm_zero] at hr'; exact not_lt.2 (norm_nonneg _) hr')).1 h0)
  simp only [boxChild] at h
  split_ifs at h with hc hc' hc'
  · obtain ⟨z, hz⟩ : ∃ z, z = p.2 / p.1 := ⟨_, rfl⟩
    have hz' : p'.2 / p'.1 = z := by
      rw [hz]
      exact eq_of_orbit_facePoint_eq (hdiv hc') (hdiv hc) ((hf' hc').symm.trans (hf hc))
    rw [← hz, hz'] at h
    have hx := hne (hz ▸ (orbit_facePoint_mem (hdiv hc)).1) h
    refine Prod.ext hx ?_
    rw [← div_mul_cancel₀ p.2 (hne0 hp hc), ← div_mul_cancel₀ p'.2 (hne0 hp' hc'), ← hz, hz', hx]
  · exact (hmix hc (not_le.1 hc') ((hf hc).symm.trans (hs' (not_le.1 hc')))).elim
  · exact (hmix hc' (not_le.1 hc) ((hf' hc').symm.trans (hs (not_le.1 hc)))).elim
  · obtain ⟨z, hz⟩ : ∃ z, z = p.1 / p.2 := ⟨_, rfl⟩
    have hz' : p'.1 / p'.2 = z := by
      rw [hz]
      exact eq_of_sideOrbit_eq (hdiv (not_le.1 hc').le)
        ((hs' (not_le.1 hc')).symm.trans (hs (not_le.1 hc)))
    rw [← hz, hz'] at h
    have hm : orbit (sidePoint z) ∈ bayBoundary := by
      rw [hz, orbit_sidePoint (hdiv (not_le.1 hc).le)]
      exact sideOrbit_mem (hdiv (not_le.1 hc).le)
    have hx := hne hm h
    have hn2 : ∀ {r : ℂ × ℂ}, ‖r.1‖ < ‖r.2‖ → r.2 ≠ 0 := fun hr e => by
      rw [e, norm_zero] at hr; exact not_lt.2 (norm_nonneg _) hr
    refine Prod.ext ?_ hx
    rw [← div_mul_cancel₀ p.1 (hn2 (not_le.1 hc)), ← div_mul_cancel₀ p'.1 (hn2 (not_le.1 hc')),
      ← hz, hz', hx]

/-- The rest of the box meets the child only in the face, over the circle. -/
theorem eq_of_boxPoint_eq_boxChild {Y : ℝ} {v : ℝ × ℝ} (hv : ‖v‖ ≤ 1) (hl : faceLevel Y ≤ v.1)
    {x : ℂ} (hx : ‖x‖ = 1) {p : ℂ × ℂ} (hp : ‖p‖ ≤ 1)
    (h : (x * (boxPoint Y v).1, x * (boxPoint Y v).2) = boxChild p) :
    ‖p.1‖ = 1 ∧ v.1 = faceLevel Y := by
  have ho := congrArg orbit h
  rw [orbit_mul, orbit_boxPoint hv (ne_zero_of_faceLevel_le hl), hx, one_pow, one_smul] at ho
  have hd : 0 ≤ boxDepth (boxOrbit Y v) := by rw [boxDepth_boxOrbit _ hv]; linarith
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [boxChild_eq_zero_iff.2 rfl] at ho
    rw [ho] at hd
    simp [boxDepth, orbit, square, rescale_zero] at hd
    norm_num at hd
  obtain ⟨q, hq, he, hf, hs⟩ := exists_bay_eq p
  rw [he] at ho
  rw [ho] at hd
  have hn : ‖p‖ = 1 := by
    by_contra hne
    have := lt_of_le_of_ne hp hne
    exact absurd hd (not_le.2 (bay_smul hq (sq_nonneg _)
      (pow_lt_one₀ (norm_nonneg _) this two_ne_zero)).1)
  rw [hn, one_pow, one_smul] at hd ho
  have h0 : boxDepth q = 0 := le_antisymm hq.2.1 hd
  refine ⟨?_, ?_⟩
  · rw [Prod.norm_def] at hn
    rcases le_or_gt ‖p.2‖ ‖p.1‖ with h' | h'
    · rwa [max_eq_left h'] at hn
    · rw [max_eq_right h'.le] at hn
      rw [hs h', norm_eq_one_of_boxDepth_sideOrbit (by
        rw [norm_div, hn, div_one]; exact hn ▸ h'.le), norm_div, hn, div_one] at h0
      exact absurd h0 (hn ▸ h').ne
  · rw [← ho, boxDepth_boxOrbit _ hv] at h0
    linarith

/-- **The map of the child is continuous.** -/
theorem continuousOn_boxChild : ContinuousOn boxChild (closedBall 0 1) := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
    continuousOn_facePoint).isBounded.exists_norm_le
  obtain ⟨C', hC'⟩ := ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
    continuousOn_sidePoint).isBounded.exists_norm_le
  have hscale : ∀ {F : ℂ → ℂ × ℂ} {K : ℝ}, (∀ z : ℂ, ‖z‖ ≤ 1 → ‖F z‖ ≤ K) →
      ContinuousOn F (closedBall 0 1) →
      ContinuousOn (fun r : ℂ × ℂ => (r.1 * (F (r.2 / r.1)).1, r.1 * (F (r.2 / r.1)).2))
        {r | ‖r.2‖ ≤ ‖r.1‖} := by
    intro F K hK hF r hr
    rcases eq_or_ne r.1 0 with e | e
    · refine Metric.continuousWithinAt_iff.2 fun ε hε => ?_
      refine ⟨ε / (|K| + 1), by positivity, fun x hx hd => ?_⟩
      have hr2 : r.2 = 0 := norm_le_zero_iff.1 (by simpa [e] using (show ‖r.2‖ ≤ ‖r.1‖ from hr))
      have hx1 : ‖x.1‖ < ε / (|K| + 1) := by
        have := (show ‖x.1 - r.1‖ ≤ dist x r from
          (le_max_left _ _).trans_eq (dist_eq_norm x r).symm)
        rw [e, sub_zero] at this
        linarith
      have hb : ‖F (x.2 / x.1)‖ ≤ |K| := (hK _ (by
        rw [norm_div]; exact div_le_one_of_le₀ hx (norm_nonneg _))).trans (le_abs_self _)
      rw [e, zero_mul, zero_mul, dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_zero,
        sub_zero, norm_mul, norm_mul, ← mul_max_of_nonneg _ _ (norm_nonneg _), ← Prod.norm_def]
      calc ‖x.1‖ * ‖F (x.2 / x.1)‖ ≤ ‖x.1‖ * |K| := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
        _ ≤ ε / (|K| + 1) * |K| := mul_le_mul_of_nonneg_right hx1.le (abs_nonneg _)
        _ < ε / (|K| + 1) * (|K| + 1) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
        _ = ε := div_mul_cancel₀ _ (by positivity)
    · have hc : ContinuousWithinAt (fun x : ℂ × ℂ => F (x.2 / x.1)) {r | ‖r.2‖ ≤ ‖r.1‖} r :=
        (hF _ (mem_closedBall_zero_iff.2 (by
          rw [norm_div]; exact div_le_one_of_le₀ hr (norm_nonneg _)))).comp
          (continuous_snd.continuousWithinAt.div continuous_fst.continuousWithinAt e)
          fun x hx => mem_closedBall_zero_iff.2 (by
            rw [norm_div]; exact div_le_one_of_le₀ hx (norm_nonneg _))
      exact (continuous_fst.continuousWithinAt.mul hc.fst).prodMk
        (continuous_fst.continuousWithinAt.mul hc.snd)
  have h1 := hscale (fun z hz => hC _ ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩) continuousOn_facePoint
  have h2 := (hscale (fun z hz => hC' _ ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩)
    continuousOn_sidePoint).comp (f := Prod.swap) (s := {r : ℂ × ℂ | ‖r.1‖ ≤ ‖r.2‖})
      continuous_swap.continuousOn fun r hr => hr
  refine ((h1.congr fun r hr => ?_).union_of_isClosed (h2.congr fun r hr => ?_)
    (isClosed_le continuous_snd.norm continuous_fst.norm)
    (isClosed_le continuous_fst.norm continuous_snd.norm)).mono fun r _ =>
      le_total ‖r.2‖ ‖r.1‖
  · show boxChild r = _
    rw [boxChild, if_pos (show ‖r.2‖ ≤ ‖r.1‖ from hr)]
  · show boxChild r = _
    rw [boxChild]
    split_ifs with h
    · have hn : ‖r.1‖ = ‖r.2‖ := le_antisymm hr h
      simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
      rcases eq_or_ne r.2 0 with e | e
      · have : r.1 = 0 := norm_eq_zero.1 (by rw [hn, e, norm_zero])
        simp [e, this]
      · have hz : ‖r.1 / r.2‖ = 1 := by rw [norm_div, hn, div_self (norm_ne_zero_iff.2 e)]
        have hinv : conj (r.1 / r.2) = r.2 / r.1 := by
          rw [← inv_div r.1 r.2, ← Complex.inv_eq_conj hz]
        rw [sidePoint_of_norm_eq_one hz, hinv, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ e]
    · rfl

end

end StageHandle

end DiscEmbedding
