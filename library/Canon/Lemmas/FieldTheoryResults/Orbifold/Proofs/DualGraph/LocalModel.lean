/-
The dual lines of a tetrahedron in barycentric coordinates.
-/
import Canon.RibbonGraph.Boundary
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The dual lines of a tetrahedron in barycentric coordinates

A point of a tetrahedron `0 < 1 < 2 < 3` is written by its coordinates at the vertices `1, 2, 3`.
The coupon of the dual graph lies about the centre, spanned by the steps to the right and up; the
line to the face without the vertex `i` leaves it along `± up`, stays in a convex region, which
contains the centre of that face in its closure, and moves with falling `i`-th coordinate.  The
framing along the face is on the positive side of its sheets wherever that coordinate falls.

## Main definitions

* `FieldTheoryResults.Orbifold.Dual.bary`: all four coordinates.
* `FieldTheoryResults.Orbifold.Dual.legRegion`: the region of a line beyond its coupon.

## Main results

* `FieldTheoryResults.Orbifold.Dual.det3_sheets`: the sign of the sheets.
* `FieldTheoryResults.Orbifold.Dual.exists_connecting_curve`: curves in a convex set along which a linear
  form falls, with given jets at the two ends.
-/

open Set Filter RibbonGraphB
open scoped Topology

noncomputable section

namespace FieldTheoryResults.Orbifold.Dual

/-- The linear part of the four coordinates. -/
def rate : ℝ × ℝ × ℝ →L[ℝ] Fin 4 → ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => ![-a.1 - a.2.1 - a.2.2, a.1, a.2.1, a.2.2]
      map_add' := fun a b => by
        ext i
        fin_cases i <;> simp
        ring
      map_smul' := fun t a => by
        ext i
        fin_cases i <;> simp
        ring }

/-- The values of the linear part. -/
theorem rate_apply (a : ℝ × ℝ × ℝ) :
    rate a = ![-a.1 - a.2.1 - a.2.2, a.1, a.2.1, a.2.2] :=
  rfl

/-- The four coordinates of a point given by those at the vertices `1, 2, 3`. -/
def bary (z : ℝ × ℝ × ℝ) : Fin 4 → ℝ :=
  Pi.single 0 1 + rate z

/-- The values of the coordinates. -/
theorem bary_apply (z : ℝ × ℝ × ℝ) :
    bary z = ![1 - z.1 - z.2.1 - z.2.2, z.1, z.2.1, z.2.2] := by
  ext i
  fin_cases i <;> simp [bary, rate_apply]
  ring

/-- The coordinates add up to one. -/
theorem sum_bary (z : ℝ × ℝ × ℝ) : ∑ i, bary z i = 1 := by
  simp [bary_apply, Fin.sum_univ_four]
  ring

/-- The velocities of the coordinates add up to zero. -/
theorem sum_rate (a : ℝ × ℝ × ℝ) : ∑ i, rate a i = 0 := by
  simp [rate_apply, Fin.sum_univ_four]
  ring

/-- The coordinates along a segment. -/
theorem bary_combination (z z' : ℝ × ℝ × ℝ) {a b : ℝ} (hab : a + b = 1) :
    bary (a • z + b • z') = a • bary z + b • bary z' := by
  simp only [bary, map_add, map_smul, smul_add]
  rw [add_add_add_comm (a • (Pi.single 0 1 : Fin 4 → ℝ)), ← add_smul, hab, one_smul]

/-- The coordinates are continuous. -/
theorem continuous_bary : Continuous bary :=
  continuous_const.add rate.continuous

/-- The derivative of the coordinates. -/
theorem hasFDerivAt_bary (z : ℝ × ℝ × ℝ) : HasFDerivAt bary rate z :=
  rate.hasFDerivAt.const_add _

/-- The coordinates at the vertices `1, 2, 3`. -/
def lastThree : (Fin 4 → ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearMap.proj 1).prod
    ((ContinuousLinearMap.proj 2).prod (ContinuousLinearMap.proj 3))

/-- The values of the projection. -/
theorem lastThree_apply (l : Fin 4 → ℝ) : lastThree l = (l 1, l 2, l 3) :=
  rfl

/-- The last three coordinates determine a point. -/
theorem lastThree_bary (z : ℝ × ℝ × ℝ) : lastThree (bary z) = z := by
  simp [lastThree_apply, bary_apply]

/-- The last three coordinates determine a velocity. -/
theorem lastThree_rate (a : ℝ × ℝ × ℝ) : lastThree (rate a) = a := by
  simp [lastThree_apply, rate_apply]

/-- Coordinates of sum one are given by the last three. -/
theorem bary_lastThree {l : Fin 4 → ℝ} (h : ∑ i, l i = 1) : bary (lastThree l) = l := by
  rw [Fin.sum_univ_four] at h
  ext i
  fin_cases i <;> simp [bary_apply, lastThree_apply]
  linarith

/-- Velocities of sum zero are given by the last three. -/
theorem rate_lastThree {l : Fin 4 → ℝ} (h : ∑ i, l i = 0) : rate (lastThree l) = l := by
  rw [Fin.sum_univ_four] at h
  ext i
  fin_cases i <;> simp [rate_apply, lastThree_apply]
  linarith

/-- The row that measures the sheets along the face without the vertex `i`. -/
def sheetRow (i : Fin 4) : ℝ × ℝ × ℝ :=
  ![(1, -2, 1), (0, -2, 1), (-2, 0, 1), (-2, 1, 0)] i

/-- The row has `1, -2, 1` at the vertices of the face. -/
theorem sheetRow_eq (i : Fin 4) :
    sheetRow i = lastThree (i.insertNth 0 ![1, -2, 1]) := by
  fin_cases i <;> rfl

/-- The step from the lowest to the highest vertex of a face. -/
def faceStep (i : Fin 4) : ℝ × ℝ × ℝ :=
  ![(-1, 0, 1), (0, 0, 1), (0, 0, 1), (0, 1, 0)] i

/-- The step has `-1, 0, 1` at the vertices of the face. -/
theorem rate_faceStep (i : Fin 4) : rate (faceStep i) = i.insertNth 0 ![-1, 0, 1] := by
  refine (congrArg rate ?_).trans (rate_lastThree (l := i.insertNth 0 ![-1, 0, 1]) ?_)
  · fin_cases i <;> rfl
  · simp [Fin.sum_univ_succAbove _ i, Fin.sum_univ_three]

/-- The centre of a face. -/
def faceCentre (i : Fin 4) : ℝ × ℝ × ℝ :=
  ![(1 / 3, 1 / 3, 1 / 3), (0, 1 / 3, 1 / 3), (1 / 3, 0, 1 / 3), (1 / 3, 1 / 3, 0)] i

/-- The centre of the tetrahedron. -/
def centre : ℝ × ℝ × ℝ :=
  (1 / 4, 1 / 4, 1 / 4)

/-- The step to the right along a coupon: `l₁ + l₂` grows and `l₀ + l₂` stays. -/
def rightStep : ℝ × ℝ × ℝ :=
  (1, 1, -1)

/-- The step along a coupon at which `l₀ + l₂` grows and `l₁ + l₂` stays. -/
def upStep : ℝ × ℝ × ℝ :=
  (-1, 1, -1)

/-- The direction in which the line to the face without the vertex `i` leaves its coupon. -/
def awayStep (i : Fin 4) : ℝ × ℝ × ℝ :=
  ((-1 : ℝ) ^ ((i : ℕ) + 1)) • upStep

/-- **The sign of the sheets.** Along the face without the vertex `i` the determinant of a
velocity, the row of the sheets and the step along the face is twice the rate of the `i`-th
coordinate, up to the sign of `i`. -/
theorem det3_sheets (i : Fin 4) (a : ℝ × ℝ × ℝ) (c : ℝ) :
    (-1 : ℝ) ^ (i : ℕ) * det3 a (sheetRow i) (faceStep i + c • a) = 2 * rate a i := by
  fin_cases i <;>
    simp [det3, sheetRow, faceStep, rate_apply] <;> ring

/-- Leaving the coupon, the front is on the positive side of the sheets. -/
theorem det3_front (i : Fin 4) :
    (-1 : ℝ) ^ (i : ℕ) * det3 (awayStep i) (sheetRow i) (-1, 1, 1) < 0 := by
  fin_cases i <;>
    norm_num [det3, sheetRow, awayStep, upStep]

/-- The step along a face is in front of the coupon. -/
theorem det3_rightStep_upStep_faceStep (i : Fin 4) :
    det3 rightStep upStep (faceStep i) = 2 := by
  fin_cases i <;>
    norm_num [det3, rightStep, upStep, faceStep]

/-- Leaving the coupon, the coordinate of the opposite vertex falls. -/
theorem rate_awayStep_self (i : Fin 4) : rate (awayStep i) i = -1 := by
  fin_cases i <;> norm_num [rate_apply, awayStep, upStep]

/-- The height of a point over the middle of the coupon on the side of the face without `i`. -/
def height (i : Fin 4) (z : ℝ × ℝ × ℝ) : ℝ :=
  (-1) ^ ((i : ℕ) + 1) * (bary z 0 + bary z 2 - 1 / 2)

/-- The quarter of the face without the vertex `i`. -/
def InQuarter (i : Fin 4) (x : Fin 4 → ℝ) : Prop :=
  x i + x (i + 2) < 1 / 2 ∧ x i + x i.rev < 1 / 2

/-- The open part of the tetrahedron in which the line to the face without `i` runs once it is
higher than `θ` over the coupon. -/
def legRegion (i : Fin 4) (θ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {z | (∀ j, 0 < bary z j) ∧ InQuarter i (bary z) ∧ θ < height i z}

/-- The region is open. -/
theorem isOpen_legRegion (i : Fin 4) (θ : ℝ) : IsOpen (legRegion i θ) := by
  have hc : ∀ j, Continuous fun z => bary z j := fun j =>
    (continuous_apply j).comp continuous_bary
  rw [legRegion, ofPred_and, ofPred_and]
  refine IsOpen.inter ?_ (IsOpen.inter ?_ (isOpen_lt continuous_const
    (continuous_const.mul (((hc 0).add (hc 2)).sub continuous_const))))
  · rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (hc j)
  · exact (isOpen_lt ((hc i).add (hc _)) continuous_const).inter
      (isOpen_lt ((hc i).add (hc _)) continuous_const)

/-- The region is convex. -/
theorem convex_legRegion (i : Fin 4) (θ : ℝ) : Convex ℝ (legRegion i θ) := by
  rintro z ⟨hz, hq, hh⟩ z' ⟨hz', hq', hh'⟩ a b ha hb hab
  have key : ∀ {u v c : ℝ}, u < c → v < c → a * u + b * v < c := fun {u v c} hu hv =>
    mem_Iio.1 (convex_Iio (𝕜 := ℝ) c (mem_Iio.2 hu) (mem_Iio.2 hv) ha hb hab)
  have key' : ∀ {u v c : ℝ}, c < u → c < v → c < a * u + b * v := fun {u v c} hu hv =>
    mem_Ioi.1 (convex_Ioi (𝕜 := ℝ) c (mem_Ioi.2 hu) (mem_Ioi.2 hv) ha hb hab)
  simp only [legRegion, mem_ofPred_eq, InQuarter, height, bary_combination z z' hab,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨fun j => key' (hz j) (hz' j), ⟨?_, ?_⟩, ?_⟩
  · convert key hq.1 hq'.1 using 1; ring
  · convert key hq.2 hq'.2 using 1; ring
  · convert key' hh hh' using 1
    simp only [height]
    obtain rfl : b = 1 - a := by linarith
    ring

/-- The coordinates of the centre of a face. -/
theorem bary_faceCentre (i : Fin 4) :
    bary (faceCentre i) = i.insertNth 0 ![1 / 3, 1 / 3, 1 / 3] := by
  refine (congrArg bary ?_).trans (bary_lastThree (l := i.insertNth 0 ![1 / 3, 1 / 3, 1 / 3]) ?_)
  · fin_cases i <;> rfl
  · rw [Fin.sum_univ_succAbove _ i]
    norm_num [Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecTail, Matrix.vecHead]

/-- The centre of a face is in its quarter. -/
theorem inQuarter_faceCentre (i : Fin 4) : InQuarter i (bary (faceCentre i)) := by
  fin_cases i <;>
    norm_num [InQuarter, bary_apply, faceCentre, Fin.rev, Fin.ext_iff, Fin.add_def,
      Matrix.cons_val_two, Matrix.vecTail, Matrix.vecHead]

/-- The centre of a face is a sixth over the middle of the coupon. -/
theorem height_faceCentre (i : Fin 4) : height i (faceCentre i) = 1 / 6 := by
  fin_cases i <;> norm_num [height, bary_apply, faceCentre, Matrix.vecTail, Matrix.vecHead,
    Matrix.cons_val_two]

section Connecting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Connecting two jets.** In an open convex set, a linear form that is larger at the first
point and falls along both given velocities falls along some curve from the first jet to the
second. -/
theorem exists_connecting_curve {R : Set E} (hR : IsOpen R) (hconv : Convex ℝ R)
    (l : E →L[ℝ] ℝ) {p a q b : E} (hp : p ∈ R) (hq : q ∈ R) (ha : l a < 0) (hb : l b < 0)
    (hpq : l q < l p) :
    ∃ c c' : ℝ → E, c 0 = p ∧ c' 0 = a ∧ c 1 = q ∧ c' 1 = b ∧
      ContinuousOn c' (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt c (c' t) t ∧ c t ∈ R ∧ l (c' t) < 0 := by
  obtain ⟨δ, hδ, hδp, hδq, hδl⟩ : ∃ δ : ℝ, 0 < δ ∧ (∀ s ∈ Icc (0 : ℝ) δ, p + s • a ∈ R) ∧
      (∀ s ∈ Icc (0 : ℝ) δ, q - s • b ∈ R) ∧ δ * (|l a| + |l b|) < l p - l q := by
    have h₁ : ∀ᶠ s : ℝ in 𝓝 0, p + s • a ∈ R ∧ q - s • b ∈ R :=
      ((Continuous.tendsto' (by fun_prop) 0 p (by simp)).eventually (hR.mem_nhds hp)).and
        ((Continuous.tendsto' (by fun_prop) 0 q (by simp)).eventually (hR.mem_nhds hq))
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 h₁
    have h₂ : 0 < |l a| + |l b| + 1 := by positivity
    refine ⟨min (r / 2) ((l p - l q) / (|l a| + |l b| + 1)),
      lt_min (half_pos hr) (div_pos (sub_pos.2 hpq) h₂),
      fun s hs => (hball ?_).1, fun s hs => (hball ?_).2, ?_⟩
    · rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      linarith [hs.2.trans (min_le_left _ _)]
    · rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      linarith [hs.2.trans (min_le_left _ _)]
    · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_lt ?_
      rw [div_mul_eq_mul_div, div_lt_iff₀ h₂]
      exact mul_lt_mul_of_pos_left (by linarith) (sub_pos.2 hpq)
  set φ : ℝ → ℝ := fun t => δ * t / (δ + t) with hφ
  set φ' : ℝ → ℝ := fun t => δ ^ 2 / (δ + t) ^ 2 with hφ'
  have hd : ∀ t : ℝ, 0 ≤ t → HasDerivAt φ (φ' t) t := fun t ht => by
    have h := ((hasDerivAt_id t).const_mul δ).div ((hasDerivAt_id t).const_add δ)
      (by simp only [id]; linarith)
    refine h.congr_deriv ?_
    simp only [hφ', id]
    ring
  have hφm : ∀ t : ℝ, 0 ≤ t → φ t ∈ Icc (0 : ℝ) δ := fun t ht => by
    have h : 0 < δ + t := by linarith
    refine ⟨by positivity, ?_⟩
    rw [hφ, div_le_iff₀ h]
    nlinarith
  set A : ℝ → E := fun t => p + φ t • a with hA
  set B : ℝ → E := fun t => q - φ (1 - t) • b with hB
  set χ : ℝ → ℝ := fun t => 3 * t ^ 2 - 2 * t ^ 3 with hχ
  refine ⟨fun t => (1 - χ t) • A t + χ t • B t,
    fun t => ((1 - χ t) * φ' t) • a + (χ t * φ' (1 - t)) • b + (6 * t * (1 - t)) • (B t - A t),
    by simp [hχ, hA, hφ], ?_, by norm_num [hχ, hB, hφ], ?_, ?_, fun t ht => ⟨?_, ?_, ?_⟩⟩
  · simp [hχ, hφ', hδ.ne']
  · have h : δ + (1 - 1) = δ := by ring
    simp [hχ, hφ', hδ.ne']
    norm_num
  · have hc : ∀ {f : ℝ → ℝ}, (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f t) → Continuous f →
        ContinuousOn (fun t => φ (f t)) (Icc 0 1) ∧ ContinuousOn (fun t => φ' (f t)) (Icc 0 1) :=
      fun {f} hf hfc => by
        refine ⟨((continuous_const.mul hfc).continuousOn).div
          (continuous_const.add hfc).continuousOn fun t ht => ?_,
          continuousOn_const.div ((continuous_const.add hfc).pow 2).continuousOn fun t ht => ?_⟩
        · linarith [hf t ht]
        · exact pow_ne_zero _ (by linarith [hf t ht])
    obtain ⟨h1, h1'⟩ := hc (f := id) (fun t ht => ht.1) continuous_id
    obtain ⟨h2, h2'⟩ := hc (f := fun t => 1 - t) (fun t ht => by linarith [ht.2])
      (continuous_const.sub continuous_id)
    have hχc : ContinuousOn χ (Icc 0 1) := by rw [hχ]; fun_prop
    refine ((((continuousOn_const.sub hχc).mul h1').smul continuousOn_const).add
      ((hχc.mul h2').smul continuousOn_const)).add ?_
    exact ((by fun_prop : Continuous fun t : ℝ => 6 * t * (1 - t)).continuousOn).smul
      ((continuousOn_const.sub (h2.smul continuousOn_const)).sub
        (continuousOn_const.add (h1.smul continuousOn_const)))
  · have hA' : HasDerivAt A (φ' t • a) t := ((hd t ht.1).smul_const a).const_add p
    have hB' : HasDerivAt B (φ' (1 - t) • b) t := by
      have h₀ : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := (hasDerivAt_id' t).const_sub 1
      have h := (((hd (1 - t) (by linarith [ht.2])).comp t h₀).smul_const b).const_sub q
      refine h.congr_deriv ?_
      module
    have hχ' : HasDerivAt χ (6 * t * (1 - t)) t := by
      refine (((hasDerivAt_pow 2 t).const_mul (3 : ℝ)).fun_sub
        ((hasDerivAt_pow 3 t).const_mul (2 : ℝ))).congr_deriv ?_
      push_cast
      ring
    refine (((hχ'.const_sub 1).fun_smul hA').fun_add (hχ'.fun_smul hB')).congr_deriv ?_
    module
  · refine hconv (hδp _ (hφm t ht.1)) (hδq _ (hφm (1 - t) (by linarith [ht.2]))) ?_ ?_ (by ring)
    · rw [hχ]; nlinarith [ht.1, ht.2, sq_nonneg (1 - t)]
    · rw [hχ]; nlinarith [ht.1, ht.2, sq_nonneg t]
  · have h1 := hφm t ht.1
    have h2 := hφm (1 - t) (by linarith [ht.2])
    have hlt : l (B t - A t) < 0 := by
      simp only [hA, hB, map_sub, map_add, map_smul, smul_eq_mul]
      have := mul_le_mul_of_nonneg_right h1.2 (abs_nonneg (l a))
      have := mul_le_mul_of_nonneg_right h2.2 (abs_nonneg (l b))
      rw [abs_of_neg ha, abs_of_neg hb] at *
      nlinarith
    have hp1 : 0 < φ' t := by
      have : 0 < δ + t := by linarith [ht.1]
      positivity
    have hp2 : 0 < φ' (1 - t) := by
      have : 0 < δ + (1 - t) := by linarith [ht.2]
      positivity
    have hχ0 : 0 ≤ χ t := by rw [hχ]; nlinarith [ht.1, ht.2, sq_nonneg t]
    have hχ1 : 0 ≤ 1 - χ t := by rw [hχ]; nlinarith [ht.1, ht.2, sq_nonneg (1 - t)]
    have hw : 0 ≤ 6 * t * (1 - t) := by nlinarith [ht.1, ht.2]
    simp only [map_add, map_smul, smul_eq_mul]
    have h3 : (1 - χ t) * φ' t * l a + χ t * φ' (1 - t) * l b < 0 := by
      rcases eq_or_lt_of_le hχ0 with h | h
      · rw [← h]
        nlinarith
      · nlinarith [mul_pos h hp2, mul_nonneg hχ1 hp1.le]
    nlinarith

end Connecting

end FieldTheoryResults.Orbifold.Dual

end
