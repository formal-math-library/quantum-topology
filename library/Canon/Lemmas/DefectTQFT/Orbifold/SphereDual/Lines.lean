/-
Curves of weights along the lines dual to the triangles of the boundary of the 4-simplex.
-/
import Canon.DefectTQFT.Orbifold.DualGraph.Picture
import Canon.Lemmas.FurtherTheory.DualSphere.Weights

/-!
# The lines dual to the triangles of the boundary of the 4-simplex, in weights

A point of the boundary of the 4-simplex is given by five weights, up to a common summand and a
positive factor.  For two vertices `m` and `o` this file gives the curve of weights that runs from
the tetrahedron opposite to `m` to the one opposite to `o` along the line dual to their common
triangle, bent near the middles of the tetrahedra as the lines of a ribbon graph along the dual.

## Main definitions

* `DefectTQFT.SphereDual.ray m o v`: the curve of weights.
* `DefectTQFT.SphereDual.depth v`: the place on the line at the parameter `v`.

## Main results

* `DefectTQFT.SphereDual.inCube_ray`: the curve is that of `DefectTQFT.legCurve` in the cube.
-/

open Set FurtherTheory.DualSphere
open scoped ContDiff

noncomputable section

namespace DefectTQFT.SphereDual

/-- The half height of the coupons, in the cube. -/
def size : ℝ := 1 / 1600

/-- The place on the line dual to a triangle at the parameter `v`, from `0` at the middle of the
tetrahedron to `1` at the triangle. -/
def depth (v : ℝ) : ℝ := 3 * v / (4 - 5 * v)

/-- The share of the upright line in the curve. -/
def slack (v : ℝ) : ℝ :=
  if v ≤ 1 / 2 then 1 - Real.smoothTransition (depth v / size - 3) else 0

variable {m o : Fin 5} {v : ℝ}

theorem slack_mem (v : ℝ) : slack v ∈ Icc (0 : ℝ) 1 := by
  unfold slack
  split_ifs
  · exact ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
      sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- Away from the coupon the curve runs on the diagonal. -/
theorem slack_eq_zero (hv : 1 / 100 ≤ v) : slack v = 0 := by
  unfold slack
  split_ifs with h
  · rw [Real.smoothTransition.one_of_one_le, sub_self]
    rw [le_sub_iff_add_le, depth, size, div_div_eq_mul_div, div_one, div_mul_eq_mul_div,
      le_div_iff₀ (by linarith)]
    linarith
  · rfl

/-- Near the coupon the curve is upright. -/
theorem slack_eq_one (hv : v ≤ 1 / 500) : slack v = 1 := by
  unfold slack
  rw [if_pos (hv.trans (by norm_num)), Real.smoothTransition.zero_of_nonpos, sub_zero]
  rw [sub_nonpos, depth, size, div_div_eq_mul_div, div_one, div_mul_eq_mul_div,
    div_le_iff₀ (by linarith)]
  linarith

theorem contDiff_slack : ContDiff ℝ ∞ slack := by
  refine contDiff_iff_contDiffAt.2 fun v => ?_
  rcases lt_or_ge v (1 / 2) with h | h
  · have h1 : ContDiffAt ℝ ∞ (fun v => 1 - Real.smoothTransition (depth v / size - 3)) v := by
      have h2 : ContDiffAt ℝ ∞ depth v :=
        (contDiffAt_const.mul contDiffAt_id).div
          (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)) (by simp; linarith)
      exact contDiffAt_const.sub (Real.smoothTransition.contDiffAt.comp v
        ((h2.div_const _).sub contDiffAt_const))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h] with w hw
    exact if_pos hw.le
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (show (1 / 100 : ℝ) < v by linarith)] with w hw
    exact slack_eq_zero hw.le

/-- The part of the curve that bends it off the diagonal, near the middle of the tetrahedron
opposite to `m`. -/
def bend (m o : Fin 5) (v : ℝ) (j : Fin 5) : ℝ :=
  slack v * ((v - size * (4 - 5 * v)) * ((rightSign m o * rightSign m j : ℤ) : ℝ) +
    (size * (4 - 5 * v) - 2 * v) * ((upSign m o * upSign m j : ℤ) : ℝ) + v * turn m o j)

/-- The curve of weights along the line dual to the common triangle of the tetrahedra opposite to
`m` and `o`. -/
def ray (m o : Fin 5) (v : ℝ) (j : Fin 5) : ℝ :=
  bend m o v j + bend o m (1 - v) j - (if j = m then 4 * (1 - v) else 0) -
    if j = o then 4 * v else 0

/-- The curve run backwards is that of the other end. -/
theorem ray_one_sub (m o : Fin 5) (v : ℝ) : ray m o (1 - v) = ray o m v := by
  funext j
  simp only [ray, sub_sub_cancel]
  ring

theorem bend_self (m o : Fin 5) (v : ℝ) : bend m o v m = 0 := by
  have h : ∀ m o, rightSign m o * rightSign m m = 0 ∧ upSign m o * upSign m m = 0 ∧
    turn m o m = 0 := by decide
  simp only [bend, h]
  simp

theorem bend_other (h : m ≠ o) (v : ℝ) : bend m o v o = 0 := by
  have h' : ∀ m o, m ≠ o → rightSign m o * rightSign m o = 1 ∧ upSign m o * upSign m o = 1 ∧
    turn m o o = 1 := by decide
  simp only [bend, h' m o h]
  push_cast
  ring

theorem sum_bend (m o : Fin 5) (v : ℝ) : ∑ j, bend m o v j = 0 := by
  have h : ∀ m o, ∑ j, rightSign m o * rightSign m j = 0 ∧ ∑ j, upSign m o * upSign m j = 0 ∧
    ∑ j, turn m o j = 0 := by decide
  have h1 : ∑ j, ((rightSign m o * rightSign m j : ℤ) : ℝ) = 0 := by exact_mod_cast (h m o).1
  have h2 : ∑ j, ((upSign m o * upSign m j : ℤ) : ℝ) = 0 := by exact_mod_cast (h m o).2.1
  have h3 : ∑ j, (turn m o j : ℝ) = 0 := by exact_mod_cast (h m o).2.2
  simp only [bend, ← Finset.mul_sum, Finset.sum_add_distrib, h1, h2, h3]
  ring

theorem bend_eq_zero (hv : 1 / 100 ≤ v) (j : Fin 5) : bend m o v j = 0 := by
  rw [bend, slack_eq_zero hv, zero_mul]

theorem abs_bend_le (m o j : Fin 5) (hv : 0 ≤ v) : |bend m o v j| ≤ 1 / 20 := by
  rcases le_total (1 / 100) v with h | h
  · rw [bend_eq_zero h, abs_zero]
    norm_num
  have hs := slack_mem v
  have h' : ∀ m o j, |rightSign m o * rightSign m j| ≤ 1 ∧ |upSign m o * upSign m j| ≤ 1 ∧
    |turn m o j| ≤ 1 := by decide
  have h1 : |((rightSign m o * rightSign m j : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast (h' m o j).1
  have h2 : |((upSign m o * upSign m j : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast (h' m o j).2.1
  have h3 : |(turn m o j : ℝ)| ≤ 1 := by exact_mod_cast (h' m o j).2.2
  have hx : |v - size * (4 - 5 * v)| ≤ 1 / 100 := abs_le.2 (by
    rw [size]
    constructor <;> linarith)
  have hy : |size * (4 - 5 * v) - 2 * v| ≤ 1 / 50 := abs_le.2 (by
    rw [size]
    constructor <;> linarith)
  rw [bend, abs_mul, abs_of_nonneg hs.1]
  refine (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans ((abs_add_le _ _).trans ?_)
  refine (add_le_add_left (abs_add_le _ _) _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hv]
  have := mul_le_mul hx h1 (abs_nonneg _) (by norm_num)
  have := mul_le_mul hy h2 (abs_nonneg _) (by norm_num)
  have := mul_le_mul h h3 (abs_nonneg _) (by norm_num)
  linarith

theorem ray_self (h : m ≠ o) (v : ℝ) : ray m o v m = -4 * (1 - v) := by
  simp [ray, bend_self, bend_other h.symm, h]

theorem ray_other (h : m ≠ o) (v : ℝ) : ray m o v o = -4 * v := by
  simp [ray, bend_self, bend_other h, h.symm]

theorem sum_ray (m o : Fin 5) (v : ℝ) : ∑ j, ray m o v j = -4 := by
  simp only [ray, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_bend,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- On the half at `m` the other vertices of the common triangle weigh more than `m`. -/
theorem ray_self_add_one_le (h : m ≠ o) {j : Fin 5} (hm : j ≠ m) (ho : j ≠ o) (hv0 : 0 ≤ v)
    (hv : v ≤ 1 / 2) : ray m o v m + 1 ≤ ray m o v j := by
  have h1 := neg_le_of_abs_le (abs_bend_le m o j hv0)
  have h2 : bend o m (1 - v) j = 0 := bend_eq_zero (by linarith) j
  rw [ray_self h, ray, h2, if_neg hm, if_neg ho]
  linarith

theorem ray_self_le (h : m ≠ o) (hv : v ∈ Icc (0 : ℝ) (1 / 2)) (j : Fin 5) :
    ray m o v m ≤ ray m o v j := by
  by_cases h1 : j = m
  · rw [h1]
  by_cases h2 : j = o
  · rw [h2, ray_self h, ray_other h]
    linarith [hv.2]
  linarith [ray_self_add_one_le h h1 h2 hv.1 hv.2]

/-- The weights stay in an interval of length `5`. -/
theorem ray_sub_le (h : m ≠ o) (hv0 : 0 ≤ v) (hv : v ≤ 1) (i j : Fin 5) :
    ray m o v i - ray m o v j ≤ 5 := by
  have h1 := fun j => abs_le.1 (abs_bend_le m o j hv0)
  have h2 := fun j => abs_le.1 (abs_bend_le o m j (show 0 ≤ 1 - v by linarith))
  have e : (if j = m then 4 * (1 - v) else 0) + (if j = o then 4 * v else 0) ≤ 4 := by
    split_ifs with a b b
    · exact absurd (a.symm.trans b) h
    all_goals linarith
  have e' : 0 ≤ (if i = m then 4 * (1 - v) else 0) + (if i = o then 4 * v else 0) := by
    split_ifs <;> linarith
  simp only [ray]
  linarith [h1 i, h1 j, h2 i, h2 j, (h1 i).2, (h1 j).1, (h2 i).2, (h2 j).1]

theorem contDiff_bend (m o : Fin 5) : ContDiff ℝ ∞ (bend m o) := by
  refine contDiff_pi.2 fun j => ?_
  unfold bend
  exact contDiff_slack.mul (by fun_prop)

theorem contDiff_ray (m o : Fin 5) : ContDiff ℝ ∞ (ray m o) := by
  refine contDiff_pi.2 fun j => ?_
  have h1 : ContDiff ℝ ∞ fun v : ℝ => if j = m then 4 * (1 - v) else 0 := by
    split_ifs <;> fun_prop
  have h2 : ContDiff ℝ ∞ fun v : ℝ => if j = o then 4 * v else 0 := by
    split_ifs <;> fun_prop
  exact (((contDiff_pi.1 (contDiff_bend m o) j).add ((contDiff_pi.1 (contDiff_bend o m) j).comp
    (contDiff_const.sub contDiff_id))).sub h1).sub h2

/-- A leg of a ribbon graph along the dual, in the three directions of the cube. -/
theorem legCurve_eq (r d : ℝ) (c : ℝ × ℝ × ℝ) :
    legCurve r c d = (let μ := Real.smoothTransition (d / r - 3)
      (((1 - μ) * r + μ * d / 3) * c.1, ((1 - μ) * (d - r) + μ * d / 3) * c.2.1,
        μ * d / 3 * c.2.2)) := by
  simp only [legCurve]
  ext <;> simp <;> ring

/-- **The curve of weights is the line dual to the triangle**, bent near the middle as a leg of a
ribbon graph along the dual. -/
theorem inCube_ray (ε : ℤˣ) (i : Fin 4) (hv : v ≤ 1 / 2) :
    inCube ε (fun k => (ray m (m.succAbove i) v (m.succAbove k) -
      ray m (m.succAbove i) v m) / (4 * (4 - 5 * v))) =
        legCurve size (-inCube ε (Pi.single i 1)) (depth v) := by
  have h : m ≠ m.succAbove i := (Fin.succAbove_ne m i).symm
  have hp : 4 - 5 * v ≠ 0 := by linarith
  have hs : Real.smoothTransition (depth v / size - 3) = 1 - slack v := by
    rw [slack, if_pos hv]
    ring
  have hw : ∀ k, ray m (m.succAbove i) v (m.succAbove k) =
      slack v * ((v - size * (4 - 5 * v)) * (![-1, 1, 1, -1] i * ![-1, 1, 1, -1] k) +
        (size * (4 - 5 * v) - 2 * v) * (![1, -1, 1, -1] i * ![1, -1, 1, -1] k) +
          v * (![-1, 1, 1, -1] i * ![1, -1, 1, -1] i * (![-1, 1, 1, -1] k * ![1, -1, 1, -1] k))) -
        if k = i then 4 * v else 0 := fun k => by
    have h2 : bend (m.succAbove i) m (1 - v) (m.succAbove k) = 0 :=
      bend_eq_zero (by linarith) _
    rw [ray, h2, if_neg (Fin.succAbove_ne m k), bend, turn, rightSign_succAbove,
      rightSign_succAbove, upSign_succAbove, upSign_succAbove]
    simp only [(Fin.succAbove_right_injective (p := m)).eq_iff]
    fin_cases i <;> fin_cases k <;> simp
  rw [legCurve_eq]
  simp only [hs, ray_self h, inCube, hw]
  clear hw hs h
  unfold depth
  generalize slack v = s
  generalize 4 - 5 * v = p at hp ⊢
  fin_cases i <;> simp <;> refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

end DefectTQFT.SphereDual
