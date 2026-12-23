/-
The lines dual to the triangles of the boundary of the 4-simplex, drawn in space.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.SphereDual.Lines
import Canon.Lemmas.FurtherTheory.DualSphere.Embedding

/-!
# The lines dual to the triangles of the boundary of the 4-simplex, drawn in space

The curves of weights `ray m o`, from the side of one square to that of another one, are drawn
inside the open cube as immersions without double points.  They meet the squares only at their
ends, where they are attached to them.

## Main definitions

* `DefectTQFT.SphereDual.foot`: the parameter at which a curve leaves the square.

## Main results

* `DefectTQFT.SphereDual.eq_of_draw_ray_eq`: the curves have no double points.
* `DefectTQFT.SphereDual.exists_deriv_ray_eq`, `DefectTQFT.SphereDual.isLegAt_ray`: they are
  attached to the squares, which they leave vertically.
-/

open RibbonGraphB Set Filter FurtherTheory.DualSphere
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.SphereDual

/-! ### Weights of one point -/

section Scaling

variable {w w' : Fin 5 → ℝ} {a : ℝ}

/-- Weights that differ by a common summand and a positive factor are drawn at one point. -/
theorem draw_eq_of_sub_eq (h : IsDrawn w) (h' : IsDrawn w') (ha : 0 < a)
    (e : ∀ i j, w i - w j = a * (w' i - w' j)) : draw w = draw w' := by
  have hq : sqDist w = a ^ 2 * sqDist w' := by
    simp only [sqDist, e, mul_pow, Finset.mul_sum]
  have hg : gap w = a * gap w' := by
    rw [gap_eq h, gap_eq h', e, hq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha.le]
    ring
  have hg' := (gap_pos w').ne'
  simp only [draw, hg, e]
  ext <;> field_simp

/-- The differentials of the drawing at such weights are proportional. -/
theorem fderiv_draw_eq_smul (h : IsDrawn w) (h' : IsDrawn w') (ha : 0 < a)
    (e : ∀ i j, w i - w j = a * (w' i - w' j)) (ξ : Fin 5 → ℝ) :
    fderiv ℝ draw w' ξ = a • fderiv ℝ draw w ξ := by
  let A : (Fin 5 → ℝ) → Fin 5 → ℝ := fun u => a • u + fun _ => w 0 - a * w' 0
  have hA : A w' = w := funext fun j => by
    simp only [A, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [e j 0]
  have hAd : HasFDerivAt A (a • ContinuousLinearMap.id ℝ (Fin 5 → ℝ)) w' :=
    ((hasFDerivAt_id w').const_smul a).add_const _
  have h1 := (hA ▸ (contDiff_draw.differentiable (by simp) w).hasFDerivAt :
    HasFDerivAt draw (fderiv ℝ draw w) (A w')).comp w' hAd
  have h2 : draw =ᶠ[𝓝 w'] draw ∘ A := by
    filter_upwards [isOpen_isDrawn.mem_nhds h', hAd.continuousAt.preimage_mem_nhds
      (isOpen_isDrawn.mem_nhds (hA.symm ▸ h))] with u hu hu'
    exact (draw_eq_of_sub_eq hu' hu ha fun i j => by
      simp only [A, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring).symm
  rw [(h1.congr_of_eventuallyEq h2).fderiv]
  simp

end Scaling

variable {m o : Fin 5} {v : ℝ}

/-! ### The curves -/

/-- The curves of weights are drawn inside the cube. -/
theorem isDrawn_ray (h : m ≠ o) (hv : v ∈ Icc (0 : ℝ) 1) :
    IsDrawn (ray m o v) ∧ draw (ray m o v) ∈ openCube := by
  have key : ∀ {m o : Fin 5} (_ : m ≠ o) {v : ℝ} (_ : 0 ≤ v) (_ : v ≤ 1 / 2),
      IsDrawn (ray m o v) ∧ draw (ray m o v) ∈ openCube := fun h _ h0 h1 =>
    isDrawn_of_least h (ray_self_le h ⟨h0, h1⟩ _)
      (fun j hm ho => ray_self_add_one_le h hm ho h0 h1) (ray_sub_le h h0 (h1.trans (by norm_num)))
  rcases le_total v (1 / 2) with h1 | h1
  · exact key h hv.1 h1
  · rw [← ray_one_sub o m]
    exact key h.symm (sub_nonneg.2 hv.2) (by linarith)

/-- The coordinates along the half of a curve that starts opposite to `m`. -/
theorem coord_ray (h : m ≠ o) (hv : v ∈ Icc (0 : ℝ) (1 / 2)) (j : Fin 5) :
    coord (chart (draw (ray m o v))) j =
      (ray m o v j - ray m o v m) / (4 * (4 - 5 * v)) := by
  rw [coord_chart_draw (isDrawn_ray h ⟨hv.1, by linarith [hv.2]⟩).1 (ray_self_le h hv),
    excess_eq (sum_ray _ _ _), ray_self h]
  congr 1
  ring

/-- The velocity of the curve of weights. -/
theorem deriv_ray (h : m ≠ o) (v : ℝ) : deriv (ray m o) v m = 4 ∧ deriv (ray m o) v o = -4 ∧
    ∑ j, deriv (ray m o) v j = 0 := by
  have hd := hasDerivAt_pi.1
    ((contDiff_ray m o).differentiable (by simp) v).hasDerivAt
  refine ⟨(hd m).unique ?_, (hd o).unique ?_, (HasDerivAt.fun_sum fun j _ => hd j).unique ?_⟩
  · simp only [ray_self h]
    simpa using ((hasDerivAt_id v).const_sub 1).const_mul (-4)
  · simp only [ray_other h]
    simpa using (hasDerivAt_id v).const_mul (-4)
  · simpa only [sum_ray] using hasDerivAt_const v (-4 : ℝ)

/-- The drawing of the curve and of the direction across it is an immersion. -/
theorem eq_zero_of_fderiv_draw_ray (h : m ≠ o) (hv : v ∈ Icc (0 : ℝ) 1) {a b : ℝ}
    (h0 : fderiv ℝ draw (ray m o v) (a • deriv (ray m o) v + b • fun j => (tilt m o j : ℝ)) = 0) :
    a = 0 ∧ b = 0 := by
  obtain ⟨α, β, hαβ⟩ := eq_of_fderiv_draw_eq_zero (isDrawn_ray h hv).1 h0
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hαβ
  obtain ⟨d1, d2, d3⟩ := deriv_ray h v
  have ht : ∑ j, (tilt m o j : ℝ) = 0 := by
    exact_mod_cast (by decide : ∀ m o, m ≠ o → ∑ j, tilt m o j = 0) m o h
  have hs : α * -4 + 5 * β = 0 := by
    have e := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => hαβ j
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, d3, ht, sum_ray] at e
    simp at e
    linarith
  have hm := hαβ m
  have ho := hαβ o
  simp only [tilt, true_or, or_true, if_true, Int.cast_zero, mul_zero, add_zero, d1, d2,
    ray_self h, ray_other h] at hm ho
  have hα : α = 0 := by linarith
  subst hα
  obtain ⟨j, hj⟩ := (by decide : ∀ m o, m ≠ o → ∃ j, tilt m o j = 1) m o h
  have := hαβ j
  have hβ : β = 0 := by linarith
  have ha : a = 0 := by linarith
  rw [hj, hβ, ha] at this
  exact ⟨ha, by simpa using this⟩

/-! ### No double points -/

/-- The parameter at which a curve leaves the square. -/
def foot : ℝ := 4 / 2405

theorem depth_foot : depth foot = 2 * size := by
  norm_num [depth, foot, size]

theorem strictMonoOn_depth : StrictMonoOn depth (Icc 0 (1 / 2)) := fun v hv w hw h => by
  rw [depth, depth, div_lt_div_iff₀ (by linarith [hv.2]) (by linarith [hw.2])]
  linarith

theorem two_mul_size_le_depth (hv : v ∈ Icc foot (1 / 2)) : 2 * size ≤ depth v := by
  have h0 : foot ∈ Icc (0 : ℝ) (1 / 2) := by norm_num [foot]
  rw [← depth_foot]
  exact strictMonoOn_depth.monotoneOn h0 ⟨h0.1.trans hv.1, hv.2⟩ hv.1

/-- The legs of a coupon are disjoint and have no double points. -/
theorem eq_of_legCurve_eq {r : ℝ} (hr : 0 < r) {ε : ℤˣ} {i i' : Fin 4} {d d' : ℝ} (hd : 2 * r ≤ d)
    (hd' : 2 * r ≤ d') (e : legCurve r (-inCube ε (Pi.single i 1)) d =
      legCurve r (-inCube ε (Pi.single i' 1)) d') : i = i' ∧ d = d' := by
  have key : ∀ {d}, 2 * r ≤ d → ∃ x > 0, ∃ y > 0, ∃ z, x + y + z = d ∧ ∀ c, legCurve r c d =
      (x * c.1, y * c.2.1, z * c.2.2) := fun {d} hd => by
    have h0 := Real.smoothTransition.nonneg (d / r - 3)
    have h1 := Real.smoothTransition.le_one (d / r - 3)
    have := mul_nonneg h0 (show 0 ≤ d / 3 - 2 * r / 3 by linarith)
    have := mul_nonneg (sub_nonneg.2 h1) (show 0 ≤ d - 2 * r by linarith)
    exact ⟨_, by nlinarith, _, by nlinarith, _, by ring, legCurve_eq r d⟩
  obtain ⟨x, hx, y, hy, z, hs, h1⟩ := key hd
  obtain ⟨x', hx', y', hy', z', hs', h1'⟩ := key hd'
  rw [h1, h1'] at e
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  have hi : i = i' := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> fin_cases i <;> fin_cases i' <;>
      first | rfl | (simp [inCube] at e1 e2; linarith)
  subst hi
  refine ⟨rfl, ?_⟩
  rcases Int.units_eq_one_or ε with rfl | rfl <;> fin_cases i <;>
    simp [inCube] at e1 e2 e3 <;> linarith

/-- On the halves at their starting points the curves meet only in the middle of two opposite
curves. -/
theorem eq_of_draw_ray_eq {m' o' : Fin 5} (h : m ≠ o) (h' : m' ≠ o') {v v' : ℝ}
    (hv : v ∈ Icc foot (1 / 2)) (hv' : v' ∈ Icc foot (1 / 2))
    (e : draw (ray m o v) = draw (ray m' o' v')) :
    m = m' ∧ o = o' ∧ v = v' ∨ v = 1 / 2 ∧ v' = 1 / 2 ∧ m = o' ∧ o = m' := by
  have hf : (0 : ℝ) ≤ foot := by norm_num [foot]
  have hv0 : v ∈ Icc (0 : ℝ) (1 / 2) := ⟨hf.trans hv.1, hv.2⟩
  have hv0' : v' ∈ Icc (0 : ℝ) (1 / 2) := ⟨hf.trans hv'.1, hv'.2⟩
  have hx : ∀ j, (ray m o v j - ray m o v m) / (4 * (4 - 5 * v)) =
      (ray m' o' v' j - ray m' o' v' m') / (4 * (4 - 5 * v')) := fun j => by
    rw [← coord_ray h hv0, ← coord_ray h' hv0', e]
  by_cases hm : m = m'
  · subst hm
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq h.symm
    obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq h'.symm
    have e1 := inCube_ray (m := m) 1 i hv.2
    rw [funext fun k => hx (m.succAbove k), inCube_ray 1 i' hv'.2] at e1
    obtain ⟨rfl, hd⟩ := eq_of_legCurve_eq (by norm_num [size]) (two_mul_size_le_depth hv')
      (two_mul_size_le_depth hv) e1
    exact Or.inl ⟨rfl, rfl, (strictMonoOn_depth.injOn hv0' hv0 hd).symm⟩
  · have key : ∀ {m o m' : Fin 5} (_ : m ≠ o) {v : ℝ} (_ : v ∈ Icc (0 : ℝ) (1 / 2)) (_ : m' ≠ m),
        (ray m o v m' - ray m o v m) / (4 * (4 - 5 * v)) = 0 → m' = o ∧ v = 1 / 2 := by
      intro m o m' h v hv hm h0
      rw [div_eq_zero_iff, or_iff_left (by linarith [hv.2])] at h0
      by_cases ho : m' = o
      · subst ho
        rw [ray_self h, ray_other h] at h0
        exact ⟨rfl, by linarith⟩
      · linarith [ray_self_add_one_le h hm ho hv.1 hv.2]
    have h1 := key h' hv0' hm (by rw [← hx, sub_self, zero_div])
    have h2 := key h hv0 (Ne.symm hm) (by rw [hx, sub_self, zero_div])
    exact Or.inr ⟨h2.2, h1.2, h1.1, h2.1.symm⟩

/-! ### The squares -/

/-- The coordinates of the points of a square. -/
theorem coord_square (m : Fin 5) {q : ℝ × ℝ} (hq : q ∈ unitSquare) (j : Fin 5) :
    coord (chart (draw (square m q))) j = (square m q j - square m q m) / 16 := by
  rw [coord_chart_draw (isDrawn_square m hq).1 (fun j => ?_), excess_eq (sum_square _ _),
    square_self]
  · norm_num
  · rcases eq_or_ne j m with rfl | hj
    · exact le_rfl
    · linarith [square_self_add_one_le m hq hj]

/-- **The squares are upright rectangles at the centre of the cube.** -/
theorem inCube_square {ε : ℤˣ} (hε : ((ε : ℤ) : ℝ) = (-1) ^ (m : ℕ)) (q : ℝ × ℝ) :
    inCube ε (fun k => (square m q (m.succAbove k) - square m q m) / 16) =
      (2 * size * (2 * q.1 - 1), size * (2 * q.2 - 1), 0) := by
  have hw : ∀ k, square m q (m.succAbove k) = ![-1, 1, 1, -1] k * ((q.1 - 1 / 2) / 100) +
      ((ε : ℤ) : ℝ) * ![1, -1, 1, -1] k * ((q.2 - 1 / 2) / 200) := fun k => by
    rw [square, if_neg (Fin.succAbove_ne m k), rightSign_succAbove, upSign_succAbove, hε, sub_zero]
    fin_cases k <;> simp
  simp only [inCube, square_self, hw, size]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp <;> refine ⟨?_, ?_, ?_⟩ <;> ring

/-- The sign of a tetrahedron, as a number. -/
theorem exists_units_eq (m : Fin 5) : ∃ ε : ℤˣ, ((ε : ℤ) : ℝ) = (-1) ^ (m : ℕ) :=
  ⟨(-1) ^ (m : ℕ), by simp⟩

/-- The curves meet the squares only at their ends. -/
theorem eq_of_draw_ray_eq_square {m' : Fin 5} (h : m ≠ o) (hv : v ∈ Icc foot (1 / 2))
    {q : ℝ × ℝ} (hq : q ∈ unitSquare) (e : draw (ray m o v) = draw (square m' q)) :
    m' = m ∧ v = foot ∧ q.2 = 1 / 2 - (-1) ^ (m : ℕ) * upSign m o / 2 := by
  have hf : (0 : ℝ) ≤ foot := by norm_num [foot]
  have hv0 : v ∈ Icc (0 : ℝ) (1 / 2) := ⟨hf.trans hv.1, hv.2⟩
  have hx : ∀ j, (ray m o v j - ray m o v m) / (4 * (4 - 5 * v)) =
      (square m' q j - square m' q m') / 16 := fun j => by
    rw [← coord_ray h hv0, ← coord_square m' hq, e]
  have hm : m' = m := by
    by_contra hm
    have h1 := hx m
    rw [sub_self, zero_div] at h1
    linarith [square_self_add_one_le m' hq (Ne.symm hm)]
  subst hm
  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq h.symm
  obtain ⟨ε, hε⟩ := exists_units_eq m'
  have e1 := inCube_ray (m := m') ε i hv.2
  rw [funext fun k => hx (m'.succAbove k), inCube_square hε, legCurve_eq] at e1
  simp only [Prod.mk.injEq] at e1
  obtain ⟨-, e2, e3⟩ := e1
  have hd := two_mul_size_le_depth hv
  have hs : 0 < size := by norm_num [size]
  have hμ : Real.smoothTransition (depth v / size - 3) = 0 := by
    have h3 : (-inCube ε (Pi.single i 1)).2.2 ≠ 0 := by
      fin_cases i <;> simp [inCube]
    have h4 := (mul_eq_zero.1 e3.symm).resolve_right h3
    have h5 : depth v ≠ 0 := by linarith
    simpa [h5] using h4
  rw [hμ] at e2
  have hu : (-inCube ε (Pi.single i 1)).2.1 = -((-1) ^ (m' : ℕ) * upSign m' (m'.succAbove i)) := by
    rw [← hε, upSign_succAbove]
    fin_cases i <;> simp [inCube]
  have hk : (-1 : ℝ) ^ (m' : ℕ) * upSign m' (m'.succAbove i) = 1 ∨
      (-1 : ℝ) ^ (m' : ℕ) * upSign m' (m'.succAbove i) = -1 := by
    exact_mod_cast (by decide : ∀ (m : Fin 5) (i : Fin 4),
      (-1 : ℤ) ^ (m : ℕ) * upSign m (m.succAbove i) = 1 ∨
        (-1 : ℤ) ^ (m : ℕ) * upSign m (m.succAbove i) = -1) m' i
  obtain ⟨-, hq0, hq1⟩ : _ ∧ 0 ≤ q.2 ∧ q.2 ≤ 1 := hq
  rw [hu] at e2
  have hv1 : depth v = 2 * size ∧
      q.2 = 1 / 2 - (-1) ^ (m' : ℕ) * upSign m' (m'.succAbove i) / 2 := by
    rcases hk with hk | hk <;> rw [hk] at e2 ⊢ <;> constructor <;> nlinarith
  refine ⟨rfl, strictMonoOn_depth.injOn hv0 ⟨hf, by norm_num [foot]⟩ (hv1.1.trans depth_foot.symm),
    hv1.2⟩

/-! ### The legs -/

/-- The curves leave the squares vertically. -/
theorem exists_deriv_ray_eq (h : m ≠ o) {e top : Bool} {γ ν : ℝ → ℝ × ℝ × ℝ} {x : ℝ}
    (hγ : γ = fun s => draw (ray m o (foot + (1 - 2 * foot) * if e then 1 - s else s)))
    (hν : ν (level e) = fderiv ℝ draw (ray m o foot) fun j => tilt m o j)
    (hx : x = 1 / 2 - rightSign m o / 4)
    (ht : outward top = -((-1) ^ (m : ℕ) * upSign m o)) :
    γ (level e) = draw (square m (x, level top)) ∧
      (∃ b > 0, -outward e • deriv γ (level e) =
        (b * outward top) • fderiv ℝ (fun q => draw (square m q)) (x, level top) (0, 1)) ∧
      0 < det3 (fderiv ℝ (fun q => draw (square m q)) (x, level top) (1, 0))
        (fderiv ℝ (fun q => draw (square m q)) (x, level top) (0, 1)) (ν (level e)) := by
  -- near its foot the curve runs in the plane of the square
  let y : ℝ → ℝ := fun v => 1 / 2 + outward top * (800 * (depth v - size))
  let V : ℝ → ℝ := fun s => foot + (1 - 2 * foot) * if e then 1 - s else s
  have hl : level top = 1 / 2 + outward top / 2 := by
    cases top <;> norm_num [level, outward]
  have hy : y foot = level top := by
    simp only [y, depth_foot, hl, size]
    ring
  have hxI : x ∈ Icc (0 : ℝ) 1 := by
    have h1 := (by decide : ∀ m o, |rightSign m o| ≤ 1) m o
    have h2 : |(rightSign m o : ℝ)| ≤ 1 := by exact_mod_cast h1
    rw [abs_le] at h2
    rw [hx]
    constructor <;> linarith
  have hq : (x, level top) ∈ unitSquare := ⟨hxI, level_mem_Icc top⟩
  have hdf : IsDrawn (ray m o foot) := (isDrawn_ray h (by norm_num [foot])).1
  have hdq : IsDrawn (square m (x, level top)) := (isDrawn_square m hq).1
  have hprop : ∀ v ≤ 1 / 500, ∀ i j, ray m o v i - ray m o v j =
      (4 - 5 * v) / 4 * (square m (x, y v) i - square m (x, y v) j) := fun v hv => by
    have hp : 4 - 5 * v ≠ 0 := by linarith
    have hs : ((-1 : ℝ) ^ (m : ℕ)) * (-1) ^ (m : ℕ) = 1 := by
      rw [← mul_pow]
      norm_num
    have e1 : ∀ j, ray m o v j = (4 - 5 * v) / 4 * square m (x, y v) j - v := fun j => by
      have e2 : (if j = o then 4 else 0 : ℝ) = (if j = m then 0 else 1) + turn m o j +
          start m o j := by
        exact_mod_cast (by decide : ∀ m o, m ≠ o → ∀ j, (if j = o then 4 else 0) =
          (if j = m then 0 else 1) + turn m o j + start m o j) m o h j
      have e3 : (if j = o then 4 * v else 0 : ℝ) = v * if j = o then 4 else 0 := by
        split_ifs <;> ring
      have e4 : (4 - 5 * v) * depth v = 3 * v := mul_div_cancel₀ _ hp
      rw [ray, bend_eq_zero (show 1 / 100 ≤ 1 - v by linarith), bend, slack_eq_one hv, e3, e2,
        square, hx]
      simp only [y, ht, size, start]
      push_cast
      split_ifs <;> linear_combination
        (upSign m o * upSign m j : ℝ) * ((-1) ^ (m : ℕ) * (-1) ^ (m : ℕ)) * e4 +
          (upSign m o * upSign m j : ℝ) * (3 * v - (4 - 5 * v) / 1600) * hs
    intro i j
    rw [e1, e1]
    ring
  have hpos : 0 < (4 - 5 * foot) / 4 := by norm_num [foot]
  have hfoot := hprop foot (by norm_num [foot])
  rw [hy] at hfoot
  have hVd : HasDerivAt V (-outward e * (1 - 2 * foot)) (level e) := by
    have h1 : HasDerivAt (fun s : ℝ => if e then 1 - s else s) (-outward e) (level e) := by
      cases e
      · simpa [outward] using hasDerivAt_id' (level false)
      · simpa [outward] using (hasDerivAt_id (level true)).const_sub 1
    exact ((h1.const_mul (1 - 2 * foot)).const_add foot).congr_deriv (mul_comm _ _)
  have hV0 : V (level e) = foot := by
    cases e <;> simp [V, level]
  have hyd : HasDerivAt y (outward top * (800 * (12 / (4 - 5 * foot) ^ 2))) foot := by
    have h1 : HasDerivAt depth (12 / (4 - 5 * foot) ^ 2) foot := by
      have h2 := ((hasDerivAt_id foot).const_mul 3).fun_div
        (((hasDerivAt_id foot).const_mul 5).const_sub 4) (by norm_num [foot])
      refine h2.congr_deriv ?_
      simp only [id]
      congr 1
      ring
    exact (((h1.sub_const size).const_mul 800).const_mul (outward top)).const_add (1 / 2)
  have hev : γ =ᶠ[𝓝 (level e)] fun s => draw (square m (x, y (V s))) := by
    have h1 : ContinuousAt (fun s => square m (x, y (V s))) (level e) :=
      (contDiff_square m).continuous.continuousAt.comp (continuousAt_const.prodMk
        ((hV0.symm ▸ hyd.continuousAt : ContinuousAt y (V (level e))).comp hVd.continuousAt))
    filter_upwards [hVd.continuousAt.preimage_mem_nhds (Ioo_mem_nhds
      (show 0 < V (level e) by rw [hV0]; norm_num [foot])
      (show V (level e) < 1 / 500 by rw [hV0]; norm_num [foot])),
      h1.preimage_mem_nhds (isOpen_isDrawn.mem_nhds (by rw [hV0, hy]; exact hdq))] with s hs hs'
    rw [hγ]
    exact draw_eq_of_sub_eq (isDrawn_ray h ⟨hs.1.le, hs.2.le.trans (by norm_num)⟩).1 hs'
      (by linarith [hs.2]) (hprop _ hs.2.le)
  have hder : HasDerivAt γ ((-outward e * (1 - 2 * foot)) •
      (outward top * (800 * (12 / (4 - 5 * foot) ^ 2))) •
        fderiv ℝ (fun q => draw (square m q)) (x, level top) (0, 1)) (level e) := by
    have h1 : HasDerivAt (fun s => (x, y (V s)))
        (0, (outward top * (800 * (12 / (4 - 5 * foot) ^ 2))) * (-outward e * (1 - 2 * foot)))
        (level e) :=
      (hasDerivAt_const _ _).prodMk
        ((hV0.symm ▸ hyd : HasDerivAt y _ (V (level e))).comp (level e) hVd)
    have h2 : HasFDerivAt (fun q => draw (square m q))
        (fderiv ℝ (fun q => draw (square m q)) (x, level top)) (x, y (V (level e))) := by
      rw [hV0, hy]
      exact ((contDiff_draw.comp (contDiff_square m)).differentiable (by simp) _).hasFDerivAt
    refine ((h2.comp_hasDerivAt (level e) h1).congr_of_eventuallyEq hev).congr_deriv ?_
    rw [smul_smul, ← map_smul]
    congr 1
    ext <;> simp
    ring
  refine ⟨?_, ⟨(1 - 2 * foot) * (800 * (12 / (4 - 5 * foot) ^ 2)), by norm_num [foot], ?_⟩, ?_⟩
  · exact hev.self_of_nhds.trans (congrArg (fun z => draw (square m (x, z)))
      ((congrArg y hV0).trans hy))
  · rw [hder.deriv, smul_smul, smul_smul]
    congr 1
    cases e <;> simp [outward]
  · rw [fderiv_draw_square, fderiv_draw_square, hν,
      ← inv_smul_smul₀ hpos.ne' (fderiv ℝ draw (ray m o foot) _),
      ← fderiv_draw_eq_smul hdf hdq hpos hfoot]
    rw [det3_smul_right]
    exact mul_pos (inv_pos.2 hpos) (det3_fderiv_draw_pos hdq (volume_square_pos h (x, level top)))

/-- The curves leave the squares as legs of a coupon. -/
theorem isLegAt_ray (h : m ≠ o) {e top : Bool} {γ ν : ℝ → ℝ × ℝ × ℝ} {x : ℝ}
    (hγ : γ = fun s => draw (ray m o (foot + (1 - 2 * foot) * if e then 1 - s else s)))
    (hν : ν (level e) = fderiv ℝ draw (ray m o foot) fun j => tilt m o j)
    (hx : x = 1 / 2 - rightSign m o / 4)
    (ht : outward top = -((-1) ^ (m : ℕ) * upSign m o)) :
    IsLegAt γ ν (fun q => draw (square m q)) e top x := by
  obtain ⟨h1, ⟨b, hb, h2⟩, h3⟩ := exists_deriv_ray_eq h hγ hν hx ht
  exact ⟨h1, ⟨0, b, hb, by rw [h2, zero_smul, zero_add]⟩, h3⟩

end DefectTQFT.SphereDual
