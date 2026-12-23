import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Homotopy.Lifting

/-!
# Turns of the upper half plane, and loops of two by two matrices

A point `z` of the upper half plane is fixed by a circle of real matrices of determinant one, the
turns about `z`. Every loop of such matrices is homotopic to a power of the loop of all turns about
the point `i`, the rotations.

## Main definitions

* `Checks.TautSphere.turn`: the turn about a point.
* `Checks.TautSphere.turnLoop`: the loop that runs several times through the turns about a point.
* `Checks.TautSphere.ofColumn`: the matrix with a given first column.

## Main results

* `Checks.TautSphere.exists_homotopic_turnLoop`: each loop of matrices is homotopic to a loop of
  rotations.
-/

open Matrix Matrix.SpecialLinearGroup Set Topology UpperHalfPlane unitInterval
open scoped MatrixGroups Real

noncomputable section

namespace Checks.TautSphere

lemma ext_entries {g h : SL(2, ℝ)} (h₀ : g 0 0 = h 0 0) (h₁ : g 0 1 = h 0 1) (h₂ : g 1 0 = h 1 0)
    (h₃ : g 1 1 = h 1 1) : g = h := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

/-! ### Turns -/

/-- The turn about the point `z` of the upper half plane: the matrix that fixes `z` and turns the
plane about it by the angle `2 θ`. -/
def turn (z : ℍ) (θ : ℝ) : SL(2, ℝ) :=
  ⟨!![Real.cos θ + z.re / z.im * Real.sin θ, -(z.re ^ 2 + z.im ^ 2) / z.im * Real.sin θ;
      Real.sin θ / z.im, Real.cos θ - z.re / z.im * Real.sin θ], by
    have h := z.im_ne_zero
    rw [det_fin_two_of]
    field_simp
    linear_combination z.im ^ 2 * Real.sin_sq_add_cos_sq θ⟩

lemma turn_entries (z : ℍ) (θ : ℝ) :
    turn z θ 0 0 = Real.cos θ + z.re / z.im * Real.sin θ ∧
      turn z θ 0 1 = -(z.re ^ 2 + z.im ^ 2) / z.im * Real.sin θ ∧
      turn z θ 1 0 = Real.sin θ / z.im ∧
      turn z θ 1 1 = Real.cos θ - z.re / z.im * Real.sin θ := ⟨rfl, rfl, rfl, rfl⟩

@[simp]
lemma turn_zero (z : ℍ) : turn z 0 = 1 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := turn_entries z 0
  refine ext_entries ?_ ?_ ?_ ?_ <;> simp [h₀, h₁, h₂, h₃]

@[simp]
lemma turn_two_pi_mul_int (z : ℍ) (n : ℤ) : turn z (2 * π * n) = 1 := by
  have hc : Real.cos (2 * π * n) = 1 := by rw [mul_comm, Real.cos_int_mul_two_pi]
  have hs : Real.sin (2 * π * n) = 0 := by
    rw [mul_comm, ← zero_add (_ * _), Real.sin_add_int_mul_two_pi, Real.sin_zero]
  obtain ⟨h₀, h₁, h₂, h₃⟩ := turn_entries z (2 * π * n)
  refine ext_entries ?_ ?_ ?_ ?_ <;> simp [h₀, h₁, h₂, h₃, hc, hs]

@[simp]
lemma turn_two_pi (z : ℍ) : turn z (2 * π) = 1 := by
  simpa using turn_two_pi_mul_int z 1

/-- The turns about a point form a one-parameter group. -/
lemma turn_add (z : ℍ) (θ φ : ℝ) : turn z (θ + φ) = turn z θ * turn z φ := by
  have h := z.im_ne_zero
  refine ext_entries ?_ ?_ ?_ ?_ <;>
  · simp only [coe_mul, mul_apply, Fin.sum_univ_two, turn_entries, Real.cos_add, Real.sin_add]
    field_simp
    ring

@[fun_prop]
lemma continuous_turn {X : Type*} [TopologicalSpace X] {f : X → ℍ} {g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => turn (f x) (g x) := by
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  have hr : Continuous fun x => (f x).re := UpperHalfPlane.continuous_re.comp hf
  have hi : Continuous fun x => (f x).im := UpperHalfPlane.continuous_im.comp hf
  have hc : Continuous fun x => Real.cos (g x) := Real.continuous_cos.comp hg
  have hs : Continuous fun x => Real.sin (g x) := Real.continuous_sin.comp hg
  have h (x : X) : (f x).im ≠ 0 := (f x).im_ne_zero
  fin_cases i <;> fin_cases j
  · exact hc.add ((hr.div hi h).mul hs)
  · exact ((((hr.pow 2).add (hi.pow 2)).neg).div hi h).mul hs
  · exact hs.div hi h
  · exact hc.sub ((hr.div hi h).mul hs)

/-- The loop of turns about the point `z` that runs `n` times through all of them. -/
def turnLoop (z : ℍ) (n : ℤ) : Path (1 : SL(2, ℝ)) 1 where
  toFun t := turn z (2 * π * n * t)
  continuous_toFun := continuous_turn continuous_const (by fun_prop)
  source' := by simp
  target' := by simp

/-! ### Matrices by their first column -/

/-- The matrix with first column `exp w` and second column `i exp w / ‖exp w‖² + s exp w`. -/
def ofColumn (w : ℂ) (s : ℝ) : SL(2, ℝ) :=
  ⟨!![Real.exp w.re * Real.cos w.im,
        -(Real.sin w.im / Real.exp w.re) + s * (Real.exp w.re * Real.cos w.im);
      Real.exp w.re * Real.sin w.im,
        Real.cos w.im / Real.exp w.re + s * (Real.exp w.re * Real.sin w.im)], by
    have h := Real.exp_ne_zero w.re
    rw [det_fin_two_of]
    field_simp
    linear_combination Real.sin_sq_add_cos_sq w.im⟩

lemma continuous_ofColumn : Continuous fun q : ℂ × ℝ => ofColumn q.1 q.2 := by
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  have h (q : ℂ × ℝ) : Real.exp q.1.re ≠ 0 := Real.exp_ne_zero _
  have he : Continuous fun q : ℂ × ℝ => Real.exp q.1.re := by fun_prop
  have hc : Continuous fun q : ℂ × ℝ => Real.cos q.1.im := by fun_prop
  have hs : Continuous fun q : ℂ × ℝ => Real.sin q.1.im := by fun_prop
  fin_cases i <;> fin_cases j
  · exact he.mul hc
  · exact (hs.div he h).neg.add (continuous_snd.mul (he.mul hc))
  · exact he.mul hs
  · exact (hc.div he h).add (continuous_snd.mul (he.mul hs))

/-- Logarithms on the imaginary axis give the rotations. -/
lemma ofColumn_mul_I (θ : ℝ) : ofColumn (θ * Complex.I) 0 = turn UpperHalfPlane.I θ := by
  refine ext_entries ?_ ?_ ?_ ?_ <;> simp [ofColumn, turn]

/-- The first column of a matrix, as a complex number. -/
def column (g : SL(2, ℝ)) : ℂ := ⟨g 0 0, g 1 0⟩

lemma column_ne_zero (g : SL(2, ℝ)) : column g ≠ 0 := fun h => by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by rw [← det_fin_two, g.det_coe]
  have h₀ : g 0 0 = 0 := congrArg Complex.re h
  have h₁ : g 1 0 = 0 := congrArg Complex.im h
  simp [h₀, h₁] at hdet

/-- The multiple of the first column that is contained in the second one. -/
def slope (g : SL(2, ℝ)) : ℝ := (g 0 0 * g 0 1 + g 1 0 * g 1 1) / (g 0 0 ^ 2 + g 1 0 ^ 2)

lemma sq_add_sq_ne_zero (g : SL(2, ℝ)) : g 0 0 ^ 2 + g 1 0 ^ 2 ≠ 0 := fun h => by
  have h₀ : g 0 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by
    linarith [sq_nonneg (g 0 0), sq_nonneg (g 1 0)])
  have h₁ : g 1 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by
    linarith [sq_nonneg (g 0 0), sq_nonneg (g 1 0)])
  exact column_ne_zero g (Complex.ext h₀ h₁)

lemma continuous_slope : Continuous slope := by
  have hc (i j : Fin 2) : Continuous fun g : SL(2, ℝ) => g i j := by fun_prop
  exact (((hc 0 0).mul (hc 0 1)).add ((hc 1 0).mul (hc 1 1))).div
    (((hc 0 0).pow 2).add ((hc 1 0).pow 2)) sq_add_sq_ne_zero

/-- Each matrix is determined by a logarithm of its first column and its slope. -/
lemma ofColumn_slope {g : SL(2, ℝ)} {w : ℂ} (hw : Complex.exp w = column g) :
    ofColumn w (slope g) = g := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by rw [← det_fin_two, g.det_coe]
  have h₀ : Real.exp w.re * Real.cos w.im = g 0 0 := by
    rw [← Complex.exp_re, hw]
    rfl
  have h₁ : Real.exp w.re * Real.sin w.im = g 1 0 := by
    rw [← Complex.exp_im, hw]
    rfl
  have h := Real.exp_ne_zero w.re
  have hr : g 0 0 ^ 2 + g 1 0 ^ 2 = Real.exp w.re ^ 2 := by
    rw [← h₀, ← h₁]
    linear_combination Real.exp w.re ^ 2 * Real.sin_sq_add_cos_sq w.im
  have hs : Real.sin w.im / Real.exp w.re = g 1 0 / Real.exp w.re ^ 2 := by
    rw [← h₁]
    field_simp
  have hc : Real.cos w.im / Real.exp w.re = g 0 0 / Real.exp w.re ^ 2 := by
    rw [← h₀]
    field_simp
  refine ext_entries h₀ ?_ h₁ ?_
  · change -(Real.sin w.im / Real.exp w.re) + _ * (Real.exp w.re * Real.cos w.im) = _
    rw [h₀, hs, slope, hr]
    field_simp
    linear_combination (g 0 1) * hr + g 1 0 * hdet
  · change Real.cos w.im / Real.exp w.re + _ * (Real.exp w.re * Real.sin w.im) = _
    rw [h₁, hc, slope, hr]
    field_simp
    linear_combination (g 1 1) * hr - g 0 0 * hdet

/-- The matrices form a path-connected space. -/
theorem pathConnectedSpace : PathConnectedSpace SL(2, ℝ) :=
  Function.Surjective.pathConnectedSpace (f := fun q : ℂ × ℝ => ofColumn q.1 q.2)
    (fun g => ⟨(Complex.log (column g), slope g),
      ofColumn_slope (Complex.exp_log (column_ne_zero g))⟩) continuous_ofColumn

/-- **Each loop of matrices is homotopic to a loop of rotations.** -/
theorem exists_homotopic_turnLoop (ℓ : Path (1 : SL(2, ℝ)) 1) :
    ∃ n, ℓ.Homotopic (turnLoop UpperHalfPlane.I n) := by
  have hc (i j : Fin 2) : Continuous fun t => ℓ t i j := by fun_prop
  let F : C(I, {z : ℂ // z ≠ 0}) := ⟨fun t => ⟨column (ℓ t), column_ne_zero _⟩,
    Continuous.subtype_mk (Complex.equivRealProdCLM.symm.continuous.comp
      ((hc 0 0).prodMk (hc 1 0))) _⟩
  have h1 : column 1 = 1 := by apply Complex.ext <;> simp [column]
  obtain ⟨Λ, hΛ, hΛ₀⟩ := Complex.isCoveringMap_exp.exists_path_lifts F 0
    (Subtype.ext (by change column (ℓ 0) = Complex.exp 0; rw [ℓ.source, h1, Complex.exp_zero]))
  have hexp (t : I) : Complex.exp (Λ t) = column (ℓ t) := congrArg Subtype.val (congrFun hΛ t)
  obtain ⟨n, hn⟩ : ∃ n : ℤ, Λ 1 = n * (2 * π * Complex.I) := by
    rw [← Complex.exp_eq_one_iff, hexp, ℓ.target, h1]
  have hs : slope 1 = 0 := by simp [slope]
  let L : Path ((0 : ℂ), (0 : ℝ)) (n * (2 * π * Complex.I), 0) :=
    { toFun := fun t => (Λ t, slope (ℓ t))
      continuous_toFun := Λ.continuous.prodMk (continuous_slope.comp ℓ.continuous)
      source' := by simp [hΛ₀, hs]
      target' := by simp [hn, hs] }
  let K : Path ((0 : ℂ), (0 : ℝ)) (n * (2 * π * Complex.I), 0) :=
    { toFun := fun t => ((2 * π * n * t : ℝ) * Complex.I, 0)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp; ring }
  refine ⟨n, ?_⟩
  have h := ContinuousMap.HomotopicRel.comp_continuousMap (SimplyConnectedSpace.paths_homotopic L K)
    ⟨_, continuous_ofColumn⟩
  have h₀ : ℓ.toContinuousMap =
      (⟨_, continuous_ofColumn⟩ : C(ℂ × ℝ, SL(2, ℝ))).comp L.toContinuousMap :=
    ContinuousMap.ext fun t => (ofColumn_slope (hexp t)).symm
  have h₁ : (turnLoop UpperHalfPlane.I n).toContinuousMap =
      (⟨_, continuous_ofColumn⟩ : C(ℂ × ℝ, SL(2, ℝ))).comp K.toContinuousMap :=
    ContinuousMap.ext fun t => (ofColumn_mul_I _).symm
  rw [← h₀, ← h₁] at h
  exact h

end Checks.TautSphere
