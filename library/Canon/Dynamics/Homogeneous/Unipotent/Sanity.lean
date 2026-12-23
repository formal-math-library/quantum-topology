import Canon.Dynamics.Homogeneous.Unipotent
import Mathlib.Algebra.Ring.Subring.Units
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

open scoped Manifold Quaternion

namespace UnipotentSanity

/-- On the units of a complete normed `ℝ`-algebra, the derivative at `1` of conjugation by `g`
is `v ↦ g v g⁻¹`. -/
theorem mfderiv_units_conj_one_apply {R : Type*} [NormedRing R] [CompleteSpace R]
    [NormedAlgebra ℝ R] (g : Rˣ) (v : R) :
    (mfderiv 𝓘(ℝ, R) 𝓘(ℝ, R) (fun x : Rˣ ↦ g * x * g⁻¹) 1 v : R) =
      (g : R) * v * ((g⁻¹ : Rˣ) : R) := by
  let L : R →L[ℝ] R :=
    (ContinuousLinearMap.mul ℝ R (g : R)).comp ((ContinuousLinearMap.mul ℝ R).flip (↑g⁻¹ : R))
  have hval : ∀ a b : Rˣ, extChartAt 𝓘(ℝ, R) a b = (b : R) := fun _ _ ↦ rfl
  have hL : HasMFDerivAt 𝓘(ℝ, R) 𝓘(ℝ, R) (fun x : Rˣ ↦ g * x * g⁻¹) 1 L := by
    refine ⟨((continuous_const.mul continuous_id).mul continuous_const).continuousAt, ?_⟩
    refine HasFDerivAt.hasFDerivWithinAt ?_
    refine L.hasFDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, R)) (1 : Rˣ)] with y hy
    have h1 := (extChartAt 𝓘(ℝ, R) (1 : Rˣ)).right_inv hy
    rw [hval] at h1
    simp only [writtenInExtChartAt, Function.comp_apply, hval, Units.val_mul, h1, L,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
      ContinuousLinearMap.flip_apply, mul_assoc]
  refine (congrArg (fun f ↦ f v) hL.mfderiv).trans ?_
  show L v = (g : R) * v * ((g⁻¹ : Rˣ) : R)
  simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
    ContinuousLinearMap.flip_apply, mul_assoc]

/-- Every one-parameter subgroup of `ℝˣ` takes positive values: `u t = u (t/2) ^ 2`. -/
theorem mem_posSubgroup_of_oneParameter (u : Multiplicative ℝ →ₜ* ℝˣ) (t : Multiplicative ℝ) :
    u t ∈ Units.posSubgroup ℝ := by
  have ht : t = Multiplicative.ofAdd (t.toAdd / 2) * Multiplicative.ofAdd (t.toAdd / 2) := by
    rw [← ofAdd_add, add_halves, ofAdd_toAdd]
  rw [Units.mem_posSubgroup, ht, map_mul, Units.val_mul]
  exact mul_self_pos.mpr (Units.ne_zero _)

/-- The one-parameter subgroup `t ↦ exp t` of `ℝˣ`. -/
noncomputable def realExp : Multiplicative ℝ →ₜ* ℝˣ where
  toFun t := Units.mk0 (Real.exp t.toAdd) (Real.exp_ne_zero _)
  map_one' := by ext; simp
  map_mul' s t := by ext; simp [Real.exp_add]
  continuous_toFun := by
    refine Units.continuous_iff.mpr ⟨?_, ?_⟩
    · exact Real.continuous_exp.comp continuous_toAdd
    · simp only [Units.val_inv_eq_inv_val, Units.val_mk0]
      exact (Real.continuous_exp.comp continuous_toAdd).inv₀ fun _ ↦ Real.exp_ne_zero _

/-- The quaternion `i`. -/
def qI : ℍ := ⟨0, 1, 0, 0⟩

/-- The quaternion `j`. -/
def qJ : ℍ := ⟨0, 0, 1, 0⟩

@[simp] theorem qI_re : qI.re = 0 := rfl
@[simp] theorem qI_imI : qI.imI = 1 := rfl
@[simp] theorem qI_imJ : qI.imJ = 0 := rfl
@[simp] theorem qI_imK : qI.imK = 0 := rfl
@[simp] theorem qJ_re : qJ.re = 0 := rfl
@[simp] theorem qJ_imI : qJ.imI = 0 := rfl
@[simp] theorem qJ_imJ : qJ.imJ = 1 := rfl
@[simp] theorem qJ_imK : qJ.imK = 0 := rfl

/-- The quaternion `i` as a unit, with inverse `-i`. -/
def unitI : ℍˣ := ⟨qI, -qI, by ext <;> simp, by ext <;> simp⟩

/-- The quaternion `j` as a vector of the Lie algebra `T₁ℍˣ = ℍ`. -/
def jLie : GroupLieAlgebra 𝓘(ℝ, ℍ) ℍˣ := qJ

/-- The circle `t ↦ cos t + i sin t` in `ℍˣ`, with inverse `cos t - i sin t`. -/
noncomputable def quaternionCircle : Multiplicative ℝ →ₜ* ℍˣ where
  toFun t := ⟨(Real.cos t.toAdd : ℍ) + Real.sin t.toAdd • qI,
    (Real.cos t.toAdd : ℍ) - Real.sin t.toAdd • qI,
    by ext <;> simp <;> first | linear_combination Real.cos_sq_add_sin_sq t.toAdd | ring1,
    by ext <;> simp <;> first | linear_combination Real.cos_sq_add_sin_sq t.toAdd | ring1⟩
  map_one' := by ext <;> simp
  map_mul' s t := by
    ext <;> simp [Real.cos_add, Real.sin_add]
    ring
  continuous_toFun := by
    refine Units.continuous_iff.mpr ⟨?_, ?_⟩
    · exact (Quaternion.continuous_coe.comp (Real.continuous_cos.comp continuous_toAdd)).add
        ((Real.continuous_sin.comp continuous_toAdd).smul continuous_const)
    · exact (Quaternion.continuous_coe.comp (Real.continuous_cos.comp continuous_toAdd)).sub
        ((Real.continuous_sin.comp continuous_toAdd).smul continuous_const)

/-- The circle passes through `i` at `t = π/2`. -/
theorem quaternionCircle_pi_div_two :
    quaternionCircle (Multiplicative.ofAdd (Real.pi / 2)) = unitI := by
  apply Units.ext
  show ((Real.cos (Real.pi / 2) : ℝ) : ℍ) + Real.sin (Real.pi / 2) • qI = qI
  simp

/-- Continuous endomorphisms of `ℝ²`: `GL₂(ℝ)` is their group of units. -/
abbrev M2 := (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)

/-- The matrix unit `E i j`, sending `x` to `x j • e i`. -/
noncomputable def matE (i j : Fin 2) : M2 :=
  (ContinuousLinearMap.proj j).smulRight (Pi.single i 1)

/-- `E i j x = x j • e i`. -/
theorem matE_apply (i j : Fin 2) (x : Fin 2 → ℝ) : matE i j x = x j • Pi.single i 1 := rfl

/-- `E₀₁ E₀₁ = 0`. -/
theorem matE01_mul_self : matE 0 1 * matE 0 1 = 0 := by
  ext x m
  fin_cases m <;> simp [matE_apply]

/-- The matrix `[[1, 1], [0, 1]]` is `1 + E₀₁`. -/
theorem unitriangular_val_eq :
    LinearMap.toContinuousLinearMap (Matrix.toLin' !![(1 : ℝ), 1; 0, 1]) = 1 + matE 0 1 := by
  ext x m
  fin_cases m <;> simp [matE_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

/-- The matrix `[[1, -1], [0, 1]]` is `1 - E₀₁`. -/
theorem unitriangular_inv_eq :
    LinearMap.toContinuousLinearMap (Matrix.toLin' !![(1 : ℝ), -1; 0, 1]) = 1 - matE 0 1 := by
  ext x m
  fin_cases m <;> simp [matE_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, sub_eq_add_neg]

/-- The upper unitriangular matrix `[[1, 1], [0, 1]]` as an element of `GL₂(ℝ)`, with inverse
`[[1, -1], [0, 1]]`. -/
noncomputable def unitriangular : M2ˣ where
  val := LinearMap.toContinuousLinearMap (Matrix.toLin' !![(1 : ℝ), 1; 0, 1])
  inv := LinearMap.toContinuousLinearMap (Matrix.toLin' !![(1 : ℝ), -1; 0, 1])
  val_inv := by
    rw [unitriangular_val_eq, unitriangular_inv_eq, add_mul, one_mul, mul_sub, mul_one,
      matE01_mul_self]; abel
  inv_val := by
    rw [unitriangular_val_eq, unitriangular_inv_eq, sub_mul, one_mul, mul_add, mul_one,
      matE01_mul_self]; abel

/-- In a ring, if `N * N = 0` then `D v = N v - v N - N v N` satisfies `D (D (D v)) = 0`. -/
theorem cube_eq_zero_of_sq {R : Type*} [Ring R] {N : R} (hN : N * N = 0) (v : R) :
    let D : R → R := fun w ↦ N * w - w * N - N * w * N
    D (D (D v)) = 0 := by
  have hN' : ∀ x : R, N * (N * x) = 0 := fun x ↦ by rw [← mul_assoc, hN, zero_mul]
  simp only [mul_sub, sub_mul, mul_assoc, hN, hN', mul_zero, zero_mul, sub_zero, zero_sub,
    mul_neg, neg_mul, neg_zero]

/-- The matrix `A` as a vector of the Lie algebra `T₁GL₂(ℝ) = M₂(ℝ)`. -/
def lieM2 (A : M2) : GroupLieAlgebra 𝓘(ℝ, M2) M2ˣ := A

/-- A vector of the Lie algebra `T₁GL₂(ℝ)` as the matrix it is. -/
def ofLie (v : GroupLieAlgebra 𝓘(ℝ, M2) M2ˣ) : M2 := v

/-- The diagonal matrix `diag(a, b)`. -/
noncomputable def diagM (a b : ℝ) : M2 := a • matE 0 0 + b • matE 1 1

/-- `diag(a, b) diag(c, d) = diag(a c, b d)`. -/
theorem diagM_mul (a b c d : ℝ) : diagM a b * diagM c d = diagM (a * c) (b * d) := by
  ext x m
  fin_cases m <;> simp [diagM, matE_apply] <;> ring

/-- `diag(1, 1) = 1`. -/
theorem diagM_one : diagM 1 1 = 1 := by
  ext x m
  fin_cases m <;> simp [diagM, matE_apply]

/-- `diag(a, b) E₀₁ = a E₀₁`. -/
theorem diagM_mul_matE01 (a b : ℝ) : diagM a b * matE 0 1 = a • matE 0 1 := by
  ext x m
  fin_cases m <;> simp [diagM, matE_apply, mul_comm]

/-- `E₀₁ diag(a, b) = b E₀₁`. -/
theorem matE01_mul_diagM (a b : ℝ) : matE 0 1 * diagM a b = b • matE 0 1 := by
  ext x m
  fin_cases m <;> simp [diagM, matE_apply]

/-- `diag(a, b)` as an element of `GL₂(ℝ)`, for `a, b ≠ 0`. -/
noncomputable def diagUnit (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) : M2ˣ where
  val := diagM a b
  inv := diagM a⁻¹ b⁻¹
  val_inv := by rw [diagM_mul, mul_inv_cancel₀ ha, mul_inv_cancel₀ hb, diagM_one]
  inv_val := by rw [diagM_mul, inv_mul_cancel₀ ha, inv_mul_cancel₀ hb, diagM_one]

/-- `diag(2, 1)` in `GL₂(ℝ)`. -/
noncomputable def diagTwoOne : M2ˣ := diagUnit 2 1 two_ne_zero one_ne_zero

/-- The positive diagonal torus `{diag(a, b) : a, b > 0}` of `GL₂(ℝ)`. -/
noncomputable def posTorus : Subgroup M2ˣ where
  carrier := {g | ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ (g : M2) = diagM a b}
  one_mem' := ⟨1, 1, one_pos, one_pos, diagM_one.symm⟩
  mul_mem' := by
    rintro g h ⟨a, b, ha, hb, hg⟩ ⟨c, d, hc, hd, hh⟩
    exact ⟨a * c, b * d, mul_pos ha hc, mul_pos hb hd, by rw [Units.val_mul, hg, hh, diagM_mul]⟩
  inv_mem' := by
    rintro g ⟨a, b, ha, hb, hg⟩
    refine ⟨a⁻¹, b⁻¹, inv_pos.mpr ha, inv_pos.mpr hb, Units.inv_eq_of_mul_eq_one_right ?_⟩
    rw [hg, diagM_mul, mul_inv_cancel₀ ha.ne', mul_inv_cancel₀ hb.ne', diagM_one]

/-- The stabiliser of `E₀₁` under conjugation, a subgroup of `GL₂(ℝ)`. -/
noncomputable def stabE01 : Subgroup M2ˣ where
  carrier := {g | (g : M2) * matE 0 1 * ((g⁻¹ : M2ˣ) : M2) = matE 0 1}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    simp only [Set.mem_ofPred_eq, mul_inv_rev, Units.val_mul] at *
    calc (g : M2) * h * matE 0 1 * (((h⁻¹ : M2ˣ) : M2) * ((g⁻¹ : M2ˣ) : M2))
        = g * (h * matE 0 1 * ((h⁻¹ : M2ˣ) : M2)) * ((g⁻¹ : M2ˣ) : M2) := by
          simp only [mul_assoc]
      _ = matE 0 1 := by rw [hh, hg]
  inv_mem' := by
    intro g hg
    simp only [Set.mem_ofPred_eq, inv_inv] at *
    calc ((g⁻¹ : M2ˣ) : M2) * matE 0 1 * g
        = ((g⁻¹ : M2ˣ) : M2) * ((g : M2) * matE 0 1 * ((g⁻¹ : M2ˣ) : M2)) * g := by rw [hg]
      _ = matE 0 1 := by
          simp only [mul_assoc, Units.inv_mul, mul_one, ← mul_assoc (((g⁻¹ : M2ˣ) : M2)),
            one_mul]

/-- The one-parameter subgroup `t ↦ diag(exp (c t), exp (d t))` of `GL₂(ℝ)`. -/
noncomputable def expDiag (c d : ℝ) : Multiplicative ℝ →ₜ* M2ˣ where
  toFun t := diagUnit (Real.exp (c * t.toAdd)) (Real.exp (d * t.toAdd)) (Real.exp_ne_zero _)
    (Real.exp_ne_zero _)
  map_one' := by
    ext1
    simp [diagUnit, diagM_one]
  map_mul' s t := by
    ext1
    simp only [diagUnit, toAdd_mul, Units.val_mul, diagM_mul, mul_add, Real.exp_add]
  continuous_toFun := by
    have hc : ∀ e : ℝ, Continuous fun t : Multiplicative ℝ ↦ Real.exp (e * t.toAdd) :=
      fun e ↦ Real.continuous_exp.comp (continuous_const.mul continuous_toAdd)
    refine Units.continuous_iff.mpr ⟨?_, ?_⟩
    · exact ((hc c).smul continuous_const).add ((hc d).smul continuous_const)
    · exact (((hc c).inv₀ fun _ ↦ Real.exp_ne_zero _).smul continuous_const).add
        (((hc d).inv₀ fun _ ↦ Real.exp_ne_zero _).smul continuous_const)

/-- The one-parameter subgroups `t ↦ diag(exp (c t), exp (d t))` lie in the positive torus. -/
theorem range_expDiag_subset (c d : ℝ) : Set.range (expDiag c d) ⊆ (posTorus : Set M2ˣ) := by
  rintro _ ⟨t, rfl⟩
  exact ⟨_, _, Real.exp_pos _, Real.exp_pos _, rfl⟩

/-- In a commutative group `Ad g` is the identity for every `g`. -/
theorem adjointEnd_of_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {G : Type*} [TopologicalSpace G]
    [ChartedSpace H G] [CommGroup G] (g : G) : LieGroup.adjointEnd I g = 1 := by
  have h : (fun x : G ↦ g * x * g⁻¹) = id := funext fun x ↦ mul_inv_cancel_comm g x
  have h1 : mfderiv I I (fun x : G ↦ g * x * g⁻¹) 1 = mfderiv I I (id : G → G) 1 := by rw [h]
  rw [mfderiv_id] at h1
  exact LinearMap.ext fun v ↦ congrArg (fun f ↦ f v) h1

/-- Every one-parameter subgroup of a commutative group is Ad-unipotent. -/
theorem isAdUnipotent_oneParameter_of_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {G : Type*} [TopologicalSpace G]
    [ChartedSpace H G] [CommGroup G] (u : Multiplicative ℝ →ₜ* G) : u.IsAdUnipotent I := by
  intro t
  rw [LieGroup.IsAdUnipotent, adjointEnd_of_comm, sub_self]
  exact IsNilpotent.zero

/-- The line `t ↦ (exp (2πi t), exp (2πi √2 t))` which winds around the torus. -/
noncomputable def windingLine : Multiplicative ℝ →ₜ* Circle × Circle where
  toFun t := (Circle.exp (2 * Real.pi * t.toAdd), Circle.exp (2 * Real.pi * (√2 * t.toAdd)))
  map_one' := by simp
  map_mul' s t := by simp [mul_add, Circle.exp_add]
  continuous_toFun := by
    have h : Continuous (Multiplicative.toAdd : Multiplicative ℝ → ℝ) := continuous_toAdd
    exact (Circle.exp.continuous.comp (continuous_const.mul h)).prodMk
      (Circle.exp.continuous.comp (continuous_const.mul (continuous_const.mul h)))

/-- The winding line is not closed in the torus. It contains the points `(1, exp (2πi x))` with
`x = m √2 + n`, `m` and `n` integers; these `x` are dense in `ℝ`, and `x = 1 / 2` is not one. -/
theorem not_isClosed_range_windingLine : ¬ IsClosed (Set.range windingLine) := by
  intro hc
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  let f : ℝ → Circle × Circle := fun x ↦ (1, Circle.exp (2 * Real.pi * x))
  have hf : Continuous f :=
    continuous_const.prodMk (Circle.exp.continuous.comp (continuous_const.mul continuous_id))
  have hdense : Dense (AddSubgroup.closure {√2, 1} : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.2 (by simpa using irrational_sqrt_two)
  have hmaps : Set.MapsTo f (AddSubgroup.closure {√2, 1} : Set ℝ) (Set.range windingLine) := by
    intro x hx
    obtain ⟨m, n, rfl⟩ := AddSubgroup.mem_closure_pair.1 hx
    refine ⟨Multiplicative.ofAdd (m : ℝ), Prod.ext (Circle.exp_two_pi_mul_int m) ?_⟩
    show Circle.exp (2 * Real.pi * (√2 * m)) = Circle.exp (2 * Real.pi * (m • √2 + n • 1))
    rw [zsmul_eq_mul, zsmul_eq_mul, mul_one, mul_add, Circle.exp_add, Circle.exp_two_pi_mul_int,
      mul_one, mul_comm (m : ℝ)]
  obtain ⟨t, ht⟩ : f (1 / 2) ∈ Set.range windingLine :=
    hc.closure_eq ▸ map_mem_closure hf (hdense (1 / 2)) hmaps
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 (congrArg Prod.fst ht)
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd ht)
  have hm' : t.toAdd = m := mul_left_cancel₀ hpi (by linarith)
  have hn' : √2 * m = 1 / 2 + n := mul_left_cancel₀ hpi (by rw [← hm']; linarith)
  rcases eq_or_ne m 0 with rfl | hm0
  · have h3 : (2 * n + 1 : ℝ) = 0 := by push_cast at hn'; linarith
    have h4 : 2 * n + 1 = 0 := by exact_mod_cast h3
    omega
  · refine irrational_sqrt_two.ne_rat ((1 / 2 + n) / m : ℚ) ?_
    push_cast
    field_simp
    linarith

/-- On the units of a complete normed `ℝ`-algebra `R`, whose Lie algebra is `R`, the adjoint
action is conjugation: `Ad g v = g v g⁻¹`. Catches a derivative of left translation `x ↦ g x`
(`Ad g v = g v`) and the opposite conjugation `x ↦ g⁻¹ x g`, which differ in noncommutative `R`.
Catalogue: nt-def-unipotent-subgroup. -/
theorem adjointEnd_units_apply {R : Type*} [NormedRing R] [CompleteSpace R] [NormedAlgebra ℝ R]
    (g : Rˣ) (v : R) :
    (LieGroup.adjointEnd 𝓘(ℝ, R) g v : R) = (g : R) * v * ((g⁻¹ : Rˣ) : R) :=
  mfderiv_units_conj_one_apply g v

/-- `Ad i` sends `j` to `i j i⁻¹ = -j` in `ℍˣ`. Catches left translation (`i j = k`) and any
definition that makes `Ad` trivial, such as the derivative at `1` of the identity or of a
constant map.
Catalogue: nt-def-unipotent-subgroup. -/
theorem adjointEnd_quaternionI_qJ : LieGroup.adjointEnd 𝓘(ℝ, ℍ) unitI jLie = -jLie := by
  have h := adjointEnd_units_apply unitI qJ
  have h2 : (unitI : ℍ) * qJ * ((unitI⁻¹ : ℍˣ) : ℍ) = -qJ := by
    show qI * qJ * -qI = -qJ
    ext <;> simp [qI_re, qI_imI, qI_imJ, qI_imK, qJ_re, qJ_imI, qJ_imJ, qJ_imK]
  exact h.trans h2

/-- In the abelian Lie group `ℝˣ`, `Ad g` is the identity for every `g`. Catches left
translation (`Ad g = g • 1`, not `1` for `g ≠ 1`).
Catalogue: nt-def-unipotent-subgroup. -/
theorem adjointEnd_units_real (g : ℝˣ) : LieGroup.adjointEnd 𝓘(ℝ, ℝ) g = 1 := by
  refine LinearMap.ext fun (v : ℝ) ↦ ?_
  have h := adjointEnd_units_apply g v
  rw [mul_comm (g : ℝ) v, mul_assoc, Units.mul_inv, mul_one] at h
  exact h

/-- Every element of `ℝˣ` is Ad-unipotent (`Ad g = 1`). Catches reading unipotent as
"`Ad g` is nilpotent", under which no element of a nontrivial Lie group would qualify.
Catalogue: nt-def-unipotent-subgroup. -/
theorem isAdUnipotent_units_real (g : ℝˣ) : LieGroup.IsAdUnipotent 𝓘(ℝ, ℝ) g := by
  rw [LieGroup.IsAdUnipotent, adjointEnd_units_real, sub_self]
  exact IsNilpotent.zero

/-- The unit quaternion `i` is not Ad-unipotent: `(Ad i - 1)^m j = (-2)^m j ≠ 0`. Catches a
condition that holds for every element (`Ad g` invertible, or of finite order: `Ad i` has order
two).
Catalogue: nt-def-unipotent-subgroup. -/
theorem not_isAdUnipotent_quaternionI : ¬ LieGroup.IsAdUnipotent 𝓘(ℝ, ℍ) unitI := by
  rintro ⟨n, hn⟩
  have key : ∀ m : ℕ,
      ((LieGroup.adjointEnd 𝓘(ℝ, ℍ) unitI - 1) ^ m) jLie = (-2 : ℝ) ^ m • jLie := by
    intro m
    induction m with
    | zero => rw [pow_zero, pow_zero, one_smul, Module.End.one_apply]
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, LinearMap.sub_apply,
        Module.End.one_apply, adjointEnd_quaternionI_qJ, pow_succ, mul_smul]
      congr 1
      module
  have h := key n
  rw [hn, LinearMap.zero_apply] at h
  have h0 : (0 : GroupLieAlgebra 𝓘(ℝ, ℍ) ℍˣ) = jLie := by
    have := congrArg (((-2 : ℝ) ^ n)⁻¹ • ·) h
    simpa [smul_smul, inv_mul_cancel₀ (pow_ne_zero n (by norm_num : (-2 : ℝ) ≠ 0))] using this
  have h1 : (0 : ℍ) = qJ := h0
  have h2 := congrArg QuaternionAlgebra.imJ h1
  simp [qJ_imJ] at h2

/-- The unitriangular `g = [[1, 1], [0, 1]]` in `GL₂(ℝ)` is Ad-unipotent, and `Ad g ≠ 1`. With
`N = E₀₁`, `Ad g v - v = N v - v N - N v N`, whose third iterate vanishes since `N² = 0` (the
second does not: it is `-2 N v N`), while `Ad g E₁₀ - E₁₀` sends `e₀` to `e₀`. Catches reading
Ad-unipotent as `Ad g = 1`, which the examples with abelian `ℝˣ` and with `Ad` of order two in `ℍˣ`
cannot tell apart, and asking `(Ad g - 1)^2 = 0`.
Catalogue: nt-def-unipotent-subgroup. -/
theorem isAdUnipotent_unitriangular :
    LieGroup.IsAdUnipotent 𝓘(ℝ, M2) unitriangular ∧
      LieGroup.adjointEnd 𝓘(ℝ, M2) unitriangular ≠ 1 := by
  let D : M2 → M2 := fun w ↦ matE 0 1 * w - w * matE 0 1 - matE 0 1 * w * matE 0 1
  have hD : ∀ v : M2, (LieGroup.adjointEnd 𝓘(ℝ, M2) unitriangular - 1) (lieM2 v) =
      lieM2 (D v) := by
    intro v
    change ofLie (LieGroup.adjointEnd 𝓘(ℝ, M2) unitriangular (lieM2 v)) - v = D v
    rw [show ofLie (LieGroup.adjointEnd 𝓘(ℝ, M2) unitriangular (lieM2 v)) = _ from
      adjointEnd_units_apply unitriangular v]
    change LinearMap.toContinuousLinearMap (Matrix.toLin' !![(1 : ℝ), 1; 0, 1]) * v *
      LinearMap.toContinuousLinearMap (Matrix.toLin' !![(1 : ℝ), -1; 0, 1]) - v = D v
    rw [unitriangular_val_eq, unitriangular_inv_eq]
    simp only [D, add_mul, one_mul, mul_one, mul_sub, mul_assoc]
    abel
  refine ⟨⟨3, LinearMap.ext fun (v : M2) ↦ ?_⟩, fun h1 ↦ ?_⟩
  · change (((LieGroup.adjointEnd 𝓘(ℝ, M2) unitriangular - 1) ^ 3 :
      Module.End ℝ (GroupLieAlgebra 𝓘(ℝ, M2) M2ˣ)) (lieM2 v)) = 0
    rw [pow_succ, pow_succ, pow_one, Module.End.mul_apply, Module.End.mul_apply, hD, hD, hD]
    exact cube_eq_zero_of_sq matE01_mul_self v
  · have h := hD (matE 1 0)
    rw [h1, sub_self, LinearMap.zero_apply] at h
    change (0 : M2) = D (matE 1 0) at h
    have h2 := congrArg (fun A : M2 ↦ A (Pi.single 0 1) 0) h
    simp [D, matE_apply] at h2

/-- If `N² = 0` then `1 + N`, with inverse `1 - N`, is Ad-unipotent in `GL₂(ℝ)`: the third power of
`Ad (1 + N) - 1` vanishes. -/
theorem isAdUnipotent_of_sq_eq_zero {N : M2} (hN : N * N = 0) {g : M2ˣ} (hg : (g : M2) = 1 + N)
    (hg' : ((g⁻¹ : M2ˣ) : M2) = 1 - N) : LieGroup.IsAdUnipotent 𝓘(ℝ, M2) g := by
  let D : M2 → M2 := fun w ↦ N * w - w * N - N * w * N
  have hD : ∀ v : M2, (LieGroup.adjointEnd 𝓘(ℝ, M2) g - 1) (lieM2 v) = lieM2 (D v) := by
    intro v
    change ofLie (LieGroup.adjointEnd 𝓘(ℝ, M2) g (lieM2 v)) - v = D v
    rw [show ofLie (LieGroup.adjointEnd 𝓘(ℝ, M2) g (lieM2 v)) = _ from adjointEnd_units_apply g v,
      hg, hg']
    simp only [D, add_mul, one_mul, mul_one, mul_sub, mul_assoc]
    abel
  refine ⟨3, LinearMap.ext fun (v : M2) ↦ ?_⟩
  change (((LieGroup.adjointEnd 𝓘(ℝ, M2) g - 1) ^ 3 :
    Module.End ℝ (GroupLieAlgebra 𝓘(ℝ, M2) M2ˣ)) (lieM2 v)) = 0
  rw [pow_succ, pow_succ, pow_one, Module.End.mul_apply, Module.End.mul_apply, hD, hD, hD]
  exact cube_eq_zero_of_sq hN v

/-- The horocycle flow `t ↦ [[1, t], [0, 1]]` in `GL₂(ℝ)`. -/
noncomputable def horocycle : Multiplicative ℝ →ₜ* M2ˣ where
  toFun t := ⟨1 + t.toAdd • matE 0 1, 1 - t.toAdd • matE 0 1,
    by rw [add_mul, one_mul, mul_sub, mul_one, smul_mul_smul_comm, matE01_mul_self, smul_zero]
       abel,
    by rw [sub_mul, one_mul, mul_add, mul_one, smul_mul_smul_comm, matE01_mul_self, smul_zero]
       abel⟩
  map_one' := by ext1; simp
  map_mul' s t := by
    ext1
    rw [Units.val_mul]
    simp only [toAdd_mul, add_mul, one_mul, mul_add, mul_one, smul_mul_smul_comm, matE01_mul_self,
      smul_zero, add_smul, add_zero]
    abel
  continuous_toFun := by
    have h : Continuous (Multiplicative.toAdd : Multiplicative ℝ → ℝ) := continuous_toAdd
    exact Units.continuous_iff.mpr ⟨continuous_const.add (h.smul continuous_const),
      continuous_const.sub (h.smul continuous_const)⟩

/-- The horocycle flow is Ad-unipotent. -/
theorem isAdUnipotent_horocycle : horocycle.IsAdUnipotent 𝓘(ℝ, M2) := fun t ↦
  isAdUnipotent_of_sq_eq_zero (N := t.toAdd • matE 0 1)
    (by rw [smul_mul_smul_comm, matE01_mul_self, smul_zero]) rfl rfl

/-- The values of the horocycle flow as matrices. -/
theorem horocycle_val (t : ℝ) : (horocycle (Multiplicative.ofAdd t) : M2) =
    LinearMap.toContinuousLinearMap (Matrix.toLin' !![(1 : ℝ), t; 0, 1]) := by
  show 1 + t • matE 0 1 = _
  ext x m
  fin_cases m <;> simp [matE_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

/-- Every one-parameter subgroup of `ℝˣ` is Ad-unipotent. Catches a condition on `u` that fails
on an abelian group, such as asking `Ad (u t)` nilpotent.
Catalogue: nt-def-unipotent-subgroup. -/
theorem isAdUnipotent_oneParameter_units_real (u : Multiplicative ℝ →ₜ* ℝˣ) :
    u.IsAdUnipotent 𝓘(ℝ, ℝ) :=
  fun t ↦ isAdUnipotent_units_real (u t)

/-- The circle `t ↦ cos t + i sin t` in `ℍˣ` is not Ad-unipotent: at `t = π/2` it is `i`.
Catches asking Ad-unipotence for some `t` only (`t = 0` always qualifies) instead of every `t`.
Catalogue: nt-def-unipotent-subgroup. -/
theorem not_isAdUnipotent_quaternionCircle : ¬ quaternionCircle.IsAdUnipotent 𝓘(ℝ, ℍ) := by
  intro h
  have := h (Multiplicative.ofAdd (Real.pi / 2))
  rw [quaternionCircle_pi_div_two] at this
  exact not_isAdUnipotent_quaternionI this

/-- A subgroup is generated by Ad-unipotent one-parameter subgroups exactly if it is generated by
all those which it contains.
Catalogue: nt-def-unipotent-subgroup. -/
theorem isAdUnipotentlyGenerated_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {G : Type*} [TopologicalSpace G]
    [ChartedSpace H G] [Group G] (U : Subgroup G) :
    U.IsAdUnipotentlyGenerated I ↔ U = Subgroup.closure
      (⋃ (u : Multiplicative ℝ →ₜ* G) (_ : u.IsAdUnipotent I ∧ Set.range u ⊆ U), Set.range u) := by
  constructor
  · rintro ⟨S, hS, rfl⟩
    refine le_antisymm (Subgroup.closure_mono ?_) (Subgroup.closure_le _ |>.mpr ?_)
    · refine Set.iUnion₂_subset fun u hu ↦ ?_
      have hsub : Set.range u ⊆ (Subgroup.closure (⋃ u ∈ S, Set.range u) : Set G) :=
        (Set.subset_biUnion_of_mem (u := fun u : Multiplicative ℝ →ₜ* G ↦ Set.range u) hu).trans
          Subgroup.subset_closure
      exact Set.subset_iUnion₂ (s := fun (u : Multiplicative ℝ →ₜ* G) (_ : u.IsAdUnipotent I ∧
        Set.range u ⊆ (Subgroup.closure (⋃ u ∈ S, Set.range u) : Set G)) ↦ Set.range u)
        u ⟨hS u hu, hsub⟩
    · exact Set.iUnion₂_subset fun u hu ↦ hu.2
  · intro h
    refine ⟨{u | u.IsAdUnipotent I ∧ Set.range u ⊆ U}, fun u hu ↦ hu.1, ?_⟩
    exact h

/-- Everything in a subgroup generated by Ad-unipotent one-parameter subgroups lies in any subgroup
that contains all the Ad-unipotent one-parameter subgroups. -/
theorem le_of_isAdUnipotentlyGenerated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G]
    [ChartedSpace H G] [Group G] {U V : Subgroup G} (h : U.IsAdUnipotentlyGenerated I)
    (hV : ∀ u : Multiplicative ℝ →ₜ* G, u.IsAdUnipotent I → Set.range u ⊆ U → Set.range u ⊆ V) :
    U ≤ V := by
  rw [(isAdUnipotentlyGenerated_iff I U).1 h]
  exact Subgroup.closure_le _ |>.mpr (Set.iUnion₂_subset fun u hu ↦ hV u hu.1 hu.2)

/-- The image of an Ad-unipotent one-parameter subgroup is generated by it. -/
theorem isAdUnipotentlyGenerated_range {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {G : Type*} [TopologicalSpace G]
    [ChartedSpace H G] [Group G] {u : Multiplicative ℝ →ₜ* G} (hu : u.IsAdUnipotent I) :
    u.toMonoidHom.range.IsAdUnipotentlyGenerated I := by
  refine ⟨{u}, fun v hv ↦ hv ▸ hu, ?_⟩
  rw [Set.biUnion_singleton]
  exact (Subgroup.closure_eq u.toMonoidHom.range).symm

/-- The trivial subgroup of `ℝˣ` is generated by Ad-unipotent one-parameter subgroups (by none).
Catches asking for a nonempty family of nontrivial one-parameter subgroups.
Catalogue: nt-def-unipotent-subgroup. -/
theorem isAdUnipotentlyGenerated_bot : (⊥ : Subgroup ℝˣ).IsAdUnipotentlyGenerated 𝓘(ℝ, ℝ) :=
  ⟨∅, fun _ h ↦ h.elim, by simp⟩

/-- The positive reals form a subgroup of `ℝˣ` generated by an Ad-unipotent one-parameter
subgroup, `t ↦ exp t`. Catches a definition with no nontrivial instance (for instance one that
uses no one-parameter subgroups, or only the trivial one).
Catalogue: nt-def-unipotent-subgroup. -/
theorem isAdUnipotentlyGenerated_posSubgroup :
    (Units.posSubgroup ℝ).IsAdUnipotentlyGenerated 𝓘(ℝ, ℝ) := by
  have h : Units.posSubgroup ℝ = realExp.toMonoidHom.range := by
    refine le_antisymm ?_ ?_
    · exact fun x hx ↦ ⟨Multiplicative.ofAdd (Real.log x),
        Units.ext (Real.exp_log ((Units.mem_posSubgroup x).mp hx))⟩
    · rintro _ ⟨t, rfl⟩
      exact mem_posSubgroup_of_oneParameter realExp t
  rw [h]
  exact isAdUnipotentlyGenerated_range _ (isAdUnipotent_oneParameter_units_real realExp)

/-- **A subgroup generated by Ad-unipotent one-parameter subgroups need not be closed.** In the
torus, the product of two circles, the line `t ↦ (exp (2πi t), exp (2πi √2 t))` is an Ad-unipotent
one-parameter subgroup, its image is the subgroup that it generates, and this subgroup is not
closed. Catches asking for the closed subgroup generated by the one-parameter subgroups.
Catalogue: nt-def-unipotent-subgroup. -/
theorem exists_isAdUnipotentlyGenerated_not_isClosed :
    ∃ U : Subgroup (Circle × Circle), U.IsAdUnipotentlyGenerated ((𝓡 1).prod (𝓡 1)) ∧
      ¬ IsClosed (U : Set (Circle × Circle)) ∧
      ∀ z, z ∈ U ↔
        ∃ t : ℝ, z = (Circle.exp (2 * Real.pi * t), Circle.exp (2 * Real.pi * (√2 * t))) :=
  ⟨windingLine.toMonoidHom.range,
    isAdUnipotentlyGenerated_range _ (isAdUnipotent_oneParameter_of_comm _ windingLine),
    not_isClosed_range_windingLine,
    fun _ ↦ ⟨fun ⟨t, ht⟩ ↦ ⟨t.toAdd, ht.symm⟩, fun ⟨t, ht⟩ ↦ ⟨Multiplicative.ofAdd t, ht.symm⟩⟩⟩

/-- All of `ℝˣ` is not generated by Ad-unipotent one-parameter subgroups: they all lie in the
subgroup of positive reals, which does not contain `-1`. Catches a condition that every subgroup
satisfies.
Catalogue: nt-def-unipotent-subgroup. -/
theorem not_isAdUnipotentlyGenerated_top :
    ¬ (⊤ : Subgroup ℝˣ).IsAdUnipotentlyGenerated 𝓘(ℝ, ℝ) := by
  intro h
  have hm : (-1 : ℝˣ) ∈ Units.posSubgroup ℝ :=
    le_of_isAdUnipotentlyGenerated h (fun u _ _ ↦
      Set.range_subset_iff.mpr (mem_posSubgroup_of_oneParameter u)) (Subgroup.mem_top _)
  rw [Units.mem_posSubgroup] at hm
  norm_num at hm

/-- The upper unitriangular matrices `[[1, t], [0, 1]]` form a subgroup of `GL₂(ℝ)` generated by
an Ad-unipotent one-parameter subgroup, the horocycle flow. Catches a condition that holds only
where `Ad` is trivial.
Catalogue: nt-def-unipotent-subgroup. -/
theorem isAdUnipotentlyGenerated_unitriangular :
    horocycle.toMonoidHom.range.IsAdUnipotentlyGenerated 𝓘(ℝ, M2) ∧
      ∀ g : M2ˣ, g ∈ horocycle.toMonoidHom.range ↔ ∃ t : ℝ, (g : M2) =
        LinearMap.toContinuousLinearMap (Matrix.toLin' !![(1 : ℝ), t; 0, 1]) := by
  refine ⟨isAdUnipotentlyGenerated_range _ isAdUnipotent_horocycle, fun g ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t.toAdd, horocycle_val t.toAdd⟩
  · rintro ⟨t, ht⟩
    exact ⟨Multiplicative.ofAdd t, Units.ext ((horocycle_val t).trans ht.symm)⟩

/-- The positive diagonal torus `A = {diag(a, b) : a, b > 0}` of `GL₂(ℝ)` is generated by the
one-parameter subgroups it contains (every `diag(a, b)` is `t ↦ diag(a^t, b^t)` at `t = 1`), but
it is not generated by Ad-unipotent ones. An Ad-unipotent `diag(a, b)` has `Ad` eigenvalue
`a/b = 1` on `E₀₁`, so every Ad-unipotent one-parameter subgroup in `A` lies in the stabiliser of
`E₀₁`, and `diag(2, 1)` is not in it.
Catches dropping the Ad-unipotence condition on `u`, which no statement on `ℝˣ` can detect.
Catalogue: nt-def-unipotent-subgroup. -/
theorem not_isAdUnipotentlyGenerated_posTorus :
    posTorus = Subgroup.closure
      (⋃ (u : Multiplicative ℝ →ₜ* M2ˣ) (_ : Set.range u ⊆ posTorus), Set.range u) ∧
    ¬ posTorus.IsAdUnipotentlyGenerated 𝓘(ℝ, M2) := by
  refine ⟨le_antisymm ?_ ?_, fun h ↦ ?_⟩
  · rintro g ⟨a, b, ha, hb, hg⟩
    refine Subgroup.subset_closure (Set.mem_iUnion₂.mpr
      ⟨expDiag (Real.log a) (Real.log b), range_expDiag_subset _ _,
        Multiplicative.ofAdd 1, Units.ext ?_⟩)
    rw [hg]
    show diagM (Real.exp (Real.log a * Multiplicative.toAdd (Multiplicative.ofAdd 1)))
      (Real.exp (Real.log b * Multiplicative.toAdd (Multiplicative.ofAdd 1))) = diagM a b
    simp [Real.exp_log ha, Real.exp_log hb]
  · exact Subgroup.closure_le _ |>.mpr (Set.iUnion₂_subset fun u hu ↦ hu)
  · have hstab : ∀ g ∈ posTorus, LieGroup.IsAdUnipotent 𝓘(ℝ, M2) g → g ∈ stabE01 := by
      rintro g ⟨a, b, ha, hb, hgab⟩ ⟨n, hn⟩
      have hinv : ((g⁻¹ : M2ˣ) : M2) = diagM a⁻¹ b⁻¹ := by
        refine Units.inv_eq_of_mul_eq_one_right ?_
        rw [hgab, diagM_mul, mul_inv_cancel₀ ha.ne', mul_inv_cancel₀ hb.ne', diagM_one]
      have hconj : (g : M2) * matE 0 1 * ((g⁻¹ : M2ˣ) : M2) = (a * b⁻¹) • matE 0 1 := by
        rw [hgab, hinv, diagM_mul_matE01, smul_mul_assoc, matE01_mul_diagM, smul_smul]
      have hAd : (LieGroup.adjointEnd 𝓘(ℝ, M2) g - 1) (lieM2 (matE 0 1)) =
          (a * b⁻¹ - 1) • lieM2 (matE 0 1) := by
        change ofLie (LieGroup.adjointEnd 𝓘(ℝ, M2) g (lieM2 (matE 0 1))) - matE 0 1 =
          (a * b⁻¹ - 1) • matE 0 1
        rw [show ofLie (LieGroup.adjointEnd 𝓘(ℝ, M2) g (lieM2 (matE 0 1))) = _ from
          adjointEnd_units_apply g (matE 0 1), hconj]
        module
      have key : ∀ m : ℕ, ((LieGroup.adjointEnd 𝓘(ℝ, M2) g - 1) ^ m) (lieM2 (matE 0 1)) =
          (a * b⁻¹ - 1) ^ m • lieM2 (matE 0 1) := by
        intro m
        induction m with
        | zero => rw [pow_zero, pow_zero, one_smul, Module.End.one_apply]
        | succ m ih =>
          rw [pow_succ', Module.End.mul_apply, ih, map_smul, hAd, smul_smul, pow_succ]
      have h0 := key n
      rw [hn, LinearMap.zero_apply] at h0
      change (0 : M2) = (a * b⁻¹ - 1) ^ n • matE 0 1 at h0
      have h2 := congrArg (fun A : M2 ↦ A (Pi.single 1 1) 0) h0
      simp [matE_apply] at h2
      have h3 : a * b⁻¹ - 1 = 0 := eq_zero_of_pow_eq_zero h2.symm
      show (g : M2) * matE 0 1 * ((g⁻¹ : M2ˣ) : M2) = matE 0 1
      rw [hconj, sub_eq_zero.mp h3, one_smul]
    have hmem : diagTwoOne ∈ posTorus := ⟨2, 1, two_pos, one_pos, rfl⟩
    have h2 : (diagTwoOne : M2) * matE 0 1 * ((diagTwoOne⁻¹ : M2ˣ) : M2) = matE 0 1 := by
      refine le_of_isAdUnipotentlyGenerated (V := stabE01) h ?_ hmem
      rintro u hu hr _ ⟨t, rfl⟩
      exact hstab _ (hr ⟨t, rfl⟩) (hu t)
    change diagM 2 1 * matE 0 1 * diagM 2⁻¹ 1⁻¹ = matE 0 1 at h2
    rw [diagM_mul_matE01, smul_mul_assoc, matE01_mul_diagM, smul_smul] at h2
    have h3 := congrArg (fun A : M2 ↦ A (Pi.single 1 1) 0) h2
    norm_num [matE_apply] at h3

end UnipotentSanity
