import Canon.AlgebraicTopology.InstantonFloer.Singular.Perturbation
import Canon.AlgebraicTopology.InstantonFloer.Singular.CriticalPoints.Sanity
import Canon.AlgebraicTopology.InstantonFloer.Singular.CriticalPoints.Witnesses.TorusSetting
import Canon.AlgebraicTopology.InstantonFloer.Singular.Perturbation.Witnesses.TorusFamily
import Canon.AlgebraicTopology.InstantonFloer.Moduli.Cylinder.Sanity
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Tests for holonomy perturbations and the perturbed equation on the cylinder

The example is the flat three-torus with the empty link and the trivial bundle.

* Two kinds of immersed solid tori, mollified by a bump, give the cylinder functions of constant
  abelian connections their values, for every class function and every number of loops; a
  connection of the determinant that varies over the disc is averaged, and a twisted pure gauge
  has the value of the trivial connection.
* Constant class functions give data of a Banach space of perturbations, with the norm
  `∑ C_i |π_i|`; class functions that do not decay with the weights give none.
* The perturbed functional, its critical set and the perturbed equation are compared with the
  unperturbed ones and, for prescribed gradients, computed on constant connections.
* Functions of the traces of the holonomies along the three axes give data with a gradient that is
  not zero: they move the critical set, the solutions, the moduli space and the linearised operator.
* The relative homotopy class does not depend on the interval or the gauge, and time reversal
  inverts it.
* The moduli space from a constant connection to itself contains the constant trajectory when
  the connection is flat and is empty otherwise.
* Interpolating connections join constant connections, and their affine spaces, the projection
  onto self-dual forms and the linearised operator are computed on the cylinder.
-/

noncomputable section

attribute [local instance] LieRing.ofAssociativeRing

namespace InstantonFloerPerturbationSanity

open scoped Manifold ContDiff Quaternion ENNReal
open Set MeasureTheory Manifold Manifold.FlatTorus
open InstantonFloer hiding constForm R3 T3 weakDeriv_const
open InstantonFloer.CriticalPointsSanity

/-! ### Solid tori in the three-torus -/

/-- The linear map `(t, z) ↦ (t, re z + m t, im z)`. -/
def loopLift (m : ℤ) : ℝ × ℂ →L[ℝ] R3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => !₂[p.1, p.2.re + m * p.1, p.2.im]
      map_add' := fun p q => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c p => by ext i; fin_cases i <;> simp <;> ring }

theorem loopLift_apply (m : ℤ) (p : ℝ × ℂ) :
    loopLift m p = !₂[p.1, p.2.re + m * p.1, p.2.im] := rfl

theorem injective_loopLift (m : ℤ) : Function.Injective (loopLift m) := by
  intro p q h
  have h0 := congrArg (fun v : R3 => v 0) h
  have h1 := congrArg (fun v : R3 => v 1) h
  have h2 := congrArg (fun v : R3 => v 2) h
  simp [loopLift_apply] at h0 h1 h2
  refine Prod.ext h0 (Complex.ext ?_ h2)
  rw [h0] at h1
  linarith

/-- The solid torus of slope `(1, m, 0)`. -/
def torusLoop (m : ℤ) (t : ℝ) (z : ℂ) : T3 := proj (loopLift m (t, z))

theorem mfderiv_torusLoop (m : ℤ) (p : ℝ × ℂ) :
    mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun p : ℝ × ℂ => torusLoop m p.1 p.2) p = loopLift m := by
  have h := ((contMDiff_proj (d := 3) 1).mdifferentiableAt one_ne_zero (x := loopLift m p))
  have h' := h.hasMFDerivAt
  rw [mfderiv_proj] at h'
  have h2 := h'.comp p ((loopLift m).hasFDerivAt (x := p)).hasMFDerivAt
  exact h2.mfderiv.trans (ContinuousLinearMap.id_comp _)

/-- Solid tori of the slopes `m j`, with a common disc over the base point, and a class
function. -/
def torusData {l : ℕ} (hl : 0 < l) (m : Fin l → ℤ) (h : (Fin l → U2) → ℝ)
    (hh : IsSmoothClassFunction h) : CylinderData (𝓡 3) T3 where
  len := l
  len_pos := hl
  loop j := torusLoop (m j)
  periodic j z t := by
    refine proj_eq_proj_iff.2 fun i => ?_
    fin_cases i
    · exact ⟨-1, by simp [loopLift_apply]⟩
    · exact ⟨-(m j), by simp [loopLift_apply]; ring⟩
    · exact ⟨0, by simp [loopLift_apply]⟩
  contMDiff_loop j := (contMDiff_proj ∞).comp (loopLift (m j)).contDiff.contMDiff
  injective_mfderiv j t z _ := by
    rw [mfderiv_torusLoop]
    exact injective_loopLift (m j)
  loop_zero j j' z _ := by simp [torusLoop, loopLift_apply]
  classFunction := h
  isSmoothClassFunction := hh

/-- There are cylinder data, here two loops of different slopes. -/
theorem exists_cylinderData :
    ∃ q : CylinderData (𝓡 3) (FlatTorus 3), q.len = 2 ∧ q.classFunction (fun _ => 1) = 0 :=
  ⟨torusData two_pos ![0, 1] (fun _ => 0) ⟨fun _ _ => rfl, fun _ => 0, contDiff_const,
    fun _ => rfl⟩, rfl, rfl⟩

section Immersions

theorem contMDiff_coe_circle : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun w : Circle => (w : ℂ) := by
  have := finrank_real_complex_fact'
  exact contMDiff_coe_sphere (E := ℂ) (n := 1)

/-- The map `(t, z) ↦ (exp (2π i t), z)` to the solid torus, with the plane pressed into a disc of
radius `1 + ε`. -/
theorem exists_solidTorus_map {ε : ℝ} (hε : 0 < ε) : ∃ ρ : ℂ → ℂ, (∀ z, ‖ρ z‖ < 1 + ε) ∧
    (∀ z, ‖z‖ ≤ 1 → ρ z = z) ∧
    ContMDiff 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      (fun p : ℝ × ℂ => (Circle.exp (2 * Real.pi * p.1), ρ p.2)) ∧
    ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 → Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ))
      (fun p : ℝ × ℂ => (Circle.exp (2 * Real.pi * p.1), ρ p.2)) p) := by
  let χ : ContDiffBump (0 : ℂ) := ⟨1 + ε / 3, 1 + ε / 2, by positivity, by linarith⟩
  have hF : ContMDiff 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      fun p : ℝ × ℂ => (Circle.exp (2 * Real.pi * p.1), χ p.2 • p.2) :=
    (contMDiff_circleExp.comp (contDiff_const.mul contDiff_fst).contMDiff).prodMk
      ((χ.contDiff.comp contDiff_snd).smul contDiff_snd).contMDiff
  have hone : ∀ z : ℂ, ‖z‖ < 1 + ε / 3 → χ z • z = z := fun z hz => by
    rw [χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hz.le), one_smul]
  refine ⟨fun z => χ z • z, fun z => ?_, fun z hz => hone z (by linarith), hF, fun p hp => ?_⟩
  · show ‖χ z • z‖ < 1 + ε
    rcases lt_or_ge ‖z‖ (1 + ε / 2) with hz | hz
    · rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg z) χ.le_one).trans_lt (by linarith)
    · rw [χ.zero_of_le_dist (by simpa using hz), zero_smul, norm_zero]
      linarith
  · have hΦ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞
        fun w : Circle × ℂ => ((w.1 : ℂ), w.2) :=
      (contMDiff_coe_circle.comp contMDiff_fst).prodMk_space contMDiff_snd
    have hc := ((hΦ.mdifferentiableAt (by simp)).hasMFDerivAt).comp p
      ((hF.mdifferentiableAt (by simp)).hasMFDerivAt)
    set a : ℂ := Complex.exp (2 * Real.pi * p.1 * Complex.I) * (2 * Real.pi * Complex.I) with ha
    have hd : HasFDerivAt (fun p : ℝ × ℂ => ((Circle.exp (2 * Real.pi * p.1) : ℂ), χ p.2 • p.2))
        (((ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight a).prod (ContinuousLinearMap.snd ℝ ℝ ℂ)) p := by
      refine HasFDerivAt.prodMk ?_ ?_
      · have h1 : HasDerivAt (fun t : ℝ => (Circle.exp (2 * Real.pi * t) : ℂ)) a p.1 := by
          have h := (((hasDerivAt_id p.1).ofReal_comp.const_mul (2 * Real.pi : ℂ)).mul_const
            Complex.I).cexp
          simpa [Circle.coe_exp, ha] using h
        exact (h1.hasFDerivAt.comp p hasFDerivAt_fst).congr_fderiv (by ext <;> simp)
      · refine (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).congr_of_eventuallyEq ?_
        filter_upwards [(continuous_snd.norm.tendsto p).eventually_lt_const
          (hp.trans_lt (by linarith : (1 : ℝ) < 1 + ε / 3))] with x hx
        exact hone _ hx
    have he := hasMFDerivAt_unique hd.hasMFDerivAt hc
    refine (Function.Injective.of_comp (f := mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ)
        (fun w : Circle × ℂ => ((w.1 : ℂ), w.2)) (Circle.exp (2 * Real.pi * p.1), χ p.2 • p.2)) ?_)
    have hi : Function.Injective (((ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight a).prod
        (ContinuousLinearMap.snd ℝ ℝ ℂ)) := by
      intro x y h
      have ha0 : a ≠ 0 := by simp [ha, Real.pi_ne_zero]
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      refine Prod.ext ?_ h2
      have h3 : (x.1 : ℂ) * a = y.1 * a := by simpa using h1
      exact_mod_cast mul_right_cancel₀ ha0 h3
    rw [he] at hi
    exact hi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Immersions of the solid torus `S¹ × D²`, smooth near it, that agree on the disc over the base
point are the solid tori of cylinder data, with every smooth class function. -/
theorem exists_cylinderData_of_immersion {l : ℕ} (hl : 0 < l) {ε : ℝ} (hε : 0 < ε)
    (q : Fin l → Circle × ℂ → M)
    (hq : ∀ j, ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ (q j) {p | ‖p.2‖ < 1 + ε})
    (hinj : ∀ j p, ‖p.2‖ ≤ 1 → Function.Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) I (q j) p))
    (h0 : ∀ j j' z, ‖z‖ ≤ 1 → q j (1, z) = q j' (1, z)) {h : (Fin l → U2) → ℝ}
    (hh : IsSmoothClassFunction h) :
    ∃ (d : CylinderData I M) (e : Fin l ≃ Fin d.len),
      (∀ j t z, ‖z‖ ≤ 1 → d.loop (e j) t z = q j (Circle.exp (2 * Real.pi * t), z)) ∧
        ∀ x, d.classFunction x = h (x ∘ e) := by
  obtain ⟨ρ, hρ, hρ1, hF, hFi⟩ := exists_solidTorus_map hε
  have ho : IsOpen {p : Circle × ℂ | ‖p.2‖ < 1 + ε} :=
    isOpen_lt continuous_snd.norm continuous_const
  refine ⟨{ len := l, len_pos := hl
            loop := fun j t z => q j (Circle.exp (2 * Real.pi * t), ρ z)
            periodic := fun j z t => ?_
            contMDiff_loop := fun j => (hq j).comp_contMDiff hF fun p => hρ _
            injective_mfderiv := fun j t z hz => ?_
            loop_zero := fun j j' z hz => ?_
            classFunction := h, isSmoothClassFunction := hh }, Equiv.refl _, fun j t z hz => ?_,
    fun x => rfl⟩
  · simp only [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi]
  · have hp : ‖(Circle.exp (2 * Real.pi * t), ρ z).2‖ < 1 + ε := hρ z
    have h1 := (((hq j).contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp)).hasMFDerivAt.comp
      ((t, z) : ℝ × ℂ) (hF.mdifferentiableAt (by simp)).hasMFDerivAt
    rw [show (fun p : ℝ × ℂ => q j (Circle.exp (2 * Real.pi * p.1), ρ p.2)) =
      q j ∘ fun p : ℝ × ℂ => (Circle.exp (2 * Real.pi * p.1), ρ p.2) from rfl, h1.mfderiv]
    exact (hinj j _ (by rw [hρ1 z hz]; exact hz)).comp (hFi (t, z) hz)
  · simp only [mul_zero, Circle.exp_zero, hρ1 z hz]
    exact h0 j j' z hz
  · show q j (_, ρ z) = _
    rw [hρ1 z hz]

end Immersions

/-- A map of the solid torus onto its core circle is no immersion. -/
theorem not_cylinderData_core (q : CylinderData (𝓡 3) T3) (j : Fin q.len) :
    q.loop j ≠ fun t _ => torusLoop 0 t 0 := by
  intro h
  have h0 := q.injective_mfderiv j 0 0 (by simp)
  rw [h] at h0
  have hd : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun p : ℝ × ℂ => torusLoop 0 p.1 0) (0, 0) =
      (loopLift 0).comp ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod 0) := by
    have h' := ((contMDiff_proj (d := 3) 1).mdifferentiableAt one_ne_zero
      (x := loopLift 0 ((0 : ℝ), (0 : ℂ)))).hasMFDerivAt
    rw [mfderiv_proj] at h'
    have h2 := h'.comp (f := fun p : ℝ × ℂ =>
        (loopLift 0).comp ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod 0) p) ((0 : ℝ), (0 : ℂ))
      (((loopLift 0).comp ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod 0)).hasFDerivAt
        (x := ((0 : ℝ), (0 : ℂ)))).hasMFDerivAt
    exact h2.mfderiv.trans (ContinuousLinearMap.id_comp _)
  rw [hd] at h0
  exact one_ne_zero (congrArg Prod.snd (@h0 (0, 1) (0, 0) rfl))

/-- Two solid tori which miss one another over the base point are no data: the second is the
first moved by half a period across the disc. -/
theorem not_cylinderData_disagreeing (q : CylinderData (𝓡 3) (FlatTorus 3)) (j j' : Fin q.len)
    (h : q.loop j = fun t z => proj !₂[t, z.re, z.im]) :
    q.loop j' ≠ fun t z => proj !₂[t, z.re + 1 / 2, z.im] := by
  intro h'
  have h0 := q.loop_zero j j' 0 (by simp)
  rw [h, h'] at h0
  obtain ⟨n, hn⟩ := proj_eq_proj_iff.1 h0 1
  simp at hn
  have h2 : (2 * n : ℤ) = 1 := by exact_mod_cast (by linarith : (2 * (n : ℝ)) = 1)
  omega

/-- A solid strip which only goes half way round the first circle does not close up. -/
theorem not_cylinderData_halfway (q : CylinderData (𝓡 3) (FlatTorus 3)) (j : Fin q.len) :
    q.loop j ≠ fun t z => proj !₂[t / 2, z.re, z.im] := by
  intro h
  have h0 := q.periodic j 0 0
  rw [h] at h0
  obtain ⟨n, hn⟩ := proj_eq_proj_iff.1 h0 0
  simp at hn
  have h2 : (2 * n : ℤ) = -1 := by exact_mod_cast (by linarith : (2 * (n : ℝ)) = -1)
  omega

/-- The bump of inner radius `1/4` and outer radius `1/2`. -/
def discBump : ContDiffBump (0 : ℂ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- A bump of integral one on the disc. -/
def bumpDensity : DiscDensity where
  toFun := discBump.normed volume
  contDiff := discBump.contDiff_normed
  nonneg := discBump.nonneg_normed
  tsupport_subset := by
    rw [discBump.tsupport_normed_eq]
    exact Metric.closedBall_subset_ball (by norm_num [discBump])
  integral_eq_one := discBump.integral_normed

/-- A density vanishes outside the open disc, so it is not a constant. -/
theorem discDensity_apply_of_one_le (μ : DiscDensity) {z : ℂ} (hz : 1 ≤ ‖z‖) : μ.toFun z = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => by
    have := mem_ball_zero_iff.1 (μ.tsupport_subset h)
    linarith

/-- There is a density. -/
theorem nonempty_discDensity : Nonempty DiscDensity := ⟨bumpDensity⟩

/-- A density has total variation one. -/
theorem integral_abs_discDensity (μ : DiscDensity) : ∫ z, |μ.toFun z| = 1 := by
  simp only [abs_of_nonneg (μ.nonneg _), μ.integral_eq_one]

/-- The real part of the trace of the first matrix, as a function of matrices. -/
theorem isSmoothClassFunction_trace :
    IsSmoothClassFunction fun x : Fin 1 → U2 => (x 0 : Matrix (Fin 2) (Fin 2) ℂ).trace.re :=
  InstantonFloer.isSmoothClassFunction_trace

/-- The real part of the first entry is no class function: conjugation exchanges the entries of
a diagonal matrix. -/
theorem not_isClassFunction_entry :
    ¬ IsClassFunction fun x : Fin 1 → U2 => ((x 0 : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re := by
  intro h
  have := h ⟨!![0, 1; 1, 0], by
      rw [Matrix.mem_unitaryGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]⟩
    (fun _ => ⟨!![1, 0; 0, -1], by
      rw [Matrix.mem_unitaryGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]⟩)
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.UnitaryGroup.inv_val, Matrix.star_apply] at this
  norm_num at this

/-- An entry of one of the matrices is not allowed as the function of cylinder data: the class
function does not see a change of frame at the common base point. -/
theorem not_cylinderData_entry (q : CylinderData (𝓡 3) (FlatTorus 3)) (j : Fin q.len) :
    q.classFunction ≠ fun x => ((x j : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re := by
  intro hq
  have h := q.isSmoothClassFunction.1 ⟨!![0, 1; 1, 0], by
      rw [Matrix.mem_unitaryGroup_iff]; ext a b; fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]⟩
    (fun _ => ⟨!![1, 0; 0, -1], by
      rw [Matrix.mem_unitaryGroup_iff]; ext a b; fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]⟩)
  rw [hq] at h
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.UnitaryGroup.inv_val, Matrix.star_apply] at h
  norm_num at h

/-! ### Holonomy and cylinder functions -/

section Holonomy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] in
/-- A unitary transport of a skew-Hermitian form is the only transport, so the holonomy is its
value at one. -/
theorem holonomy_eq_of_transport {θ : Fin 3 → M → ℝ} {B : Fin 3 → M → ℍ[ℝ]} {c : ℝ → M}
    {u : ℝ → Matrix (Fin 2) (Fin 2) ℂ} (hu : IsParallelTransport he θ B c u)
    (hU : ∀ t ∈ Icc (0 : ℝ) 1, u t ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hA : ∀ t ∈ Icc (0 : ℝ) 1,
      star (liftAlongCurve he θ B c t) = -liftAlongCurve he θ B c t) :
    (holonomy he θ B c : Matrix (Fin 2) (Fin 2) ℂ) = u 1 := by
  have key : ∀ w, IsParallelTransport he θ B c w → w 1 = u 1 := by
    intro w hw
    have hd : ∀ a b, ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun s => (star (u s) * w s) a b) 0 (Icc 0 1) t := by
      intro a b t ht
      set A := liftAlongCurve he θ B c t with hAdef
      have h : HasDerivWithinAt (fun s => ∑ r, star (u s r a) * w s r b)
          (∑ r, (star ((-A * u t) r a) * w t r b + star (u t r a) * (-A * w t) r b))
          (Icc 0 1) t := by
        refine HasDerivWithinAt.fun_sum fun r _ => ?_
        exact (hu.2 t ht r a).star.mul (hw.2 t ht r b)
      refine (h.congr_deriv ?_).congr (fun s _ => by simp [Matrix.mul_apply, Matrix.star_apply])
        (by simp [Matrix.mul_apply, Matrix.star_apply])
      have hz : star (-A * u t) * w t + star (u t) * (-A * w t) = 0 := by
        rw [star_mul, star_neg, hA t ht, neg_neg]
        noncomm_ring
      have := congrFun (congrFun hz a) b
      simp [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two] at this ⊢
      linear_combination this
    have h1 : star (u 1) * w 1 = 1 := by
      ext a b
      have h := constant_of_has_deriv_right_zero (a := (0 : ℝ)) (b := 1)
        (f := fun s => (star (u s) * w s) a b)
        (fun t ht => (hd a b t ht).continuousWithinAt)
        (fun t ht => (hd a b t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE_of_mem ht)) 1 (right_mem_Icc.2 zero_le_one)
      simpa [hu.1, hw.1] using h
    calc w 1 = (u 1 * star (u 1)) * w 1 := by
          rw [Matrix.mem_unitaryGroup_iff.1 (hU 1 (right_mem_Icc.2 zero_le_one)), one_mul]
      _ = u 1 := by rw [mul_assoc, h1, mul_one]
  have hex : ∃! v : U2, ∃ w, IsParallelTransport he θ B c w ∧
      w 1 = (v : Matrix (Fin 2) (Fin 2) ℂ) :=
    ⟨⟨u 1, hU 1 (right_mem_Icc.2 zero_le_one)⟩, ⟨u, hu, rfl⟩, fun v ⟨w, hw, hv⟩ =>
      Subtype.ext (hv.symm.trans (key w hw))⟩
  rw [holonomy, dif_pos hex]
  obtain ⟨⟨w, hw, hv⟩, -⟩ := hex.choose_spec
  exact hv.symm.trans (key w hw)

/-- The diagonal unitary matrix `(exp (-i α), exp (-i β))`. -/
def diagU (α β : ℝ) : U2 :=
  ⟨Matrix.diagonal ![Complex.exp (-(α * Complex.I)), Complex.exp (-(β * Complex.I))], by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, ← Complex.exp_conj,
        ← Complex.exp_add]⟩

theorem trace_diagU (α β : ℝ) :
    (diagU α β : Matrix (Fin 2) (Fin 2) ℂ).trace.re = Real.cos α + Real.cos β := by
  simp [diagU, Complex.exp_re]

/-- Where the lifted form is the same diagonal matrix all along a curve the holonomy is its
exponential with the sign changed. -/
theorem holonomy_eq_diagU {θ : Fin 3 → M → ℝ} {B : Fin 3 → M → ℍ[ℝ]} {c : ℝ → M} {α β : ℝ}
    (h : ∀ t, liftAlongCurve he θ B c t =
      Matrix.diagonal ![(α : ℂ) * Complex.I, (β : ℂ) * Complex.I]) :
    holonomy he θ B c = diagU α β := by
  refine Subtype.ext ?_
  rw [holonomy_eq_of_transport he (u := fun t => (diagU (t * α) (t * β) :
    Matrix (Fin 2) (Fin 2) ℂ)) ⟨?_, fun t _ a b => ?_⟩ (fun t _ => (diagU _ _).2) fun t _ => ?_]
  · simp
  · simp [diagU, Matrix.diagonal, ← Matrix.ext_iff, Fin.forall_fin_two]
  · have hd : ∀ r : ℝ, HasDerivWithinAt (fun s : ℝ => Complex.exp (-((↑(s * r) : ℂ) * Complex.I)))
        (-((r : ℂ) * Complex.I) * Complex.exp (-((↑(t * r) : ℂ) * Complex.I))) (Icc 0 1) t := by
      intro r
      have := (((hasDerivAt_id t).mul_const r).ofReal_comp.mul_const Complex.I).neg.cexp
      simp only [id_eq, one_mul] at this
      exact (this.congr_deriv (mul_comm _ _)).hasDerivWithinAt
    fin_cases a <;> fin_cases b
    · simpa [diagU, h, Matrix.diagonal, Matrix.mul_apply, Fin.sum_univ_two] using hd α
    · simpa [diagU, h, Matrix.diagonal, Matrix.mul_apply, Fin.sum_univ_two] using
        hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (0 : ℂ)
    · simpa [diagU, h, Matrix.diagonal, Matrix.mul_apply, Fin.sum_univ_two] using
        hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (0 : ℂ)
    · simpa [diagU, h, Matrix.diagonal, Matrix.mul_apply, Fin.sum_univ_two] using hd β
  · rw [h]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.star_apply, Matrix.diagonal]

end Holonomy

/-- Continuous components are their own continuous representatives. -/
theorem continuousRep_eq {B : Fin 3 → T3 → ℍ[ℝ]} (hB : ∀ i, Continuous (B i)) :
    continuousRep torusFrame B = B := by
  have : (frameVolume (torusFrame (d := 3))).IsOpenPosMeasure :=
    isOpenPosMeasure_frameVolume torusHe
  funext i
  have h : ∃ g, Continuous g ∧ B i =ᵐ[frameVolume (torusFrame (d := 3))] g :=
    ⟨B i, hB i, ae_eq_refl _⟩
  rw [continuousRep, dif_pos h]
  exact (Continuous.ae_eq_iff_eq _ (hB i) h.choose_spec.1).1 h.choose_spec.2 |>.symm

/-- The representative of a constant is the constant. -/
theorem continuousRep_const (q : ℍ[ℝ]) (i : Fin 3) (x : FlatTorus 3) :
    continuousRep (torusFrame (d := 3)) (fun _ _ => q) i x = q := by
  rw [continuousRep_eq fun _ => continuous_const]

theorem mfderiv_torusLoop_circle (m : ℤ) (t : ℝ) (z : ℂ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => torusLoop m s z) t (1 : ℝ) =
      (loopLift m (1, 0) : R3) := by
  have h' := ((contMDiff_proj (d := 3) 1).mdifferentiableAt one_ne_zero
    (x := loopLift m (t, z))).hasMFDerivAt
  rw [mfderiv_proj] at h'
  have hL : HasFDerivAt (fun s : ℝ => loopLift m (s, z))
      ((loopLift m).comp ((ContinuousLinearMap.id ℝ ℝ).prod 0)) t :=
    (loopLift m).hasFDerivAt.comp t ((hasFDerivAt_id t).prodMk (hasFDerivAt_const z t))
  have h := h'.comp t hL.hasMFDerivAt
  show mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (proj ∘ fun s : ℝ => loopLift m (s, z)) t (1 : ℝ) = _
  rw [h.mfderiv]
  rfl

theorem coeff_torusFrame (i : Fin 3) (x : T3) (v : R3) : torusHe.coeff i x v = v i := by
  have hv : v = ∑ j, v j • (EuclideanSpace.single j (1 : ℝ)) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  show torusHe.coeff i x (∑ j, v j • torusFrame j x : TangentSpace (𝓡 3) x) = v i
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, IsLocalFrameOn.coeff_self torusHe (mem_univ x)]
  simp

/-- The velocity of a solid torus of slope `m` is `e₀ + m e₁`. -/
theorem liftAlongCurve_torusLoop (θ : Fin 3 → T3 → ℝ) (B : Fin 3 → T3 → ℍ[ℝ]) (m : ℤ) (t : ℝ)
    (z : ℂ) :
    liftAlongCurve torusHe θ B (fun s => torusLoop m s z) t =
      (Quaternion.toMatrix (B 0 (torusLoop m t z)) +
        ((θ 0 (torusLoop m t z) : ℂ) * Complex.I / 2) • 1) +
      (m : ℝ) • (Quaternion.toMatrix (B 1 (torusLoop m t z)) +
        ((θ 1 (torusLoop m t z) : ℂ) * Complex.I / 2) • 1) := by
  simp only [liftAlongCurve, mfderiv_torusLoop_circle, coeff_torusFrame, Fin.sum_univ_three]
  simp [loopLift_apply]

/-- Along the first coordinate circle the lift of the trivial connection by `a dx₀` is `a i / 2`. -/
theorem liftAlongCurve_circle (a : ℝ) :
    liftAlongCurve (isLocalFrameOn_torusFrame (d := 3)) (fun i _ => ![a, 0, 0] i) 0
        (fun s : ℝ => proj (s • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)))) 0 0 0 =
      (a : ℂ) * Complex.I / 2 := by
  have hc : (fun s : ℝ => proj (s • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)))) =
      fun s => torusLoop 0 s 0 := funext fun s => congrArg proj <| by
    ext i
    fin_cases i <;> simp [loopLift_apply]
  rw [hc, liftAlongCurve_torusLoop]
  simp

/-- The abelian constant connection with components `r i`. -/
def abelian (r : Fin 3 → ℝ) : Fin 3 → T3 → ℍ[ℝ] := constForm fun i => qi (r i)

/-- For constant `θ` and a constant abelian connection every cylinder function is the class
function of the diagonal holonomies. -/
theorem cylinderFunction_abelian {l : ℕ} (hl : 0 < l) (m : Fin l → ℤ) (h : (Fin l → U2) → ℝ)
    (hh : IsSmoothClassFunction h) (μ : DiscDensity) (a r : Fin 3 → ℝ) :
    cylinderFunction torusHe (fun i _ => a i) μ (torusData hl m h hh) (abelian r) =
      h fun j => diagU (r 0 + m j * r 1 + (a 0 + m j * a 1) / 2)
        (-(r 0 + m j * r 1) + (a 0 + m j * a 1) / 2) := by
  have hc : continuousRep torusFrame (abelian r) = abelian r :=
    continuousRep_eq fun i => continuous_const
  have hol : ∀ j z, holonomy torusHe (fun i _ => a i) (abelian r)
      (fun t => torusLoop (m j) t z) =
      diagU (r 0 + m j * r 1 + (a 0 + m j * a 1) / 2)
        (-(r 0 + m j * r 1) + (a 0 + m j * a 1) / 2) := fun j z => by
    refine holonomy_eq_diagU torusHe fun t => ?_
    rw [liftAlongCurve_torusLoop]
    ext p q
    fin_cases p <;> fin_cases q <;>
      simp [abelian, CriticalPointsSanity.constForm, Quaternion.toMatrix_apply, qi_components] <;>
      ring
  show ∫ z : ℂ, h (fun j => holonomy torusHe (fun i _ => a i)
    (continuousRep torusFrame (abelian r)) fun t => torusLoop (m j) t z) * μ.toFun z = _
  simp only [hc, hol, integral_const_mul, μ.integral_eq_one, mul_one]

/-- The trace on one loop: `2 cos r cos (a/2)`, which is `2` at the trivial connection and does
not see the sign of `r`, as the Weyl group asks. -/
theorem cylinderFunction_trace (μ : DiscDensity) (a r : ℝ) :
    cylinderFunction torusHe (fun i _ => ![a, 0, 0] i) μ
      (torusData one_pos (fun _ => 0) _ isSmoothClassFunction_trace) (abelian ![r, 0, 0]) =
      2 * Real.cos r * Real.cos (a / 2) := by
  rw [cylinderFunction_abelian, trace_diagU]
  simp [Real.cos_add, Real.cos_neg, Real.sin_neg]
  ring

/-- The two extreme values of the trace. -/
theorem cylinderFunction_trace_values (μ : DiscDensity) :
    cylinderFunction torusHe (fun i _ => ![0, 0, 0] i) μ
      (torusData one_pos (fun _ => 0) _ isSmoothClassFunction_trace) (abelian ![0, 0, 0]) = 2 ∧
    cylinderFunction torusHe (fun i _ => ![0, 0, 0] i) μ
      (torusData one_pos (fun _ => 0) _ isSmoothClassFunction_trace)
        (abelian ![Real.pi, 0, 0]) = -2 := by
  constructor <;> rw [cylinderFunction_trace] <;> simp

/-- The real part of the trace of the product of two matrices is a smooth class function. -/
theorem isSmoothClassFunction_trace_mul : IsSmoothClassFunction fun x : Fin 2 → U2 =>
    ((x 0 * x 1 : U2) : Matrix (Fin 2) (Fin 2) ℂ).trace.re :=
  InstantonFloer.isSmoothClassFunction_trace_mul

/-- Two solid tori with a common disc over the base point, and the trace of the product of the two
holonomies: the value is the one for the product of the loops. -/
theorem cylinderFunction_trace_mul (μ : DiscDensity) (r : Fin 3 → ℝ) :
    cylinderFunction torusHe (fun _ _ => 0) μ
      (torusData two_pos ![0, 1] _ isSmoothClassFunction_trace_mul) (abelian r) =
        2 * Real.cos (2 * r 0 + r 1) := by
  refine (cylinderFunction_abelian two_pos ![0, 1] _ isSmoothClassFunction_trace_mul μ 0 r).trans ?_
  have h : ∀ α β γ δ, ((diagU α β * diagU γ δ : U2) : Matrix (Fin 2) (Fin 2) ℂ) =
      diagU (α + γ) (β + δ) := fun α β γ δ => by
    simp only [Matrix.UnitaryGroup.mul_val, diagU, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    fin_cases i <;> simp [← Complex.exp_add] <;> ring_nf
  rw [h, trace_diagU]
  have h2 : Real.cos (-r 0 + (-r 1 + -r 0)) = Real.cos (2 * r 0 + r 1) := by
    rw [← Real.cos_neg]
    congr 1
    ring
  have h1 : r 0 + (r 0 + r 1) = 2 * r 0 + r 1 := by ring
  simp [h1, h2, two_mul (Real.cos _)]

/-- The lift carries half of the connection of the determinant: the determinant of the holonomy
is `exp (-i a)`, whatever the connection. -/
theorem cylinderFunction_det (μ : DiscDensity) (a r : ℝ) (h : (Fin 1 → U2) → ℝ)
    (hh : IsSmoothClassFunction h)
    (hdet : ∀ x, h x = (x 0 : Matrix (Fin 2) (Fin 2) ℂ).det.im) :
    cylinderFunction torusHe (fun i _ => ![a, 0, 0] i) μ
      (torusData one_pos (fun _ => 0) h hh) (abelian ![r, 0, 0]) = -Real.sin a := by
  rw [cylinderFunction_abelian, hdet]
  simp [diagU, Matrix.det_diagonal, ← Complex.exp_add, Complex.exp_im]
  rw [← Real.sin_neg]
  congr 1
  ring

/-- The imaginary part of the determinant is a smooth class function. -/
theorem exists_det_classFunction :
    ∃ h : (Fin 1 → U2) → ℝ, IsSmoothClassFunction h ∧
      ∀ x, h x = (x 0 : Matrix (Fin 2) (Fin 2) ℂ).det.im := by
  refine ⟨fun x => (x 0 : Matrix (Fin 2) (Fin 2) ℂ).det.im, ⟨fun g x => ?_,
    fun H => (H 0 0 0 * H 0 1 1 - H 0 0 1 * H 0 1 0).im, ?_, fun x => ?_⟩, fun _ => rfl⟩
  · have hg : (g : Matrix (Fin 2) (Fin 2) ℂ).det * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
      rw [← Matrix.det_mul, ← Matrix.UnitaryGroup.mul_val, mul_inv_cancel]
      simp
    simp only [Matrix.UnitaryGroup.mul_val, Matrix.det_mul]
    rw [mul_right_comm, hg, one_mul]
  · have h : ∀ a b, ContDiff ℝ ∞ fun H : Fin 1 → Fin 2 → Fin 2 → ℂ => H 0 a b := fun a b =>
      (contDiff_apply ℝ ℂ b).comp ((contDiff_apply ℝ (Fin 2 → ℂ) a).comp
        (contDiff_apply ℝ (Fin 2 → Fin 2 → ℂ) 0))
    exact Complex.imCLM.contDiff.comp (((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0)))
  · simp [Matrix.det_fin_two]

/-- The connection of the determinant with component `a sin (2π x₁)` along `e₀`. -/
def wavyDet (a : ℝ) : Fin 3 → T3 → ℝ :=
  ![fun q => a * (torusPhase ![0, 1, 0] q).im, fun _ => 0, fun _ => 0]

/-- The cylinder function averages over the disc: with a connection of the determinant varying
across the solid torus its value is below the one over the centre. -/
theorem cylinderFunction_mollified (μ : DiscDensity) :
    cylinderFunction torusHe (wavyDet Real.pi) μ
      (torusData one_pos (fun _ => 0) _ isSmoothClassFunction_trace) (abelian ![0, 0, 0]) =
      (∫ z : ℂ, 2 * Real.cos (Real.pi * Real.sin (2 * Real.pi * z.re) / 2) * μ.toFun z) ∧
    cylinderFunction torusHe (wavyDet Real.pi) μ
      (torusData one_pos (fun _ => 0) _ isSmoothClassFunction_trace) (abelian ![0, 0, 0]) < 2 := by
  have hphase : ∀ t z, (torusPhase ![0, 1, 0] (torusLoop 0 t z)).im =
      Real.sin (2 * Real.pi * z.re) := fun t z => by
    simp [torusLoop, torusPhase_proj, loopLift_apply, Complex.exp_im, Fin.sum_univ_three]
  have hol : ∀ z, holonomy torusHe (wavyDet Real.pi) (abelian ![0, 0, 0])
      (fun t => torusLoop 0 t z) =
      diagU (Real.pi * Real.sin (2 * Real.pi * z.re) / 2)
        (Real.pi * Real.sin (2 * Real.pi * z.re) / 2) := fun z => by
    refine holonomy_eq_diagU torusHe fun t => ?_
    rw [liftAlongCurve_torusLoop]
    ext p q
    fin_cases p <;> fin_cases q <;>
      simp [abelian, CriticalPointsSanity.constForm, Quaternion.toMatrix_apply, qi_components,
        wavyDet, hphase] <;> ring
  have heq : cylinderFunction torusHe (wavyDet Real.pi) μ
      (torusData one_pos (fun _ => 0) _ isSmoothClassFunction_trace) (abelian ![0, 0, 0]) =
      ∫ z : ℂ, 2 * Real.cos (Real.pi * Real.sin (2 * Real.pi * z.re) / 2) * μ.toFun z := by
    show ∫ z : ℂ, (holonomy torusHe (wavyDet Real.pi)
      (continuousRep torusFrame (abelian ![0, 0, 0]))
      (fun t => torusLoop 0 t z) : Matrix (Fin 2) (Fin 2) ℂ).trace.re * μ.toFun z = _
    rw [continuousRep_eq (B := abelian ![0, 0, 0]) fun i => continuous_const]
    simp only [hol, trace_diagU, two_mul]
  refine ⟨heq, ?_⟩
  rw [heq]
  set g := fun z : ℂ => Real.cos (Real.pi * Real.sin (2 * Real.pi * z.re) / 2)
  have hg : Continuous g := by fun_prop
  have hμ : Continuous μ.toFun := μ.contDiff.continuous
  have hs : HasCompactSupport μ.toFun := HasCompactSupport.intro (isCompact_closedBall 0 1)
    fun z hz => discDensity_apply_of_one_le μ (by
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hz
      exact hz.le)
  have hi : ∀ f : ℂ → ℝ, Continuous f → Integrable fun z => f z * μ.toFun z := fun f hf =>
    (hf.mul hμ).integrable_of_hasCompactSupport hs.mul_left
  have hpos : 0 < ∫ z : ℂ, (2 - 2 * g z) * μ.toFun z := by
    obtain ⟨z₀, hz₀⟩ : ∃ z, μ.toFun z ≠ 0 := by
      by_contra hall
      push Not at hall
      simpa [hall] using μ.integral_eq_one
    -- near any point of the support there is one off the lines `2 re z ∈ ℤ`
    obtain ⟨z₁, hz₁, hsin⟩ : ∃ z, μ.toFun z ≠ 0 ∧ Real.sin (2 * Real.pi * z.re) ≠ 0 := by
      by_contra hall
      push Not at hall
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hμ.continuousAt.eventually_ne hz₀)
      set δ := min (ε / 2) (1 / 8)
      have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
      have h0 := hall z₀ hz₀
      have h1 := hall (z₀ + δ) (hball (by
        simp [abs_of_pos hδ]
        linarith [min_le_left (ε / 2) (1 / 8)]))
      rw [Complex.add_re, Complex.ofReal_re, mul_add, Real.sin_add, h0, zero_mul, zero_add] at h1
      have hc : Real.cos (2 * Real.pi * z₀.re) ≠ 0 := fun hc => by
        simpa [h0, hc] using Real.sin_sq_add_cos_sq (2 * Real.pi * z₀.re)
      refine (Real.sin_pos_of_pos_of_lt_pi (mul_pos (by positivity) hδ) ?_).ne'
        ((mul_eq_zero.1 h1).resolve_left hc)
      nlinarith [Real.pi_pos, min_le_right (ε / 2) (1 / 8)]
    refine ((continuous_const.sub (continuous_const.mul hg)).mul hμ
      ).integral_pos_of_hasCompactSupport_nonneg_nonzero hs.mul_left
      (fun z => ?_) (x := z₁) ?_
    · exact mul_nonneg (sub_nonneg.2 (mul_le_of_le_one_right zero_le_two
        (Real.cos_le_one _))) (μ.nonneg z)
    refine mul_ne_zero (fun h => hsin ?_) hz₁
    have h2 : g z₁ = 1 := by
      have : (2 : ℝ) - 2 * g z₁ = 0 := h
      linarith
    have hb := Real.abs_sin_le_one (2 * Real.pi * z₁.re)
    have h3 : |Real.pi * Real.sin (2 * Real.pi * z₁.re) / 2| < 2 * Real.pi := by
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two]
      nlinarith [Real.pi_pos]
    have h4 := (Real.cos_eq_one_iff_of_lt_of_lt (abs_lt.1 h3).1 (abs_lt.1 h3).2).1 h2
    simpa [Real.pi_ne_zero] using h4
  have hsplit : ∫ z : ℂ, (2 - 2 * g z) * μ.toFun z = 2 - ∫ z : ℂ, 2 * g z * μ.toFun z := by
    simp only [sub_mul]
    rw [integral_sub (hi (fun _ => 2) continuous_const)
      (hi (fun z => 2 * g z) (continuous_const.mul hg)), integral_const_mul,
      μ.integral_eq_one, mul_one]
  linarith

/-- The connection `-π (i + cos (2π x₀) j + sin (2π x₀) k) dx₀`, a twisted pure gauge. -/
def twisted : Fin 3 → T3 → ℍ[ℝ] :=
  ![fun q => -(qi Real.pi + (torusPhase freq q).re • qj Real.pi +
    (torusPhase freq q).im • qk Real.pi), fun _ => 0, fun _ => 0]

/-- The transport `exp (π t i) exp (π t j)` of the twisted connection. -/
def twistedTransport (t : ℝ) : ℍ[ℝ] :=
  ⟨Real.cos (Real.pi * t) ^ 2, Real.sin (Real.pi * t) * Real.cos (Real.pi * t),
    Real.cos (Real.pi * t) * Real.sin (Real.pi * t), Real.sin (Real.pi * t) ^ 2⟩

/-- The velocity `u' u⁻¹` of `twistedTransport`. -/
def twistedVelocity (t : ℝ) : ℍ[ℝ] :=
  ⟨0, Real.pi, Real.pi * Real.cos (2 * Real.pi * t), Real.pi * Real.sin (2 * Real.pi * t)⟩

theorem twistedVelocity_components (t : ℝ) :
    (twistedVelocity t).re = 0 ∧ (twistedVelocity t).imI = Real.pi ∧
      (twistedVelocity t).imJ = Real.pi * Real.cos (2 * Real.pi * t) ∧
      (twistedVelocity t).imK = Real.pi * Real.sin (2 * Real.pi * t) := ⟨rfl, rfl, rfl, rfl⟩

theorem twistedTransport_components (t : ℝ) :
    (twistedTransport t).re = Real.cos (Real.pi * t) ^ 2 ∧
      (twistedTransport t).imI = Real.sin (Real.pi * t) * Real.cos (Real.pi * t) ∧
      (twistedTransport t).imJ = Real.cos (Real.pi * t) * Real.sin (Real.pi * t) ∧
      (twistedTransport t).imK = Real.sin (Real.pi * t) ^ 2 := ⟨rfl, rfl, rfl, rfl⟩

/-- Gauge invariance on an example: the twisted pure gauge has the value of the trivial
connection for every class function, though the connection does not commute with itself at
different times. -/
theorem cylinderFunction_twisted {l : ℕ} (hl : 0 < l) (h : (Fin l → U2) → ℝ)
    (hh : IsSmoothClassFunction h) (μ : DiscDensity) :
    cylinderFunction torusHe (fun _ _ => 0) μ (torusData hl (fun _ => 0) h hh) twisted =
      h fun _ => 1 := by
  have hcont : ∀ i, Continuous (twisted i) := fun i => by
    fin_cases i
    · exact ((continuous_const.add ((Complex.continuous_re.comp (continuous_torusPhase freq)).smul
        continuous_const)).add ((Complex.continuous_im.comp (continuous_torusPhase freq)).smul
        continuous_const)).neg
    · exact continuous_const
    · exact continuous_const
  have hphase : ∀ t z, torusPhase freq (torusLoop 0 t z) =
      Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) := fun t z => by
    simp [torusLoop, torusPhase_proj, loopLift_apply, freq, Fin.sum_univ_three]
    ring_nf
  have hq : ∀ t z, liftAlongCurve torusHe (fun _ _ => 0) twisted (fun s => torusLoop 0 s z) t =
      Quaternion.toMatrix (-twistedVelocity t) := fun t z => by
    rw [liftAlongCurve_torusLoop]
    simp only [Complex.ofReal_zero, zero_mul, zero_div, zero_smul, add_zero, Int.cast_zero]
    congr 1
    simp only [twisted, hphase, Matrix.cons_val_zero, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    ext <;> simp [twistedVelocity_components, qi_components, qj_components, qk_components] <;>
      ring_nf
  have hol : ∀ z, holonomy torusHe (fun _ _ => 0) twisted (fun s => torusLoop 0 s z) = 1 :=
    fun z => by
    refine Subtype.ext ?_
    have hn : ∀ t, ‖twistedTransport t‖ = 1 := fun t => by
      rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, sq,
        ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
      simp only [twistedTransport]
      nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t)]
    rw [holonomy_eq_of_transport torusHe
      (u := fun t => Quaternion.toMatrix (twistedTransport t)) ⟨?_, fun t _ a b => ?_⟩
      (fun t _ => (Matrix.mem_specialUnitaryGroup_iff.1
        (Quaternion.toMatrix_mem_specialUnitaryGroup (hn t))).1)
      fun t _ => ?_]
    · have : twistedTransport 1 = 1 := by ext <;> simp [twistedTransport]
      simp [this]
    · have : twistedTransport 0 = 1 := by ext <;> simp [twistedTransport]
      simp [this]
    · have hu : HasDerivAt twistedTransport
          (twistedVelocity t * twistedTransport t) t := by
        have hs : HasDerivAt (fun s : ℝ => Real.sin (Real.pi * s))
            (Real.cos (Real.pi * t) * Real.pi) t := by
          simpa using ((hasDerivAt_id t).const_mul Real.pi).sin
        have hc : HasDerivAt (fun s : ℝ => Real.cos (Real.pi * s))
            (-Real.sin (Real.pi * t) * Real.pi) t := by
          simpa using ((hasDerivAt_id t).const_mul Real.pi).cos
        have hfun : twistedTransport = fun s => (Real.cos (Real.pi * s) ^ 2) • (1 : ℍ[ℝ]) +
            (Real.sin (Real.pi * s) * Real.cos (Real.pi * s)) • qi 1 +
            (Real.cos (Real.pi * s) * Real.sin (Real.pi * s)) • qj 1 +
            (Real.sin (Real.pi * s) ^ 2) • qk 1 := by
          funext s
          ext <;> simp [twistedTransport_components, qi_components, qj_components, qk_components]
        rw [hfun]
        refine (((((hc.pow 2).smul_const _).add ((hs.mul hc).smul_const _)).add
          ((hc.mul hs).smul_const _)).add ((hs.pow 2).smul_const _)).congr_deriv ?_
        rw [← hfun]
        have hS := Real.sin_sq_add_cos_sq (Real.pi * t)
        have h2 : 2 * Real.pi * t = 2 * (Real.pi * t) := mul_assoc _ _ _
        ext <;> simp [twistedVelocity_components, twistedTransport_components, qi_components,
          qj_components, qk_components, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
          Quaternion.imK_mul, h2, Real.sin_two_mul, Real.cos_two_mul']
        · linear_combination (Real.pi * Real.sin (Real.pi * t) * Real.cos (Real.pi * t)) * hS
        · linear_combination (Real.pi * Real.sin (Real.pi * t) ^ 2) * hS
        · linear_combination (-(Real.pi * Real.cos (Real.pi * t) ^ 2)) * hS
        · linear_combination
            (-(Real.pi * Real.sin (Real.pi * t) * Real.cos (Real.pi * t))) * hS
      rw [hq, ← map_neg, neg_neg, ← map_mul]
      let L : ℍ[ℝ] →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
        ((LinearMap.proj b).comp ((LinearMap.proj a).comp Quaternion.toMatrix.toLinearMap))
      exact (L.hasFDerivAt.comp_hasDerivAt t hu).hasDerivWithinAt
    · rw [hq, ← Quaternion.toMatrix_star, ← map_neg]
      congr 1
      ext <;> simp [twistedVelocity_components]
  show ∫ z : ℂ, h (fun _ => holonomy torusHe (fun _ _ => 0) (continuousRep torusFrame twisted)
    fun s => torusLoop 0 s z) * μ.toFun z = _
  rw [continuousRep_eq hcont]
  simp only [hol, integral_const_mul, μ.integral_eq_one, mul_one]

/-! ### The Sobolev energy -/

section Energy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)

omit [T2Space M] [SigmaCompactSpace M] in
theorem isWeakCovariantDeriv_congr {A : Fin 3 → M → ℍ[ℝ]} {j : ℕ}
    {T T' : (Fin j → Fin 3) → M → ℍ[ℝ]} {S S' : (Fin (j + 1) → Fin 3) → M → ℍ[ℝ]}
    (h : IsWeakCovariantDeriv he A T S) (hT : ∀ J, T J =ᵐ[frameVolume e] T' J)
    (hS : ∀ K, S K =ᵐ[frameVolume e] S' K) : IsWeakCovariantDeriv he A T' S' := fun a J =>
  (h a J).congr (hT J) <| by
    filter_upwards [ae_all_iff.2 hS, ae_all_iff.2 hT] with x hx hy
    simp only [hx, hy]

/-- Weak covariant derivatives are unique almost everywhere. -/
theorem isWeakCovariantDeriv_ae_eq {A : Fin 3 → M → ℍ[ℝ]} {j : ℕ}
    {T : (Fin j → Fin 3) → M → ℍ[ℝ]} {S S' : (Fin (j + 1) → Fin 3) → M → ℍ[ℝ]}
    (h : IsWeakCovariantDeriv he A T S) (h' : IsWeakCovariantDeriv he A T S')
    (K : Fin (j + 1) → Fin 3) : S K =ᵐ[frameVolume e] S' K := by
  filter_upwards [(h (K 0) (Fin.tail K)).ae_eq (h' (K 0) (Fin.tail K))] with x hx
  simpa using hx

/-- The energy only depends on the field up to null sets. -/
theorem sobolevEnergy_congr (A : Fin 3 → M → ℍ[ℝ]) :
    ∀ (k : ℕ) {j : ℕ} {T T' : (Fin j → Fin 3) → M → ℍ[ℝ]},
      (∀ J, T J =ᵐ[frameVolume e] T' J) →
        sobolevEnergy he A k T = sobolevEnergy he A k T'
  | 0, _, _, _, h => by simp only [sobolevEnergy, eLpNorm_congr_ae (h _)]
  | k + 1, _, T, T', h => by
    simp only [sobolevEnergy, eLpNorm_congr_ae (h _)]
    congr 1
    by_cases hS : ∃ S, IsWeakCovariantDeriv he A T S
    · have hS' : ∃ S, IsWeakCovariantDeriv he A T' S :=
        hS.imp fun S hs => isWeakCovariantDeriv_congr he hs h fun _ => ae_eq_refl _
      rw [dif_pos hS, dif_pos hS']
      exact sobolevEnergy_congr A k <| isWeakCovariantDeriv_ae_eq he
        (isWeakCovariantDeriv_congr he hS.choose_spec h fun _ => ae_eq_refl _) hS'.choose_spec
    · have hS' : ¬ ∃ S, IsWeakCovariantDeriv he A T' S := fun hS' => hS (hS'.imp fun S hs =>
        isWeakCovariantDeriv_congr he hs (fun J => (h J).symm) fun _ => ae_eq_refl _)
      rw [dif_neg hS, dif_neg hS']

/-- The energy is computed by any weak derivative. -/
theorem sobolevEnergy_succ {A : Fin 3 → M → ℍ[ℝ]} (k : ℕ) {j : ℕ}
    {T : (Fin j → Fin 3) → M → ℍ[ℝ]} {S : (Fin (j + 1) → Fin 3) → M → ℍ[ℝ]}
    (h : IsWeakCovariantDeriv he A T S) :
    sobolevEnergy he A (k + 1) T =
      (∑ J, eLpNorm (T J) 2 (frameVolume e) ^ 2) + sobolevEnergy he A k S := by
  simp only [sobolevEnergy]
  rw [dif_pos ⟨S, h⟩]
  congr 1
  exact sobolevEnergy_congr he A k (isWeakCovariantDeriv_ae_eq he (Exists.choose_spec _) h)

/-- The zero field has no energy. -/
theorem sobolevEnergy_zero (A : Fin 3 → M → ℍ[ℝ]) : ∀ (k j : ℕ),
    sobolevEnergy he A k (fun _ : Fin j → Fin 3 => (0 : M → ℍ[ℝ])) = 0
  | 0, _ => by simp [sobolevEnergy]
  | k + 1, j => by
    rw [sobolevEnergy_succ he k (S := fun _ => 0) fun a J w hw hc => by simp [Ring.lie_def],
      sobolevEnergy_zero A k (j + 1)]
    simp

end Energy

/-- Without derivatives the energy is the square of the `L²` norm, here of a constant field on
the torus of volume one. -/
theorem sobolevEnergy_const_zero (B₀ : Fin 3 → T3 → ℍ[ℝ]) (q : ℍ[ℝ]) :
    sobolevEnergy torusHe B₀ 0 (fun (_ : Fin 0 → Fin 3) (_ : T3) => q) = ‖q‖ₑ ^ 2 := by
  have := isProbabilityMeasure_frameVolume_torusFrame (d := 3)
  simp [sobolevEnergy, eLpNorm_const q two_ne_zero (IsProbabilityMeasure.ne_zero _)]

/-! ### The Banach space of perturbations -/

/-- A constant function is a smooth class function. -/
theorem isSmoothClassFunction_const (l : ℕ) (c : ℝ) :
    IsSmoothClassFunction fun _ : Fin l → U2 => c :=
  ⟨fun _ _ => rfl, fun _ => c, contDiff_const, fun _ => rfl⟩

/-- A cylinder function of a constant class function is that constant. -/
theorem cylinderFunction_constant (θ : Fin 3 → T3 → ℝ) (μ : DiscDensity) (c : ℝ)
    (B : Fin 3 → T3 → ℍ[ℝ]) :
    cylinderFunction torusHe θ μ
      (torusData (l := 1) one_pos (fun _ => 0) _ (isSmoothClassFunction_const 1 c)) B = c := by
  show ∫ z : ℂ, c * μ.toFun z = c
  rw [integral_const_mul, μ.integral_eq_one, mul_one]

/-- Perturbation data on the torus from constant class functions bounded by a multiple of the
weights. -/
def constData (k : ℕ) (c w : ℕ → ℝ) (hw : ∀ i, 0 < w i) (K : ℝ) (hK : ∀ i, |c i| ≤ K * w i) :
    HolonomyPerturbationData torusHe (constForm 0) k where
  det _ _ := 0
  contMDiff_det _ := contMDiff_const
  density := bumpDensity
  cylinder i := torusData (l := 1) one_pos (fun _ => 0) _ (isSmoothClassFunction_const 1 (c i))
  weight := w
  weight_pos := hw
  gradient _ _ _ _ := 0
  gradient_re _ _ _ _ := rfl
  gauge_invariant i B _ B' _ _ := by rw [cylinderFunction_constant, cylinderFunction_constant]
  isFormalL2Gradient i B _ b _ := by
    simpa [cylinderFunction_constant, formPairing] using hasDerivAt_const (0 : ℝ) (c i)
  smooth i B _ b _ := by
    simp only [cylinderFunction_constant]
    exact ⟨contDiff_const, fun _ _ => contDiff_const⟩
  derivative_bound n := ⟨K, fun i B _ b _ _ => by
    have h0 : 0 ≤ K * w i := (abs_nonneg _).trans (hK i)
    simp only [cylinderFunction_constant, iteratedDeriv_const]
    split_ifs <;> simp [hK i, h0]⟩
  gradient_mem i B _ := memCovariantL2Sobolev_zero torusHe _ k
  gradient_bound R := ⟨0, fun i B _ _ => by
    exact (sobolevEnergy_zero torusHe (constForm 0) k 1).le.trans bot_le⟩

/-- The data whose `i`-th function is the constant `1 / 2 ^ i`, with the weight `1 / 2 ^ i`. -/
def geometricData (k : ℕ) : HolonomyPerturbationData torusHe (constForm 0) k :=
  constData k (fun i => (1 / 2) ^ i) (fun i => (1 / 2) ^ i) (fun i => by positivity) 1 fun i => by
    rw [one_mul, abs_of_pos (by positivity)]

/-- Cylinder functions equal to one allow no weights tending to zero: the bounds are uniform in
the index. -/
theorem weight_not_decaying {k : ℕ} (d : HolonomyPerturbationData torusHe (constForm 0) k)
    (h1 : ∀ i B, cylinderFunction torusHe d.det d.density (d.cylinder i) B = 1) :
    ¬ Filter.Tendsto d.weight Filter.atTop (nhds 0) := by
  intro ht
  obtain ⟨K, hK⟩ := d.derivative_bound 0
  have hle : ∀ i, 1 ≤ K * d.weight i := fun i => by
    simpa [h1] using (hK i (constForm 0) (constForm_zero_mem k).1 0
      (fun _ => ⟨contMDiff_const, HasCompactSupport.zero, fun _ => rfl⟩) fun _ _ => by simp).1
  have h2 := ht.const_mul K
  rw [mul_zero] at h2
  exact absurd (le_of_tendsto_of_tendsto' tendsto_const_nhds h2 hle) (by norm_num)

/-- A cylinder datum of the constant one on every loop has no such weights either. -/
theorem weight_not_decaying_constant {k : ℕ}
    (d : HolonomyPerturbationData torusHe (constForm 0) k)
    (h1 : ∀ i, d.cylinder i =
      torusData (l := 1) one_pos (fun _ => 0) _ (isSmoothClassFunction_const 1 1)) :
    d.weight ≠ fun i : ℕ => 1 / ((i : ℝ) + 1) := fun h =>
  weight_not_decaying d (fun i B => by rw [h1]; exact cylinderFunction_constant _ _ _ _)
    (h ▸ tendsto_one_div_add_atTop_nhds_zero_nat)

section Space

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {B₀ : Fin 3 → M → ℍ[ℝ]} {k : ℕ} (d : HolonomyPerturbationData he B₀ k)

/-- The perturbation with the one coefficient `t` in place `i`. -/
def single (i : ℕ) (t : ℝ) : d.PerturbationSpace :=
  (⟨Pi.single i t, memℓp_gen (summable_of_ne_finset_zero (s := {i}) fun j hj => by
    simp [HolonomyPerturbationData.weighting, Finset.notMem_singleton.1 hj])⟩ :
      d.perturbationSubmodule)

theorem single_apply (i j : ℕ) (t : ℝ) : single d i t j = if j = i then t else 0 :=
  Pi.single_apply i t j

/-- The coordinates of the map to `ℓ¹` are `C_i π_i`. -/
theorem toLp_apply (π : d.PerturbationSpace) (i : ℕ) : d.toLp π i = d.weight i * π i := rfl

/-- The norm of a perturbation is `∑ C_i |π_i|`. -/
theorem norm_eq_tsum (π : d.PerturbationSpace) : ‖π‖ = ∑' i, d.weight i * |π i| := by
  show ‖d.toLp π‖ = _
  rw [lp.norm_eq_tsum_rpow (by simp)]
  simp [toLp_apply, abs_of_pos (d.weight_pos _)]

/-- The norm of a single coefficient. -/
theorem norm_single (i : ℕ) (t : ℝ) : ‖single d i t‖ = d.weight i * |t| := by
  rw [norm_eq_tsum, tsum_eq_single i fun j hj => by simp [single_apply, hj]]
  simp [single_apply]

/-- Every summable weighted sequence is a perturbation. -/
theorem surjective_toLp : Function.Surjective d.toLp := by
  intro f
  have hv : d.weighting (fun i => f i / d.weight i) = f := funext fun i => by
    show d.weight i * (f i / d.weight i) = f i
    field_simp [(d.weight_pos i).ne']
  have hm : (fun i => f i / d.weight i) ∈ d.perturbationSubmodule := by
    show Memℓp _ 1
    rw [hv]
    exact lp.memℓp f
  exact ⟨(⟨_, hm⟩ : d.perturbationSubmodule), lp.ext hv⟩

/-- The space is a Banach space, isometric to `ℓ¹`. -/
theorem completeSpace_perturbationSpace : CompleteSpace d.PerturbationSpace := by
  let f : d.PerturbationSpace ≃ₗᵢ[ℝ] lp (fun _ : ℕ => ℝ) 1 :=
    { LinearEquiv.ofBijective d.toLp ⟨fun π ρ h => by
          refine DFunLike.ext π ρ fun i => ?_
          have := congrFun (congrArg (fun g : lp (fun _ : ℕ => ℝ) 1 => (g : ℕ → ℝ)) h) i
          simpa [toLp_apply, (d.weight_pos i).ne'] using this, surjective_toLp d⟩ with
      norm_map' := fun _ => rfl }
  exact f.toIsometryEquiv.completeSpace

/-- The perturbation of a single coefficient is a multiple of one cylinder function, and so is
its gradient. -/
theorem holonomyPerturbation_single (i : ℕ) (t : ℝ) (B : Fin 3 → M → ℍ[ℝ]) :
    d.holonomyPerturbation (single d i t) B =
      t * cylinderFunction he d.det d.density (d.cylinder i) B ∧
    d.formalGradient (single d i t) B = t • d.gradient i B := by
  refine ⟨?_, funext fun j => funext fun x => ?_⟩
  · rw [HolonomyPerturbationData.holonomyPerturbation, combination,
      tsum_eq_single i fun j hj => by simp [single_apply, hj]]
    simp [single_apply]
  · rw [HolonomyPerturbationData.formalGradient, combination,
      tsum_eq_single i fun j hj => by simp [single_apply, hj]]
    simp [single_apply]

/-- On the space of connections a perturbation is bounded by a multiple of its norm. -/
theorem exists_holonomyPerturbation_le :
    ∃ K, ∀ π, ∀ B ∈ singularConnections he B₀ k, |d.holonomyPerturbation π B| ≤ K * ‖π‖ := by
  obtain ⟨K, hK⟩ := d.derivative_bound 0
  refine ⟨K, fun π B hB => ?_⟩
  have hle : ∀ i, |π i * cylinderFunction he d.det d.density (d.cylinder i) B| ≤
      K * (d.weight i * |π i|) := fun i => by
    have h := (hK i B hB 0 (fun _ => ⟨contMDiff_const, HasCompactSupport.zero, fun _ => rfl⟩)
      fun _ _ => by simp).1
    simp only [iteratedDeriv_zero, smul_zero, add_zero] at h
    rw [abs_mul]
    nlinarith [abs_nonneg (π i)]
  have hs : Summable fun i => d.weight i * |π i| := by
    have h := (lp.memℓp (d.toLp π)).summable (by simp)
    simpa [toLp_apply, abs_mul, abs_of_pos (d.weight_pos _)] using h
  have hs' : Summable fun i =>
      ‖π i * cylinderFunction he d.det d.density (d.cylinder i) B‖ :=
    (hs.mul_left K).of_nonneg_of_le (fun _ => norm_nonneg _)
      fun i => (Real.norm_eq_abs _).trans_le (hle i)
  have h1 : d.holonomyPerturbation π B =
      ∑' i, π i * cylinderFunction he d.det d.density (d.cylinder i) B := rfl
  rw [norm_eq_tsum, ← tsum_mul_left, h1, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hs').trans
    (hs'.tsum_le_tsum (fun i => (Real.norm_eq_abs _).trans_le (hle i)) (hs.mul_left K))

/-- The connection of the determinant is continuous, so the lifts have holonomies. -/
theorem continuous_det (j : Fin 3) : Continuous (d.det j) :=
  (d.contMDiff_det j).continuous

end Space

/-- In three-space, which is not compact, the perturbations are bounded on `C_k` too. -/
theorem exists_holonomyPerturbation_le_space
    (e : Fin 3 → (x : EuclideanSpace ℝ (Fin 3)) → TangentSpace (𝓡 3) x)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (B₀ : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℍ[ℝ]) (k : ℕ)
    (d : HolonomyPerturbationData he B₀ k) :
    ∃ K, ∀ π, ∀ B ∈ singularConnections he B₀ k, |d.holonomyPerturbation π B| ≤ K * ‖π‖ :=
  exists_holonomyPerturbation_le d

/-- There the connection of the determinant is continuous. -/
theorem continuous_det_space
    (e : Fin 3 → (x : EuclideanSpace ℝ (Fin 3)) → TangentSpace (𝓡 3) x)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (B₀ : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℍ[ℝ]) (k : ℕ)
    (d : HolonomyPerturbationData he B₀ k) (j : Fin 3) : Continuous (d.det j) :=
  continuous_det d j

/-- Values: the perturbation `3` in place `2` of the geometric data has norm `3/4`, and its
function is `3/4`. -/
theorem geometricData_values (k : ℕ) (B : Fin 3 → T3 → ℍ[ℝ]) :
    ‖single (geometricData k) 2 3‖ = 3 / 4 ∧
      (geometricData k).holonomyPerturbation (single (geometricData k) 2 3) B = 3 / 4 := by
  refine ⟨?_, ?_⟩
  · rw [norm_single]
    norm_num [geometricData, constData]
  · rw [(holonomyPerturbation_single _ _ _ _).1]
    show 3 * cylinderFunction torusHe (fun _ _ => 0) bumpDensity
      (torusData (l := 1) one_pos (fun _ => 0) _ (isSmoothClassFunction_const 1 _)) B = _
    rw [cylinderFunction_constant]
    norm_num

/-- **Functions of two holonomies.**  There are data with the weights `C_i = 2` and the class
function `re tr (x₀ x₁)` of the holonomies around two loops, and on the constant abelian connections
the perturbation `π` is `(∑ π_i) 2 cos (2 r₀ + r₁)`. -/
theorem exists_holonomyPerturbation_trace_mul {k : ℕ} (hk : 3 ≤ k) :
    ∃ d : HolonomyPerturbationData torusHe (constForm 0) k, (∀ i, d.weight i = 2 ∧
      ∃ h : 2 = (d.cylinder i).len, ∀ x, (d.cylinder i).classFunction x =
        ((x (Fin.cast h 0) * x (Fin.cast h 1) : U2) : Matrix (Fin 2) (Fin 2) ℂ).trace.re) ∧
      ∀ (π : d.PerturbationSpace) (r : Fin 3 → ℝ), ‖π‖ = 2 * ∑' i, |π i| ∧
        d.holonomyPerturbation π (abelian r) = (∑' i, π i) * (2 * Real.cos (2 * r 0 + r 1)) := by
  obtain ⟨d, hd⟩ : ∃ d : HolonomyPerturbationData torusHe (constForm 0) k, ∀ i, d.weight i = 2 ∧
      (∃ h : 2 = (d.cylinder i).len, ∀ x, (d.cylinder i).classFunction x =
        ((x (Fin.cast h 0) * x (Fin.cast h 1) : U2) : Matrix (Fin 2) (Fin 2) ℂ).trace.re) ∧
        ∀ r : Fin 3 → ℝ, cylinderFunction torusHe d.det d.density (d.cylinder i)
          (fun a _ => r a • SingularInstanton.imUnit 0) = 2 * Real.cos (2 * r 0 + r 1) :=
    exists_pairFamily hk
  refine ⟨d, fun i => ⟨(hd i).1, (hd i).2.1⟩, fun π r => ⟨?_, ?_⟩⟩
  · simp only [norm_eq_tsum, (hd _).1, tsum_mul_left]
  · have hr : abelian r = fun a _ => r a • SingularInstanton.imUnit 0 := funext fun a =>
      funext fun _ => QuaternionAlgebra.ext (mul_zero _).symm (mul_one _).symm (mul_zero _).symm
        (mul_zero _).symm
    rw [← tsum_mul_right, hr]
    exact tsum_congr fun i => congrArg (π i * ·) ((hd i).2.2 r)

/-- The constant sequence one is no perturbation for weights which are not summable. -/
theorem one_notMem (k : ℕ) : (fun _ => (1 : ℝ)) ∉
    (constData k (fun _ => 1) (fun _ => 1) (fun _ => one_pos) 1
      fun _ => by simp).perturbationSubmodule := by
  intro h
  have := (show Memℓp _ 1 from h).summable (by simp)
  simp [HolonomyPerturbationData.weighting, constData, summable_const_iff] at this

/-- The combination weights each term by its coefficient. -/
theorem combination_values :
    combination (fun i : ℕ => if i = 1 then 2 else 0) (fun i : ℕ => (i : ℝ) + 1) = 4 ∧
      combination (fun i : ℕ => if i = 0 then 2 else 0) (fun i : ℕ => (i : ℝ) + 1) = 2 := by
  constructor
  · rw [combination, tsum_eq_single 1 fun j hj => by simp [hj]]
    norm_num
  · rw [combination, tsum_eq_single 0 fun j hj => by simp [hj]]
    norm_num

/-- A linear function `B ↦ ⟨v, B⟩` has at zero the formal gradient `v`. -/
theorem isFormalL2Gradient_linear (v : Fin 3 → T3 → ℍ[ℝ]) :
    IsFormalL2Gradient torusFrame (formPairing torusFrame v) 0 v := by
  intro b _
  have h : (fun s : ℝ => formPairing torusFrame v (0 + s • b)) =
      fun s => s * formPairing torusFrame v b := funext fun s => by
    simp only [formPairing, zero_add, Pi.smul_apply, map_smul, smul_eq_mul, ← Finset.mul_sum,
      ← mul_neg, integral_const_mul]
  rw [h]
  simpa using (hasDerivAt_id (0 : ℝ)).mul_const (formPairing torusFrame v b)

/-- The opposite of that gradient is no gradient. -/
theorem not_isFormalL2Gradient_neg :
    ¬ IsFormalL2Gradient torusFrame (formPairing torusFrame (constForm ![qi 1, 0, 0])) 0
      (constForm ![qi (-1), 0, 0]) := by
  intro h
  have hb : IsTestVariation (𝓡 3) (constForm ![qi 1, 0, 0]) := fun i =>
    ⟨contMDiff_const, HasCompactSupport.of_compactSpace _, fun _ => by fin_cases i <;> rfl⟩
  have := (h _ hb).unique (isFormalL2Gradient_linear _ _ hb)
  simp [formPairing, CriticalPointsSanity.constForm, SingularInstanton.killingForm_quaternion,
    Fin.sum_univ_three, qi_components, frameVolume_torusFrame_eq_haar] at this
  norm_num at this

/-! ### The perturbed functional and its critical set -/

/-- The value at `(i, j, k)` for the geometric data. -/
theorem perturbedChernSimons_ijk (k : ℕ) :
    perturbedChernSimons (geometricData k) (single (geometricData k) 2 3)
      (constForm ![qi 1, qj 1, qk 1]) = 16 + 3 / 4 := by
  rw [perturbedChernSimons, (geometricData_values k _).2, chernSimons_ijk]

/-- Without perturbation it is the Chern-Simons functional. -/
theorem perturbedChernSimons_zero {k : ℕ}
    (d : HolonomyPerturbationData torusHe (constForm 0) k) (B : Fin 3 → T3 → ℍ[ℝ]) :
    perturbedChernSimons d 0 B = chernSimonsIntegral torusHe (constForm 0) B := by
  have h : ∀ i, (0 : d.PerturbationSpace) i = 0 := fun _ => rfl
  simp [perturbedChernSimons, HolonomyPerturbationData.holonomyPerturbation, combination, h]

/-- At a constant connection the derivative of the perturbed functional along a constant
direction is the pairing with `∗F + V_π`, whose vanishing is the equation of a critical point. -/
theorem hasDerivAt_perturbedChernSimons {k : ℕ}
    (d : HolonomyPerturbationData torusHe (constForm 0) k) (i : ℕ) (t : ℝ) (b c : Fin 3 → ℍ[ℝ])
    (hb : ∀ j, (b j).re = 0) (hc : ∀ j, (c j).re = 0) :
    HasDerivAt (fun s : ℝ => perturbedChernSimons d (single d i t) (constForm b + s • constForm c))
      (formPairing torusFrame (starCurvature torusHe (constForm b) 0) (constForm c) +
        t * formPairing torusFrame (d.gradient i (constForm b)) (constForm c)) 0 := by
  have hf := d.isFormalL2Gradient i _ (mem_singularConnections_const b hb k) (constForm c)
    fun j => ⟨contMDiff_const, HasCompactSupport.of_compactSpace _, fun _ => hc j⟩
  simp only [perturbedChernSimons, (holonomyPerturbation_single d i t _).1]
  exact (hasDerivAt_chernSimons_const 0 b c).add (hf.const_mul t)

/-- A prescribed constant gradient `v` is balanced at `b` exactly when `⁅b_{i+1}, b_{i+2}⁆ = -v_i`
for each `i`. -/
theorem hasVanishingGradient_const_iff (b v : Fin 3 → ℍ[ℝ]) :
    HasVanishingGradient torusHe (fun _ => constForm v) (constForm b) ↔
      ∀ i : Fin 3, ⁅b (i + 1), b (i + 2)⁆ + v i = 0 := by
  have : NeZero (frameVolume (torusFrame (d := 3))) := ⟨frameVolume_torusFrame_ne_zero⟩
  constructor
  · rintro ⟨D, hD, hF⟩ i
    obtain ⟨x, hx, h⟩ := ((ae_all_iff.2 fun a => ae_all_iff.2 fun c =>
      (hD a c).ae_eq (weakDeriv_const a (b c))).and (hF i)).exists
    simpa [starCurvature, hx, structureFunction_torusFrame, CriticalPointsSanity.constForm] using h
  · intro h
    refine ⟨0, fun a c => weakDeriv_const a (b c), fun i => ae_of_all _ fun x => ?_⟩
    simpa [starCurvature, structureFunction_torusFrame, CriticalPointsSanity.constForm] using h i

/-- An instance: `(0, i, j)` is balanced by `v = (-2k, 0, 0)` and not by its opposite. -/
theorem hasVanishingGradient_values :
    HasVanishingGradient torusHe (fun _ => constForm ![qk (-2), 0, 0])
        (constForm ![0, qi 1, qj 1]) ∧
      ¬ HasVanishingGradient torusHe (fun _ => constForm ![qk 2, 0, 0])
        (constForm ![0, qi 1, qj 1]) := by
  simp only [hasVanishingGradient_const_iff]
  constructor
  · intro i
    fin_cases i <;> ext <;> simp [Ring.lie_def, qi_components, qj_components, qk_components] <;>
      norm_num
  · intro h
    have := congrArg QuaternionAlgebra.imK (h 0)
    simp [Ring.lie_def, qi_components, qj_components, qk_components] at this
    norm_num at this

/-- The function `sin (2π x₁)` on the torus. -/
def wavy (q : T3) : ℝ := (torusPhase ![0, 1, 0] q).im

/-- Its derivative along `e₁`, `2π cos (2π x₁)`. -/
def wavyDeriv (q : T3) : ℝ := 2 * Real.pi * (torusPhase ![0, 1, 0] q).re

theorem frameDeriv_wavy (a : Fin 3) (q : T3) :
    frameDeriv torusFrame a wavy q = if a = 1 then wavyDeriv q else 0 := by
  unfold wavy
  rw [frameDeriv_im_torusPhase]
  fin_cases a <;> simp [wavyDeriv]

/-- A connection which varies across its direction is balanced by its curvature taken with the
opposite sign: `∗F` of `(sin (2π x₁), 0, 0)` is `-2π cos (2π x₁)` along `e₂`. -/
theorem hasVanishingGradient_wavy :
    HasVanishingGradient (isLocalFrameOn_torusFrame (d := 3))
      (fun _ => ![0, 0, fun q => wavyDeriv q • (1 : ℍ[ℝ])])
      ![fun q => wavy q • (1 : ℍ[ℝ]), 0, 0] := by
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) 1 wavy := (contMDiff_im_torusPhase _).of_le (by simp)
  refine ⟨fun a b q => if b = 0 ∧ a = 1 then wavyDeriv q • (1 : ℍ[ℝ]) else 0, fun a b => ?_,
    fun i => ae_of_all _ fun q => ?_⟩
  · fin_cases b
    · refine (weakDeriv_smul_quat ((1 : ℍ[ℝ])) (isWeakFrameDeriv_frameDeriv torusHe a hs)).congr
        (ae_eq_refl _) (ae_of_all _ fun q => ?_)
      simp only [frameDeriv_wavy]
      fin_cases a <;> simp
    · simpa [Pi.zero_def] using weakDeriv_const a 0
    · simpa [Pi.zero_def] using weakDeriv_const a 0
  · fin_cases i <;> simp [starCurvature, structureFunction_torusFrame, Ring.lie_def]

/-- Where the gradient of the perturbation vanishes, the critical points are the flat
connections. -/
theorem isPerturbedCriticalPoint_iff {k : ℕ}
    (d : HolonomyPerturbationData torusHe (constForm 0) k) (π : d.PerturbationSpace)
    (B : Fin 3 → T3 → ℍ[ℝ]) (h : d.formalGradient π B = 0) :
    IsPerturbedCriticalPoint d π B ↔ B ∈ flatConnections torusHe (constForm 0) k := by
  simp only [IsPerturbedCriticalPoint, HasVanishingGradient, h, Pi.zero_apply, add_zero]
  rfl

/-- For constant class functions the gradient vanishes. -/
theorem formalGradient_geometricData (k : ℕ) (π : (geometricData k).PerturbationSpace)
    (B : Fin 3 → T3 → ℍ[ℝ]) : (geometricData k).formalGradient π B = 0 := by
  funext j x
  show combination (fun i => π i) (fun _ => (0 : ℍ[ℝ])) = 0
  simp [combination]

/-- For constant class functions the perturbed critical set is the unperturbed one. -/
theorem perturbedCriticalSet_geometricData (k : ℕ) (π : (geometricData k).PerturbationSpace) :
    perturbedCriticalSet (geometricData k) π = criticalSet torusSetting k := by
  simp only [perturbedCriticalSet, criticalSet, criticalClasses,
    isPerturbedCriticalPoint_iff _ π _ (formalGradient_geometricData k π _)]
  rfl

/-- A flat axial connection gives a point of the perturbed critical set and a noncommuting
constant connection lies in none; the classes of the trivial connection and of holonomy `-1` are
different points. -/
theorem perturbedCriticalSet_members (k : ℕ) (π : (geometricData k).PerturbationSpace) (r : ℝ) :
    (∃ β ∈ perturbedCriticalSet (geometricData k) π, axial r ∈ β) ∧
      (∀ β ∈ perturbedCriticalSet (geometricData k) π, constForm ![qi 1, qj 1, 0] ∉ β) ∧
      ∃ β ∈ perturbedCriticalSet (geometricData k) π,
        constForm 0 ∈ β ∧ axial Real.pi ∉ β := by
  rw [perturbedCriticalSet_geometricData]
  exact ⟨exists_axial_class r k, noncommuting_notMem k, exists_class_separating k⟩

/-! ### Interpolating connections -/

/-- A constant field is of every Sobolev class over a trivial base connection, and its difference
from another field has the derivative of that field with the sign changed. -/
theorem isWeakCovariantDeriv_const_sub {j : ℕ} (c : (Fin j → Fin 3) → ℍ[ℝ])
    {P : (Fin j → Fin 3) → T3 → ℍ[ℝ]} {S : (Fin (j + 1) → Fin 3) → T3 → ℍ[ℝ]}
    (h : IsWeakCovariantDeriv torusHe (constForm 0) P S) :
    IsWeakCovariantDeriv torusHe (constForm 0) (fun J x => c J - P J x) fun K x => -S K x := by
  intro a J
  refine ((weakDeriv_const a (c J)).add ((h a J).const_smul (-1 : ℝ))).congr
    (ae_of_all _ fun x => by simp [sub_eq_add_neg]) (ae_of_all _ fun x => ?_)
  simp [CriticalPointsSanity.constForm, Ring.lie_def, frameLeviCivitaCoeff,
    structureFunction_torusFrame]

/-- The energy of the difference of a moving constant field and a field of class `L²_k` is
continuous in time. -/
theorem continuous_sobolevEnergy : ∀ (k : ℕ) {j : ℕ} {c : ℝ → (Fin j → Fin 3) → ℍ[ℝ]}
    {P : (Fin j → Fin 3) → T3 → ℍ[ℝ]}, Continuous c →
    MemCovariantL2Sobolev torusHe (constForm 0) k P →
      Continuous fun t => sobolevEnergy torusHe (constForm 0) k fun J x => c t J - P J x := by
  have := isProbabilityMeasure_frameVolume_torusFrame (d := 3)
  have key : ∀ {j : ℕ} {c : ℝ → (Fin j → Fin 3) → ℍ[ℝ]} {P : (Fin j → Fin 3) → T3 → ℍ[ℝ]},
      Continuous c → (∀ J, MemLp (P J) 2 (frameVolume (torusFrame (d := 3)))) →
        Continuous fun t =>
          ∑ J, eLpNorm (fun x => c t J - P J x) 2 (frameVolume (torusFrame (d := 3))) ^ 2 := by
    intro j c P hc hP
    refine continuous_finsetSum _ fun J _ => (ENNReal.continuous_pow 2).comp ?_
    have h : ∀ t, eLpNorm (fun x => c t J - P J x) 2 (frameVolume (torusFrame (d := 3))) =
        ‖Lp.constL 2 (frameVolume (torusFrame (d := 3))) ℝ (c t J) - (hP J).toLp (P J)‖ₑ := by
      intro t
      rw [Lp.enorm_def]
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (Lp.constL 2 (frameVolume (torusFrame (d := 3))) ℝ (c t J))
        ((hP J).toLp (P J)), (hP J).coeFn_toLp,
        Lp.coeFn_const 2 (frameVolume (torusFrame (d := 3))) (c t J)] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, Lp.constL_apply, h3]
      rfl
    simp only [h]
    exact (((Lp.constL 2 (frameVolume (torusFrame (d := 3))) ℝ).continuous.comp
      ((continuous_apply J).comp hc)).sub continuous_const).enorm
  intro k
  cases k with
  | zero => exact fun hc hP => by simpa only [sobolevEnergy] using key hc hP
  | succ k =>
    intro j c P hc hP
    obtain ⟨hP0, S, hS, -⟩ := hP
    simp only [sobolevEnergy_succ torusHe k (isWeakCovariantDeriv_const_sub _ hS)]
    exact (key hc hP0).add continuous_const

theorem cylinderPullback_zero (a : Fin 4) (p : ℝ × T3) :
    cylinderPullback (constForm 0) a p = 0 := by
  refine Fin.cases rfl (fun _ => rfl) a

/-- A smooth cut-off joins two constant connections through constant connections, continuously in
`C_k`. -/
def joinConst (k : ℕ) (b₁ b₀ : Fin 3 → ℍ[ℝ]) (h₁ : ∀ i, (b₁ i).re = 0) (h₀ : ∀ i, (b₀ i).re = 0) :
    InterpolatingConnection torusHe (constForm 0) k
      ⟨constForm b₁, mem_singularConnections_const b₁ h₁ k⟩
      ⟨constForm b₀, mem_singularConnections_const b₀ h₀ k⟩ where
  form := (joining torusHe (B₁ := constForm b₁) (B₀ := constForm b₀)
    (fun _ => continuous_const) (fun i _ => h₁ i) (fun _ => continuous_const) fun i _ => h₀ i).1
  form_re a := ae_of_all _ ((joining torusHe (B₁ := constForm b₁) (B₀ := constForm b₀)
    (fun _ => continuous_const) (fun i _ => h₁ i) (fun _ => continuous_const)
    fun i _ => h₀ i).2.2.1 a)
  eventually_left := ⟨0, fun t ht => Fin.cases (fun _ => rfl) fun i x => by
    show (1 - Real.smoothTransition t) • b₁ i + Real.smoothTransition t • b₀ i = b₁ i
    simp [Real.smoothTransition.zero_of_nonpos ht]⟩
  eventually_right := ⟨1, fun t ht => Fin.cases (fun _ => rfl) fun i x => by
    show (1 - Real.smoothTransition t) • b₁ i + Real.smoothTransition t • b₀ i = b₀ i
    simp [Real.smoothTransition.one_of_one_le ht]⟩
  locally_mem χ hχ hχc := by
    refine memCovariantL2Sobolev_of_hasCompactSupport (isLocalFrameOn_cylinderFrame torusHe)
      (Fin.cases contMDiff_const fun _ => contMDiff_const) k fun J => ⟨?_, ?_⟩
    · simp only [cylinderPullback_zero, sub_zero]
      refine (hχ.contMDiff.comp contMDiff_fst).smul ?_
      exact Fin.cases contMDiff_const (fun i =>
        (((contDiff_const.sub Real.smoothTransition.contDiff).contMDiff.comp contMDiff_fst).smul
          contMDiff_const).add
        ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).smul contMDiff_const)) (J 0)
    · exact HasCompactSupport.intro (hχc.isCompact.prod (isCompact_univ (X := T3)))
        fun p hp => by
          simp only [mem_prod, mem_univ, and_true] at hp
          simp [image_eq_zero_of_notMem_tsupport hp]
  slice_mem t := mem_singularConnections_const
    (fun i => (1 - Real.smoothTransition t) • b₁ i + Real.smoothTransition t • b₀ i)
    (fun i => by simp [h₁, h₀]) k
  continuous_slice := by
    refine continuous_generateFrom_iff.2 ?_
    rintro _ ⟨⟨P, r⟩, rfl⟩
    have hmem : MemCovariantL2Sobolev torusHe (constForm 0) k
        fun J : Fin 1 → Fin 3 => P.1 (J 0) := by
      simpa [CriticalPointsSanity.constForm, Pi.sub_def] using P.2.2
    have hs : Continuous Real.smoothTransition := Real.smoothTransition.continuous
    exact isOpen_Iio.preimage (continuous_sobolevEnergy k
      (c := fun t J => (1 - Real.smoothTransition t) • b₁ (J 0) +
        Real.smoothTransition t • b₀ (J 0)) (by fun_prop) hmem)

/-- The instance: a straight segment from the trivial connection to
`(i, j, k)`, whose slices are the multiples of it. -/
theorem joinConst_slice (k : ℕ) (t : ℝ) (i : Fin 3) (x : T3) :
    ((joinConst k 0 ![qi 1, qj 1, qk 1] (fun _ => rfl)
      fun i => by fin_cases i <;> rfl).slice t).1 i x =
      Real.smoothTransition t • ![qi 1, qj 1, qk 1] i := by
  show (1 - Real.smoothTransition t) • (0 : ℍ[ℝ]) + Real.smoothTransition t • _ = _
  rw [smul_zero, zero_add]
  rfl

/-- The path of the slices passes through the class of the slice at time zero at its middle. -/
theorem path_half {k : ℕ} {B B' : SingularConnection torusHe (constForm 0) k}
    (A : InterpolatingConnection torusHe (constForm 0) k B B') :
    A.path ⟨1 / 2, by norm_num⟩ = Quot.mk _ (A.slice 0) := by
  show Quot.mk _ (A.slice (A.bound * (2 * (1 / 2) - 1))) = _
  norm_num

/-- A connection whose slices never move gives the class of the constant path, here on the torus
with the empty link and the trivial bundle data. -/
theorem relativeHomotopyClass_eq_refl {k : ℕ}
    {B : SingularConnection torusSetting.isFrame torusSetting.base k}
    (A : InterpolatingConnection torusSetting.isFrame torusSetting.base k B B)
    (h : ∀ t, A.slice t = B) :
    InterpolatingConnection.relativeHomotopyClass torusSetting A =
      Path.Homotopic.Quotient.refl _ := by
  show Path.Homotopic.Quotient.mk A.path = Path.Homotopic.Quotient.mk (Path.refl _)
  congr 1
  refine Path.ext (funext fun s => ?_)
  show Quot.mk _ (A.slice _) = Quot.mk _ B
  rw [h]

/-- The stationary segment at a constant connection has the class of the constant path. -/
theorem relativeHomotopyClass_joinConst_self (k : ℕ) (b : Fin 3 → ℍ[ℝ])
    (hb : ∀ i, (b i).re = 0) :
    InterpolatingConnection.relativeHomotopyClass torusSetting (joinConst k b b hb hb) =
      Path.Homotopic.Quotient.refl _ :=
  relativeHomotopyClass_eq_refl _ fun t => Subtype.ext <| funext fun i => funext fun x => by
    show (1 - Real.smoothTransition t) • b i + Real.smoothTransition t • b i = b i
    rw [← add_smul, sub_add_cancel, one_smul]

/-- The constant gauge transformation `j` takes `r i dx₀` to `-r i dx₀`. -/
theorem isSingularGaugeTransform_axial_neg (r : ℝ) (k : ℕ) :
    IsSingularGaugeTransform torusHe (constForm 0) k (axial r) (axial (-r)) := by
  refine ⟨fun _ => qj 1, 0, ae_of_all _ fun _ => ?_, fun a J => ?_, ?_, fun a => ?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq, ← Quaternion.normSq_eq_norm_mul_self]
    simp [Quaternion.normSq_def', qj_components]
  · simpa [constForm, Ring.lie_def] using weakDeriv_const a (qj 1)
  · simpa [constForm, Pi.sub_def] using
      (mem_singularConnections_const 0 (fun _ => rfl) k).2
  · refine ae_of_all _ fun x => ?_
    fin_cases a <;> ext <;>
      simp [axial, constForm, Ring.lie_def, qi_components, qj_components, Quaternion.re_mul,
        Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.inv_def,
        Quaternion.normSq_def']

/-- The points of `B_k` are orbits: a path from `r i dx₀` to `-r i dx₀` is a loop there, so that
the class `z` depends on the choice of representatives in the orbits. -/
theorem mk_axial_neg (r : ℝ) (k : ℕ)
    (B B' : SingularConnection (isLocalFrameOn_torusFrame (d := 3)) (fun _ _ => 0) k)
    (hB : B.1 = fun a _ => ![(⟨0, r, 0, 0⟩ : ℍ[ℝ]), 0, 0] a)
    (hB' : B'.1 = fun a _ => ![(⟨0, -r, 0, 0⟩ : ℍ[ℝ]), 0, 0] a) :
    (Quot.mk _ B : ConfigurationSpace (isLocalFrameOn_torusFrame (d := 3)) (fun _ _ => 0) k) =
      Quot.mk _ B' := by
  refine Quot.sound ?_
  show IsSingularGaugeTransform _ _ k B.1 B'.1
  rw [hB, hB']
  exact isSingularGaugeTransform_axial_neg r k

/-- Two reparametrisations of one curve on intervals outside which it is constant are homotopic. -/
theorem homotopic_of_rescaled {X : Type*} [TopologicalSpace X] {x y : X} {p q : Path x y}
    {c : ℝ → X} (hc : Continuous c) {R R' : ℝ} (hp : ∀ s : unitInterval, p s = c (R * (2 * s - 1)))
    (hq : ∀ s : unitInterval, q s = c (R' * (2 * s - 1))) (hx : ∀ t, t ≤ -R ∨ t ≤ -R' → c t = x)
    (hy : ∀ t, R ≤ t ∨ R' ≤ t → c t = y) : p.Homotopic q := by
  have hle : ∀ u : unitInterval, R ≤ (1 - u) * R + u * R' ∨ R' ≤ (1 - u) * R + u * R' := fun u => by
    rcases le_total R R' with h | h
    · exact Or.inl (by nlinarith [u.2.1])
    · exact Or.inr (by nlinarith [u.2.2])
  exact ⟨{
    toFun := fun z => c (((1 - z.1) * R + z.1 * R') * (2 * z.2 - 1))
    continuous_toFun := hc.comp (by fun_prop)
    map_zero_left := fun s => by simp [hp]
    map_one_left := fun s => by simp [hq]
    prop' := fun u s hs => by
      rcases hs with rfl | rfl
      · refine Eq.trans ?_ ((hx (-((1 - u) * R + u * R')) ((hle u).imp neg_le_neg neg_le_neg)).trans
          p.source.symm)
        exact congrArg c (by simp)
      · refine Eq.trans ?_ ((hy ((1 - u) * R + u * R') (hle u)).trans p.target.symm)
        exact congrArg c (by norm_num) }⟩

/-- Outside its bound an interpolating connection is at rest. -/
theorem slice_of_bound_le {k : ℕ} {B B' : SingularConnection torusHe (constForm 0) k}
    (A : InterpolatingConnection torusHe (constForm 0) k B B') (t : ℝ) :
    (t ≤ -A.bound → A.slice t = B) ∧ (A.bound ≤ t → A.slice t = B') := by
  have h1 := neg_abs_le A.eventually_left.choose
  have h2 := le_abs_self A.eventually_right.choose
  have h3 := abs_nonneg A.eventually_left.choose
  have h4 := abs_nonneg A.eventually_right.choose
  unfold InterpolatingConnection.bound
  exact ⟨fun h => Subtype.ext <| funext fun i => funext fun x =>
      A.eventually_left.choose_spec t (by linarith) i.succ x,
    fun h => Subtype.ext <| funext fun i => funext fun x =>
      A.eventually_right.choose_spec t (by linarith) i.succ x⟩

/-- The class depends on the gauge orbits of the slices alone, not on the interval chosen for the
path. -/
theorem relativeHomotopyClass_eq_of_gauge {k : ℕ}
    {B B' : SingularConnection torusSetting.isFrame torusSetting.base k}
    (A A' : InterpolatingConnection torusSetting.isFrame torusSetting.base k B B')
    (h : ∀ t, IsSingularGaugeTransform torusSetting.isFrame torusSetting.base k (A'.slice t).1
      (A.slice t).1) :
    InterpolatingConnection.relativeHomotopyClass torusSetting A =
      InterpolatingConnection.relativeHomotopyClass torusSetting A' := by
  have h' : ∀ t, (Quot.mk _ (A'.slice t) :
      ConfigurationSpace torusSetting.isFrame torusSetting.base k) = Quot.mk _ (A.slice t) :=
    fun t => Quot.sound (h t)
  refine Path.Homotopic.Quotient.eq.2 (homotopic_of_rescaled
    (c := fun t => Quot.mk _ (A.slice t)) (R := A.bound) (R' := A'.bound)
    (continuous_quot_mk.comp A.continuous_slice) (fun _ => rfl) (fun s => h' _)
    (fun t ht => ?_) fun t ht => ?_)
  · rcases ht with ht | ht
    · exact congrArg _ ((slice_of_bound_le A t).1 ht)
    · exact (h' t).symm.trans (congrArg _ ((slice_of_bound_le A' t).1 ht))
  · rcases ht with ht | ht
    · exact congrArg _ ((slice_of_bound_le A t).2 ht)
    · exact (h' t).symm.trans (congrArg _ ((slice_of_bound_le A' t).2 ht))

/-- The connection run backwards in time has the inverse class. -/
theorem relativeHomotopyClass_eq_symm {k : ℕ}
    {B B' : SingularConnection torusSetting.isFrame torusSetting.base k}
    (A : InterpolatingConnection torusSetting.isFrame torusSetting.base k B B')
    (A' : InterpolatingConnection torusSetting.isFrame torusSetting.base k B' B)
    (h : ∀ t, A'.slice t = A.slice (-t)) :
    InterpolatingConnection.relativeHomotopyClass torusSetting A' =
      (InterpolatingConnection.relativeHomotopyClass torusSetting A).symm := by
  refine Path.Homotopic.Quotient.eq.2 (homotopic_of_rescaled
    (c := fun t => Quot.mk _ (A'.slice t)) (R := A'.bound) (R' := A.bound)
    (continuous_quot_mk.comp A'.continuous_slice) (fun _ => rfl) (fun s => ?_)
    (fun t ht => ?_) fun t ht => ?_)
  · refine congrArg _ (Eq.trans ?_ (h _).symm)
    exact congrArg A.slice (by simp [unitInterval.coe_symm_eq]; ring)
  · refine congrArg _ ?_
    rcases ht with ht | ht
    · exact (slice_of_bound_le A' t).1 ht
    · exact (h t).trans ((slice_of_bound_le A (-t)).2 (le_neg_of_le_neg ht))
  · refine congrArg _ ?_
    rcases ht with ht | ht
    · exact (slice_of_bound_le A' t).2 ht
    · exact (h t).trans ((slice_of_bound_le A (-t)).1 (neg_le_neg ht))

/-- The connection `ρ i dx₀` runs continuously through `C_k`. -/
theorem continuous_axial (k : ℕ) : Continuous (Y := SingularConnection torusHe (constForm 0) k)
    fun ρ : ℝ =>
      ⟨axial ρ, mem_singularConnections_const _ (fun i => by fin_cases i <;> rfl) k⟩ := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨⟨P, r⟩, rfl⟩
  have hmem : MemCovariantL2Sobolev torusHe (constForm 0) k
      fun J : Fin 1 → Fin 3 => P.1 (J 0) := by
    simpa [CriticalPointsSanity.constForm, Pi.sub_def] using P.2.2
  have hq : Continuous qi := (continuous_id.smul (continuous_const (y := qi 1))).congr fun ρ => by
    ext <;> simp [qi_components]
  refine isOpen_Iio.preimage (continuous_sobolevEnergy k
    (c := fun ρ J => ![qi ρ, 0, 0] (J 0)) (continuous_pi fun J => ?_) hmem)
  generalize J 0 = i
  fin_cases i
  exacts [hq, continuous_const, continuous_const]

/-- The segment from `r i dx₀` to `-r i dx₀` through zero runs back along its own orbits: once its
ends are identified, it has the class of the constant path. -/
theorem relativeHomotopyClass_axial (k : ℕ) (r : ℝ) (h₁ h₀) (h) :
    (InterpolatingConnection.relativeHomotopyClass torusSetting
      (joinConst k ![qi r, 0, 0] ![qi (-r), 0, 0] h₁ h₀)).cast rfl h =
        Path.Homotopic.Quotient.refl _ := by
  let o : ℝ → ConfigurationSpace torusSetting.isFrame torusSetting.base k := fun ρ => Quot.mk _
    ⟨axial ρ, mem_singularConnections_const _ (fun i => by fin_cases i <;> rfl) k⟩
  have ho : Continuous o := continuous_quot_mk.comp (continuous_axial k)
  have hneg : ∀ ρ, o ρ = o (-ρ) := fun ρ => Quot.sound (isSingularGaugeTransform_axial_neg ρ k)
  have habs : ∀ c : ℝ, o (|c| * r) = o (c * r) := fun c => by
    rcases abs_choice c with hc | hc
    · rw [hc]
    · rw [hc, neg_mul, ← hneg]
  let A := joinConst k ![qi r, 0, 0] ![qi (-r), 0, 0] h₁ h₀
  let c : ℝ → ℝ := fun t => 1 - 2 * Real.smoothTransition (A.bound * (2 * t - 1))
  have hc : Continuous c := by
    have := Real.smoothTransition.continuous
    fun_prop
  have hA : ∀ s : unitInterval, A.path s = o (c s * r) := fun s => by
    refine congrArg (Quot.mk _) (Subtype.ext (funext fun i => funext fun x => ?_))
    show (1 - Real.smoothTransition _) • ![qi r, 0, 0] i +
      Real.smoothTransition _ • ![qi (-r), 0, 0] i = ![qi (c s * r), 0, 0] i
    fin_cases i
    · ext <;> simp [qi_components, c, A]
      ring
    · simp
    · simp
  have hb : 1 ≤ A.bound := by
    unfold InterpolatingConnection.bound
    linarith [abs_nonneg A.eventually_left.choose, abs_nonneg A.eventually_right.choose]
  refine Path.Homotopic.Quotient.eq.2 ⟨{
    toFun := fun z => o (max |c z.2| z.1 * r)
    continuous_toFun := ho.comp (by fun_prop)
    map_zero_left := fun s => ?_
    map_one_left := fun s => ?_
    prop' := fun u s hs => ?_ }⟩
  · exact (congrArg (fun m => o (m * r)) (max_eq_left (abs_nonneg (c s)))).trans
      ((habs _).trans (hA s).symm)
  · have h2 : |c s| ≤ 1 := abs_le.2 ⟨by
      linarith [Real.smoothTransition.le_one (A.bound * (2 * s - 1))], by
      linarith [Real.smoothTransition.nonneg (A.bound * (2 * s - 1))]⟩
    exact (congrArg o (by simp [h2])).trans (b := o r) rfl
  · have h2 : |c s| = 1 := by
      rcases hs with rfl | rfl
      · simp [c, Real.smoothTransition.zero_of_nonpos (x := -A.bound) (by linarith)]
      · have h3 : A.bound * (2 * 1 - 1) = A.bound := by ring
        simp only [c, Icc.coe_one, h3, Real.smoothTransition.one_of_one_le hb]
        norm_num
    exact (congrArg (fun m => o (m * r)) (max_eq_left (h2 ▸ u.2.2))).trans
      ((habs _).trans (hA s).symm)

/-- The form which is zero in the past and `(i, 0, 0)` in the future interpolates from zero to
`(i, 0, 0)`, in this order. -/
theorem exists_interpolating_of_form
    (B B' : SingularConnection (isLocalFrameOn_torusFrame (d := 3)) (fun _ _ => 0) 0)
    (hB : B.1 = fun _ _ => 0)
    (hB' : B'.1 = fun a _ => ![(⟨0, 1, 0, 0⟩ : ℍ[ℝ]), 0, 0] a) :
    ∃ A : InterpolatingConnection (isLocalFrameOn_torusFrame (d := 3)) (fun _ _ => 0) 0 B B',
      ∀ t a x, (A.slice t).1 a x =
        Real.smoothTransition t • ![(⟨0, 1, 0, 0⟩ : ℍ[ℝ]), 0, 0] a := by
  have hb : ∀ a : Fin 3, (![(⟨0, 1, 0, 0⟩ : ℍ[ℝ]), 0, 0] a).re = 0 := fun a => by
    fin_cases a <;> rfl
  have h₁ : B = ⟨CriticalPointsSanity.constForm 0,
      mem_singularConnections_const 0 (fun _ => rfl) 0⟩ := Subtype.ext hB
  have h₂ : B' = ⟨CriticalPointsSanity.constForm _, mem_singularConnections_const _ hb 0⟩ :=
    Subtype.ext hB'
  subst h₁ h₂
  refine ⟨joinConst 0 0 _ (fun _ => rfl) hb, fun t a x => ?_⟩
  show (1 - Real.smoothTransition t) • (0 : ℍ[ℝ]) + Real.smoothTransition t • _ =
    Real.smoothTransition t • _
  rw [smul_zero, zero_add]
  rfl

/-- The half of the torus over the upper half of the first circle. -/
def halfTorus : Set T3 := {x | 0 < (torusPhase freq x).im}

theorem measurableSet_halfTorus : MeasurableSet halfTorus :=
  (isOpen_Ioi.preimage (Complex.continuous_im.comp (continuous_torusPhase freq))).measurableSet

/-- The ends are arbitrary connections of `C_k`: for `k = 0` the discontinuous connection which
is `i dx₀` on half of the torus is joined to itself, and the interpolating connection is then
itself discontinuous. -/
theorem exists_interpolating_discontinuous :
    ∃ (B : SingularConnection torusHe (constForm 0) 0)
      (A : InterpolatingConnection torusHe (constForm 0) 0 B B), ¬ Continuous (A.form 1) := by
  have := isProbabilityMeasure_frameVolume_torusFrame (d := 3)
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡 3) (M := T3)
  have := isLocallyFiniteMeasure_frameVolume (isLocalFrameOn_cylinderFrame torusHe)
  set b : Fin 3 → T3 → ℍ[ℝ] := ![halfTorus.indicator fun _ => qi 1, 0, 0]
  have hb : ∀ i, StronglyMeasurable (b i) ∧ (∀ x, (b i x).re = 0) ∧ ∀ x, ‖b i x‖ ≤ ‖qi 1‖ := by
    intro i
    fin_cases i
    · refine ⟨stronglyMeasurable_const.indicator measurableSet_halfTorus, fun x => ?_,
        norm_indicator_le_norm_self _⟩
      show (halfTorus.indicator (fun _ => qi 1) x).re = 0
      by_cases hx : x ∈ halfTorus <;> simp [hx, qi_components]
    · exact ⟨stronglyMeasurable_const, fun _ => rfl, fun _ => by simp [b]⟩
    · exact ⟨stronglyMeasurable_const, fun _ => rfl, fun _ => by simp [b]⟩
  have hmem : b ∈ singularConnections torusHe (constForm 0) 0 := by
    refine ⟨fun i => ae_of_all _ (hb i).2.1, fun J => ?_⟩
    simp only [CriticalPointsSanity.constForm, Pi.zero_apply, Pi.sub_def, sub_zero]
    exact MemLp.of_le (memLp_const (qi 1)) (hb (J 0)).1.aestronglyMeasurable
      (ae_of_all _ (hb (J 0)).2.2)
  have hre : ∀ a p, (cylinderPullback b a p).re = 0 :=
    Fin.cases (fun _ => rfl) fun i p => (hb i).2.1 p.2
  refine ⟨⟨b, hmem⟩, { form := cylinderPullback b
                       form_re := fun a => ae_of_all _ (hre a)
                       eventually_left := ⟨0, fun _ _ _ _ => rfl⟩
                       eventually_right := ⟨0, fun _ _ _ _ => rfl⟩
                       slice_mem := fun _ => hmem
                       continuous_slice := @continuous_const ℝ
                         (SingularConnection torusHe (constForm 0) 0) _ _ ⟨b, hmem⟩
                       locally_mem := fun χ hχ hχc J => ?_ }, ?_⟩
  · simp only [cylinderPullback_zero, sub_zero]
    have hmeas : ∀ a, StronglyMeasurable (cylinderPullback b a) := by
      refine Fin.cases ?_ fun i => ?_
      · exact stronglyMeasurable_const (b := (0 : ℍ[ℝ]))
      · exact (hb i).1.comp_measurable measurable_snd
    have hg : MemLp (fun p : ℝ × T3 => χ p.1 • qi 1) 2
        (frameVolume (cylinderFrame (torusFrame (d := 3)))) :=
      ((hχ.continuous.comp continuous_fst).smul continuous_const).memLp_of_hasCompactSupport
        (HasCompactSupport.intro (hχc.isCompact.prod (isCompact_univ (X := T3))) fun p hp => by
          simp only [mem_prod, mem_univ, and_true] at hp
          simp [image_eq_zero_of_notMem_tsupport hp])
    refine hg.of_le ?_ (ae_of_all _ fun p => ?_)
    · refine (((hχ.continuous.comp continuous_fst).stronglyMeasurable).smul
        (hmeas (J 0))).aestronglyMeasurable
    · rw [norm_smul, norm_smul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine Fin.cases (by simp [cylinderPullback]) (fun i => (hb i).2.2 p.2) (J 0)
  · intro hc
    have h : Continuous fun t : ℝ => (b 0 (torusLoop 0 t 0)).imI :=
      (Quaternion.continuous_imI.comp hc).comp ((continuous_const (y := (0 : ℝ))).prodMk
        ((contMDiff_proj (d := 3) ∞).continuous.comp
          ((loopLift 0).continuous.comp (continuous_id.prodMk continuous_const))))
    have hv : ∀ t : ℝ, 0 < t → t < 1 / 2 → (b 0 (torusLoop 0 t 0)).imI = 1 := fun t h0 h1 => by
      have ht : torusLoop 0 t 0 ∈ halfTorus := by
        simp [halfTorus, torusLoop, torusPhase_proj, loopLift_apply, freq, Fin.sum_univ_three,
          Complex.exp_im]
        exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
      simp [b, ht, qi_components]
    have h00 : (b 0 (torusLoop 0 0 0)).imI = 0 := by
      simp [b, halfTorus, torusLoop, torusPhase_proj, loopLift_apply, freq, Fin.sum_univ_three]
    obtain ⟨δ, hδ, hh⟩ := Metric.continuous_iff.1 h 0 (1 / 2) one_half_pos
    have := hh (min δ (1 / 2) / 2) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      linarith [min_le_left δ (1 / 2)])
    rw [hv _ (by positivity) (by linarith [min_le_right δ (1 / 2)]), h00] at this
    norm_num [Real.dist_eq] at this

/-- The `dt` component takes values in the adjoint bundle too: a real bump in time is not the
`dt` component of an interpolating connection. -/
theorem not_interpolating_real_dt
    {B B' : SingularConnection (isLocalFrameOn_torusFrame (d := 3)) (fun _ _ => 0) 0} :
    ¬ ∃ A : InterpolatingConnection (isLocalFrameOn_torusFrame (d := 3)) (fun _ _ => 0) 0 B B',
      A.form 0 = fun p => max (1 - |p.1|) 0 • (1 : ℍ[ℝ]) := by
  rintro ⟨A, hA⟩
  have := isOpenPosMeasure_frameVolume (isLocalFrameOn_cylinderFrame torusHe)
  have h0 : (fun p : ℝ × T3 => max (1 - |p.1|) 0) =ᵐ[frameVolume
      (cylinderFrame (torusFrame (d := 3)))] fun _ => 0 := by
    filter_upwards [A.form_re 0] with p hp
    simpa [hA] using hp
  have hcont : Continuous fun p : ℝ × T3 => max (1 - |p.1|) 0 := by fun_prop
  have h1 := congrFun ((hcont.ae_eq_iff_eq _ continuous_const).1 h0) (0, proj 0)
  norm_num at h1

/-- A connection which oscillates for all time interpolates between nothing. -/
theorem not_interpolating_oscillating {k : ℕ}
    {B B' : SingularConnection torusHe (constForm 0) k} :
    ¬ ∃ A : InterpolatingConnection torusHe (constForm 0) k B B',
      A.form = fun _ p => qi (Real.sin p.1) := by
  rintro ⟨A, hA⟩
  obtain ⟨T, hT⟩ := A.eventually_right
  have hform : A.form = fun _ p => qi (Real.sin p.1) := hA
  obtain ⟨n, hn⟩ := exists_nat_gt ((T - Real.pi / 2) / (2 * Real.pi))
  have ht : T ≤ Real.pi / 2 + n * (2 * Real.pi) := by
    rw [div_lt_iff₀ (by positivity)] at hn
    linarith
  have h0 : A.form 0 _ = 0 := hT _ ht 0 (proj 0)
  rw [hform] at h0
  have h1 := congrArg QuaternionAlgebra.imI h0
  simp [qi_components, Real.sin_add_nat_mul_two_pi] at h1

/-! ### The affine space of connections on the cylinder -/

/-- The segment from zero to zero, the trivial connection on the cylinder. -/
abbrev trivialSegment (k : ℕ) := joinConst k 0 0 (fun _ => rfl) fun _ => rfl

theorem trivialSegment_form (k : ℕ) (a : Fin 4) : (trivialSegment k).form a = 0 := by
  refine Fin.cases rfl (fun i => funext fun p => ?_) a
  show (1 - Real.smoothTransition p.1) • (0 : ℍ[ℝ]) + Real.smoothTransition p.1 • 0 = 0
  simp

/-- The interpolating connection is a point of its affine space, whose points are imaginary with
square integrable difference from it. -/
theorem cylinderConnectionSpace_basic {k : ℕ}
    {B B' : SingularConnection torusHe (constForm 0) k}
    (A₀ : InterpolatingConnection torusHe (constForm 0) k B B') :
    A₀.form ∈ cylinderConnectionsNear A₀ ∧
      ∀ A ∈ cylinderConnectionsNear A₀, ∀ a,
        MemLp (A a - A₀.form a) 2 (frameVolume (cylinderFrame (torusFrame (d := 3)))) := by
  refine ⟨⟨A₀.form_re, ?_⟩, fun A hA a => ?_⟩
  · simpa using memCovariantL2Sobolev_zero (isLocalFrameOn_cylinderFrame torusHe) A₀.form k
      (j := 1)
  cases k with
  | zero => exact hA.2 fun _ => a
  | succ k => exact hA.2.1 fun _ => a

/-- Where the interpolating connection is smooth, the affine space is that of the connections of
the cylinder over its smooth reference. -/
theorem mem_cylinderConnectionSpace_iff_isCylinderConnection {k : ℕ}
    {B B' : SingularConnection torusHe (constForm 0) k}
    (A₀ : InterpolatingConnection torusHe (constForm 0) k B B')
    (C : InterpolatingCylinderConnection (torusFrame (d := 3)) B.1 B'.1) (h : C.form = A₀.form)
    (A : Fin 4 → ℝ × T3 → ℍ[ℝ]) :
    A ∈ cylinderConnectionsNear A₀ ↔ IsCylinderConnection torusHe C k A := by
  unfold IsCylinderConnection
  rw [h]
  rfl

/-- A smooth imaginary form with compact support can be added to a smooth interpolating
connection, at every order. -/
theorem add_mem_cylinderConnectionSpace {k : ℕ}
    {B B' : SingularConnection torusHe (constForm 0) k}
    (A₀ : InterpolatingConnection torusHe (constForm 0) k B B') (a : Fin 4 → ℝ × T3 → ℍ[ℝ])
    (hA₀ : ∀ i, ContMDiff torusCyl 𝓘(ℝ, ℍ[ℝ]) ∞ (A₀.form i))
    (ha : ∀ i, ContMDiff torusCyl 𝓘(ℝ, ℍ[ℝ]) ∞ (a i) ∧ HasCompactSupport (a i) ∧
      ∀ p, (a i p).re = 0) :
    A₀.form + a ∈ cylinderConnectionsNear A₀ := by
  refine ⟨fun i => (A₀.form_re i).mono fun p hp => ?_, ?_⟩
  · simp [(ha i).2.2 p, hp]
  · simp only [Pi.add_apply, add_sub_cancel_left]
    exact memCovariantL2Sobolev_of_hasCompactSupport (isLocalFrameOn_cylinderFrame torusHe)
      hA₀ k fun J => ⟨(ha _).1, (ha _).2.1⟩

/-- A constant non-zero shift leaves the space: it is not square integrable on the cylinder. -/
theorem const_notMem_cylinderConnectionSpace (k : ℕ) (q : ℍ[ℝ]) (hq : q ≠ 0) :
    (fun _ _ => q) ∉ cylinderConnectionsNear (trivialSegment k) := by
  intro h
  have h' := (cylinderConnectionSpace_basic (trivialSegment k)).2 _ h 0
  rw [trivialSegment_form, sub_zero, memLp_const_iff two_ne_zero ENNReal.ofNat_ne_top] at h'
  simp [hq, frameVolume_cylinder_torus_univ] at h'

/-- The connections are imaginary: a non-zero real form is not in the space. -/
theorem real_notMem_cylinderConnectionSpace (k : ℕ) :
    (fun _ _ => (1 : ℍ[ℝ])) ∉ cylinderConnectionsNear (trivialSegment k) := by
  intro h
  obtain ⟨p, hp⟩ := (h.1 0).exists
  simp at hp

/-- Every connection of the affine space is imaginary almost everywhere, at the order zero as
well: it takes values in the adjoint bundle. -/
theorem cylinderConnectionSpace_imaginary
    {B B' : SingularConnection (isLocalFrameOn_torusFrame (d := 3)) (fun _ _ => 0) 0}
    (A₀ : InterpolatingConnection (isLocalFrameOn_torusFrame (d := 3)) (fun _ _ => 0) 0 B B')
    (A : Fin 4 → ℝ × FlatTorus 3 → ℍ[ℝ]) (hA : A ∈ cylinderConnectionsNear A₀) (a : Fin 4) :
    ∀ᵐ p ∂frameVolume (cylinderFrame (torusFrame (d := 3))), (A a p).re = 0 :=
  hA.1 a

section Step

open Filter Topology

/-- A plateau of height one on `|t| ≤ 1 / m`, which vanishes for `|t| ≥ 2 / m`. -/
def plateau (m : ℝ) (t : ℝ) : ℝ :=
  Real.smoothTransition (2 - m * t) * Real.smoothTransition (2 + m * t)

theorem contDiff_plateau (m : ℝ) : ContDiff ℝ ∞ (plateau m) :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id)))

theorem plateau_eq_one {m t : ℝ} (h : |m * t| ≤ 1) : plateau m t = 1 := by
  rw [abs_le] at h
  rw [plateau, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

theorem plateau_eq_zero {m t : ℝ} (h : 2 ≤ |m * t|) : plateau m t = 0 := by
  rcases le_abs.1 h with h | h
  · rw [plateau, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [plateau, Real.smoothTransition.zero_of_nonpos (x := 2 + m * t) (by linarith), mul_zero]

theorem abs_plateau_le (m t : ℝ) : |plateau m t| ≤ 1 := by
  rw [plateau, abs_of_nonneg (mul_nonneg (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.nonneg _))]
  exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

theorem deriv_plateau_eq_zero {m t : ℝ} (hm : 0 < m) (h : 2 / m < t ∨ |m * t| < 1) :
    deriv (plateau m) t = 0 := by
  rcases h with h | h
  · refine (EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)) ?_).trans (deriv_const _ _)
    filter_upwards [eventually_gt_nhds h] with s hs
    exact plateau_eq_zero (le_abs.2 (Or.inl (by rw [div_lt_iff₀ hm] at hs; linarith)))
  · refine (EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ)) ?_).trans (deriv_const _ _)
    filter_upwards [(isOpen_lt (by fun_prop : Continuous fun s : ℝ => |m * s|)
      continuous_const).mem_nhds h] with s hs
    exact plateau_eq_one (le_of_lt hs)

theorem deriv_plateau_nonpos {m t : ℝ} (hm : 0 < m) (ht : 0 < t) : deriv (plateau m) t ≤ 0 := by
  have he : plateau m =ᶠ[𝓝 t] fun s => Real.smoothTransition (2 - m * s) := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    rw [plateau, Real.smoothTransition.one_of_one_le (x := 2 + m * s) (by nlinarith), mul_one]
  rw [he.deriv_eq]
  exact Antitone.deriv_nonpos fun a b hab =>
    Real.smoothTransition.monotone (by nlinarith)

/-- The slice at time zero is null. -/
theorem frameVolume_cylinder_slice :
    frameVolume (cylinderFrame (torusFrame (d := 3))) {p : ℝ × T3 | p.1 = 0} = 0 := by
  refine measure_null_of_locally_null _ fun x _ => ?_
  refine ⟨{p : ℝ × T3 | p.1 = 0} ∩ (chartAt (ModelProd ℝ R3) x).source,
    inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds ((chartAt _ x).open_source.mem_nhds (mem_chart_source _ x))), ?_⟩
  have hms : MeasurableSet {p : ℝ × T3 | p.1 = 0} :=
    (isClosed_eq continuous_fst continuous_const).measurableSet
  rw [← Measure.restrict_apply hms, frameVolume_restrict_chartAt_source]
  unfold chartVolume
  have hm : AEMeasurable (extChartAt torusCyl x).symm
      ((Module.finBasis ℝ (ℝ × R3)).addHaar.restrict (extChartAt torusCyl x).target) :=
    (continuousOn_extChartAt_symm x).aemeasurable (isOpen_extChartAt_target x).measurableSet
  refine (Measure.map_apply_of_aemeasurable
    (hm.mono_ac (withDensity_absolutelyContinuous _ _)) hms).trans ?_
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [Measure.restrict_apply' (isOpen_extChartAt_target x).measurableSet]
  refine measure_mono_null ?_ (Measure.addHaar_submodule _
    (LinearMap.ker (LinearMap.fst ℝ ℝ R3)) fun h => ?_)
  · rintro ⟨t, w⟩ ⟨h, hw⟩
    rw [extChartAt_prod] at h
    simpa only [mem_preimage, mem_ofPred_eq, PartialEquiv.prod_coe_symm, Prod.map_apply,
      extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq,
      SetLike.mem_coe, LinearMap.mem_ker, LinearMap.fst_apply] using h
  · have := (h ▸ Submodule.mem_top : ((1 : ℝ), (0 : R3)) ∈ LinearMap.ker (LinearMap.fst ℝ ℝ R3))
    simp at this

/-- The one-form on the cylinder whose only component along the slices jumps at time zero. -/
theorem not_isWeakFrameDeriv_step (q : ℍ[ℝ]) (hq : q ≠ 0) (g : ℝ × T3 → ℍ[ℝ]) :
    ¬ IsWeakFrameDeriv (isLocalFrameOn_cylinderFrame torusHe) 0
      (fun p : ℝ × T3 => if 0 < p.1 ∧ p.1 < 2 then q else 0) g := by
  intro hg
  set ν := frameVolume (cylinderFrame (torusFrame (d := 3))) with hν
  have hf := isLocalFrameOn_cylinderFrame torusHe
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡 3) (M := T3)
  have := isOpenPosMeasure_frameVolume hf
  have := isLocallyFiniteMeasure_frameVolume hf
  have hw : ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h → ∀ p : ℝ × T3,
      frameDeriv (cylinderFrame (torusFrame (d := 3))) 0 (fun p : ℝ × T3 => h p.1) p +
        frameDivergence (isLocalFrameOn_cylinderFrame torusHe) 0 p * h p.1 = deriv h p.1 := by
    intro h hh p
    have hd : frameDivergence (isLocalFrameOn_cylinderFrame torusHe) 0 p = 0 := by
      simp [frameDivergence, structureFunction_cylinderFrame_torus]
    rw [hd, zero_mul, add_zero, frameDeriv, show (fun p : ℝ × T3 => h p.1) = h ∘ Prod.fst from rfl,
      mfderiv_comp p (hh.contMDiff.mdifferentiableAt (by simp)) mdifferentiableAt_fst, mfderiv_fst,
      mfderiv_eq_fderiv]
    exact fderiv_apply_one_eq_deriv
  have hcs : ∀ h : ℝ → ℝ, (∀ t, 2 ≤ |t| → h t = 0) → HasCompactSupport fun p : ℝ × T3 => h p.1 :=
    fun h hh => HasCompactSupport.intro
      ((isCompact_Icc (a := (-2 : ℝ)) (b := 2)).prod isCompact_univ) fun p hp => hh _ <| by
        by_contra hle
        exact hp ⟨abs_le.1 (not_le.1 hle).le, trivial⟩
  have hm : ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h → ContMDiff torusCyl 𝓘(ℝ) ∞ fun p : ℝ × T3 => h p.1 :=
    fun h hh => hh.contMDiff.comp contMDiff_fst
  have hsupp : ∀ n : ℕ, ∀ t : ℝ, 2 ≤ |t| → plateau (n + 2) t = 0 := fun n t ht =>
    plateau_eq_zero (by rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < n + 2)]; nlinarith)
  -- the pairing with the derivative of a plateau does not depend on its width
  have hint : ∀ n : ℕ, Integrable (fun p : ℝ × T3 => deriv (plateau (n + 2)) p.1 *
      if 0 < p.1 ∧ p.1 < 2 then (1 : ℝ) else 0) ν := by
    intro n
    have hc : Continuous (deriv (plateau (n + 2))) :=
      (contDiff_plateau _).continuous_deriv (by simp)
    refine Integrable.mul_bdd (c := 1) ((hc.comp continuous_fst).integrable_of_hasCompactSupport
      ((hcs _ fun t ht => ?_))) (Measurable.aestronglyMeasurable ?_) (ae_of_all _ fun p => ?_)
    · rcases lt_or_ge t 0 with h0 | h0
      · refine (EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)) ?_).trans (deriv_const _ _)
        have : t < -(2 / ((n : ℝ) + 2)) := by
          rw [abs_of_neg h0] at ht
          have : 2 / ((n : ℝ) + 2) < 2 := by rw [div_lt_iff₀ (by positivity)]; nlinarith
          linarith
        filter_upwards [eventually_lt_nhds this] with s hs
        refine plateau_eq_zero (le_abs.2 (Or.inr ?_))
        rw [lt_neg, div_lt_iff₀ (by positivity)] at hs
        linarith
      · refine deriv_plateau_eq_zero (by positivity) (Or.inl ?_)
        rw [div_lt_iff₀ (by positivity)]
        rw [abs_of_nonneg h0] at ht
        nlinarith
    · exact Measurable.ite ((measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_const)) measurable_const measurable_const
    · split_ifs <;> simp
  set R : ℕ → ℝ := fun n => ∫ p, deriv (plateau (n + 2)) p.1 *
    (if 0 < p.1 ∧ p.1 < 2 then (1 : ℝ) else 0) ∂ν with hR
  have hL : ∀ n : ℕ, ∫ p, plateau (n + 2) p.1 • g p ∂ν = -(R n • q) := by
    intro n
    obtain ⟨-, -, h⟩ := hg _ (hm _ (contDiff_plateau _)) (hcs _ (hsupp n))
    rw [h, hR, ← integral_smul_const]
    refine congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun p => ?_))
    show (_ + _ * _) • (if _ then q else 0) = _
    rw [hw _ (contDiff_plateau _) p]
    by_cases hc : 0 < p.1 ∧ p.1 < 2 <;> simp [hc]
  have hconst : ∀ n, R n = R 0 := by
    intro n
    set d : ℝ → ℝ := fun t => plateau (n + 2) t - plateau 2 t
    set η : ℝ → ℝ := fun t => d t * Real.smoothTransition ((n + 2) * t) with hη
    have hdd : ContDiff ℝ ∞ d := (contDiff_plateau _).sub (contDiff_plateau _)
    have hηd : ContDiff ℝ ∞ η :=
      hdd.mul (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))
    have hη0 : ∀ t : ℝ, 2 ≤ |t| → η t = 0 := fun t ht => by
      simp [hη, d, hsupp n t ht, show plateau 2 t = 0 from plateau_eq_zero (by
        rw [abs_mul, abs_two]; linarith)]
    obtain ⟨-, -, h⟩ := InstantonFloer.weakDeriv_const 0 q _ (hm _ hηd) (hcs _ hη0)
    have hd0 : ∀ t : ℝ, |(n + 2 : ℝ) * t| ≤ 1 → d t = 0 := fun t ht => by
      simp only [d, plateau_eq_one ht]
      rw [plateau_eq_one, sub_self]
      refine le_trans ?_ ht
      rw [abs_mul, abs_mul, abs_two, abs_of_pos (by positivity : (0 : ℝ) < n + 2)]
      gcongr
      linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    have hder : ∀ t, deriv η t =
        (deriv (plateau (n + 2)) t - deriv (plateau 2) t) *
          if 0 < t ∧ t < 2 then 1 else 0 := by
      intro t
      split_ifs with ht
      · have he : η =ᶠ[𝓝 t] d := by
          filter_upwards [eventually_gt_nhds ht.1] with s hs
          rcases le_total ((n + 2 : ℝ) * s) 1 with h1 | h1
          · simp [hη, hd0 s (abs_le.2 ⟨by nlinarith, h1⟩)]
          · simp [hη, Real.smoothTransition.one_of_one_le h1]
        rw [he.deriv_eq, mul_one]
        exact deriv_sub ((contDiff_plateau _).differentiable (by simp) t)
          ((contDiff_plateau _).differentiable (by simp) t)
      · rw [mul_zero]
        rcases not_and_or.1 ht with h0 | h2
        · refine (EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)) ?_).trans (deriv_const _ _)
          filter_upwards [eventually_lt_nhds
            (show t < 1 / (n + 2 : ℝ) from lt_of_le_of_lt (not_lt.1 h0) (by positivity))] with s hs
          rw [lt_div_iff₀ (by positivity)] at hs
          rcases le_total s 0 with h1 | h1
          · simp [hη, Real.smoothTransition.zero_of_nonpos
              (mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ n + 2) h1)]
          · simp [hη, hd0 s (abs_le.2 ⟨by nlinarith, by linarith⟩)]
        · have h2' : (3 / 2 : ℝ) < t := by linarith [not_lt.1 h2]
          refine (EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)) ?_).trans (deriv_const _ _)
          filter_upwards [eventually_gt_nhds h2'] with s hs
          have : ∀ m : ℝ, 2 ≤ m → plateau m s = 0 := fun m hm =>
            plateau_eq_zero (le_abs.2 (Or.inl (by nlinarith)))
          simp [hη, d, this 2 le_rfl, this (n + 2) (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])]
    have h' : (R n - R 0) • q = 0 := by
      have h00 : (0 : ℕ) + (2 : ℝ) = 2 := by simp
      rw [hR, ← integral_sub (hint n) (hint 0), ← integral_smul_const]
      simp only [Nat.cast_zero, zero_add]
      simp only [Pi.zero_apply, smul_zero, integral_zero, zero_eq_neg] at h
      refine Eq.trans (integral_congr_ae (ae_of_all _ fun p => ?_)) h
      show _ = (_ + _ * η p.1) • q
      rw [hw η hηd p, hder, sub_mul]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h').resolve_right hq)
  have hlim : Tendsto (fun n : ℕ => ∫ p, plateau (n + 2) p.1 • g p ∂ν) atTop (𝓝 0) := by
    obtain ⟨hi, -, -⟩ := hg _ (hm _ (contDiff_plateau 1)) (hcs _ fun t ht =>
      plateau_eq_zero (by rwa [one_mul]))
    have hi' : ∀ n : ℕ, Integrable (fun p => plateau (n + 2) p.1 • g p) ν := fun n =>
      (hg _ (hm _ (contDiff_plateau _)) (hcs _ (hsupp n))).1
    rw [← integral_zero (ℝ × T3) ℍ[ℝ] (μ := ν)]
    refine tendsto_integral_of_dominated_convergence (fun p => ‖plateau 1 p.1 • g p‖)
      (fun n => (hi' n).1) hi.norm (fun n => ae_of_all _ fun p => ?_) ?_
    · rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      rcases le_total |p.1| 1 with h1 | h1
      · rw [plateau_eq_one (m := 1) (by rwa [one_mul]), abs_one]
        gcongr
        exact abs_plateau_le _ _
      · rw [plateau_eq_zero (m := (n : ℝ) + 2), abs_zero, zero_mul]
        · positivity
        · rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < n + 2)]; nlinarith
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 frameVolume_cylinder_slice] with p hp
      have hp0 : 0 < |p.1| := abs_pos.2 hp
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / |p.1|)
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn => ?_⟩)
      show 0 = _ • _
      rw [plateau_eq_zero, zero_smul]
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < n + 2)]
      rw [div_lt_iff₀ hp0] at hN
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
  have hR0 : R 0 = 0 := by
    have h := tendsto_nhds_unique (hlim.congr fun n => (hL n).trans (by rw [hconst n]))
      tendsto_const_nhds
    simpa [hq] using h.symm
  -- a plateau falls from one to zero in positive time
  obtain ⟨c, hc, hc'⟩ := exists_deriv_eq_slope (plateau 2) (show (1 / 4 : ℝ) < 3 / 2 by norm_num)
    (contDiff_plateau 2).continuous.continuousOn
    ((contDiff_plateau 2).differentiable (by simp)).differentiableOn
  have hG : Continuous fun p : ℝ × T3 => min 0 (deriv (plateau 2) (max p.1 0)) := by
    have := (contDiff_plateau 2).continuous_deriv (n := ∞) (by simp)
    fun_prop
  have hsign : ∀ p : ℝ × T3,
      deriv (plateau 2) p.1 * (if 0 < p.1 ∧ p.1 < 2 then (1 : ℝ) else 0) ≤ 0 := by
    intro p
    split_ifs with h
    · simpa using deriv_plateau_nonpos two_pos h.1
    · simp
  have h0 := (integral_eq_zero_iff_of_nonneg (fun p => neg_nonneg.2 (hsign p))
    (by simpa using (hint 0).neg)).1 (by
      rw [integral_neg]
      simpa [hR] using hR0)
  have hzero : (fun p : ℝ × T3 => min 0 (deriv (plateau 2) (max p.1 0))) =ᵐ[ν] fun _ => 0 := by
    filter_upwards [h0] with p hp
    simp only [Pi.zero_apply, neg_eq_zero, mul_eq_zero] at hp
    rcases le_or_gt p.1 0 with h1 | h1
    · rw [max_eq_right h1, deriv_plateau_eq_zero two_pos (Or.inr (by norm_num))]
      simp
    · rw [max_eq_left h1.le]
      rcases hp with hp | hp
      · simp [hp]
      · have : 2 ≤ p.1 := by
          by_contra hlt
          simp [h1, not_le.1 hlt] at hp
        rw [deriv_plateau_eq_zero two_pos (Or.inl (by linarith)), min_self]
  have h1 := congrFun ((hG.ae_eq_iff_eq _ continuous_const).1 hzero) (c, proj 0)
  rw [max_eq_left (by linarith [hc.1] : (0 : ℝ) ≤ c), hc',
    plateau_eq_zero (t := 3 / 2) (by norm_num),
    plateau_eq_one (t := 1 / 4) (by norm_num [abs_le])] at h1
  norm_num at h1

end Step

/-- A form that jumps in time is not a connection of order one: it has no weak time derivative. -/
theorem step_notMem_cylinderConnectionSpace
    {B B' : SingularConnection (isLocalFrameOn_torusFrame (d := 3)) (fun _ _ => 0) 1}
    (A₀ : InterpolatingConnection (isLocalFrameOn_torusFrame (d := 3)) (fun _ _ => 0) 1 B B')
    (hA₀ : ∀ a, A₀.form a = 0) (q : ℍ[ℝ]) (hq : q ≠ 0) :
    (fun (_ : Fin 4) (p : ℝ × FlatTorus 3) => if 0 < p.1 ∧ p.1 < 2 then q else 0) ∉
      cylinderConnectionsNear A₀ := by
  rintro ⟨-, -, S, hS, -⟩
  exact not_isWeakFrameDeriv_step q hq _
    (by simpa only [hA₀, sub_zero] using hS 0 fun _ => 1)

/-- The same form is a connection of order zero: it is square integrable. -/
theorem step_mem_cylinderConnectionSpace :
    (fun (_ : Fin 4) (p : ℝ × T3) => if 0 < p.1 ∧ p.1 < 2 then qi 1 else 0) ∈
      cylinderConnectionsNear (trivialSegment 0) := by
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡 3) (M := T3)
  have := isLocallyFiniteMeasure_frameVolume (isLocalFrameOn_cylinderFrame torusHe)
  refine ⟨fun a => ae_of_all _ fun p => ?_, fun J => ?_⟩
  · dsimp only
    split_ifs <;> simp [qi_components]
  · simp only [trivialSegment_form, sub_zero]
    have hs : MeasurableSet {p : ℝ × T3 | 0 < p.1 ∧ p.1 < 2} :=
      (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_const)
    refine (MemLp.indicator hs (memLp_indicator_const 2
      (isCompact_Icc (a := (0 : ℝ)) (b := 2) |>.prod (isCompact_univ (X := T3))).measurableSet
      (qi 1) (Or.inr ((isCompact_Icc (a := (0 : ℝ)) (b := 2)).prod
        (isCompact_univ (X := T3))).measure_lt_top.ne))).ae_eq (ae_of_all _ fun p => ?_)
    by_cases h : 0 < p.1 ∧ p.1 < 2
    · simp [h, h.1.le, h.2.le]
    · simp [h]

/-- The interpolating connection is itself a point of order zero of its affine space. -/
theorem form_mem_cylinderConnectionSpace
    {B B' : SingularConnection (isLocalFrameOn_torusFrame (d := 3)) (fun _ _ => 0) 0}
    (A₀ : InterpolatingConnection (isLocalFrameOn_torusFrame (d := 3)) (fun _ _ => 0) 0 B B') :
    A₀.form ∈ cylinderConnectionsNear A₀ :=
  (cylinderConnectionSpace_basic A₀).1

/-! ### Self-dual parts and the perturbed equation -/

/-- The electric and magnetic components of the self-dual part. -/
theorem selfDualPart_components (θ : Fin 4 → Fin 4 → ℍ[ℝ]) (k : Fin 3) :
    selfDualPart θ 0 k.succ = selfDualComponent θ k ∧
      selfDualPart θ k.succ 0 = -selfDualComponent θ k ∧
      selfDualPart θ (k + 1).succ (k + 2).succ = selfDualComponent θ k ∧
      selfDualPart θ (k + 2).succ (k + 1).succ = -selfDualComponent θ k ∧
      selfDualPart θ k.succ k.succ = 0 ∧ selfDualPart θ 0 0 = 0 := by
  simp only [selfDualPart, Fin.cons_succ, Fin.cons_zero]
  fin_cases k <;> simp

/-- The form is determined by its electric components. -/
theorem selfDualPart_eq_iff (θ η : Fin 4 → Fin 4 → ℍ[ℝ]) :
    selfDualPart θ = selfDualPart η ↔ ∀ k, selfDualComponent θ k = selfDualComponent η k := by
  constructor
  · intro h k
    rw [← (selfDualPart_components θ k).1, h, (selfDualPart_components η k).1]
  · intro h
    simp only [selfDualPart, funext h]

/-- The self-dual part vanishes with its electric components. -/
theorem selfDualPart_eq_zero {θ : Fin 4 → Fin 4 → ℍ[ℝ]} (h : selfDualComponent θ = 0) :
    selfDualPart θ = 0 := by
  funext a b
  refine Fin.cases (Fin.cases ?_ (fun j => ?_) b) (fun i => Fin.cases ?_ (fun j => ?_) b) a <;>
    simp [selfDualPart, h]

/-- The component on `e₁ ∧ e₂` is the electric one on `dt ∧ e₀`. -/
theorem selfDualPart_magnetic (θ : Fin 4 → Fin 4 → ℍ[ℝ]) :
    selfDualPart θ 2 3 = selfDualComponent θ 0 :=
  (selfDualPart_components θ 0).2.2.1

/-- The projection is idempotent. -/
theorem selfDualPart_idem (θ : Fin 4 → Fin 4 → ℍ[ℝ]) :
    selfDualPart (selfDualPart θ) = selfDualPart θ := by
  refine (selfDualPart_eq_iff _ _).2 fun k => ?_
  rw [selfDualComponent, (selfDualPart_components θ k).1, (selfDualPart_components θ k).2.2.1]
  ext <;> simp <;> ring

/-- The two-form `q dt ∧ e₀ + s e₁ ∧ e₂`. -/
def twoForm (q s : ℍ[ℝ]) : Fin 4 → Fin 4 → ℍ[ℝ] := fun a b =>
  if a = 0 ∧ b = 1 then q else if a = 1 ∧ b = 0 then -q
  else if a = 2 ∧ b = 3 then s else if a = 3 ∧ b = 2 then -s else 0

/-- It fixes `dt ∧ e₀ + e₁ ∧ e₂` and kills `dt ∧ e₀ - e₁ ∧ e₂`. -/
theorem selfDualPart_orientation (q : ℍ[ℝ]) :
    selfDualPart (twoForm q q) = twoForm q q ∧ selfDualPart (twoForm q (-q)) = 0 := by
  constructor
  · funext a b
    refine Fin.cases (Fin.cases ?_ (fun j => ?_) b) (fun i => Fin.cases ?_ (fun j => ?_) b) a <;>
      simp only [selfDualPart, Fin.cons_zero, Fin.cons_succ] <;>
      first
        | (fin_cases i <;> fin_cases j <;>
            simp [selfDualComponent, twoForm, ← two_smul ℝ, smul_smul])
        | (fin_cases i <;> simp [selfDualComponent, twoForm, ← two_smul ℝ, smul_smul])
        | (fin_cases j <;> simp [selfDualComponent, twoForm, ← two_smul ℝ, smul_smul])
        | simp [twoForm]
  · refine selfDualPart_eq_zero (funext fun k => ?_)
    fin_cases k <;> simp [selfDualComponent, twoForm]

/-- The perturbation term of the identity field at a point is the self-dual part of `dt ∧ B` at
that time and point. -/
theorem cylinderPerturbationTerm_id (A : Fin 4 → ℝ × T3 → ℍ[ℝ]) (p : ℝ × T3) (k : Fin 3) :
    cylinderPerturbationTerm (fun B => B) A p 0 k.succ = (2⁻¹ : ℝ) • A k.succ p ∧
      cylinderPerturbationTerm (fun B => B) A p (k + 1).succ (k + 2).succ =
        (2⁻¹ : ℝ) • A k.succ p := by
  constructor
  · rw [cylinderPerturbationTerm, (selfDualPart_components _ k).1, selfDualComponent_dtWedge]
  · rw [cylinderPerturbationTerm, (selfDualPart_components _ k).2.2.1, selfDualComponent_dtWedge]

/-- A form whose components on `dt ∧ e₀` and `e₁ ∧ e₂` agree keeps them. -/
theorem selfDualPart_eq_self :
    ∀ θ : Fin 4 → Fin 4 → ℍ[ℝ], θ 0 1 = θ 2 3 → selfDualPart θ 0 1 = θ 0 1 := fun θ h => by
  show selfDualPart θ 0 (0 : Fin 3).succ = θ 0 1
  rw [(selfDualPart_components θ 0).1, selfDualComponent]
  show (2⁻¹ : ℝ) • (θ 0 1 + θ 2 3) = θ 0 1
  rw [← h, ← two_smul ℝ, smul_smul]
  norm_num

/-- For the identity field the term has the component `B₀ / 2` on `dt ∧ e₀`. -/
theorem cylinderPerturbationTerm_sign :
    ∀ A : Fin 4 → ℝ × PUnit → ℍ[ℝ],
      cylinderPerturbationTerm (fun B => B) A (0, PUnit.unit) 0 1 =
        (2⁻¹ : ℝ) • A 1 (0, PUnit.unit) := fun A => by
  show cylinderPerturbationTerm (fun B => B) A (0, PUnit.unit) 0 (0 : Fin 3).succ = _
  rw [cylinderPerturbationTerm, (selfDualPart_components _ 0).1, selfDualComponent_dtWedge]
  rfl

/-- The equation has three independent components, those on `dt ∧ e k`. -/
theorem solvesPerturbedASD_iff (V : (Fin 3 → T3 → ℍ[ℝ]) → Fin 3 → T3 → ℍ[ℝ])
    (A : Fin 4 → ℝ × T3 → ℍ[ℝ]) :
    SolvesPerturbedASD torusHe V A ↔ ∃ D : Fin 4 → Fin 4 → ℝ × T3 → ℍ[ℝ],
      (∀ a b, IsWeakFrameDeriv (isLocalFrameOn_cylinderFrame torusHe) a (A b) (D a b)) ∧
        ∀ j, ∀ᵐ p ∂frameVolume (cylinderFrame (torusFrame (d := 3))),
          selfDualComponent (cylinderCurvature torusHe A D p) j +
            (2⁻¹ : ℝ) • V (fun i x => A i.succ (p.1, x)) j p.2 = 0 := by
  refine exists_congr fun D => and_congr_right fun _ => ⟨fun h j => ?_, fun h a b => ?_⟩
  · filter_upwards [h 0 j.succ] with p hp
    rwa [(selfDualPart_components _ j).1, cylinderPerturbationTerm,
      (selfDualPart_components _ j).1, selfDualComponent_dtWedge] at hp
  · filter_upwards [ae_all_iff.2 h] with p hp
    have hp' : ∀ j, selfDualComponent (cylinderCurvature torusHe A D p) j =
        -selfDualComponent (dtWedge fun i => V (fun j x => A j.succ (p.1, x)) i p.2) j := by
      intro j
      rw [selfDualComponent_dtWedge]
      exact eq_neg_of_add_eq_zero_left (hp j)
    refine Fin.cases (Fin.cases ?_ (fun j => ?_) b) (fun i => Fin.cases ?_ (fun j => ?_) b) a <;>
      simp [cylinderPerturbationTerm, selfDualPart, hp'] <;> split_ifs <;> simp

/-- A solution for a vanishing perturbation is an anti-self-dual connection: the self-dual part
of its curvature vanishes. -/
theorem isPerturbedASD_geometricData_iff (k : ℕ) (π : (geometricData k).PerturbationSpace)
    (A : Fin 4 → ℝ × T3 → ℍ[ℝ]) :
    IsPerturbedASD (geometricData k) π A ↔ ∃ D : Fin 4 → Fin 4 → ℝ × T3 → ℍ[ℝ],
      (∀ a b, IsWeakFrameDeriv (isLocalFrameOn_cylinderFrame torusHe) a (A b) (D a b)) ∧
        ∀ j, ∀ᵐ p ∂frameVolume (cylinderFrame (torusFrame (d := 3))),
          selfDualComponent (cylinderCurvature torusHe A D p) j = 0 := by
  simp only [IsPerturbedASD, solvesPerturbedASD_iff, formalGradient_geometricData, Pi.zero_apply,
    smul_zero, add_zero]

/-- On a constant trajectory the equation of a field says that the field takes the value `-∗F`
of the connection: twice the electric part of the curvature is the commutator. -/
theorem solvesPerturbedASD_constTrajectory_iff (V : (Fin 3 → T3 → ℍ[ℝ]) → Fin 3 → T3 → ℍ[ℝ])
    (b : Fin 3 → ℍ[ℝ]) (hb : ∀ i, (b i).re = 0) :
    SolvesPerturbedASD torusHe V (constTrajectory b hb).form ↔
      ∀ j, ∀ᵐ p ∂frameVolume (cylinderFrame (torusFrame (d := 3))),
        ⁅b (j + 1), b (j + 2)⁆ + V (constForm b) j p.2 = 0 := by
  obtain ⟨hw, hF⟩ := selfDualComponent_curvature_constTrajectory b hb
  have hs : ∀ t : ℝ, (fun i x => (constTrajectory b hb).form (Fin.succ i) (t, x)) = constForm b :=
    fun t => funext fun i => funext fun x => by rw [constTrajectory_component]; rfl
  simp only [solvesPerturbedASD_iff, hs]
  constructor
  · rintro ⟨D, hD, h⟩ j
    filter_upwards [h j, ae_all_iff.2 fun a => ae_all_iff.2 fun c => (hD a c).ae_eq (hw a c)]
      with p hp hDp
    have hcur : cylinderCurvature torusHe (constTrajectory b hb).form D p =
        cylinderCurvature torusHe (constTrajectory b hb).form (fun _ _ => 0) p := by
      funext a c
      simp [cylinderCurvature, hDp]
    rw [hcur, hF p j, ← smul_add] at hp
    exact (smul_eq_zero_iff_right (by norm_num)).1 hp
  · refine fun h => ⟨fun _ _ => 0, hw, fun j => ?_⟩
    filter_upwards [h j] with p hp
    rw [hF p j, ← smul_add, hp, smul_zero]

/-- The constant trajectory at a constant connection solves the equation exactly when its
components commute. -/
theorem isPerturbedASD_constTrajectory_iff (k : ℕ) (π : (geometricData k).PerturbationSpace)
    (b : Fin 3 → ℍ[ℝ]) (hb : ∀ i, (b i).re = 0) :
    IsPerturbedASD (geometricData k) π (constTrajectory b hb).form ↔
      ∀ j : Fin 3, ⁅b (j + 1), b (j + 2)⁆ = 0 := by
  rw [IsPerturbedASD, solvesPerturbedASD_constTrajectory_iff]
  simp [formalGradient_geometricData]

/-- A constant connection as a point of `C_k` of the torus. -/
abbrev constPoint (b : Fin 3 → ℍ[ℝ]) (hb : ∀ i, (b i).re = 0) (k : ℕ) :
    SingularConnection torusHe (constForm 0) k :=
  ⟨constForm b, mem_singularConnections_const b hb k⟩

/-- **Degenerate case.**  The constant trajectory at a zero of `∗F + V` gives a point of the
solutions from that connection to itself, whatever the field does elsewhere. -/
theorem constTrajectory_mem_perturbedSolutionClasses (k : ℕ)
    (V : (Fin 3 → T3 → ℍ[ℝ]) → Fin 3 → T3 → ℍ[ℝ]) (b : Fin 3 → ℍ[ℝ]) (hb : ∀ i, (b i).re = 0)
    (hV : ∀ j x, ⁅b (j + 1), b (j + 2)⁆ + V (constForm b) j x = 0) :
    referenceClass torusHe (constTrajectory b hb) k ∈
      perturbedSolutionClasses (B := constPoint b hb k) (B' := constPoint b hb k) V
        (constTrajectory b hb) := by
  refine ⟨_, rfl, ae_of_all _ fun t => ?_,
    (solvesPerturbedASD_constTrajectory_iff V b hb).2 fun j => ae_of_all _ fun p => hV j p.2⟩
  convert mem_singularConnections_const b hb k using 1
  funext i x
  show (constTrajectory b hb).form i.succ (t, x) = b i
  rw [constTrajectory_component]
  rfl

/-- The constant trajectory at a flat constant connection is a point of its moduli space. -/
theorem constTrajectory_mem_moduliSpace (k : ℕ) (π : (geometricData k).PerturbationSpace)
    (r : Fin 3 → ℝ) :
    referenceClass torusHe (constTrajectory (fun i => qi (r i)) fun _ => rfl) k ∈
      moduliSpace (geometricData k) π (B := constPoint (fun i => qi (r i)) (fun _ => rfl) k)
        (B' := constPoint (fun i => qi (r i)) (fun _ => rfl) k)
        (constTrajectory (fun i => qi (r i)) fun _ => rfl) := by
  refine constTrajectory_mem_perturbedSolutionClasses k _ _ _ fun j x => ?_
  rw [formalGradient_geometricData]
  ext <;> simp [Ring.lie_def, qi_components] <;> ring

/-- The derivative along the fields of the cylinder of a function of time, with the divergence
term of integration by parts, which vanishes. -/
theorem frameDeriv_time (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (a : Fin 4) (p : ℝ × T3) :
    frameDeriv (cylinderFrame (torusFrame (d := 3))) a (fun p : ℝ × T3 => h p.1) p +
      frameDivergence (isLocalFrameOn_cylinderFrame torusHe) a p * h p.1 =
        if a = 0 then deriv h p.1 else 0 := by
  have hd : frameDivergence (isLocalFrameOn_cylinderFrame torusHe) a p = 0 := by
    simp [frameDivergence, structureFunction_cylinderFrame_torus]
  rw [hd, zero_mul, add_zero, frameDeriv, show (fun p : ℝ × T3 => h p.1) = h ∘ Prod.fst from rfl,
    mfderiv_comp p (hh.contMDiff.mdifferentiableAt (by simp)) mdifferentiableAt_fst, mfderiv_fst,
    mfderiv_eq_fderiv]
  refine Fin.cases ?_ (fun i => ?_) a
  · rw [if_pos rfl]
    exact fderiv_apply_one_eq_deriv
  · rw [if_neg (Fin.succ_ne_zero i)]
    exact map_zero (fderiv ℝ h p.1)

/-- A smooth function of time with compact support is a test function on the cylinder. -/
theorem hasCompactSupport_time {h : ℝ → ℝ} (hh : HasCompactSupport h) :
    HasCompactSupport fun p : ℝ × T3 => h p.1 :=
  HasCompactSupport.intro (hh.isCompact.prod (isCompact_univ (X := T3))) fun p hp => by
    simp only [mem_prod, mem_univ, and_true] at hp
    exact image_eq_zero_of_notMem_tsupport hp

/-- The derivative of a test function of time has integral zero on the cylinder. -/
theorem integral_deriv_time (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    ∫ p : ℝ × T3, deriv h p.1 ∂frameVolume (cylinderFrame (torusFrame (d := 3))) = 0 := by
  obtain ⟨-, -, he⟩ := InstantonFloer.weakDeriv_const 0 (1 : ℍ[ℝ]) (fun p => h p.1)
    (hh.contMDiff.comp contMDiff_fst) (hasCompactSupport_time hc)
  simp only [frameDeriv_time h hh, if_true, Pi.zero_apply, smul_zero, integral_zero] at he
  rw [integral_smul_const, zero_eq_neg] at he
  simpa using he

/-- The volume of the cylinder over the torus is invariant under the translations in time. -/
theorem integral_time_sub (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) (s : ℝ) :
    ∫ p : ℝ × T3, h (p.1 - s) ∂frameVolume (cylinderFrame (torusFrame (d := 3))) =
      ∫ p : ℝ × T3, h p.1 ∂frameVolume (cylinderFrame (torusFrame (d := 3))) := by
  have := isLocallyFiniteMeasure_frameVolume (isLocalFrameOn_cylinderFrame torusHe)
  set G : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, h u with hG
  have hGd : ∀ t, HasDerivAt G (h t) t := fun t =>
    (hh.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hGs : ContDiff ℝ ∞ G := contDiff_infty_iff_deriv.2
    ⟨fun t => (hGd t).differentiableAt, by rwa [funext fun t => (hGd t).deriv]⟩
  have hs : ContDiff ℝ ∞ fun t : ℝ => t - s := contDiff_id.sub contDiff_const
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have hzero : ∀ t, R < |t| → h t = 0 := fun t ht => image_eq_zero_of_notMem_tsupport fun hm => by
    have := hR hm
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
    linarith
  have hH : HasCompactSupport fun t => G t - G (t - s) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -(|R| + |s|)) (b := |R| + |s|))
      fun t ht => ?_
    simp only [hG]
    rw [intervalIntegral.integral_interval_sub_left (hh.continuous.intervalIntegrable _ _)
      (hh.continuous.intervalIntegrable _ _)]
    refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => hzero u ?_).trans
      intervalIntegral.integral_zero
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    have := abs_le.1 (le_refl |s|)
    have := le_abs_self R
    rcases ht with ht | ht
    · have : u < -|R| := by rcases mem_uIcc.1 hu with hu | hu <;> linarith
      rw [abs_of_nonpos (by linarith [abs_nonneg R])]
      linarith
    · have : |R| < u := by rcases mem_uIcc.1 hu with hu | hu <;> linarith
      rw [abs_of_nonneg (by linarith [abs_nonneg R])]
      linarith
  have h0 := integral_deriv_time _ (hGs.sub (hGs.comp hs)) hH
  have hd : ∀ t, deriv (fun t => G t - G (t - s)) t = h t - h (t - s) := fun t =>
    ((hGd t).sub (((hGd (t - s)).comp_sub_const t s))).deriv
  have hi : ∀ c : ℝ, Integrable (fun p : ℝ × T3 => h (p.1 - c))
      (frameVolume (cylinderFrame (torusFrame (d := 3)))) := fun c =>
    (hh.continuous.comp (continuous_fst.sub continuous_const)).integrable_of_hasCompactSupport
      (hasCompactSupport_time (hc.comp_homeomorph (Homeomorph.subRight c)))
  simp only [Function.comp_def, hd] at h0
  rw [integral_sub (by simpa using hi 0) (hi s), sub_eq_zero] at h0
  exact h0.symm

theorem norm_lie_le (y z : ℍ[ℝ]) : ‖⁅y, z⁆‖ ≤ 2 * (‖y‖ * ‖z‖) := by
  rw [Ring.lie_def]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  linarith [mul_comm ‖y‖ ‖z‖]

/-- The terms of the curvature beside the commutator of the constant connection are at most a
multiple of `m (ε + s²/ε + s²)`, for a square integrable deviation `s`. -/
theorem norm_remainder_le {u v m L B s ε : ℝ} (hm : 0 ≤ m) (hu : |u| ≤ L * m) (hv : |v| ≤ m)
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hε : 0 < ε) {x₀ x₁ x₂ x₃ b₁ b₂ b₃ : ℍ[ℝ]} (h₀ : ‖x₀‖ ≤ s)
    (h₁ : ‖x₁‖ ≤ s) (h₂ : ‖x₂‖ ≤ s) (h₃ : ‖x₃‖ ≤ s) (g₁ : ‖b₁‖ ≤ B) (g₂ : ‖b₂‖ ≤ B)
    (g₃ : ‖b₃‖ ≤ B) :
    ‖u • x₁ - v • (⁅x₀, x₁ + b₁⁆ + (⁅x₂, b₃⁆ + ⁅b₂, x₃⁆ + ⁅x₂, x₃⁆))‖ ≤
      (L + 6 * B + 4) * ε * m + ((L + 6 * B + 4) / (4 * ε) + (L + 6 * B + 4)) * (m * s ^ 2) := by
  have hs : 0 ≤ s := (norm_nonneg _).trans h₀
  have e₀ : ‖⁅x₀, x₁ + b₁⁆‖ ≤ 2 * (s * (s + B)) := (norm_lie_le _ _).trans (by
    gcongr
    exact (norm_add_le _ _).trans (add_le_add h₁ g₁))
  have e₂ : ‖⁅x₂, b₃⁆‖ ≤ 2 * (s * B) := (norm_lie_le _ _).trans (by gcongr)
  have e₃ : ‖⁅b₂, x₃⁆‖ ≤ 2 * (B * s) := (norm_lie_le _ _).trans (by gcongr)
  have e₄ : ‖⁅x₂, x₃⁆‖ ≤ 2 * (s * s) := (norm_lie_le _ _).trans (by gcongr)
  have e : ‖⁅x₀, x₁ + b₁⁆ + (⁅x₂, b₃⁆ + ⁅b₂, x₃⁆ + ⁅x₂, x₃⁆)‖ ≤ 6 * B * s + 4 * s ^ 2 := by
    refine (norm_add_le _ _).trans ((add_le_add e₀
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add e₂ e₃)) e₄))).trans
        (le_of_eq ?_))
    ring
  have hamgm : s ≤ ε + s ^ 2 / (4 * ε) := by
    have h : ε + s ^ 2 / (4 * ε) - s = (s - 2 * ε) ^ 2 / (4 * ε) := by
      field_simp
      ring
    have : 0 ≤ (s - 2 * ε) ^ 2 / (4 * ε) := by positivity
    linarith
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc |u| * ‖x₁‖ + |v| * ‖⁅x₀, x₁ + b₁⁆ + (⁅x₂, b₃⁆ + ⁅b₂, x₃⁆ + ⁅x₂, x₃⁆)‖
      ≤ L * m * s + m * (6 * B * s + 4 * s ^ 2) := by gcongr
    _ ≤ (L + 6 * B + 4) * (m * s) + (L + 6 * B + 4) * (m * s ^ 2) := by
        have : 0 ≤ 4 * (m * s) + (L + 6 * B) * (m * s ^ 2) := by positivity
        linarith
    _ ≤ (L + 6 * B + 4) * (m * (ε + s ^ 2 / (4 * ε))) + (L + 6 * B + 4) * (m * s ^ 2) := by gcongr
    _ = _ := by ring

/-- A plateau is supported in a bounded interval. -/
theorem hasCompactSupport_plateau {m : ℝ} (hm : 0 < m) : HasCompactSupport (plateau m) :=
  HasCompactSupport.intro (isCompact_Icc (a := -(2 / m)) (b := 2 / m)) fun t ht => by
    refine plateau_eq_zero ?_
    by_contra hlt
    rw [not_le, abs_mul, abs_of_pos hm, ← lt_div_iff₀' hm, abs_lt] at hlt
    exact ht ⟨hlt.1.le, hlt.2.le⟩

theorem plateau_mem_Icc (m t : ℝ) : plateau m t ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (le_abs_self _).trans (abs_plateau_le _ t)⟩

/-- The narrow plateau and its derivative are bounded by the wide one. -/
theorem exists_plateau_le : ∃ L, 0 ≤ L ∧ ∀ t, |plateau 1 t| ≤ plateau (1 / 2) t ∧
    |deriv (plateau 1) t| ≤ L * plateau (1 / 2) t := by
  obtain ⟨L, hL⟩ :=
    ((contDiff_plateau 1).continuous_deriv (by simp)).bounded_above_of_compact_support
      (hasCompactSupport_plateau one_pos).deriv
  refine ⟨|L|, abs_nonneg L, fun t => ?_⟩
  rcases le_or_gt |t| 2 with ht | ht
  · rw [plateau_eq_one (m := 1 / 2) (by rw [abs_mul]; norm_num; linarith), mul_one]
    exact ⟨abs_plateau_le _ t,
      ((Real.norm_eq_abs _).symm.le.trans (hL t)).trans (le_abs_self L)⟩
  · have h0 : plateau 1 =ᶠ[nhds t] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds ht] with u hu
      exact plateau_eq_zero (by rw [one_mul]; exact hu.le)
    rw [h0.deriv_eq, h0.eq_of_nhds]
    have h := (plateau_mem_Icc (1 / 2) t).1
    simp only [one_div] at h ⊢
    simp [h, mul_nonneg (abs_nonneg L) h]

/-- Where the equation holds for a field with the constant value `v`, testing it with the
translate of a plateau bounds its failure at the constant end by the deviation there. -/
theorem exists_norm_smul_lie_le (b : Fin 3 → ℍ[ℝ]) (v : ℍ[ℝ]) (j : Fin 3)
    (A : Fin 4 → ℝ × T3 → ℍ[ℝ]) (D : Fin 4 → Fin 4 → ℝ × T3 → ℍ[ℝ])
    (hD : ∀ a c, IsWeakFrameDeriv (isLocalFrameOn_cylinderFrame torusHe) a (A c) (D a c))
    (hF : ∀ᵐ p ∂frameVolume (cylinderFrame (torusFrame (d := 3))),
      selfDualComponent (cylinderCurvature torusHe A D p) j + (2⁻¹ : ℝ) • v = 0)
    (hS : Integrable (fun p => (∑ i, ‖A i p - (Fin.cons 0 b : Fin 4 → ℍ[ℝ]) i‖) ^ 2)
      (frameVolume (cylinderFrame (torusFrame (d := 3))))) :
    ∃ K, 0 ≤ K ∧ ∀ (n : ℕ) (ε : ℝ), 0 < ε →
      ‖(∫ p : ℝ × T3, plateau 1 p.1 ∂frameVolume (cylinderFrame (torusFrame (d := 3)))) •
          (⁅b (j + 1), b (j + 2)⁆ + v)‖ ≤
        K * ε *
          ∫ p : ℝ × T3, plateau (1 / 2) p.1 ∂frameVolume (cylinderFrame (torusFrame (d := 3))) +
          (K / (4 * ε) + K) * ∫ p : ℝ × T3, plateau (1 / 2) (p.1 - n) *
            (∑ i, ‖A i p - (Fin.cons 0 b : Fin 4 → ℍ[ℝ]) i‖) ^ 2
              ∂frameVolume (cylinderFrame (torusFrame (d := 3))) := by
  obtain ⟨L, hL0, hle⟩ := exists_plateau_le
  have hB0 : 0 ≤ ∑ i, ‖b i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  refine ⟨L + 6 * (∑ i, ‖b i‖) + 4, by positivity, fun n ε hε => ?_⟩
  have := isLocallyFiniteMeasure_frameVolume (isLocalFrameOn_cylinderFrame torusHe)
  set ν := frameVolume (cylinderFrame (torusFrame (d := 3))) with hν
  set w : ℝ → ℝ := fun t => plateau 1 (t - n) with hw
  have hws : ContDiff ℝ ∞ w := (contDiff_plateau 1).comp (contDiff_id.sub contDiff_const)
  have hwc : HasCompactSupport w :=
    (hasCompactSupport_plateau one_pos).comp_homeomorph (Homeomorph.subRight (n : ℝ))
  have hwd : ∀ t, deriv w t = deriv (plateau 1) (t - n) := fun t => deriv_comp_sub_const _ _ _
  have hwi : Integrable (fun p : ℝ × T3 => w p.1) ν :=
    (hws.continuous.comp continuous_fst).integrable_of_hasCompactSupport
      (hasCompactSupport_time hwc)
  have hwi' : Integrable (fun p : ℝ × T3 => deriv w p.1) ν :=
    ((hws.continuous_deriv (by simp)).comp continuous_fst).integrable_of_hasCompactSupport
      (hasCompactSupport_time hwc.deriv)
  have hwk : ∀ a i, Integrable (fun p => w p.1 • D a i p) ν ∧
      Integrable (fun p => (if a = 0 then deriv w p.1 else 0) • A i p) ν ∧
      ∫ p, w p.1 • D a i p ∂ν = -∫ p, (if a = 0 then deriv w p.1 else 0) • A i p ∂ν := fun a i => by
    have h := hD a i (fun p => w p.1) (hws.contMDiff.comp contMDiff_fst)
      (hasCompactSupport_time hwc)
    simpa only [frameDeriv_time w hws] using h
  obtain ⟨i1, i1', e1⟩ := hwk 0 j.succ
  obtain ⟨i2, -, e2⟩ := hwk j.succ 0
  obtain ⟨i3, -, e3⟩ := hwk (j + 1).succ (j + 2).succ
  obtain ⟨i4, -, e4⟩ := hwk (j + 2).succ (j + 1).succ
  simp only [Fin.succ_ne_zero, if_false, if_true, zero_smul, integral_zero, neg_zero]
    at i1' e1 e2 e3 e4
  have k1 := i1.sub i2
  have k2 := k1.add i3
  have k3 := k2.sub i4
  have k4 := k3.add i1'
  have k5 := k4.add (hwi.smul_const (⁅b (j + 1), b (j + 2)⁆ + v))
  have k6 := k5.sub (hwi'.smul_const (b j))
  simp only [Pi.add_def, Pi.sub_def] at k1 k2 k3 k4 k5 k6
  have hψi : Integrable (fun p : ℝ × T3 => plateau (1 / 2) (p.1 - n) *
      (∑ i, ‖A i p - (Fin.cons 0 b : Fin 4 → ℍ[ℝ]) i‖) ^ 2) ν :=
    hS.bdd_mul (c := 1) (((contDiff_plateau _).continuous.comp
      (continuous_fst.sub continuous_const)).aestronglyMeasurable) (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs]; exact abs_plateau_le _ _)
  have hψn : Integrable (fun p : ℝ × T3 => plateau (1 / 2) (p.1 - n)) ν :=
    ((contDiff_plateau _).continuous.comp
      (continuous_fst.sub continuous_const)).integrable_of_hasCompactSupport
      (hasCompactSupport_time ((hasCompactSupport_plateau (by norm_num)).comp_homeomorph
        (Homeomorph.subRight (n : ℝ))))
  rw [← integral_time_sub (plateau 1) (contDiff_plateau 1) (hasCompactSupport_plateau one_pos) n,
    ← integral_time_sub (plateau (1 / 2)) (contDiff_plateau _)
      (hasCompactSupport_plateau (by norm_num)) n, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hψn.const_mul _) (hψi.const_mul _)]
  refine le_trans (le_of_eq ?_)
    ((norm_integral_le_integral_norm _).trans
      (integral_mono_ae k6.norm ((hψn.const_mul _).add (hψi.const_mul _)) ?_))
  · rw [integral_sub k5 (hwi'.smul_const _), integral_add k4 (hwi.smul_const _),
      integral_add k3 i1', integral_sub k2 i4, integral_add k1 i3, integral_sub i1 i2,
      e1, e2, e3, e4, integral_smul_const, integral_smul_const,
      integral_deriv_time w hws hwc, zero_smul]
    simp [hw]
    rfl
  · filter_upwards [hF] with p hp
    set c : Fin 4 → ℍ[ℝ] := Fin.cons 0 b with hc
    have hp' : D 0 j.succ p - D j.succ 0 p + ⁅A 0 p, A j.succ p⁆ +
        (D (j + 1).succ (j + 2).succ p - D (j + 2).succ (j + 1).succ p +
          ⁅A (j + 1).succ p, A (j + 2).succ p⁆) + v = 0 := by
      rw [selfDualComponent, ← smul_add] at hp
      have := (smul_eq_zero_iff_right (by norm_num)).1 hp
      simpa [cylinderCurvature, structureFunction_cylinderFrame_torus] using this
    have hgx : w p.1 • D 0 j.succ p - w p.1 • D j.succ 0 p + w p.1 • D (j + 1).succ (j + 2).succ p -
        w p.1 • D (j + 2).succ (j + 1).succ p + deriv w p.1 • A j.succ p +
        w p.1 • (⁅b (j + 1), b (j + 2)⁆ + v) - deriv w p.1 • b j =
        deriv w p.1 • (A j.succ p - c j.succ) -
          w p.1 • (⁅A 0 p - c 0, A j.succ p - c j.succ + b j⁆ +
          (⁅A (j + 1).succ p - c (j + 1).succ, b (j + 2)⁆ +
            ⁅b (j + 1), A (j + 2).succ p - c (j + 2).succ⁆ +
            ⁅A (j + 1).succ p - c (j + 1).succ, A (j + 2).succ p - c (j + 2).succ⁆)) := by
      rw [← sub_eq_zero]
      have := congrArg (fun z => w p.1 • z) hp'
      simp only [smul_zero] at this
      rw [← this]
      simp only [hc, Fin.cons_zero, Fin.cons_succ, sub_zero, Ring.lie_def, smul_add, smul_sub,
        sub_mul, mul_sub, sub_add_cancel]
      abel
    have hxS : ∀ i, ‖A i p - c i‖ ≤ ∑ i, ‖A i p - c i‖ := fun i =>
      Finset.single_le_sum (f := fun i => ‖A i p - c i‖) (fun i _ => norm_nonneg _)
        (Finset.mem_univ i)
    have hbS : ∀ i, ‖b i‖ ≤ ∑ i, ‖b i‖ := fun i =>
      Finset.single_le_sum (f := fun i => ‖b i‖) (fun i _ => norm_nonneg _) (Finset.mem_univ i)
    rw [hgx]
    exact norm_remainder_le (plateau_mem_Icc _ _).1 (by rw [hwd]; exact (hle _).2) (hle _).1
      hL0 hB0 hε (hxS _) (hxS _) (hxS _) (hxS _) (hbS _) (hbS _) (hbS _)

/-- The translates of a plateau test a fixed integrable function less and less. -/
theorem tendsto_integral_plateau_sub {f : ℝ × T3 → ℝ}
    (hf : Integrable f (frameVolume (cylinderFrame (torusFrame (d := 3))))) :
    Filter.Tendsto (fun n : ℕ => ∫ p : ℝ × T3, plateau (1 / 2) (p.1 - n) * f p
      ∂frameVolume (cylinderFrame (torusFrame (d := 3)))) Filter.atTop (nhds 0) := by
  have h := MeasureTheory.tendsto_integral_of_dominated_convergence
    (μ := frameVolume (cylinderFrame (torusFrame (d := 3))))
    (F := fun (n : ℕ) (p : ℝ × T3) => plateau (1 / 2) (p.1 - n) * f p) (f := fun _ => 0)
    (fun p => ‖f p‖)
    (fun n => (((contDiff_plateau _).continuous.comp
      (continuous_fst.sub continuous_const)).aestronglyMeasurable).mul hf.1)
    hf.norm (fun n => ae_of_all _ fun p => ?_) (ae_of_all _ fun p => ?_)
  · simpa using h
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_plateau_le _ _)
  · refine tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨⌈p.1 + 4⌉₊, fun n hn => ?_⟩)
    have hn' : p.1 + 4 ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.2 hn)
    have hψz : plateau (1 / 2) (p.1 - n) = 0 := plateau_eq_zero (by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonpos (by linarith)]
      linarith)
    show 0 = plateau (1 / 2) (p.1 - n) * f p
    rw [hψz, zero_mul]

/-- The solution classes of a field with constant values `v` from a constant connection to itself
are none unless `∗F + v` vanishes there: along the cylinder the equation cannot hold for a
connection that differs from the constant trajectory by a square integrable form. -/
theorem perturbedSolutionClasses_const_eq_empty {k : ℕ} (b v : Fin 3 → ℍ[ℝ]) (j : Fin 3)
    (hj : ⁅b (j + 1), b (j + 2)⁆ + v j ≠ 0)
    (B : SingularConnection (isLocalFrameOn_torusFrame (d := 3)) (fun _ _ => 0) k)
    (A₀ : InterpolatingCylinderConnection (torusFrame (d := 3)) B.1 B.1)
    (h₀ : A₀.form = fun a _ => (Fin.cons 0 b : Fin 4 → ℍ[ℝ]) a) :
    perturbedSolutionClasses (fun _ i _ => v i) A₀ = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  intro β hβ
  obtain ⟨⟨A, _, hA⟩, _, _, hsol⟩ := hβ
  obtain ⟨D, hD, hF⟩ := (solvesPerturbedASD_iff _ A).1 hsol
  have := isLocallyFiniteMeasure_frameVolume (isLocalFrameOn_cylinderFrame torusHe)
  have := isOpenPosMeasure_frameVolume (isLocalFrameOn_cylinderFrame torusHe)
  set ν := frameVolume (cylinderFrame (torusFrame (d := 3))) with hν
  have ha : ∀ i, MemLp (fun p => A i p - (Fin.cons 0 b : Fin 4 → ℍ[ℝ]) i) 2 ν := by
    intro i
    have h : MemLp (A i - A₀.form i) 2 ν := by
      cases k with
      | zero => exact hA fun _ => i
      | succ k => exact hA.1 fun _ => i
    rwa [h₀] at h
  have hS2 := (memLp_finsetSum Finset.univ fun i _ => (ha i).norm).integrable_sq
  obtain ⟨K, hK0, hbound⟩ := exists_norm_smul_lie_le b (v j) j A D hD (hF j) hS2
  have hpos : 0 < ∫ p : ℝ × T3, plateau 1 p.1 ∂ν :=
    ((contDiff_plateau 1).continuous.comp
      continuous_fst).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (hasCompactSupport_time (hasCompactSupport_plateau one_pos))
      (fun p => (plateau_mem_Icc _ _).1)
      (x := (0, proj 0)) (by simp [plateau_eq_one])
  refine (smul_ne_zero hpos.ne' hj) (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun δ hδ => ?_))
  set C : ℝ := ∫ p : ℝ × T3, plateau (1 / 2) p.1 ∂ν with hC
  have hC0 : 0 ≤ C := integral_nonneg fun p => (plateau_mem_Icc _ _).1
  have hε0 : 0 < δ / (K * C + 1) := by positivity
  have h := ge_of_tendsto' (((tendsto_integral_plateau_sub hS2).const_mul
    (K / (4 * (δ / (K * C + 1))) + K)).const_add (K * (δ / (K * C + 1)) * C))
    fun n => hbound n _ hε0
  rw [mul_zero, add_zero] at h
  refine h.trans ?_
  rw [zero_add, show K * (δ / (K * C + 1)) * C = K * C * δ / (K * C + 1) by ring,
    div_le_iff₀ (by positivity)]
  nlinarith

/-- **Degenerate case.**  The moduli space from a constant connection that is not flat to itself
is empty. -/
theorem moduliSpace_constTrajectory_eq_empty (k : ℕ) (π : (geometricData k).PerturbationSpace)
    (b : Fin 3 → ℍ[ℝ]) (hb : ∀ i, (b i).re = 0) (j : Fin 3) (hj : ⁅b (j + 1), b (j + 2)⁆ ≠ 0) :
    moduliSpace (geometricData k) π (B := constPoint b hb k) (B' := constPoint b hb k)
      (constTrajectory b hb) = ∅ := by
  have hV : (geometricData k).formalGradient π = fun _ => constForm 0 :=
    funext (formalGradient_geometricData k π)
  unfold InstantonFloer.moduliSpace
  rw [hV]
  exact perturbedSolutionClasses_const_eq_empty b 0 j (by simpa using hj) (constPoint b hb k) _
    (funext (constTrajectory_component b hb))

/-- The moduli space from a constant connection to itself has a point exactly when the connection
is flat, a critical point of the functional. -/
theorem moduliSpace_constTrajectory_nonempty_iff (k : ℕ) (π : (geometricData k).PerturbationSpace)
    (b : Fin 3 → ℍ[ℝ]) (hb : ∀ i, (b i).re = 0) :
    (moduliSpace (geometricData k) π (B := constPoint b hb k) (B' := constPoint b hb k)
      (constTrajectory b hb)).Nonempty ↔ ∀ j : Fin 3, ⁅b (j + 1), b (j + 2)⁆ = 0 := by
  refine ⟨fun h j => by_contra fun hj => h.ne_empty
    (moduliSpace_constTrajectory_eq_empty k π b hb j hj), fun h => ⟨_,
      constTrajectory_mem_perturbedSolutionClasses k _ b hb fun j x => ?_⟩⟩
  rw [formalGradient_geometricData, h j]
  exact add_zero _

/-- That the slices lie in `C_k` is no restriction on smooth representatives over the closed
manifold: every slice of such a connection does. -/
theorem slice_mem_singularConnections (k : ℕ) (A : Fin 4 → ℝ × T3 → ℍ[ℝ])
    (hA : ∀ a, ContMDiff torusCyl 𝓘(ℝ, ℍ[ℝ]) ∞ (A a)) (hre : ∀ a p, (A a p).re = 0) (t : ℝ) :
    (fun i x => A i.succ (t, x)) ∈ singularConnections torusHe (constForm 0) k := by
  refine ⟨fun i => ae_of_all _ fun x => hre _ _, memCovariantL2Sobolev_of_hasCompactSupport torusHe
    (fun i => contMDiff_const) k fun J => ⟨?_, HasCompactSupport.of_compactSpace _⟩⟩
  simp only [CriticalPointsSanity.constForm, Pi.sub_def, Pi.zero_apply, sub_zero]
  exact (hA _).comp (contMDiff_const.prodMk contMDiff_id)

/-- The connection `t v` in temporal gauge on the cylinder. -/
def linearTrajectory (v : Fin 3 → ℍ[ℝ]) : Fin 4 → ℝ × T3 → ℍ[ℝ] :=
  Fin.cons (fun _ => 0) fun i p => p.1 • v i

theorem weakDeriv_linearTrajectory (v : Fin 3 → ℍ[ℝ]) (a b : Fin 4) :
    IsWeakFrameDeriv (isLocalFrameOn_cylinderFrame torusHe) a (linearTrajectory v b)
      fun _ => (if a = 0 then (Fin.cons 0 v : Fin 4 → ℍ[ℝ]) b else 0) := by
  refine Fin.cases ?_ (fun i => ?_) b
  · simpa [linearTrajectory, Pi.zero_def] using InstantonFloer.weakDeriv_const a 0
  · have h : ∀ p : ℝ × T3, frameDeriv (cylinderFrame (torusFrame (d := 3))) a
        (Prod.fst : ℝ × T3 → ℝ) p = if a = 0 then (1 : ℝ) else 0 := by
      intro p
      rw [frameDeriv, mfderiv_fst]
      exact Fin.cases rfl (fun i => by simp [Fin.succ_ne_zero]; rfl) a
    refine ((isWeakFrameDeriv_frameDeriv (isLocalFrameOn_cylinderFrame torusHe) a
      (contMDiff_fst (n := 1))).clm_comp
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (v i))).congr (ae_eq_refl _)
      (ae_of_all _ fun p => ?_)
    simp [h]

/-- The solutions in temporal gauge are downward gradient lines: for a constant gradient `v`
commuting with itself `t ↦ -t v` is a solution, and `t ↦ t v` is one only for `v = 0`. -/
theorem solvesPerturbedASD_linear (r : Fin 3 → ℝ) :
    SolvesPerturbedASD torusHe (fun _ => constForm fun i => qi (r i))
        (linearTrajectory fun i => qi (-r i)) ∧
      (SolvesPerturbedASD torusHe (fun _ => constForm fun i => qi (r i))
        (linearTrajectory fun i => qi (r i)) → r = 0) := by
  have hcomm : ∀ (u : Fin 3 → ℝ) (p : ℝ × T3) (a b : Fin 3),
      ⁅linearTrajectory (fun i => qi (u i)) a.succ p,
        linearTrajectory (fun i => qi (u i)) b.succ p⁆ = 0 := fun u p a b => by
    ext <;> simp [linearTrajectory, Ring.lie_def, qi_components] <;> ring
  have hcomp : ∀ (u : Fin 3 → ℝ) (D : Fin 4 → Fin 4 → ℝ × T3 → ℍ[ℝ]) (p : ℝ × T3) (j : Fin 3),
      (∀ a b, D a b p = if a = 0 then (Fin.cons 0 (fun i => qi (u i)) : Fin 4 → ℍ[ℝ]) b else 0) →
      selfDualComponent (cylinderCurvature torusHe (linearTrajectory fun i => qi (u i)) D p) j =
        (2⁻¹ : ℝ) • qi (u j) := fun u D p j hD => by
    have h0 : linearTrajectory (fun i => qi (u i)) 0 p = 0 := rfl
    simp [selfDualComponent, cylinderCurvature, structureFunction_cylinderFrame_torus, hD, hcomm,
      h0, Fin.succ_ne_zero]
  constructor
  · refine ⟨fun a b _ => if a = 0 then (Fin.cons 0 (fun i => qi (-r i)) : Fin 4 → ℍ[ℝ]) b else 0,
      fun a b => weakDeriv_linearTrajectory _ a b, fun a b => ae_of_all _ fun p => ?_⟩
    have h : ∀ j, selfDualComponent (cylinderCurvature torusHe
        (linearTrajectory fun i => qi (-r i))
        (fun a b _ =>
          if a = 0 then (Fin.cons 0 (fun i => qi (-r i)) : Fin 4 → ℍ[ℝ]) b else 0) p) j =
        -selfDualComponent (dtWedge fun i => qi (r i)) j := fun j => by
      rw [hcomp _ _ p j fun _ _ => rfl, selfDualComponent_dtWedge]
      ext <;> simp [qi_components]
    refine Fin.cases (Fin.cases ?_ (fun j => ?_) b) (fun i => Fin.cases ?_ (fun j => ?_) b) a <;>
      simp [cylinderPerturbationTerm, selfDualPart, CriticalPointsSanity.constForm, h] <;>
      split_ifs <;> simp
  · rintro ⟨D, hD, hF⟩
    funext j
    obtain ⟨p, hx, hp⟩ := ((ae_all_iff.2 fun a => ae_all_iff.2 fun b =>
      (hD a b).ae_eq (weakDeriv_linearTrajectory _ a b)).and (hF 0 j.succ)).exists
    have := congrArg QuaternionAlgebra.imI hp
    simp [cylinderPerturbationTerm, (selfDualPart_components _ j).1, hcomp r D p j hx,
      selfDualComponent_dtWedge, CriticalPointsSanity.constForm, qi_components] at this
    show r j = 0
    linarith

/-- The connection `c dt` with `c = sin (2π x₁)` solves the equation of the field with the one
component `2π cos (2π x₁)` along `e₁`: the perturbation balances `-∂c`. -/
theorem solvesPerturbedASD_wavy :
    SolvesPerturbedASD (isLocalFrameOn_torusFrame (d := 3))
      (fun _ => ![0, fun q => wavyDeriv q • (1 : ℍ[ℝ]), 0])
      (Fin.cons (fun p : ℝ × T3 => wavy p.2 • (1 : ℍ[ℝ])) fun _ _ => 0) := by
  have hs : ContMDiff torusCyl 𝓘(ℝ, ℝ) 1 fun p : ℝ × T3 => wavy p.2 :=
    ((contMDiff_im_torusPhase _).of_le (by simp)).comp contMDiff_snd
  have hd : ∀ a p, frameDeriv (cylinderFrame (torusFrame (d := 3))) a
      (fun p : ℝ × T3 => wavy p.2) p = if a = 2 then wavyDeriv p.2 else 0 := by
    intro a p
    have hm : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) wavy p.2 :=
      ((contMDiff_im_torusPhase ![0, 1, 0]).of_le (n := ∞) le_rfl).mdifferentiableAt (by simp)
    rw [frameDeriv, show (fun p : ℝ × T3 => wavy p.2) = wavy ∘ Prod.snd from rfl,
      mfderiv_comp p hm mdifferentiableAt_snd, mfderiv_snd]
    refine Fin.cases ?_ (fun i => ?_) a
    · show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) wavy p.2 (0 : R3) = _
      simp [show (0 : Fin 4) ≠ 2 by decide]
      exact map_zero _
    · show frameDeriv torusFrame i wavy p.2 = _
      rw [frameDeriv_wavy]
      fin_cases i <;> simp [Fin.ext_iff]
  refine ⟨fun a b p => if b = 0 ∧ a = 2 then wavyDeriv p.2 • (1 : ℍ[ℝ]) else 0, fun a b => ?_,
    fun a b => ae_of_all _ fun p => ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) b
    · refine ((isWeakFrameDeriv_frameDeriv (isLocalFrameOn_cylinderFrame torusHe) a hs).clm_comp
        ((ContinuousLinearMap.id ℝ ℝ).smulRight ((1 : ℍ[ℝ])))).congr (ae_eq_refl _)
        (ae_of_all _ fun p => ?_)
      simp only [hd, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
      by_cases ha : a = 2 <;> simp [ha]
    · simpa [Fin.succ_ne_zero, Pi.zero_def] using InstantonFloer.weakDeriv_const a 0
  · have hA : ∀ i : Fin 3, (Fin.cons (fun p : ℝ × T3 => wavy p.2 • (1 : ℍ[ℝ])) fun _ _ => 0 :
        Fin 4 → ℝ × T3 → ℍ[ℝ]) i.succ p = 0 := fun i => by simp
    have h : ∀ j, selfDualComponent (cylinderCurvature torusHe
        (Fin.cons (fun p : ℝ × T3 => wavy p.2 • (1 : ℍ[ℝ])) fun _ _ => 0)
        (fun a b p => if b = 0 ∧ a = 2 then wavyDeriv p.2 • (1 : ℍ[ℝ]) else 0) p) j =
        -selfDualComponent (dtWedge fun i =>
          (![0, fun q => wavyDeriv q • (1 : ℍ[ℝ]), 0] : Fin 3 → T3 → ℍ[ℝ]) i p.2) j := fun j => by
      rw [selfDualComponent_dtWedge]
      simp only [selfDualComponent, cylinderCurvature, structureFunction_cylinderFrame_torus, hA,
        Ring.lie_def, mul_zero, zero_mul, sub_zero, add_zero, zero_smul, Finset.sum_const_zero]
      fin_cases j <;> simp [Fin.ext_iff]
    refine Fin.cases (Fin.cases ?_ (fun j => ?_) b) (fun i => Fin.cases ?_ (fun j => ?_) b) a <;>
      simp [cylinderPerturbationTerm, selfDualPart, h] <;> split_ifs <;> simp

/-! ### The linearised operator -/

/-- The weak derivatives used by the operator are the derivatives, where there are any. -/
theorem cylinderWeakDerivatives_ae_eq {a : Fin 4 → ℝ × FlatTorus 3 → ℍ[ℝ]} {i j : Fin 4}
    {g : ℝ × FlatTorus 3 → ℍ[ℝ]}
    (h : IsWeakFrameDeriv (isLocalFrameOn_cylinderFrame (isLocalFrameOn_torusFrame (d := 3))) i
      (a j) g) :
    cylinderWeakDerivatives (isLocalFrameOn_torusFrame (d := 3)) a i j
      =ᵐ[frameVolume (cylinderFrame (torusFrame (d := 3)))] g := by
  rw [cylinderWeakDerivatives, dif_pos ⟨g, h⟩]
  exact (Exists.choose_spec (⟨g, h⟩ :
    ∃ g, IsWeakFrameDeriv (isLocalFrameOn_cylinderFrame torusHe) i (a j) g)).ae_eq h

/-- The curl at constants: at `A = i dt` the form `j e⁰` has the component `2k` on `dt ∧ e₀`. -/
theorem cylinderCovCurl_values :
    ∀ᵐ p ∂frameVolume (cylinderFrame (torusFrame (d := 3))),
      cylinderCovCurl (isLocalFrameOn_torusFrame (d := 3))
        (fun a _ => (if a = 0 then ⟨0, 1, 0, 0⟩ else 0 : ℍ[ℝ]))
        (fun a _ => (if a = 1 then ⟨0, 0, 1, 0⟩ else 0 : ℍ[ℝ])) p 0 1 = (⟨0, 0, 0, 2⟩ : ℍ[ℝ]) := by
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 fun j => cylinderWeakDerivatives_ae_eq
    (a := fun a (_ : ℝ × T3) => (if a = 1 then qj 1 else 0 : ℍ[ℝ])) (j := j)
    (InstantonFloer.weakDeriv_const i _)] with p hp
  show cylinderCovCurl torusHe (fun a _ => (if a = 0 then qi 1 else 0 : ℍ[ℝ]))
    (fun a _ => (if a = 1 then qj 1 else 0 : ℍ[ℝ])) p 0 1 = qk 2
  simp [cylinderCovCurl, hp, structureFunction_cylinderFrame_torus, Ring.lie_def]
  ext <;> simp [qi_components, qj_components, qk_components] <;> norm_num

/-- The gauge-fixing term at constants: at `A = i dt` it takes `j dt` to `2k`. -/
theorem cylinderGaugeFixing_values :
    ∀ᵐ p ∂frameVolume (cylinderFrame (torusFrame (d := 3))),
      cylinderGaugeFixing (isLocalFrameOn_torusFrame (d := 3))
        (fun a _ => (if a = 0 then ⟨0, 1, 0, 0⟩ else 0 : ℍ[ℝ]))
        (fun a _ => (if a = 0 then ⟨0, 0, 1, 0⟩ else 0 : ℍ[ℝ])) p = (⟨0, 0, 0, 2⟩ : ℍ[ℝ]) := by
  filter_upwards [ae_all_iff.2 fun i => cylinderWeakDerivatives_ae_eq
    (a := fun a (_ : ℝ × T3) => (if a = 0 then qj 1 else 0 : ℍ[ℝ])) (j := i)
    (InstantonFloer.weakDeriv_const i _)] with p hp
  show cylinderGaugeFixing torusHe (fun a _ => (if a = 0 then qi 1 else 0 : ℍ[ℝ]))
    (fun a _ => (if a = 0 then qj 1 else 0 : ℍ[ℝ])) p = qk 2
  simp [cylinderGaugeFixing, hp, frameDivergence, structureFunction_cylinderFrame_torus,
    Fin.sum_univ_four, Ring.lie_def]
  ext <;> simp [qi_components, qj_components, qk_components] <;> norm_num

/-- For constant class functions the operator is `d_A⁺ ⊕ -d_A^*`. -/
theorem perturbedDeformationOperator_geometricData (k : ℕ)
    (π : (geometricData k).PerturbationSpace) (A a : Fin 4 → ℝ × T3 → ℍ[ℝ]) :
    perturbedDeformationOperator (geometricData k) π A a =
      (fun p => selfDualPart (cylinderCovCurl torusHe A a p), cylinderGaugeFixing torusHe A a) := by
  refine Prod.ext (funext fun p => ?_) rfl
  funext i j
  simp [perturbedDeformationOperator, cylinderPerturbationDeriv, cylinderPerturbationTerm,
    formalGradient_geometricData]

/-- Values at constants: at `A = i e¹` the form `j e²` has `d⁺` with the component `k` on
`dt ∧ e₂`, and the form `j e¹` has `-d* = 2k`. -/
theorem perturbedDeformationOperator_values (k : ℕ) (π : (geometricData k).PerturbationSpace) :
    (∀ᵐ p ∂frameVolume (cylinderFrame (torusFrame (d := 3))),
      (perturbedDeformationOperator (geometricData k) π (fun a _ => ![0, qi 1, 0, 0] a)
        fun a _ => ![0, 0, qj 1, 0] a).1 p 0 3 = qk 1) ∧
    ∀ᵐ p ∂frameVolume (cylinderFrame (torusFrame (d := 3))),
      (perturbedDeformationOperator (geometricData k) π (fun a _ => ![0, qi 1, 0, 0] a)
        fun a _ => ![0, qj 1, 0, 0] a).2 p = qk 2 := by
  rw [perturbedDeformationOperator_geometricData, perturbedDeformationOperator_geometricData]
  constructor
  · filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 fun j => cylinderWeakDerivatives_ae_eq
      (a := fun a (_ : ℝ × T3) => (![0, 0, qj 1, 0] : Fin 4 → ℍ[ℝ]) a) (j := j)
      (InstantonFloer.weakDeriv_const i _)] with p hp
    show selfDualPart _ 0 (2 : Fin 3).succ = _
    rw [(selfDualPart_components _ 2).1]
    simp [selfDualComponent, cylinderCovCurl, hp, structureFunction_cylinderFrame_torus,
      Ring.lie_def]
    ext <;> simp [qi_components, qj_components, qk_components] <;> norm_num
  · filter_upwards [ae_all_iff.2 fun i => cylinderWeakDerivatives_ae_eq
      (a := fun a (_ : ℝ × T3) => (![0, qj 1, 0, 0] : Fin 4 → ℍ[ℝ]) a) (j := i)
      (InstantonFloer.weakDeriv_const i _)] with p hp
    simp [cylinderGaugeFixing, hp, frameDivergence, structureFunction_cylinderFrame_torus,
      Fin.sum_univ_four, Ring.lie_def]
    ext <;> simp [qi_components, qj_components, qk_components] <;> norm_num

/-- On the linear trajectory: `d⁺ (t v) = v / 2` on `dt ∧ eⱼ` and `-d* (t v) = 0`, at the
trivial connection. -/
theorem perturbedDeformationOperator_linear (k : ℕ) (π : (geometricData k).PerturbationSpace)
    (v : Fin 3 → ℍ[ℝ]) (j : Fin 3) :
    ∀ᵐ p ∂frameVolume (cylinderFrame (torusFrame (d := 3))),
      (perturbedDeformationOperator (geometricData k) π 0 (linearTrajectory v)).1 p 0 j.succ =
          (2⁻¹ : ℝ) • v j ∧
        (perturbedDeformationOperator (geometricData k) π 0 (linearTrajectory v)).2 p = 0 := by
  rw [perturbedDeformationOperator_geometricData]
  filter_upwards [ae_all_iff.2 fun a => ae_all_iff.2 fun b => cylinderWeakDerivatives_ae_eq
    (weakDeriv_linearTrajectory v a b)] with p hp
  refine ⟨?_, ?_⟩
  · show selfDualPart _ 0 j.succ = _
    rw [(selfDualPart_components _ j).1]
    simp [selfDualComponent, cylinderCovCurl, hp, structureFunction_cylinderFrame_torus,
      Ring.lie_def]
  · simp [cylinderGaugeFixing, hp, frameDivergence, structureFunction_cylinderFrame_torus,
      Ring.lie_def]

/-- The gauge-fixing term has the sign of the divergence: on `t q dt` it is `q`. -/
theorem cylinderGaugeFixing_dt (q : ℍ[ℝ]) :
    ∀ᵐ p ∂frameVolume (cylinderFrame (torusFrame (d := 3))),
      cylinderGaugeFixing torusHe 0 (Fin.cons (fun p => p.1 • q) fun _ _ => 0) p = q := by
  have hw : ∀ i, IsWeakFrameDeriv (isLocalFrameOn_cylinderFrame torusHe) i
      ((Fin.cons (fun p => p.1 • q) fun _ _ => 0 : Fin 4 → ℝ × T3 → ℍ[ℝ]) i)
      fun _ => if i = 0 then q else 0 := by
    refine Fin.cases ?_ (fun j => ?_)
    · exact weakDeriv_linearTrajectory (fun _ => q) 0 (0 : Fin 3).succ
    · simpa [Fin.succ_ne_zero, Pi.zero_def] using InstantonFloer.weakDeriv_const j.succ 0
  filter_upwards [ae_all_iff.2 fun i => cylinderWeakDerivatives_ae_eq (hw i)] with p hp
  simp [cylinderGaugeFixing, hp, frameDivergence, structureFunction_cylinderFrame_torus,
    Ring.lie_def]

/-- The derivative of the perturbation term is taken at `A`: for the field `B ↦ B²` in the
direction `a` it is the self-dual part of `dt ∧ (B b + b B)`, where `b` is the restriction of
`a`. -/
theorem cylinderPerturbationDeriv_sq (A a : Fin 4 → ℝ × T3 → ℍ[ℝ]) (p : ℝ × T3) (k : Fin 3) :
    cylinderPerturbationDeriv (fun B i x => B i x * B i x) A a p 0 k.succ =
      (2⁻¹ : ℝ) • (a k.succ p * A k.succ p + A k.succ p * a k.succ p) := by
  have h : (fun s : ℝ => cylinderPerturbationTerm (fun B i x => B i x * B i x) (A + s • a) p 0
      k.succ) = fun s => (2⁻¹ : ℝ) •
        ((A k.succ p + s • a k.succ p) * (A k.succ p + s • a k.succ p)) := funext fun s => by
    rw [cylinderPerturbationTerm, (selfDualPart_components _ k).1, selfDualComponent_dtWedge]
    rfl
  rw [cylinderPerturbationDeriv, h]
  have hl : HasDerivAt (fun s : ℝ => A k.succ p + s • a k.succ p) (a k.succ p) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (a k.succ p)).const_add (A k.succ p)
  exact (((hl.mul hl).const_smul (2⁻¹ : ℝ)).congr_deriv (by simp)).deriv

section OperatorGeneral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SecondCountableTopology M]
  {e : Fin 3 → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)

theorem cylinderWeakDerivatives_frameDeriv {a : Fin 4 → ℝ × M → ℍ[ℝ]}
    (ha : ∀ j, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ (a j)) (i j : Fin 4) :
    cylinderWeakDerivatives he a i j =ᵐ[frameVolume (cylinderFrame e)]
      frameDeriv (cylinderFrame e) i (a j) := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  have h := isWeakFrameDeriv_frameDeriv (isLocalFrameOn_cylinderFrame he) i
    ((ha j).of_le (by simp))
  rw [cylinderWeakDerivatives, dif_pos ⟨_, h⟩]
  exact (Exists.choose_spec (⟨_, h⟩ :
    ∃ g, IsWeakFrameDeriv (isLocalFrameOn_cylinderFrame he) i (a j) g)).ae_eq h

/-- For any frame `d⁺` kills the exact forms at the trivial connection. -/
theorem selfDualPart_covCurl_exact {F : ℝ × M → ℝ}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ F) (q : ℍ[ℝ]) :
    ∀ᵐ p ∂frameVolume (cylinderFrame e),
      selfDualPart (cylinderCovCurl he 0
        (fun a p => frameDeriv (cylinderFrame e) a F p • q) p) = 0 := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  have hG : ∀ a, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (frameDeriv (cylinderFrame e) a F) :=
    fun a => contMDiff_frameDeriv (contMDiff_cylinderFrame he a) hF
  have hw : ∀ a b, IsWeakFrameDeriv (isLocalFrameOn_cylinderFrame he) a
      (fun p => frameDeriv (cylinderFrame e) b F p • q)
      fun p => frameDeriv (cylinderFrame e) a (frameDeriv (cylinderFrame e) b F) p • q := fun a b =>
    (isWeakFrameDeriv_frameDeriv (isLocalFrameOn_cylinderFrame he) a
      ((hG b).of_le (by simp))).clm_comp ((ContinuousLinearMap.id ℝ ℝ).smulRight q)
  have hd : ∀ a b, cylinderWeakDerivatives he (fun a p => frameDeriv (cylinderFrame e) a F p • q)
      a b =ᵐ[frameVolume (cylinderFrame e)]
      fun p => frameDeriv (cylinderFrame e) a (frameDeriv (cylinderFrame e) b F) p • q := by
    intro a b
    rw [cylinderWeakDerivatives, dif_pos ⟨_, hw a b⟩]
    exact (Exists.choose_spec (⟨_, hw a b⟩ : ∃ g, IsWeakFrameDeriv
      (isLocalFrameOn_cylinderFrame he) a
        (fun p => frameDeriv (cylinderFrame e) b F p • q) g)).ae_eq (hw a b)
  filter_upwards [ae_all_iff.2 fun a => ae_all_iff.2 (hd a)] with p hp
  have hflat : cylinderCovCurl he 0 (fun a p => frameDeriv (cylinderFrame e) a F p • q) p = 0 := by
    funext a b
    have h := frameDeriv_frameDeriv_sub (isLocalFrameOn_cylinderFrame he) a b hF p
    simp only [smul_eq_mul] at h
    simp only [cylinderCovCurl, hp, smul_smul, ← Finset.sum_smul, ← sub_smul]
    rw [h]
    simp [Ring.lie_def]
  rw [hflat]
  exact selfDualPart_eq_zero (funext fun k => by simp [selfDualComponent])

/-- For any frame the gauge-fixing term is a divergence: for a smooth form with compact support
its integral vanishes at the trivial connection. -/
theorem integral_cylinderGaugeFixing {a : Fin 4 → ℝ × M → ℍ[ℝ]}
    (ha : ∀ j, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ (a j))
    (hc : ∀ j, HasCompactSupport (a j)) :
    ∫ p, cylinderGaugeFixing he 0 a p ∂frameVolume (cylinderFrame e) = 0 := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  have := isLocallyFiniteMeasure_frameVolume (isLocalFrameOn_cylinderFrame he)
  have h : (cylinderGaugeFixing he 0 a) =ᵐ[frameVolume (cylinderFrame e)] fun p =>
      ∑ i, (frameDeriv (cylinderFrame e) i (a i) p +
        frameDivergence (isLocalFrameOn_cylinderFrame he) i p • a i p) := by
    filter_upwards [ae_all_iff.2 fun i => cylinderWeakDerivatives_frameDeriv he ha i i] with p hp
    simp [cylinderGaugeFixing, hp, Ring.lie_def]
  rw [integral_congr_ae h, integral_finsetSum _ fun i _ =>
    integrable_frameDeriv_add_frameDivergence_smul _ i ((ha i).of_le (by simp)) (hc i)]
  exact Finset.sum_eq_zero fun i _ => integral_frameDeriv_add_frameDivergence_smul _ i
    ((ha i).of_le (by simp)) (hc i)

end OperatorGeneral

/-! ### Perturbations with a gradient -/

/-- The unit vector `(i, j, k)` times `s`. -/
abbrev ijk (s : ℝ) : Fin 3 → ℍ[ℝ] := ![qi s, qj s, qk s]

/-- **Data with a gradient.**  On the connections `s (i, j, k)` with `s` in `[1/16, 1/8]` a
perturbation of the flat torus by functions of the trace of the holonomies along the three axes has
the gradient `(s - 1/16) (1/8 - s) - 2 s²` times `(i, j, k)`. -/
theorem exists_formalGradient_ijk {k : ℕ} (hk : 3 ≤ k) :
    ∃ (d : HolonomyPerturbationData torusHe (constForm 0) k) (π : d.PerturbationSpace),
      ∀ t : ℝ, ∀ s ∈ Icc (1 / 16 : ℝ) (1 / 8), d.formalGradient (t • π) (constForm (ijk s)) =
        constForm (ijk (t * ((s - 1 / 16) * (1 / 8 - s) - 2 * s ^ 2))) := by
  obtain ⟨d, -, hd⟩ : ∃ d : HolonomyPerturbationData torusHe (constForm 0) k,
      (∀ i, d.weight i = 2) ∧ ∀ (i : ℕ) (A : Closed.Form T3), Closed.IsConnection A →
        d.gradient i A = (8⁻¹ : ℝ) • GaugeAnalysis.TorusTrajectory.axisGradient (Fin.ofNat 3 i) A :=
    exists_axisFamily hk
  refine ⟨d, single d 0 8 + single d 1 8 + single d 2 8, fun t s hs => ?_⟩
  have hijk : ∀ (r : ℝ) a, ijk r a = r • SingularInstanton.imUnit a := fun r a => by
    fin_cases a <;> refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
      first | exact (mul_one r).symm | exact (mul_zero r).symm
  have hA : Closed.IsConnection (constForm (ijk s)) := fun a =>
    ⟨contMDiff_const, fun _ => by fin_cases a <;> rfl⟩
  have hπ : ∀ i, (t • (single d 0 8 + single d 1 8 + single d 2 8)) i =
      if i < 3 then t * 8 else 0 := fun i => by
    show t * (single d 0 8 i + single d 1 8 i + single d 2 8 i) = _
    simp only [single_apply]
    rcases i with _ | _ | _ | i <;> simp
  funext a x
  rw [HolonomyPerturbationData.formalGradient, combination,
    tsum_eq_sum (s := Finset.range 3) fun i hi => by
      rw [hπ, if_neg (by simpa using hi), zero_smul]]
  have hg : ∀ i ∈ Finset.range 3, (t • (single d 0 8 + single d 1 8 + single d 2 8)) i •
      d.gradient i (constForm (ijk s)) a x = if i = a then ijk (t *
        ((s - 1 / 16) * (1 / 8 - s) - 2 * s ^ 2)) a else 0 := fun i hi => by
    have hi3 : i < 3 := by simpa using hi
    have ha : a = Fin.ofNat 3 i ↔ i = a := by
      rw [Fin.ext_iff, Fin.val_ofNat, Nat.mod_eq_of_lt hi3, eq_comm]
    rw [hπ, if_pos hi3, hd i _ hA]
    simp only [Pi.smul_apply, smul_smul, GaugeAnalysis.TorusTrajectory.axisGradient, ha]
    split_ifs with h
    · rw [← ha.2 h, GaugeAnalysis.TorusTrajectory.traceField_axisHolonomy_const hA a
        (SingularInstanton.re_imUnit a) (SingularInstanton.norm_imUnit a) hs (fun _ => hijk s a) x,
        hijk, smul_smul]
      congr 1
      rw [GaugeAnalysis.TorusTrajectory.slope, GaugeAnalysis.TorusTrajectory.rate]
      ring
    · exact smul_zero _
  rw [Finset.sum_congr rfl hg, Finset.sum_ite_eq', if_pos (by simp)]
  rfl

theorem re_ijk (s : ℝ) (a : Fin 3) : (ijk s a).re = 0 := by fin_cases a <;> rfl

theorem ijk_eq_smul (s : ℝ) (a : Fin 3) : ijk s a = s • ijk 1 a := by
  fin_cases a <;> refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    first | exact (mul_one s).symm | exact (mul_zero s).symm

theorem lie_ijk (s r : ℝ) (a : Fin 3) : ⁅ijk s (a + 1), ijk r (a + 2)⁆ = ijk (2 * s * r) a := by
  fin_cases a <;> ext <;> simp [Ring.lie_def, qi_components, qj_components, qk_components] <;> ring

theorem ijk_add (s r : ℝ) (a : Fin 3) : ijk s a + ijk r a = ijk (s + r) a := by
  rw [ijk_eq_smul s, ijk_eq_smul r, ← add_smul, ← ijk_eq_smul]

theorem ijk_eq_zero_iff {s : ℝ} {a : Fin 3} : ijk s a = 0 ↔ s = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · fin_cases a
    exacts [congrArg QuaternionAlgebra.imI h, congrArg QuaternionAlgebra.imJ h,
      congrArg QuaternionAlgebra.imK h]
  · rintro rfl
    fin_cases a <;> rfl

/-- **A perturbation moves the critical set.**  For some data the connection `(i, j, k) / 16`, which
is not flat, is critical for the perturbation `t π` exactly when `t = 1`. -/
theorem exists_perturbedCriticalSet_moved {k : ℕ} (hk : 3 ≤ k) :
    ∃ (d : HolonomyPerturbationData torusHe (constForm 0) k) (π : d.PerturbationSpace), ∀ t : ℝ,
      (∃ β ∈ perturbedCriticalSet d (t • π),
        constForm ![qi (1 / 16), qj (1 / 16), qk (1 / 16)] ∈ β) ↔ t = 1 := by
  obtain ⟨d, π, h⟩ := exists_formalGradient_ijk hk
  refine ⟨d, π, fun t => ?_⟩
  have key : HasVanishingGradient torusHe (d.formalGradient (t • π)) (constForm (ijk (1 / 16))) ↔
      t = 1 := by
    have hV : HasVanishingGradient torusHe (d.formalGradient (t • π)) (constForm (ijk (1 / 16))) ↔
        HasVanishingGradient torusHe (fun _ => constForm (ijk (-t / 128)))
          (constForm (ijk (1 / 16))) := by
      unfold HasVanishingGradient
      rw [h t _ ⟨le_rfl, by norm_num⟩]
      ring_nf
    simp only [hV, hasVanishingGradient_const_iff, lie_ijk, ijk_add, ijk_eq_zero_iff, forall_const]
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨β, ⟨B, hB, rfl⟩, ⟨-, hβ⟩, -⟩
    exact key.1 hβ
  · intro ht
    have hB : IsPerturbedCriticalPoint d (t • π) (constForm (ijk (1 / 16))) :=
      ⟨mem_singularConnections_const _ (re_ijk _) k, key.2 ht⟩
    exact ⟨_, mem_image_of_mem _ hB, hB, isSingularGaugeTransform_refl torusHe _ _ k⟩

/-- **The perturbation enters the equation.**  For some data the constant trajectory at
`(i, j, k) / 16`, which is not flat, solves the equation of the perturbation `t π` exactly when
`t = 1`. -/
theorem exists_isPerturbedASD_moved {k : ℕ} (hk : 3 ≤ k) :
    ∃ (d : HolonomyPerturbationData torusHe (constForm 0) k) (π : d.PerturbationSpace), ∀ t : ℝ,
      IsPerturbedASD d (t • π) (fun a _ => (Fin.cons 0 ![qi (1 / 16), qj (1 / 16), qk (1 / 16)] :
        Fin 4 → ℍ[ℝ]) a) ↔ t = 1 := by
  obtain ⟨d, π, h⟩ := exists_formalGradient_ijk hk
  refine ⟨d, π, fun t => ?_⟩
  rw [← funext (constTrajectory_component (ijk (1 / 16)) (re_ijk _)), IsPerturbedASD,
    solvesPerturbedASD_constTrajectory_iff, h t _ ⟨le_rfl, by norm_num⟩]
  simp only [CriticalPointsSanity.constForm, lie_ijk, ijk_add, ijk_eq_zero_iff,
    Filter.eventually_const, forall_const]
  constructor <;> intro h <;> linarith

/-- **Solutions in temporal gauge are downward gradient lines.**  For some data a path along the
connections `s (i, j, k)` solves the perturbed equation exactly when
`s' = -(s - 1/16) (1/8 - s)`. -/
theorem exists_isPerturbedASD_gradientLine {k : ℕ} (hk : 3 ≤ k) :
    ∃ (d : HolonomyPerturbationData torusHe (constForm 0) k) (π : d.PerturbationSpace),
      ∀ s : ℝ → ℝ, ContDiff ℝ ∞ s → (∀ t, s t ∈ Icc (1 / 16 : ℝ) (1 / 8)) →
        (IsPerturbedASD d π (Fin.cons 0 fun a p => ![qi (s p.1), qj (s p.1), qk (s p.1)] a) ↔
          ∀ t, deriv s t = -((s t - 1 / 16) * (1 / 8 - s t))) := by
  obtain ⟨d, π, h⟩ := exists_formalGradient_ijk hk
  refine ⟨d, π, fun s hs hmem => ?_⟩
  set A : Fin 4 → ℝ × T3 → ℍ[ℝ] := Fin.cons 0 fun a p => ijk (s p.1) a with hA
  have hd : ∀ a (p : ℝ × T3), frameDeriv (cylinderFrame (torusFrame (d := 3))) a
      (fun p : ℝ × T3 => s p.1) p = if a = 0 then deriv s p.1 else 0 := fun a p => by
    have h1 := frameDeriv_time s hs a p
    rwa [frameDivergence, Finset.sum_eq_zero fun b _ => by
      rw [structureFunction_cylinderFrame_torus], zero_mul, add_zero] at h1
  have hw : ∀ a b, IsWeakFrameDeriv (isLocalFrameOn_cylinderFrame torusHe) a (A b) fun p =>
      if a = 0 then (Fin.cons 0 (ijk (deriv s p.1)) : Fin 4 → ℍ[ℝ]) b else 0 := by
    refine fun a b => Fin.cases ?_ (fun i => ?_) b
    · simpa [A, Pi.zero_def] using InstantonFloer.weakDeriv_const a 0
    · refine ((isWeakFrameDeriv_frameDeriv (isLocalFrameOn_cylinderFrame torusHe) a
        ((hs.of_le (by simp)).contMDiff.comp contMDiff_fst)).clm_comp
          ((ContinuousLinearMap.id ℝ ℝ).smulRight (ijk 1 i))).congr
            (ae_of_all _ fun p => (ijk_eq_smul _ i).symm) (ae_of_all _ fun p => ?_)
      show frameDeriv (cylinderFrame torusFrame) a (fun p : ℝ × T3 => s p.1) p • ijk 1 i = _
      rw [hd]
      split_ifs
      · exact (ijk_eq_smul _ i).symm
      · exact zero_smul ℝ _
  have hF : ∀ (D : Fin 4 → Fin 4 → ℝ × T3 → ℍ[ℝ]) p j, (∀ a b, D a b p =
      if a = 0 then (Fin.cons 0 (ijk (deriv s p.1)) : Fin 4 → ℍ[ℝ]) b else 0) →
        selfDualComponent (cylinderCurvature torusHe A D p) j =
          (2⁻¹ : ℝ) • ijk (deriv s p.1 + 2 * s p.1 ^ 2) j := fun D p j hD => by
    have h0 : A 0 p = 0 := rfl
    have h1 : ⁅A (j + 1).succ p, A (j + 2).succ p⁆ = ijk (2 * s p.1 ^ 2) j := by
      rw [pow_two, ← mul_assoc]
      exact lie_ijk _ _ j
    rw [← ijk_add, ← h1]
    simp [selfDualComponent, cylinderCurvature, structureFunction_cylinderFrame_torus, hD, h0,
      Fin.succ_ne_zero]
  rw [IsPerturbedASD, solvesPerturbedASD_iff]
  have hV : ∀ t, d.formalGradient π (fun i x => A i.succ (t, x)) =
      constForm (ijk ((s t - 1 / 16) * (1 / 8 - s t) - 2 * s t ^ 2)) := fun t => by
    have h1 := h 1 (s t) (hmem t)
    rw [one_smul, one_mul] at h1
    exact h1
  have hsum : ∀ (p : ℝ × T3) j, (2⁻¹ : ℝ) • ijk (deriv s p.1 + 2 * s p.1 ^ 2) j +
      (2⁻¹ : ℝ) • ijk ((s p.1 - 1 / 16) * (1 / 8 - s p.1) - 2 * s p.1 ^ 2) j = 0 ↔
        deriv s p.1 = -((s p.1 - 1 / 16) * (1 / 8 - s p.1)) := fun p j => by
    rw [← smul_add, ijk_add, smul_eq_zero_iff_right (by norm_num), ijk_eq_zero_iff]
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨D, hD, hE⟩ t
    have := isOpenPosMeasure_frameVolume (isLocalFrameOn_cylinderFrame torusHe)
    have hc := (contDiff_infty_iff_deriv.1 hs).2.continuous
    have hs' := hs.continuous
    have hae : (fun p : ℝ × T3 => deriv s p.1) =ᵐ[frameVolume (cylinderFrame torusFrame)]
        fun p => -((s p.1 - 1 / 16) * (1 / 8 - s p.1)) := by
      filter_upwards [ae_all_iff.2 fun a => ae_all_iff.2 fun b => (hD a b).ae_eq (hw a b), hE 0]
        with p hp hEp
      rw [hF D p 0 hp, hV] at hEp
      exact (hsum p 0).1 hEp
    exact congrFun ((Continuous.ae_eq_iff_eq _ (by fun_prop) (by fun_prop)).1 hae) (t, proj 0)
  · refine fun hE => ⟨_, hw, fun j => ae_of_all _ fun p => ?_⟩
    rw [hF _ p j fun a b => rfl, hV]
    exact (hsum p j).2 (hE p.1)

/-- A solution that moves: for some data the path `s (i, j, k)` with
`s = 1/16 + 1 / (16 (1 + exp (t / 16)))` solves the perturbed equation, and the reversed path does
not. -/
theorem exists_isPerturbedASD_moving {k : ℕ} (hk : 3 ≤ k) :
    ∃ (d : HolonomyPerturbationData torusHe (constForm 0) k) (π : d.PerturbationSpace)
      (s : ℝ → ℝ), (∀ t, s t = 1 / 16 + 1 / (16 * (1 + Real.exp (t / 16)))) ∧
        IsPerturbedASD d π (Fin.cons 0 fun a p => ![qi (s p.1), qj (s p.1), qk (s p.1)] a) ∧
        ¬ IsPerturbedASD d π
          (Fin.cons 0 fun a p => ![qi (s (-p.1)), qj (s (-p.1)), qk (s (-p.1))] a) := by
  obtain ⟨d, π, h⟩ := exists_isPerturbedASD_gradientLine hk
  set s : ℝ → ℝ := fun t => 1 / 16 + 1 / (16 * (1 + Real.exp (t / 16))) with hs
  have hpos : ∀ t : ℝ, 0 < 1 + Real.exp (t / 16) := fun t => by positivity
  have hd : ∀ t, HasDerivAt s (-((s t - 1 / 16) * (1 / 8 - s t))) t := fun t => by
    have h1 : HasDerivAt (fun t => 16 * (1 + Real.exp (t / 16))) (Real.exp (t / 16)) t :=
      ((((hasDerivAt_id t).div_const 16).exp.const_add 1).const_mul 16).congr_deriv (by
        simp only [id]; ring)
    refine (((hasDerivAt_const t (1 : ℝ)).div h1
      (by have := hpos t; positivity)).const_add (1 / 16)).congr_deriv ?_
    have := (hpos t).ne'
    simp only [s]
    field_simp
    ring
  have hsm : ContDiff ℝ ∞ s := contDiff_const.add (contDiff_const.div (contDiff_const.mul
    (contDiff_const.add (contDiff_id.div_const 16).exp)) fun t => by have := hpos t; positivity)
  have hmem : ∀ t, s t ∈ Ioo (1 / 16 : ℝ) (1 / 8) := fun t => by
    have h0 := Real.exp_pos (t / 16)
    have h1 : 1 / (16 * (1 + Real.exp (t / 16))) < 1 / 16 :=
      one_div_lt_one_div_of_lt (by norm_num) (by linarith)
    have h2 : 0 < 1 / (16 * (1 + Real.exp (t / 16))) := by positivity
    exact ⟨by simp only [s]; linarith, by simp only [s]; linarith⟩
  refine ⟨d, π, s, fun _ => rfl, (h s hsm fun t => Ioo_subset_Icc_self (hmem t)).2
    fun t => (hd t).deriv, fun hr => ?_⟩
  have h1 := (h (fun t => s (-t)) (hsm.comp contDiff_neg)
    fun t => Ioo_subset_Icc_self (hmem _)).1 hr 0
  rw [deriv_comp_neg, (hd _).deriv, neg_zero] at h1
  obtain ⟨h2, h3⟩ := hmem 0
  nlinarith

/-- **The perturbation enters the moduli space.**  For some data the constant trajectory at
`(i, j, k) / 16` is a point of the moduli space of the perturbation `π`, and without perturbation
there is no point from this connection to itself. -/
theorem exists_moduliSpace_moved {k : ℕ} (hk : 3 ≤ k) :
    ∃ (d : HolonomyPerturbationData torusHe (constForm 0) k) (π : d.PerturbationSpace)
      (b : Fin 3 → ℍ[ℝ]) (hb : ∀ i, (b i).re = 0), b = ![qi (1 / 16), qj (1 / 16), qk (1 / 16)] ∧
        referenceClass torusHe (constTrajectory b hb) k ∈ moduliSpace d π
          (B := constPoint b hb k) (B' := constPoint b hb k) (constTrajectory b hb) ∧
        moduliSpace d 0 (B := constPoint b hb k) (B' := constPoint b hb k)
          (constTrajectory b hb) = ∅ := by
  obtain ⟨d, π, h⟩ := exists_formalGradient_ijk hk
  refine ⟨d, π, ijk (1 / 16), re_ijk _, rfl,
    constTrajectory_mem_perturbedSolutionClasses k _ _ _ fun j x => ?_, ?_⟩
  · have h1 := h 1 _ (left_mem_Icc.2 (by norm_num))
    rw [one_smul] at h1
    rw [h1, lie_ijk]
    refine (ijk_add _ _ j).trans (ijk_eq_zero_iff.2 ?_)
    norm_num
  · have hV : d.formalGradient 0 = fun _ => constForm 0 := funext fun B => funext fun j =>
      funext fun x => by
        show combination (fun _ => (0 : ℝ)) (fun i => d.gradient i B j x) = 0
        simp [combination]
    unfold InstantonFloer.moduliSpace
    rw [hV]
    refine perturbedSolutionClasses_const_eq_empty (ijk (1 / 16)) 0 0 ?_
      (constPoint _ (re_ijk _) k) _ (funext (constTrajectory_component _ (re_ijk _)))
    rw [lie_ijk, Pi.zero_apply, add_zero, Ne, ijk_eq_zero_iff]
    norm_num

/-- **The derivative of the perturbation enters the linearised operator.**  For some data, at the
constant trajectory `3/32 (i, j, k)` and in the direction `(i, j, k)`, the operator of `t π` has the
components `3/16 (1 - t) (i, j, k)` on `dt ∧ eⱼ`: the first term is `d_A⁺`, the second `DV̂`. -/
theorem exists_perturbedDeformationOperator_moved {k : ℕ} (hk : 3 ≤ k) :
    ∃ (d : HolonomyPerturbationData torusHe (constForm 0) k) (π : d.PerturbationSpace),
      ∀ (t : ℝ) (j : Fin 3), ∀ᵐ p ∂frameVolume (cylinderFrame (torusFrame (d := 3))),
        (perturbedDeformationOperator d (t • π)
          (fun a _ => ![0, qi (3 / 32), qj (3 / 32), qk (3 / 32)] a)
          (fun a _ => ![0, qi 1, qj 1, qk 1] a)).1 p 0 j.succ =
            (3 / 16 * (1 - t)) • ![qi 1, qj 1, qk 1] j := by
  obtain ⟨d, π, h⟩ := exists_formalGradient_ijk hk
  refine ⟨d, π, fun t j => ?_⟩
  set A : Fin 4 → ℝ × T3 → ℍ[ℝ] := fun a _ => (Fin.cons 0 (ijk (3 / 32)) : Fin 4 → ℍ[ℝ]) a
  set a : Fin 4 → ℝ × T3 → ℍ[ℝ] := fun a _ => (Fin.cons 0 (ijk 1) : Fin 4 → ℍ[ℝ]) a
  have hV : ∀ p, cylinderPerturbationDeriv (d.formalGradient (t • π)) A a p 0 j.succ =
      ijk (-(3 * t) / 16) j := fun p => by
    have hev : (fun r : ℝ => cylinderPerturbationTerm (d.formalGradient (t • π)) (A + r • a) p 0
        j.succ) =ᶠ[nhds 0] fun r => (2⁻¹ * (t * ((3 / 32 + r - 1 / 16) * (1 / 8 - (3 / 32 + r)) -
          2 * (3 / 32 + r) ^ 2))) • ijk 1 j := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (ε := 1 / 32) (by norm_num)] with r hr
      rw [Real.ball_eq_Ioo] at hr
      have hs : (fun i x => (A + r • a) (Fin.succ i) (p.1, x)) = constForm (ijk (3 / 32 + r)) := by
        funext i x
        show ijk (3 / 32) i + r • ijk 1 i = ijk (3 / 32 + r) i
        rw [← ijk_eq_smul, ijk_add]
      rw [cylinderPerturbationTerm, (selfDualPart_components _ j).1, selfDualComponent_dtWedge, hs,
        h t _ ⟨by linarith [hr.1], by linarith [hr.2]⟩, mul_smul, ← ijk_eq_smul]
      rfl
    rw [cylinderPerturbationDeriv, hev.deriv_eq]
    have hd : HasDerivAt (fun r : ℝ => 2⁻¹ * (t * ((3 / 32 + r - 1 / 16) * (1 / 8 - (3 / 32 + r)) -
        2 * (3 / 32 + r) ^ 2))) (-(3 * t) / 16) 0 := by
      have h1 := (hasDerivAt_id (0 : ℝ)).const_add (3 / 32)
      refine (((((h1.sub_const (1 / 16)).mul (h1.const_sub (1 / 8))).sub
        ((h1.pow 2).const_mul 2)).const_mul t).const_mul 2⁻¹).congr_deriv ?_
      simp only [id]
      ring
    rw [(hd.smul_const _).deriv, ← ijk_eq_smul]
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 fun l => cylinderWeakDerivatives_ae_eq
    (a := a) (j := l) (InstantonFloer.weakDeriv_const i _)] with p hp
  show selfDualPart (cylinderCovCurl torusHe A a p) 0 j.succ +
    cylinderPerturbationDeriv (d.formalGradient (t • π)) A a p 0 j.succ = _ • ijk 1 j
  have hc : selfDualComponent (cylinderCovCurl torusHe A a p) j = ijk (3 / 16) j := by
    have h1 : ⁅A (j + 1).succ p, a (j + 2).succ p⁆ = ijk (2 * (3 / 32) * 1) j := lie_ijk _ _ j
    have h2 : ⁅A (j + 2).succ p, a (j + 1).succ p⁆ = -ijk (2 * 1 * (3 / 32)) j := by
      rw [← lie_skew]
      exact congrArg Neg.neg (lie_ijk _ _ j)
    have h3 : A 0 p = 0 ∧ a 0 p = 0 := ⟨rfl, rfl⟩
    simp only [selfDualComponent, cylinderCovCurl, hp, structureFunction_cylinderFrame_torus, h1,
      h2, h3]
    simp only [Pi.zero_apply, sub_self, zero_smul, Finset.sum_const_zero, Ring.lie_def, mul_zero,
      zero_mul, sub_neg_eq_add, zero_add, ijk_add]
    rw [ijk_eq_smul, smul_smul, ← ijk_eq_smul]
    norm_num
  rw [(selfDualPart_components _ j).1, hc, hV, ijk_add, ← ijk_eq_smul]
  ring_nf

/-! ### The torus as a setting -/

/-- The interpolating connection is a point of its space on the cylinder over the flat torus with
the trivial singular bundle data. -/
theorem form_mem_cylinderConnectionSpace_torus {k : ℕ}
    {B B' : SingularConnection torusSetting.isFrame torusSetting.base k}
    (A₀ : InterpolatingConnection torusSetting.isFrame torusSetting.base k B B') :
    A₀.form ∈ cylinderConnectionSpace torusSetting A₀ :=
  (cylinderConnectionSpace_basic (k := k) A₀).1

/-- Over that setting the space is a proper set: it omits the constant real forms and the constant
non-zero imaginary ones. -/
theorem const_notMem_cylinderConnectionSpace_torus (k : ℕ) (q : ℍ[ℝ]) (hq : q ≠ 0) :
    (fun _ _ => q) ∉ cylinderConnectionSpace torusSetting (k := k) (trivialSegment k) :=
  const_notMem_cylinderConnectionSpace k q hq

/-- Over that setting a form that jumps in time is a connection of order zero and not of order
one. -/
theorem step_cylinderConnectionSpace_torus :
    (fun (_ : Fin 4) (p : ℝ × T3) => if 0 < p.1 ∧ p.1 < 2 then qi 1 else 0) ∈
        cylinderConnectionSpace torusSetting (k := 0) (trivialSegment 0) ∧
      (fun (_ : Fin 4) (p : ℝ × T3) => if 0 < p.1 ∧ p.1 < 2 then qi 1 else 0) ∉
        cylinderConnectionSpace torusSetting (k := 1) (trivialSegment 1) :=
  ⟨step_mem_cylinderConnectionSpace,
    step_notMem_cylinderConnectionSpace (trivialSegment 1) (trivialSegment_form 1) (qi 1) fun h =>
      one_ne_zero (α := ℝ) (by simpa [qi] using congrArg (fun x => x.imI) h)⟩

end InstantonFloerPerturbationSanity

end
