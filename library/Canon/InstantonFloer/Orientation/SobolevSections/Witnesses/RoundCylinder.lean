/-
Smooth sections of the Sobolev spaces over the cylinder on the round sphere.
-/
import Canon.InstantonFloer.Orientation.CovariantDerivative.Witnesses.LeviCivita
import Canon.Lemmas.InstantonFloer.SobolevSections.RoundCylinder

/-!
# Sobolev spaces over the round cylinder

A smooth 1-form lies in the Sobolev space of a smooth connection exactly when it and its covariant
derivative are square integrable with the weight.  One half rests on integration by parts, the other
on cut-off functions of the time.

## Main results

* `SingularInstanton.SobolevSectionsTests.integralAgainst_covariant`: integration by parts.
* `SingularInstanton.SobolevSectionsTests.exists_bound_of_mem_sobolevSpace`: the elements of the
  space have weak derivatives that are square integrable.
* `SingularInstanton.SobolevSectionsTests.toClass_mem_sobolevSpace_iff`: its smooth elements.
-/

open scoped Quaternion Topology RealInnerProductSpace ContDiff ENNReal
open MeasureTheory Filter Metric

noncomputable section

namespace SingularInstanton.SobolevSectionsTests

open CovariantDerivativeTests
open RoundCylinder (bump wideBump contDiff_wideBump wideBump_eq_one wideBump_mem wideBump_eq_zero
  hasCompactSupport_wideBump deriv_wideBump)

/-- The norm of the values over the round cylinder has the properties of a norm at every point. -/
private theorem exists_valueNorm : ∃ N : PairPath → ℝ → ℍ[ℝ] → ℝ,
    N = (fun (u : PairPath) (t : ℝ) (x : ℍ[ℝ]) =>
      Real.sqrt (‖(u t).1 x‖ ^ 2 + ∑ a, 2 * ‖(u t).2 a x‖ ^ 2)) ∧
    (∀ (u : PairPath) (t : ℝ) (x : ℍ[ℝ]), 0 ≤ N u t x) ∧
    (∀ (u v : PairPath) (t : ℝ) (x : ℍ[ℝ]), N (u + v) t x ≤ N u t x + N v t x) ∧
    (∀ (c : ℝ) (u : PairPath) (t : ℝ) (x : ℍ[ℝ]), N (c • u) t x = |c| * N u t x) ∧
    (∀ (u : PairPath) (t : ℝ) (x : ℍ[ℝ]), N u t x = 0 →
      (u t).1 x = 0 ∧ ∀ a, (u t).2 a x = 0) ∧
    (∀ (u v : PairPath) (t : ℝ) (x : ℍ[ℝ]),
      ((u t).1 x, fun a : Fin 3 => (u t).2 a x) = ((v t).1 x, fun a : Fin 3 => (v t).2 a x) →
        N u t x = N v t x) := by
  obtain ⟨hadd, hsmul, hzero⟩ :
      (∀ (u v : PairPath) (t : ℝ) (x : ℍ[ℝ]),
        Real.sqrt (‖((u + v) t).1 x‖ ^ 2 + ∑ a, 2 * ‖((u + v) t).2 a x‖ ^ 2) ≤
          Real.sqrt (‖(u t).1 x‖ ^ 2 + ∑ a, 2 * ‖(u t).2 a x‖ ^ 2) +
            Real.sqrt (‖(v t).1 x‖ ^ 2 + ∑ a, 2 * ‖(v t).2 a x‖ ^ 2)) ∧
      (∀ (c : ℝ) (u : PairPath) (t : ℝ) (x : ℍ[ℝ]),
        Real.sqrt (‖((c • u) t).1 x‖ ^ 2 + ∑ a, 2 * ‖((c • u) t).2 a x‖ ^ 2) =
          |c| * Real.sqrt (‖(u t).1 x‖ ^ 2 + ∑ a, 2 * ‖(u t).2 a x‖ ^ 2)) ∧
      (∀ (u : PairPath) (t : ℝ) (x : ℍ[ℝ]),
        Real.sqrt (‖(u t).1 x‖ ^ 2 + ∑ a, 2 * ‖(u t).2 a x‖ ^ 2) = 0 →
          (u t).1 x = 0 ∧ ∀ a, (u t).2 a x = 0) := by
    let T : PairPath → ℝ → ℍ[ℝ] → PiLp 2 (fun _ : Fin 4 => ℍ[ℝ]) := fun u t x =>
      WithLp.toLp 2
        (Fin.cons ((u t).1 x) (fun a => Real.sqrt 2 • (u t).2 a x) : Fin 4 → ℍ[ℝ])
    have hT (u : PairPath) (t : ℝ) (x : ℍ[ℝ]) :
        Real.sqrt (‖(u t).1 x‖ ^ 2 + ∑ a, 2 * ‖(u t).2 a x‖ ^ 2) = ‖T u t x‖ := by
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_succ (n := 3)]
      refine congrArg Real.sqrt (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun a _ => ?_))
      change 2 * ‖(u t).2 a x‖ ^ 2 = ‖Real.sqrt 2 • (u t).2 a x‖ ^ 2
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt zero_le_two]
    refine ⟨fun u v t x => ?_, fun c u t x => ?_, fun u t x h => ?_⟩
    · have h : T (u + v) t x = T u t x + T v t x := PiLp.ext fun i =>
        Fin.cases rfl (fun a => smul_add (Real.sqrt 2) ((u t).2 a x) ((v t).2 a x)) i
      rw [hT (u + v) t x, hT u t x, hT v t x, h]
      exact norm_add_le _ _
    · have h : T (c • u) t x = c • T u t x := PiLp.ext fun i =>
        Fin.cases rfl (fun a => smul_comm (Real.sqrt 2) c ((u t).2 a x)) i
      rw [hT (c • u) t x, hT u t x, h, norm_smul, Real.norm_eq_abs]
    · have h1 : 0 ≤ ∑ a, 2 * ‖(u t).2 a x‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
      have h2 := (Real.sqrt_eq_zero (add_nonneg (sq_nonneg _) h1)).1 h
      have h3 := (add_eq_zero_iff_of_nonneg (sq_nonneg _) h1).1 h2
      refine ⟨by simpa using h3.1, fun a => ?_⟩
      have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 h3.2 a
        (Finset.mem_univ a)
      simpa using h4
  refine ⟨_, rfl, fun _ _ _ => Real.sqrt_nonneg _, hadd, hsmul, hzero, fun u v t x h => ?_⟩
  have h1 : (u t).1 x = (v t).1 x := congrArg Prod.fst h
  have h2 : ∀ a, (u t).2 a x = (v t).2 a x := congrFun (congrArg Prod.snd h)
  simp only [h1, h2]

set_option maxHeartbeats 1000000 in
/-- The cylinder over the round sphere. -/
abbrev roundCylinder : SobolevData :=
  { cylinderData (sphere 0 1) 1 with
    valueNorm := fun u t x => Real.sqrt (‖(u t).1 x‖ ^ 2 + ∑ a, 2 * ‖(u t).2 a x‖ ^ 2)
    isPointwiseNorm_valueNorm := by
      let B : LinearMap.BilinForm ℝ (ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) := LinearMap.mk₂ ℝ
        (fun v w : ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) => ⟪v.1, w.1⟫ + ∑ a : Fin 3, 2 * ⟪v.2 a, w.2 a⟫)
        (fun _ _ _ => by
          simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, inner_add_left, Fin.sum_univ_three]
          ring)
        (fun _ _ _ => by
          simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, real_inner_smul_left,
            Fin.sum_univ_three, smul_eq_mul]
          ring)
        (fun _ _ _ => by
          simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, inner_add_right, Fin.sum_univ_three]
          ring)
        (fun _ _ _ => by
          simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, real_inner_smul_right,
            Fin.sum_univ_three, smul_eq_mul]
          ring)
      refine ⟨fun _ _ => LinearMap.BilinMap.toQuadraticMap B, fun u t x => ?_⟩
      change Real.sqrt (‖(u t).1 x‖ ^ 2 + ∑ a : Fin 3, 2 * ‖(u t).2 a x‖ ^ 2) =
        Real.sqrt (⟪(u t).1 x, (u t).1 x⟫ + ∑ a : Fin 3, 2 * ⟪(u t).2 a x, (u t).2 a x⟫)
      simp only [real_inner_self_eq_norm_sq] }

/-- The round metric is a Riemannian metric on the whole cylinder. -/
theorem isRiemannian_roundCylinder : roundCylinder.IsRiemannian (fun _ _ => 1) := by
  refine ⟨?_, fun t x hx => ⟨mem_sphere_zero_iff_norm.1 hx, Matrix.PosDef.one⟩,
    fun μ ν => contDiffOn_const,
    fun t x => by simp [roundCylinder, cylinderData, SobolevData.density],
    fun u p => by
      simp [roundCylinder, cylinderData, formNorm, pairNorm, matrixForm, valueAt, valueComponent,
        Matrix.one_apply, (Fin.succ_ne_zero _).symm, Fin.sum_univ_succ (n := 3)],
    fun u p => by
      first
      | (refine congrArg Real.sqrt ?_
         simp [roundCylinder, cylinderData, pairNorm, matrixForm, productGram, valueAt,
          valueComponent, Matrix.one_apply, (Fin.succ_ne_zero _).symm, Fin.sum_univ_succ (n := 3),
          Finset.mul_sum] <;> ring
         done)
      | simp [roundCylinder, cylinderData, SobolevData.valueNorm, formNorm, pairNorm, matrixForm,
          productGram, valueAt, valueComponent, formComponent, Matrix.one_apply,
          (Fin.succ_ne_zero _).symm, Fin.sum_univ_succ (n := 3), Finset.mul_sum]⟩
  have h : {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ sphere (0 : ℍ[ℝ]) 1} = {p | p.2 ≠ 0} := by
    ext q
    refine ⟨fun hq h0 => ?_, fun hq => mem_sphere_zero_iff_norm.2 (norm_inv_norm_smul hq)⟩
    simp [h0] at hq
  exact h ▸ isOpen_snd_ne_zero

theorem isQuadratic_norm : roundCylinder.IsQuadratic roundCylinder.norm :=
  isRiemannian_roundCylinder.isQuadratic_norm

theorem testSections_roundCylinder : roundCylinder.testSections = testPairs (sphere 0 1) :=
  testSections_cylinderData (sphere 0 1) 1

/-- The square of the norm, with weight `ε`, of the covariant derivative of `u` for the metric `G`
and the connection `A`. -/
def _root_.SingularInstanton.SobolevData.gradientNormSq (S : SobolevData)
    (G : ℝ → ℍ[ℝ] → Matrix (Fin 4) (Fin 4) ℝ) (A : PairPath) (ε : ℝ) (u : PairPath) : ENNReal :=
  ∫⁻ p, ENNReal.ofReal (Real.exp (2 * ε * p.1) * S.density p.1 (toQuaternion p.2) *
    ∑ μ : Fin 4, ∑ ρ : Fin 4, (G p.1 (toQuaternion p.2))⁻¹ μ ρ *
      ∑ ν : Fin 4, ∑ σ : Fin 4, (G p.1 (toQuaternion p.2))⁻¹ ν σ *
        ⟪gradient G A u μ ν p.1 (toQuaternion p.2),
          gradient G A u ρ σ p.1 (toQuaternion p.2)⟫) ∂cylinderMeasure

/-- The Sobolev space of the connection `A` with weight `ε` over the round cylinder: the square
integrable sections that are limits of smooth sections with compact support whose covariant
derivatives form a Cauchy sequence. -/
def sobolevSpace (A : PairPath) (ε : ℝ) : Set SectionClass :=
  {u | ((∀ᵐ p ∂cylinderMeasure, (valueAt (ofClass u) p).1.re = 0 ∧
      (∀ a, ((valueAt (ofClass u) p).2 a).re = 0) ∧
        (toQuaternion p.2 ∉ sphere (0 : ℍ[ℝ]) 1 → valueAt (ofClass u) p = 0)) ∧
      roundCylinder.normSq roundCylinder.norm ε u < ⊤) ∧
    ∃ φ : ℕ → PairPath, (∀ n, φ n ∈ roundCylinder.testSections) ∧
      Tendsto (fun n => roundCylinder.normSq roundCylinder.norm ε (toClass (φ n) - u)) atTop
        (𝓝 0) ∧
      Tendsto (fun n : ℕ × ℕ => roundCylinder.gradientNormSq (fun _ _ => 1) A ε
        (φ n.1 - φ n.2)) atTop (𝓝 0)}

/-- The sum of the squares of the components. -/
def lengthSq (u : PairPath) (t : ℝ) (x : ℍ[ℝ]) : ℝ := ∑ ν, ‖formComponent u ν t x‖ ^ 2

theorem energy_eq_lengthSq (u : PairPath) (p : ℝ × EuclideanSpace ℝ (Fin 4)) :
    roundCylinder.density p.1 (toQuaternion p.2) *
      roundCylinder.norm u p.1 (toQuaternion p.2) ^ 2 = lengthSq u p.1 (toQuaternion p.2) := by
  simp only [roundCylinder, cylinderData, SobolevData.density, SobolevData.norm, formNorm,
    pairNorm, matrixForm, Pi.one_apply, Matrix.det_one, Real.sqrt_one, one_mul]
  rw [Real.sq_sqrt]
  · simp [Matrix.one_apply, (Fin.succ_ne_zero _).symm, lengthSq, Fin.sum_univ_succ (n := 3),
      formComponent]
  · simp [Matrix.one_apply, (Fin.succ_ne_zero _).symm]
    positivity

theorem normSq_toClass {u : PairPath} (hu : AEStronglyMeasurable (valueAt u) cylinderMeasure)
    (ε : ℝ) : roundCylinder.normSq roundCylinder.norm ε (toClass u) =
      ∫⁻ p, ENNReal.ofReal (Real.exp (2 * ε * p.1) * lengthSq u p.1 (toQuaternion p.2))
        ∂cylinderMeasure := by
  refine lintegral_congr_ae ((valueAt_ofClass_toClass hu).mono fun p hp => ?_)
  dsimp only
  rw [mul_assoc, energy_eq_lengthSq]
  have h : ∀ ν, formComponent (ofClass (toClass u)) ν p.1 (toQuaternion p.2) =
      formComponent u ν p.1 (toQuaternion p.2) := fun ν =>
    Fin.cases (congrArg Prod.fst hp) (fun a => congrFun (congrArg Prod.snd hp) a) ν
  simp only [lengthSq, h]

/-- The covariant derivative along `E_μ` for the round metric and the connection `A`. -/
def covariant (A : PairPath) (μ : Fin 4) (u : PairPath) : PairPath := fun t =>
  (gradient (fun _ _ => 1) A u μ 0 t, fun a => gradient (fun _ _ => 1) A u μ a.succ t)

theorem formComponent_covariant (A u : PairPath) (μ ν : Fin 4) :
    formComponent (covariant A μ u) ν = gradient (fun _ _ => 1) A u μ ν :=
  Fin.cases rfl (fun _ => rfl) ν

theorem mem_testPairs_iff {V : Set ℍ[ℝ]} {φ : PairPath} :
    φ ∈ testPairs V ↔ ∀ ν, formComponent φ ν ∈ testFunctions V := by
  rw [Fin.forall_fin_succ]
  exact Iff.rfl

theorem alongFrame_mem_testFunctions {V : Set ℍ[ℝ]} {φ : ℝ → ℍ[ℝ] → ℍ[ℝ]} (μ : Fin 4)
    (hφ : φ ∈ testFunctions V) : alongFrame μ φ ∈ testFunctions V := by
  refine Fin.cases ?_ (fun a => ?_) μ
  · exact deriv_mem_testFunctions hφ
  · exact frameDeriv_mem_testFunctions a hφ

theorem pairing_alongFrame {V : Set ℍ[ℝ]} {η φ : ℝ → ℍ[ℝ] → ℍ[ℝ]} (μ : Fin 4)
    (hη : η ∈ testFunctions V) (hφ : φ ∈ testFunctions V) :
    pairing η (alongFrame μ φ) = -pairing (alongFrame μ η) φ := by
  refine Fin.cases ?_ (fun a => ?_) μ
  · exact pairing_deriv hη hφ
  · exact pairing_frameDeriv a hη hφ

theorem contDiffAt_formComponent {A : PairPath} (hA : IsSmoothSection (fun _ => sphere 0 1) A)
    (ν : Fin 4) {p : ℝ × ℍ[ℝ]} (hp : p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℍ[ℝ] => formComponent A ν q.1 (‖q.2‖⁻¹ • q.2)) p := by
  have h : {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ sphere (0 : ℍ[ℝ]) 1} = {p | p.2 ≠ 0} := by
    ext q
    refine ⟨fun hq h0 => ?_, fun hq => mem_sphere_zero_iff_norm.2 (norm_inv_norm_smul hq)⟩
    simp [h0] at hq
  have h1 := hA.1
  have h2 := hA.2.1
  rw [h] at h1
  refine Fin.cases (h1.contDiffAt (isOpen_snd_ne_zero.mem_nhds hp)) (fun a => ?_) ν
  have h3 := h2 a
  rw [h] at h3
  exact h3.contDiffAt (isOpen_snd_ne_zero.mem_nhds hp)

theorem sum_smul_mem_testFunctions {V : Set ℍ[ℝ]} {φ : Fin 4 → ℝ → ℍ[ℝ] → ℍ[ℝ]}
    (hφ : ∀ ν, φ ν ∈ testFunctions V) (c : Fin 4 → ℝ) (s : Finset (Fin 4)) :
    (∑ ν ∈ s, c ν • φ ν) ∈ testFunctions V := by
  induction s using Finset.induction_on with
  | empty => exact zero_mem_testFunctions
  | insert ν s hν h =>
    rw [Finset.sum_insert hν, add_comm]
    exact add_smul_mem_testFunctions h (hφ ν) (c ν)

theorem covariant_mem_testPairs {A : PairPath} (hA : IsSmoothSection (fun _ => sphere 0 1) A)
    (μ : Fin 4) {φ : PairPath} (hφ : φ ∈ testPairs (sphere 0 1)) :
    covariant A μ φ ∈ testPairs (sphere 0 1) := by
  have hφ' := mem_testPairs_iff.1 hφ
  refine mem_testPairs_iff.2 fun ν => ?_
  have h1 : (fun t x => ⁅formComponent A μ t x, formComponent φ ν t x⁆) ∈
      testFunctions (sphere 0 1) := by
    refine map_mem_testFunctions (F := fun t x y => ⁅formComponent A μ t x, y⁆)
      (fun {ψ p} hp hψ => ?_) (fun _ _ => by rw [Ring.lie_def, mul_zero, zero_mul, sub_zero])
      (fun _ _ y _ => by
        rw [Ring.lie_def, Quaternion.re_sub, Quaternion.re_mul, Quaternion.re_mul]
        ring) (hφ' ν)
    have h2 := contDiffAt_formComponent hA μ (p := p) fun h => by simp [h] at hp
    exact (h2.mul hψ).sub (hψ.mul h2)
  have h2 := add_smul_mem_testFunctions (add_smul_mem_testFunctions
    (alongFrame_mem_testFunctions μ (hφ' ν)) h1 1) (sum_smul_mem_testFunctions hφ'
      (fun ρ => (frameBracket μ ν ρ - frameBracket ν ρ μ + frameBracket ρ μ ν) / 2) .univ) (-1)
  rw [formComponent_covariant]
  convert h2 using 1
  funext t x
  rw [gradient_one]
  simp [sub_eq_add_neg]

/-- The covariant derivative for the round metric is metric. -/
theorem sum_inner_gradient (A u v : PairPath) (μ : Fin 4) (t : ℝ) (x : ℍ[ℝ]) :
    ∑ ν, (⟪formComponent u ν t x, gradient (fun _ _ => 1) A v μ ν t x⟫ +
      ⟪gradient (fun _ _ => 1) A u μ ν t x, formComponent v ν t x⟫) =
    ∑ ν, (⟪formComponent u ν t x, alongFrame μ (formComponent v ν) t x⟫ +
      ⟪alongFrame μ (formComponent u ν) t x, formComponent v ν t x⟫) := by
  set c : Fin 4 → Fin 4 → ℝ := fun ν ρ =>
    (frameBracket μ ν ρ - frameBracket ν ρ μ + frameBracket ρ μ ν) / 2 with hc
  have h1 (ν ρ : Fin 4) : c ρ ν = -c ν ρ := by
    simp only [hc]
    rw [frameBracket_comm ρ μ ν, frameBracket_comm ν ρ μ, frameBracket_comm μ ν ρ]
    ring
  have h2 : ∑ ν, ∑ ρ, c ν ρ * (⟪formComponent u ν t x, formComponent v ρ t x⟫ +
      ⟪formComponent u ρ t x, formComponent v ν t x⟫) = 0 := by
    have h3 : ∑ ν, ∑ ρ, c ν ρ * (⟪formComponent u ν t x, formComponent v ρ t x⟫ +
        ⟪formComponent u ρ t x, formComponent v ν t x⟫) =
          -∑ ν, ∑ ρ, c ν ρ * (⟪formComponent u ν t x, formComponent v ρ t x⟫ +
            ⟪formComponent u ρ t x, formComponent v ν t x⟫) := by
      conv_lhs => rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun ρ _ => by
        rw [h1 ν ρ]
        ring
    linarith
  have h3 (ν : Fin 4) : ⟪formComponent u ν t x, gradient (fun _ _ => 1) A v μ ν t x⟫ +
      ⟪gradient (fun _ _ => 1) A u μ ν t x, formComponent v ν t x⟫ =
        ⟪formComponent u ν t x, alongFrame μ (formComponent v ν) t x⟫ +
          ⟪alongFrame μ (formComponent u ν) t x, formComponent v ν t x⟫ -
            ∑ ρ, c ν ρ * (⟪formComponent u ν t x, formComponent v ρ t x⟫ +
              ⟪formComponent u ρ t x, formComponent v ν t x⟫) := by
    have h4 := inner_lie_add_inner_lie (formComponent A μ t x) (formComponent u ν t x)
      (formComponent v ν t x)
    simp only [gradient_one, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      inner_sum, sum_inner, real_inner_smul_left, real_inner_smul_right, mul_add,
      Finset.sum_add_distrib, hc]
    linear_combination h4
  rw [Finset.sum_congr rfl fun ν _ => h3 ν, Finset.sum_sub_distrib, h2, sub_zero]

/-- Integration by parts for the covariant derivative. -/
theorem integralAgainst_covariant {A : PairPath} (hA : IsSmoothSection (fun _ => sphere 0 1) A)
    (μ : Fin 4) {η φ : PairPath} (hη : η ∈ testPairs (sphere 0 1))
    (hφ : φ ∈ testPairs (sphere 0 1)) :
    integralAgainst η (covariant A μ φ) = -integralAgainst (covariant A μ η) φ := by
  have hη' := mem_testPairs_iff.1 hη
  have hφ' := mem_testPairs_iff.1 hφ
  have h1 {η φ : PairPath} (hη : η ∈ testPairs (sphere 0 1)) (hφ : φ ∈ testPairs (sphere 0 1)) :
      integralAgainst η φ = ∑ ν, pairing (formComponent η ν) (formComponent φ ν) := by
    rw [integralAgainst_eq_pairing hη hφ, Fin.sum_univ_succ (n := 3)]
    rfl
  have h2 {f g f' g' : Fin 4 → ℝ → ℍ[ℝ] → ℍ[ℝ]} (hf : ∀ ν, f ν ∈ testFunctions (sphere 0 1))
      (hg : ∀ ν, g ν ∈ testFunctions (sphere 0 1)) (hf' : ∀ ν, f' ν ∈ testFunctions (sphere 0 1))
      (hg' : ∀ ν, g' ν ∈ testFunctions (sphere 0 1)) :
      ∑ ν, (pairing (f ν) (g ν) + pairing (f' ν) (g' ν)) = ∫ p, ∑ ν,
        (⟪f ν p.1 (toQuaternion p.2), g ν p.1 (toQuaternion p.2)⟫ +
          ⟪f' ν p.1 (toQuaternion p.2), g' ν p.1 (toQuaternion p.2)⟫) ∂cylinderMeasure := by
    have i1 (ν : Fin 4) := integrable_inner_testFunctions (hf ν) (hg ν)
    have i2 (ν : Fin 4) := integrable_inner_testFunctions (hf' ν) (hg' ν)
    exact ((integral_finsetSum .univ fun ν _ => (i1 ν).add (i2 ν)).trans
      (Finset.sum_congr rfl fun ν _ => integral_add (i1 ν) (i2 ν))).symm
  have h3 := mem_testPairs_iff.1 (covariant_mem_testPairs hA μ hφ)
  have h4 := mem_testPairs_iff.1 (covariant_mem_testPairs hA μ hη)
  rw [eq_neg_iff_add_eq_zero, h1 hη (covariant_mem_testPairs hA μ hφ),
    h1 (covariant_mem_testPairs hA μ hη) hφ, ← Finset.sum_add_distrib, h2 hη' h3 h4 hφ']
  simp only [formComponent_covariant, sum_inner_gradient]
  rw [← h2 hη' (fun ν => alongFrame_mem_testFunctions μ (hφ' ν))
    (fun ν => alongFrame_mem_testFunctions μ (hη' ν)) hφ']
  exact Finset.sum_eq_zero fun ν _ => by
    rw [pairing_alongFrame μ (hη' ν) (hφ' ν), neg_add_cancel]

theorem smul_mem_testPairs {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) {φ : PairPath}
    (hφ : φ ∈ testPairs (sphere 0 1)) : (fun t => c t • φ t) ∈ testPairs (sphere 0 1) := by
  refine mem_testPairs_iff.2 fun ν => ?_
  have h : formComponent (fun t => c t • φ t) ν = fun t x => c t • formComponent φ ν t x :=
    Fin.cases rfl (fun _ => rfl) ν
  rw [h]
  exact map_mem_testFunctions (F := fun t _ y => c t • y)
    (fun {ψ p} _ hψ => (hc.contDiffAt.comp p contDiffAt_fst).smul hψ) (fun _ _ => smul_zero _)
    (fun _ _ y hy => by simp [hy]) (mem_testPairs_iff.1 hφ ν)

theorem integrable_lengthSq {φ : PairPath} (hφ : φ ∈ testPairs (sphere 0 1)) (c : ℝ) :
    Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 4) =>
      Real.exp (c * p.1) * lengthSq φ p.1 (toQuaternion p.2)) cylinderMeasure := by
  have h1 := mem_testPairs_iff.1 (smul_mem_testPairs (c := fun t => Real.exp (c * t))
    (by fun_prop) hφ)
  refine (integrable_finsetSum .univ fun ν _ => integrable_inner_testFunctions (h1 ν)
    (mem_testPairs_iff.1 hφ ν)).congr (.of_forall fun p => ?_)
  have h (ν : Fin 4) : formComponent (fun t => Real.exp (c * t) • φ t) ν p.1 (toQuaternion p.2) =
      Real.exp (c * p.1) • formComponent φ ν p.1 (toQuaternion p.2) :=
    Fin.cases rfl (fun _ => rfl) ν
  simp only [h, real_inner_smul_left, real_inner_self_eq_norm_sq, lengthSq, Finset.mul_sum]

theorem gradientSq_one (A u : PairPath) (t : ℝ) (x : ℍ[ℝ]) :
    ∑ μ, ∑ ν, ‖gradient (fun _ _ => 1) A u μ ν t x‖ ^ 2 =
      ∑ μ, lengthSq (covariant A μ u) t x := by
  simp only [lengthSq, formComponent_covariant]

theorem gradientNormSq_eq_lintegral (A u : PairPath) (ε : ℝ) :
    roundCylinder.gradientNormSq (fun _ _ => 1) A ε u =
      ∫⁻ p, ENNReal.ofReal (Real.exp (2 * ε * p.1) *
        ∑ μ, lengthSq (covariant A μ u) p.1 (toQuaternion p.2)) ∂cylinderMeasure := by
  refine lintegral_congr fun p => congrArg ENNReal.ofReal ?_
  have h : roundCylinder.density p.1 (toQuaternion p.2) = 1 := by
    simp [roundCylinder, cylinderData, SobolevData.density]
  have h1 : (1 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹ = 1 := inv_one
  rw [h]
  simp only [h1, mul_one, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, real_inner_self_eq_norm_sq, gradientSq_one]

/-- The norm of the covariant derivative of a smooth section with compact support. -/
theorem gradientNormSq_eq {A : PairPath} (hA : IsSmoothSection (fun _ => sphere 0 1) A)
    {φ : PairPath} (hφ : φ ∈ testPairs (sphere 0 1)) (ε : ℝ) :
    roundCylinder.gradientNormSq (fun _ _ => 1) A ε φ =
      ENNReal.ofReal (∑ μ, ∫ p, Real.exp (2 * ε * p.1) *
        lengthSq (covariant A μ φ) p.1 (toQuaternion p.2) ∂cylinderMeasure) := by
  have h1 (μ : Fin 4) := integrable_lengthSq (covariant_mem_testPairs hA μ hφ) (2 * ε)
  rw [← integral_finsetSum .univ fun μ _ => h1 μ,
    ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum .univ fun μ _ => h1 μ)]
  · exact (gradientNormSq_eq_lintegral A φ ε).trans
      (lintegral_congr fun p => congrArg ENNReal.ofReal (Finset.mul_sum ..))
  · refine .of_forall fun p => Finset.sum_nonneg fun μ _ => mul_nonneg (Real.exp_pos _).le ?_
    exact Finset.sum_nonneg fun ν _ => sq_nonneg _

theorem alongFrame_add_smul {φ ψ : ℝ → ℍ[ℝ] → ℍ[ℝ]} (hφ : φ ∈ testFunctions (sphere 0 1))
    (hψ : ψ ∈ testFunctions (sphere 0 1)) (c : ℝ) (μ : Fin 4) {t : ℝ} {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    alongFrame μ (φ + c • ψ) t x = alongFrame μ φ t x + c • alongFrame μ ψ t x := by
  refine Fin.cases ?_ (fun a => ?_) μ
  · have h1 := (fderiv_radial_fst hφ.1 t hx)
    have h2 := (fderiv_radial_fst hψ.1 t hx)
    exact (h1.add (h2.const_smul c)).deriv.trans (by rw [← h1.deriv, ← h2.deriv]; rfl)
  · have h1 := hasDerivAt_comp_frameCurve_of_smoothOn (smoothOn_of_mem_testFunctions hφ t) a hx 0
    have h2 := hasDerivAt_comp_frameCurve_of_smoothOn (smoothOn_of_mem_testFunctions hψ t) a hx 0
    exact (h1.add (h2.const_smul c)).deriv.trans (by rw [← h1.deriv, ← h2.deriv]; rfl)

theorem covariant_add_smul {φ ψ : PairPath} (hφ : φ ∈ testPairs (sphere 0 1))
    (hψ : ψ ∈ testPairs (sphere 0 1)) (A : PairPath) (c : ℝ) (μ ν : Fin 4) {t : ℝ} {x : ℍ[ℝ]}
    (hx : ‖x‖ = 1) : formComponent (covariant A μ (φ + c • ψ)) ν t x =
      formComponent (covariant A μ φ) ν t x + c • formComponent (covariant A μ ψ) ν t x := by
  have h (ν : Fin 4) : formComponent (φ + c • ψ) ν = formComponent φ ν + c • formComponent ψ ν :=
    Fin.cases rfl (fun _ => rfl) ν
  simp only [formComponent_covariant, gradient_one, h, alongFrame_add_smul
    (mem_testPairs_iff.1 hφ ν) (mem_testPairs_iff.1 hψ ν) c μ hx, Pi.add_apply, Pi.smul_apply,
    smul_add, Finset.sum_add_distrib, smul_sub, smul_smul, mul_comm _ c, Finset.smul_sum,
    Ring.lie_def, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  abel

/-- The square of the norm of the covariant derivative of a smooth section with compact support. -/
def gradientIntegral (A : PairPath) (ε : ℝ) (φ : PairPath) : ℝ :=
  ∑ μ, ∫ p, Real.exp (2 * ε * p.1) *
    lengthSq (covariant A μ φ) p.1 (toQuaternion p.2) ∂cylinderMeasure

theorem gradientIntegral_add_smul_le {A : PairPath} (hA : IsSmoothSection (fun _ => sphere 0 1) A)
    {φ ψ : PairPath} (hφ : φ ∈ testPairs (sphere 0 1)) (hψ : ψ ∈ testPairs (sphere 0 1))
    (c ε : ℝ) : gradientIntegral A ε (φ + c • ψ) ≤
      2 * gradientIntegral A ε φ + 2 * c ^ 2 * gradientIntegral A ε ψ := by
  have h0 : φ + c • ψ ∈ testPairs (sphere 0 1) := by
    rw [← testSections_roundCylinder] at hφ hψ ⊢
    exact SobolevData.add_smul_mem_testSections hφ hψ c
  simp only [gradientIntegral, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun μ _ => ?_
  have h1 := integrable_lengthSq (covariant_mem_testPairs hA μ hφ) (2 * ε)
  have h2 := integrable_lengthSq (covariant_mem_testPairs hA μ hψ) (2 * ε)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h1.const_mul _) (h2.const_mul _)]
  refine integral_mono_ae (integrable_lengthSq (covariant_mem_testPairs hA μ h0) (2 * ε))
    ((h1.const_mul _).add (h2.const_mul _)) (SobolevData.ae_norm_eq_one.mono fun p hp => ?_)
  have h3 (v w : ℍ[ℝ]) : ‖v + c • w‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 + 2 * c ^ 2 * ‖w‖ ^ 2 := by
    have h4 := norm_add_le v (c • w)
    rw [norm_smul, Real.norm_eq_abs] at h4
    nlinarith [norm_nonneg (v + c • w), norm_nonneg v, norm_nonneg w, abs_nonneg c, sq_abs c,
      sq_nonneg (‖v‖ - |c| * ‖w‖), mul_nonneg (abs_nonneg c) (norm_nonneg w)]
  have h4 : lengthSq (covariant A μ (φ + c • ψ)) p.1 (toQuaternion p.2) ≤
      2 * lengthSq (covariant A μ φ) p.1 (toQuaternion p.2) +
        2 * c ^ 2 * lengthSq (covariant A μ ψ) p.1 (toQuaternion p.2) := by
    simp only [lengthSq, covariant_add_smul hφ hψ A c μ _ hp, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun ν _ => h3 _ _
  refine (mul_le_mul_of_nonneg_left h4 (Real.exp_pos (2 * ε * p.1)).le).trans (le_of_eq ?_)
  ring

theorem integralAgainst_eq_sum (η φ : PairPath) : integralAgainst η φ =
      ∫ p, ∑ ν, ⟪formComponent η ν p.1 (toQuaternion p.2),
        formComponent φ ν p.1 (toQuaternion p.2)⟫ ∂cylinderMeasure := by
  simp only [Fin.sum_univ_succ (n := 3)]
  rfl

/-- Integration against the sections of the Sobolev space is bounded by their covariant
derivatives. -/
theorem exists_bound_of_mem_sobolevSpace {A : PairPath} {ε : ℝ}
    (hA : IsSmoothSection (fun _ => sphere 0 1) A) {u : SectionClass}
    (hu : u ∈ sobolevSpace A ε) : ∃ M : ℝ, ∀ ψ : Fin 4 → PairPath,
      (∀ μ, ψ μ ∈ testPairs (sphere 0 1)) →
        -2 * ∑ μ, integralAgainst (covariant A μ (ψ μ)) (ofClass u) ≤ M + ∑ μ, ∫ p,
          Real.exp (-(2 * ε) * p.1) * lengthSq (ψ μ) p.1 (toQuaternion p.2) ∂cylinderMeasure := by
  obtain ⟨⟨-, hu⟩, φ, hφ, h1, h2⟩ := hu
  rw [testSections_roundCylinder] at hφ
  have hsub (m n : ℕ) : φ m - φ n ∈ testPairs (sphere 0 1) := by
    rw [← testSections_roundCylinder] at hφ ⊢
    have h := SobolevData.add_smul_mem_testSections (hφ m) (hφ n) (-1)
    rwa [neg_one_smul, ← sub_eq_add_neg] at h
  obtain ⟨N, hN⟩ : ∃ N, ∀ n ≥ N, gradientIntegral A ε (φ n - φ N) ≤ 1 := by
    obtain ⟨⟨N, N'⟩, h3⟩ := eventually_atTop.1 (h2.eventually (ge_mem_nhds one_pos))
    refine ⟨max N N', fun n hn => ?_⟩
    have h4 := h3 (n, max N N') ⟨(le_max_left _ _).trans hn, le_max_right _ _⟩
    rwa [gradientNormSq_eq hA (hsub _ _), ENNReal.ofReal_le_one] at h4
  refine ⟨2 + 2 * gradientIntegral A ε (φ N), fun ψ hψ => ?_⟩
  have h3 (n : ℕ) (hn : N ≤ n) :
      gradientIntegral A ε (φ n) ≤ 2 + 2 * gradientIntegral A ε (φ N) := by
    have h4 := gradientIntegral_add_smul_le hA (hsub n N) (hφ N) 1 ε
    rw [one_smul, sub_add_cancel] at h4
    linarith [hN n hn]
  have h4 (μ : Fin 4) := SobolevData.tendsto_integralAgainst isQuadratic_norm
    (testSections_roundCylinder ▸ covariant_mem_testPairs hA μ (hψ μ)) hu h1
  refine le_of_tendsto ((tendsto_finsetSum .univ fun μ _ => h4 μ).const_mul (-2)) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  refine le_trans ?_ (add_le_add_left (h3 n hn) _)
  rw [gradientIntegral, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun μ _ => ?_
  have h5 := covariant_mem_testPairs hA μ (hφ n)
  have h6 : -2 * integralAgainst (covariant A μ (ψ μ)) (ofClass (toClass (φ n))) =
      2 * integralAgainst (ψ μ) (covariant A μ (φ n)) := by
    rw [integralAgainst_covariant hA μ (hψ μ) (hφ n), integralAgainst_congr _
      (valueAt_ofClass_toClass (SobolevData.aestronglyMeasurable_of_test (S := roundCylinder)
        (testSections_roundCylinder ▸ hφ n)))]
    ring
  rw [h6, ← integral_add (integrable_lengthSq h5 _) (integrable_lengthSq (hψ μ) _),
    integralAgainst_eq_sum, ← integral_const_mul]
  refine integral_mono ((integrable_finsetSum .univ fun ν _ => integrable_inner_testFunctions
    (mem_testPairs_iff.1 (hψ μ) ν) (mem_testPairs_iff.1 h5 ν)).const_mul 2)
    ((integrable_lengthSq h5 _).add (integrable_lengthSq (hψ μ) _)) fun p => ?_
  simp only [lengthSq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ν _ => ?_
  set v := formComponent (ψ μ) ν p.1 (toQuaternion p.2)
  set w := formComponent (covariant A μ (φ n)) ν p.1 (toQuaternion p.2)
  have e1 := Real.exp_pos (ε * p.1)
  have e2 : Real.exp (2 * ε * p.1) = Real.exp (ε * p.1) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have e3 : Real.exp (-(2 * ε) * p.1) = (Real.exp (ε * p.1) ^ 2)⁻¹ := by
    rw [← e2, ← Real.exp_neg]
    congr 1
    ring
  have e4 := real_inner_le_norm v w
  have e5 := sq_nonneg (Real.exp (ε * p.1) * ‖w‖ - (Real.exp (ε * p.1))⁻¹ * ‖v‖)
  have e6 : (Real.exp (ε * p.1) * ‖w‖) * ((Real.exp (ε * p.1))⁻¹ * ‖v‖) = ‖v‖ * ‖w‖ := by
    field_simp
  rw [e2, e3]
  have e7 : (Real.exp (ε * p.1) ^ 2)⁻¹ * ‖v‖ ^ 2 = ((Real.exp (ε * p.1))⁻¹ * ‖v‖) ^ 2 := by
    rw [mul_pow, inv_pow]
  rw [e7]
  nlinarith


/-- The derivatives of the cut-off functions are bounded. -/
theorem exists_abs_deriv_wideBump_le : ∃ C : ℝ, ∀ R ≥ (1 : ℝ), ∀ t, |deriv (wideBump R) t| ≤ C := by
  obtain ⟨C, hC⟩ := (bump.hasCompactSupport.deriv).exists_bound_of_continuous
    ((bump.contDiff (n := 1)).continuous_deriv le_rfl)
  refine ⟨C, fun R hR t => ?_⟩
  rw [deriv_wideBump, abs_div, abs_of_pos (one_pos.trans_le hR)]
  exact (div_le_self (abs_nonneg _) hR).trans (hC _)

theorem cutoff_mem_testPairs {u : PairPath} (hu : IsSmoothSection (fun _ => sphere 0 1) u) {R : ℝ}
    (hR : 0 < R) : (fun t => wideBump R t • u t) ∈ testPairs (sphere 0 1) := by
  refine mem_testPairs_iff.2 fun ν => ?_
  have h : formComponent (fun t => wideBump R t • u t) ν =
      fun t x => wideBump R t • formComponent u ν t x := Fin.cases rfl (fun _ => rfl) ν
  rw [h]
  refine ⟨fun p hp => ?_, fun t x => ?_, tsupport (wideBump R) ×ˢ sphere 0 1,
    (hasCompactSupport_wideBump hR).isCompact.prod (isCompact_sphere _ _), fun p hp => hp.2,
    fun t x hx => ?_⟩
  · exact (((contDiff_wideBump R).contDiffAt.comp p contDiffAt_fst).smul
      (contDiffAt_formComponent hu ν hp)).contDiffWithinAt
  · have h1 : (formComponent u ν t x).re = 0 :=
      Fin.cases (hu.2.2 t x).1 (fun a => ((hu.2.2 t x).2.2 a).1) ν
    simp [h1]
  · by_cases h1 : x ∈ sphere (0 : ℍ[ℝ]) 1
    · have h2 : wideBump R t = 0 := image_eq_zero_of_notMem_tsupport fun h2 => hx ⟨h2, h1⟩
      exact (congrArg (· • _) h2).trans (zero_smul ℝ _)
    · have h2 : formComponent u ν t x = 0 :=
        Fin.cases ((hu.2.2 t x).2.1 h1) (fun a => ((hu.2.2 t x).2.2 a).2 h1) ν
      exact (congrArg (wideBump R t • ·) h2).trans (smul_zero _)

/-- The components of `u` are smooth over the sphere. -/
def HasSmoothComponents (u : PairPath) : Prop := ∀ ν, ContDiffOn ℝ ∞
  (fun p : ℝ × ℍ[ℝ] => formComponent u ν p.1 (‖p.2‖⁻¹ • p.2)) {p | p.2 ≠ 0}

theorem hasSmoothComponents_of_isSmoothSection {u : PairPath}
    (hu : IsSmoothSection (fun _ => sphere 0 1) u) : HasSmoothComponents u :=
  fun ν _ hp => (contDiffAt_formComponent hu ν hp).contDiffWithinAt

theorem hasSmoothComponents_of_mem {u : PairPath} (hu : u ∈ testPairs (sphere 0 1)) :
    HasSmoothComponents u := fun ν => (mem_testPairs_iff.1 hu ν).1

/-- The covariant derivative of a product with a function of the time. -/
theorem covariant_smul {u : PairPath} (hu : HasSmoothComponents u) (A : PairPath)
    {c : ℝ → ℝ} {t : ℝ} (hc : DifferentiableAt ℝ c t) (μ ν : Fin 4) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    formComponent (covariant A μ fun t => c t • u t) ν t x =
      c t • formComponent (covariant A μ u) ν t x +
        (if μ = 0 then deriv c t else 0) • formComponent u ν t x := by
  have h (ν : Fin 4) : formComponent (fun t => c t • u t) ν =
      fun t x => c t • formComponent u ν t x := Fin.cases rfl (fun _ => rfl) ν
  have h1 : alongFrame μ (fun t x => c t • formComponent u ν t x) t x =
      c t • alongFrame μ (formComponent u ν) t x +
        (if μ = 0 then deriv c t else 0) • formComponent u ν t x := by
    refine Fin.cases ?_ (fun a => ?_) μ
    · have h3 := fderiv_radial_fst (hu ν) t hx
      rw [if_pos rfl]
      refine (hc.hasDerivAt.smul h3).deriv.trans ?_
      rw [← h3.deriv]
      rfl
    · rw [if_neg (Fin.succ_ne_zero a), zero_smul, add_zero]
      exact deriv_fun_const_smul_field _ _
  simp only [formComponent_covariant, gradient_one, h, h1]
  simp only [Finset.smul_sum, smul_add, smul_sub, smul_smul, mul_comm _ (c t), Ring.lie_def,
    mul_smul_comm, smul_mul_assoc]
  abel

/-- The derivative of the cut-off function vanishes where it is constant. -/
theorem deriv_wideBump_eq_zero {R t : ℝ} (hR : 0 < R) (ht : |t| < R ∨ 2 * R < |t|) :
    deriv (wideBump R) t = 0 := by
  rcases ht with ht | ht
  · have h : wideBump R =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds ht] with s hs
      exact wideBump_eq_one hR (le_of_lt hs)
    exact h.deriv_eq.trans (deriv_const t 1)
  · have h : wideBump R =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds ht] with s hs
      exact wideBump_eq_zero hR (le_of_lt hs)
    exact h.deriv_eq.trans (deriv_const t 0)

theorem aestronglyMeasurable_of_isSmoothSection {u : PairPath}
    (hu : IsSmoothSection (fun _ => sphere 0 1) u) :
    AEStronglyMeasurable (valueAt u) cylinderMeasure := by
  have h (n : ℕ) := SobolevData.aestronglyMeasurable_of_test (S := roundCylinder)
    (testSections_roundCylinder ▸ cutoff_mem_testPairs hu (R := n + 1) (by positivity))
  refine aestronglyMeasurable_of_tendsto_ae atTop h (.of_forall fun p => ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈|p.1|⌉₊] with n hn
  have h1 : wideBump (n + 1) p.1 = 1 := wideBump_eq_one (by positivity)
    ((Nat.le_ceil _).trans ((Nat.cast_le.2 hn).trans (by linarith)))
  simp [valueAt, h1]

theorem lengthSq_nonneg (u : PairPath) (t : ℝ) (x : ℍ[ℝ]) : 0 ≤ lengthSq u t x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The covariant derivative of a smooth section of the Sobolev space is square integrable over
bounded times, with one bound. -/
theorem exists_integral_wideBump_le {A u : PairPath} {ε : ℝ}
    (hA : IsSmoothSection (fun _ => sphere 0 1) A) (hu : IsSmoothSection (fun _ => sphere 0 1) u)
    (h : toClass u ∈ sobolevSpace A ε) : ∃ M : ℝ, ∀ R ≥ (1 : ℝ),
      ∫⁻ p, ENNReal.ofReal (wideBump R p.1 * (Real.exp (2 * ε * p.1) *
        ∑ μ, lengthSq (covariant A μ u) p.1 (toQuaternion p.2))) ∂cylinderMeasure ≤
          ENNReal.ofReal M := by
  obtain ⟨M, hM⟩ := exists_bound_of_mem_sobolevSpace hA h
  refine ⟨M, fun R hR => ?_⟩
  have hR0 : 0 < R := one_pos.trans_le hR
  have h3R : 0 < 3 * R := by linarith
  set v : PairPath := fun t => wideBump (3 * R) t • u t with hv
  have hv1 : v ∈ testPairs (sphere 0 1) := cutoff_mem_testPairs hu h3R
  set c : ℝ → ℝ := fun t => wideBump R t * Real.exp (2 * ε * t) with hc
  have hcs : ContDiff ℝ ∞ c := (contDiff_wideBump R).mul (by fun_prop)
  have hv2 (μ : Fin 4) := covariant_mem_testPairs hA μ hv1
  have hψ (μ : Fin 4) : (fun t => c t • covariant A μ v t) ∈ testPairs (sphere 0 1) :=
    smul_mem_testPairs hcs (hv2 μ)
  have hcomp (w : PairPath) (ν : Fin 4) (t : ℝ) (x : ℍ[ℝ]) :
      formComponent (fun t => c t • w t) ν t x = c t • formComponent w ν t x :=
    Fin.cases rfl (fun _ => rfl) ν
  have hvu (ν : Fin 4) {t : ℝ} (ht : |t| ≤ 3 * R) (x : ℍ[ℝ]) :
      formComponent v ν t x = formComponent u ν t x := by
    have h3 : formComponent v ν t x = wideBump (3 * R) t • formComponent u ν t x :=
      Fin.cases rfl (fun _ => rfl) ν
    rw [h3, wideBump_eq_one h3R ht, one_smul]
  have h1 := hM (fun μ t => c t • covariant A μ v t) hψ
  have h2 (μ : Fin 4) : integralAgainst (covariant A μ fun t => c t • covariant A μ v t)
      (ofClass (toClass u)) = -∫ p, c p.1 * lengthSq (covariant A μ v) p.1 (toQuaternion p.2)
        ∂cylinderMeasure := by
    have h3 : integralAgainst (covariant A μ fun t => c t • covariant A μ v t)
        (ofClass (toClass u)) = integralAgainst (covariant A μ fun t => c t • covariant A μ v t)
          v := by
      rw [integralAgainst_congr _ (valueAt_ofClass_toClass
        (aestronglyMeasurable_of_isSmoothSection hu)), integralAgainst_eq_sum,
        integralAgainst_eq_sum]
      refine integral_congr_ae (SobolevData.ae_norm_eq_one.mono fun p hp =>
        Finset.sum_congr rfl fun ν _ => ?_)
      rcases le_or_gt |p.1| (3 * R) with ht | ht
      · rw [hvu ν ht]
      · have ht2 : 2 * R < |p.1| := by linarith
        have h4 : c =ᶠ[𝓝 p.1] fun _ => 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds ht2] with s hs
          rw [hc]
          dsimp only
          rw [wideBump_eq_zero hR0 (le_of_lt hs), zero_mul]
        rw [covariant_smul (hasSmoothComponents_of_mem (hv2 μ)) A
          (hcs.contDiffAt.differentiableAt (by simp)) μ ν hp, h4.deriv_eq, h4.eq_of_nhds]
        simp
    rw [h3, ← neg_eq_iff_eq_neg, ← integralAgainst_covariant hA μ (hψ μ) hv1,
      integralAgainst_eq_sum]
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only [hcomp, real_inner_smul_left, real_inner_self_eq_norm_sq, lengthSq, Finset.mul_sum]
  have hint (μ : Fin 4) : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 4) =>
      c p.1 * lengthSq (covariant A μ v) p.1 (toQuaternion p.2)) cylinderMeasure := by
    refine (integrable_finsetSum .univ fun ν _ => integrable_inner_testFunctions
      (mem_testPairs_iff.1 (hψ μ) ν) (mem_testPairs_iff.1 (hv2 μ) ν)).congr (.of_forall fun p => ?_)
    simp only [hcomp, real_inner_smul_left, real_inner_self_eq_norm_sq, lengthSq, Finset.mul_sum]
  have h3 (μ : Fin 4) : ∫ p, Real.exp (-(2 * ε) * p.1) *
      lengthSq (fun t => c t • covariant A μ v t) p.1 (toQuaternion p.2) ∂cylinderMeasure ≤
        ∫ p, c p.1 * lengthSq (covariant A μ v) p.1 (toQuaternion p.2) ∂cylinderMeasure := by
    refine integral_mono (integrable_lengthSq (hψ μ) _) (hint μ) fun p => ?_
    have h4 : lengthSq (fun t => c t • covariant A μ v t) p.1 (toQuaternion p.2) =
        c p.1 ^ 2 * lengthSq (covariant A μ v) p.1 (toQuaternion p.2) := by
      simp only [lengthSq, hcomp, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Finset.mul_sum]
    have h5 : Real.exp (-(2 * ε) * p.1) * c p.1 = wideBump R p.1 := by
      rw [hc]
      dsimp only
      rw [mul_left_comm, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    have h6 : 0 ≤ c p.1 := mul_nonneg (wideBump_mem R p.1).1 (Real.exp_pos _).le
    dsimp only
    rw [h4, sq, mul_assoc (c p.1), ← mul_assoc, h5]
    exact mul_le_of_le_one_left (mul_nonneg h6 (lengthSq_nonneg _ _ _)) (wideBump_mem R p.1).2
  have h4 : ∑ μ, ∫ p, c p.1 * lengthSq (covariant A μ v) p.1 (toQuaternion p.2)
      ∂cylinderMeasure ≤ M := by
    have h5 := Finset.sum_le_sum fun μ (_ : μ ∈ Finset.univ) => h3 μ
    simp only [h2, Finset.sum_neg_distrib] at h1
    linarith
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h4)
  rw [← integral_finsetSum .univ fun μ _ => hint μ,
    ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum .univ fun μ _ => hint μ)]
  · refine lintegral_congr_ae (SobolevData.ae_norm_eq_one.mono fun p hp => congrArg _ ?_)
    rcases lt_or_ge |p.1| (3 * R) with ht | ht
    · have h5 (μ : Fin 4) : lengthSq (covariant A μ v) p.1 (toQuaternion p.2) =
          lengthSq (covariant A μ u) p.1 (toQuaternion p.2) := by
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [hv, covariant_smul (hasSmoothComponents_of_isSmoothSection hu) A
          ((contDiff_wideBump _).contDiffAt.differentiableAt (n := ∞) (by simp)) μ ν hp,
          deriv_wideBump_eq_zero h3R (.inl ht), wideBump_eq_one h3R ht.le]
        simp
      simp only [h5, hc, Finset.mul_sum, mul_assoc]
    · have h5 : wideBump R p.1 = 0 := wideBump_eq_zero hR0 (by linarith)
      simp [hc, h5]
  · exact .of_forall fun p => Finset.sum_nonneg fun μ _ => mul_nonneg
      (mul_nonneg (wideBump_mem R p.1).1 (Real.exp_pos _).le) (lengthSq_nonneg _ _ _)

theorem eventually_lt_natCast_add_one (t : ℝ) : ∀ᶠ n : ℕ in atTop, |t| < n + 1 := by
  filter_upwards [eventually_ge_atTop ⌈|t|⌉₊] with n hn
  exact ((Nat.le_ceil _).trans (Nat.cast_le.2 hn)).trans_lt (lt_add_one _)

theorem covariant_wideBump {u : PairPath} (hu : HasSmoothComponents u) (A : PairPath) {R t : ℝ}
    (ht : |t| < R) (μ ν : Fin 4) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    formComponent (covariant A μ fun t => wideBump R t • u t) ν t x =
      formComponent (covariant A μ u) ν t x := by
  have hR : 0 < R := (abs_nonneg t).trans_lt ht
  rw [covariant_smul hu A ((contDiff_wideBump _).contDiffAt.differentiableAt (n := ∞) (by simp))
    μ ν hx, deriv_wideBump_eq_zero hR (.inl ht), wideBump_eq_one hR ht.le]
  simp

theorem aemeasurable_lengthSq_covariant {A u : PairPath}
    (hA : IsSmoothSection (fun _ => sphere 0 1) A) (hu : IsSmoothSection (fun _ => sphere 0 1) u)
    (μ : Fin 4) : AEMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin 4) =>
      lengthSq (covariant A μ u) p.1 (toQuaternion p.2)) cylinderMeasure := by
  have h (n : ℕ) := (integrable_lengthSq (covariant_mem_testPairs hA μ
    (cutoff_mem_testPairs hu (R := n + 1) (by positivity))) 0).aemeasurable
  refine aemeasurable_of_tendsto_metrizable_ae atTop h
    (SobolevData.ae_norm_eq_one.mono fun p hp => tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_lt_natCast_add_one p.1] with n hn
  simp only [zero_mul, Real.exp_zero, one_mul, lengthSq,
    covariant_wideBump (hasSmoothComponents_of_isSmoothSection hu) A hn μ _ hp]

/-- The covariant derivative of a smooth section of the Sobolev space is square integrable. -/
theorem gradientNormSq_lt_top {A u : PairPath} {ε : ℝ}
    (hA : IsSmoothSection (fun _ => sphere 0 1) A) (hu : IsSmoothSection (fun _ => sphere 0 1) u)
    (h : toClass u ∈ sobolevSpace A ε) :
    roundCylinder.gradientNormSq (fun _ _ => 1) A ε u < ⊤ := by
  obtain ⟨M, hM⟩ := exists_integral_wideBump_le hA hu h
  rw [gradientNormSq_eq_lintegral]
  have h1 (p : ℝ × EuclideanSpace ℝ (Fin 4)) : Tendsto (fun n : ℕ => ENNReal.ofReal
      (wideBump (n + 1) p.1 * (Real.exp (2 * ε * p.1) *
        ∑ μ, lengthSq (covariant A μ u) p.1 (toQuaternion p.2)))) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (2 * ε * p.1) *
        ∑ μ, lengthSq (covariant A μ u) p.1 (toQuaternion p.2)))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_natCast_add_one p.1] with n hn
    rw [wideBump_eq_one (by positivity) hn.le, one_mul]
  simp only [← fun p => (h1 p).liminf_eq]
  refine ((lintegral_liminf_le' fun n => ?_).trans (liminf_le_of_frequently_le'
    (Frequently.of_forall fun n : ℕ => hM (n + 1) (by simp)))).trans_lt ENNReal.ofReal_lt_top
  have h2 : Continuous (wideBump (n + 1)) := (contDiff_wideBump _).continuous
  exact ((h2.measurable.comp measurable_fst).aemeasurable.mul
    ((by fun_prop : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin 4) =>
      Real.exp (2 * ε * p.1)).aemeasurable.mul (Finset.aemeasurable_fun_sum _ fun μ _ =>
        aemeasurable_lengthSq_covariant hA hu μ))).ennreal_ofReal

theorem aemeasurable_lengthSq {u : PairPath}
    (hu : AEStronglyMeasurable (valueAt u) cylinderMeasure) :
    AEMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin 4) => lengthSq u p.1 (toQuaternion p.2))
      cylinderMeasure := by
  simp only [lengthSq, Fin.sum_univ_succ (n := 3)]
  exact (hu.fst.norm.aemeasurable.pow_const 2).add (Finset.aemeasurable_fun_sum Finset.univ
    fun a _ => AEMeasurable.pow_const
      ((continuous_apply a).comp_aestronglyMeasurable hu.snd).norm.aemeasurable 2)

theorem lengthSq_smul (c : ℝ → ℝ) (u : PairPath) (t : ℝ) (x : ℍ[ℝ]) :
    lengthSq (fun t => c t • u t) t x = c t ^ 2 * lengthSq u t x := by
  have h (ν : Fin 4) : formComponent (fun t => c t • u t) ν t x = c t • formComponent u ν t x :=
    Fin.cases rfl (fun _ => rfl) ν
  simp only [lengthSq, h, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Finset.mul_sum]

theorem sum_lengthSq_covariant_smul_le {u : PairPath} (hu : HasSmoothComponents u) (A : PairPath)
    {c : ℝ → ℝ} {t K : ℝ} (hc : DifferentiableAt ℝ c t) (h1 : |c t| ≤ 1) (h2 : |deriv c t| ≤ K)
    {x : ℍ[ℝ]} (hx : ‖x‖ = 1) : ∑ μ, lengthSq (covariant A μ fun t => c t • u t) t x ≤
      2 * ∑ μ, lengthSq (covariant A μ u) t x + 2 * K ^ 2 * lengthSq u t x := by
  have h3 (v w : ℍ[ℝ]) (d : ℝ) : ‖c t • v + d • w‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 + 2 * d ^ 2 * ‖w‖ ^ 2 := by
    have h4 := norm_add_le (c t • v) (d • w)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at h4
    have h5 : |c t| * ‖v‖ ≤ ‖v‖ := mul_le_of_le_one_left (norm_nonneg v) h1
    have h6 : ‖c t • v + d • w‖ ≤ ‖v‖ + |d| * ‖w‖ := h4.trans (by linarith)
    have h7 : ‖c t • v + d • w‖ ^ 2 ≤ (‖v‖ + |d| * ‖w‖) ^ 2 := by gcongr
    nlinarith [sq_abs d, sq_nonneg (‖v‖ - |d| * ‖w‖)]
  have h4 : ∑ μ, lengthSq (covariant A μ fun t => c t • u t) t x ≤ ∑ μ : Fin 4,
      (2 * lengthSq (covariant A μ u) t x + 2 * (if μ = 0 then deriv c t else 0) ^ 2 *
        lengthSq u t x) := by
    refine Finset.sum_le_sum fun μ _ => ?_
    simp only [lengthSq, covariant_smul hu A hc μ _ hx, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun ν _ => h3 _ _ _
  refine h4.trans ?_
  have h5 : deriv c t ^ 2 ≤ K ^ 2 := sq_le_sq' (by linarith [neg_abs_le (deriv c t)])
    ((le_abs_self _).trans h2)
  have h6 := mul_le_mul_of_nonneg_right h5 (lengthSq_nonneg u t x)
  have h7 : ∑ μ : Fin 4, 2 * (if μ = 0 then deriv c t else 0) ^ 2 * lengthSq u t x =
      2 * deriv c t ^ 2 * lengthSq u t x :=
    (Finset.sum_eq_single 0 (fun μ _ hμ => by simp [hμ]) (by simp)).trans (by simp)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, h7]
  linarith

/-- The cut-off sections form a Cauchy sequence for the norm of the covariant derivative. -/
theorem tendsto_gradientNormSq_cutoff {A u : PairPath} {ε : ℝ}
    (hA : IsSmoothSection (fun _ => sphere 0 1) A) (hu : IsSmoothSection (fun _ => sphere 0 1) u)
    (h1 : ∫⁻ p, ENNReal.ofReal (Real.exp (2 * ε * p.1) * lengthSq u p.1 (toQuaternion p.2))
      ∂cylinderMeasure < ⊤)
    (h2 : ∫⁻ p, ENNReal.ofReal (Real.exp (2 * ε * p.1) *
      ∑ μ, lengthSq (covariant A μ u) p.1 (toQuaternion p.2)) ∂cylinderMeasure < ⊤) :
    Tendsto (fun n : ℕ × ℕ => roundCylinder.gradientNormSq (fun _ _ => 1) A ε
      fun t => (wideBump (n.1 + 1) t - wideBump (n.2 + 1) t) • u t) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_abs_deriv_wideBump_le
  have hu' := hasSmoothComponents_of_isSmoothSection hu
  have hm := aestronglyMeasurable_of_isSmoothSection hu
  have he : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin 4) => Real.exp (2 * ε * p.1) := by
    fun_prop
  have hd (n : ℕ × ℕ) : Differentiable ℝ fun t => wideBump (n.1 + 1) t - wideBump (n.2 + 1) t :=
    ((contDiff_wideBump _).sub (contDiff_wideBump _)).differentiable (n := ∞) (by simp)
  have h3 : ∫⁻ p, ENNReal.ofReal (Real.exp (2 * ε * p.1) *
      (2 * ∑ μ, lengthSq (covariant A μ u) p.1 (toQuaternion p.2) +
        2 * (C + C) ^ 2 * lengthSq u p.1 (toQuaternion p.2))) ∂cylinderMeasure ≠ ⊤ := by
    have h4 : AEMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin 4) =>
        Real.exp (2 * ε * p.1) * lengthSq u p.1 (toQuaternion p.2)) cylinderMeasure :=
      he.aemeasurable.mul (aemeasurable_lengthSq hm)
    refine ((lintegral_mono fun p => ?_).trans_lt (b := ∫⁻ p,
      (ENNReal.ofReal (2 * (C + C) ^ 2) * ENNReal.ofReal (Real.exp (2 * ε * p.1) *
        lengthSq u p.1 (toQuaternion p.2)) + ENNReal.ofReal 2 * ENNReal.ofReal
          (Real.exp (2 * ε * p.1) * ∑ μ, lengthSq (covariant A μ u) p.1 (toQuaternion p.2)))
            ∂cylinderMeasure) ?_).ne
    · rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul zero_le_two]
      refine le_of_eq_of_le (congrArg _ ?_) ENNReal.ofReal_add_le
      ring
    · rw [lintegral_add_left' (h4.ennreal_ofReal.const_mul _),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top h2⟩
  have h4 (n : ℕ × ℕ) : ∀ᵐ p ∂cylinderMeasure, ENNReal.ofReal (Real.exp (2 * ε * p.1) *
      ∑ μ, lengthSq (covariant A μ fun t => (wideBump (n.1 + 1) t - wideBump (n.2 + 1) t) • u t)
        p.1 (toQuaternion p.2)) ≤ ENNReal.ofReal (Real.exp (2 * ε * p.1) *
      (2 * ∑ μ, lengthSq (covariant A μ u) p.1 (toQuaternion p.2) +
        2 * (C + C) ^ 2 * lengthSq u p.1 (toQuaternion p.2))) := by
    refine SobolevData.ae_norm_eq_one.mono fun p hp => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (sum_lengthSq_covariant_smul_le hu' A (hd n p.1) ?_ ?_ hp)
        (Real.exp_pos _).le)
    · have b1 := wideBump_mem (n.1 + 1) p.1
      have b2 := wideBump_mem (n.2 + 1) p.1
      exact abs_le.2 ⟨by linarith [b1.1, b2.2], by linarith [b1.2, b2.1]⟩
    · have hR (m : ℕ) : DifferentiableAt ℝ (wideBump (m + 1)) p.1 :=
        (contDiff_wideBump _).contDiffAt.differentiableAt (n := ∞) (by simp)
      rw [deriv_fun_sub (hR n.1) (hR n.2)]
      exact (abs_sub _ _).trans (add_le_add (hC _ (by simp) _) (hC _ (by simp) _))
  have h5 (n : ℕ × ℕ) : (fun t => (wideBump (n.1 + 1) t - wideBump (n.2 + 1) t) • u t) ∈
      testPairs (sphere 0 1) := by
    have h6 := SobolevData.add_smul_mem_testSections (S := roundCylinder)
      (testSections_roundCylinder ▸ cutoff_mem_testPairs hu (R := n.1 + 1) (by positivity))
      (testSections_roundCylinder ▸ cutoff_mem_testPairs hu (R := n.2 + 1) (by positivity)) (-1)
    rw [testSections_roundCylinder, neg_one_smul ℝ, ← sub_eq_add_neg] at h6
    have h7 : ((fun t => wideBump (n.1 + 1) t • u t) - fun t => wideBump (n.2 + 1) t • u t) =
        fun t => (wideBump (n.1 + 1) t - wideBump (n.2 + 1) t) • u t :=
      funext fun t => (sub_smul _ _ _).symm
    exact h7 ▸ h6
  simp only [gradientNormSq_eq_lintegral]
  refine (tendsto_lintegral_filter_of_dominated_convergence' _ (.of_forall fun n => ?_)
    (.of_forall h4) h3 (f := fun _ => 0) (SobolevData.ae_norm_eq_one.mono fun p hp =>
        tendsto_const_nhds.congr' ?_)).trans (by simp)
  · exact (he.aemeasurable.mul (Finset.aemeasurable_fun_sum _ fun μ _ => by
      simpa using (integrable_lengthSq (covariant_mem_testPairs hA μ (h5 n)) 0).aemeasurable)
        ).ennreal_ofReal
  · have h6 := eventually_lt_natCast_add_one p.1
    rw [← prod_atTop_atTop_eq]
    filter_upwards [h6.prod_mk h6] with n hn
    have hR (m : ℕ) : DifferentiableAt ℝ (wideBump (m + 1)) p.1 :=
      (contDiff_wideBump _).contDiffAt.differentiableAt (n := ∞) (by simp)
    have h7 : deriv (fun t => wideBump (n.1 + 1) t - wideBump (n.2 + 1) t) p.1 = 0 := by
      rw [deriv_fun_sub (hR n.1) (hR n.2), deriv_wideBump_eq_zero (by positivity) (.inl hn.1),
        deriv_wideBump_eq_zero (by positivity) (.inl hn.2), sub_zero]
    have h8 (μ : Fin 4) : lengthSq (covariant A μ fun t =>
        (wideBump (n.1 + 1) t - wideBump (n.2 + 1) t) • u t) p.1 (toQuaternion p.2) = 0 := by
      simp only [lengthSq, covariant_smul hu' A (hd n p.1) μ _ hp, h7,
        wideBump_eq_one (by positivity) hn.1.le, wideBump_eq_one (by positivity) hn.2.le]
      simp
    simp [h8]

/-- Smooth sections with square integrable values and covariant derivatives lie in the Sobolev
space. -/
theorem toClass_mem_sobolevSpace {A u : PairPath} {ε : ℝ}
    (hA : IsSmoothSection (fun _ => sphere 0 1) A) (hu : IsSmoothSection (fun _ => sphere 0 1) u)
    (h1 : roundCylinder.normSq roundCylinder.norm ε (toClass u) < ⊤)
    (h2 : roundCylinder.gradientNormSq (fun _ _ => 1) A ε u < ⊤) :
    toClass u ∈ sobolevSpace A ε := by
  have hm := aestronglyMeasurable_of_isSmoothSection hu
  have hu' := hasSmoothComponents_of_isSmoothSection hu
  have hφ (n : ℕ) : (fun t => wideBump (n + 1) t • u t) ∈ testPairs (sphere 0 1) :=
    cutoff_mem_testPairs hu (by positivity)
  have hφm (n : ℕ) := SobolevData.aestronglyMeasurable_of_test (S := roundCylinder)
    (testSections_roundCylinder ▸ hφ n)
  have he : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin 4) => Real.exp (2 * ε * p.1) := by
    fun_prop
  have hb (n : ℕ) (t : ℝ) := wideBump_mem (n + 1) t
  have hc (n : ℕ) : Continuous (wideBump (n + 1)) := (contDiff_wideBump _).continuous
  refine ⟨⟨?_, h1⟩, fun n t => wideBump (n + 1) t • u t,
    fun n => testSections_roundCylinder ▸ hφ n, ?_, ?_⟩
  · filter_upwards [valueAt_ofClass_toClass hm] with p hp
    rw [hp]
    have h3 := hu.2.2 p.1 (toQuaternion p.2)
    exact ⟨h3.1, fun a => (h3.2.2 a).1, fun hn =>
      Prod.ext (h3.2.1 hn) (funext fun a => (h3.2.2 a).2 hn)⟩
  · have h3 (n : ℕ) : toClass (fun t => wideBump (n + 1) t • u t) - toClass u =
        toClass fun t => (wideBump (n + 1) t - 1) • u t := by
      have h4 := toClass_add_smul (hφm n) hm (-1)
      rw [neg_one_smul ℝ (toClass u), ← sub_eq_add_neg] at h4
      rw [← h4]
      congr 1
      funext t
      show wideBump (n + 1) t • u t + (-1 : ℝ) • u t = (wideBump (n + 1) t - 1) • u t
      module
    have h4 (n : ℕ) : AEStronglyMeasurable (valueAt fun t => (wideBump (n + 1) t - 1) • u t)
        cylinderMeasure :=
      (((hc n).sub continuous_const).comp continuous_fst).aestronglyMeasurable.smul hm
    simp only [h3, normSq_toClass (h4 _), lengthSq_smul (fun t => wideBump _ t - 1)]
    rw [normSq_toClass hm] at h1
    refine (tendsto_lintegral_of_dominated_convergence' _ (fun n => ?_) (fun n => ?_) h1.ne
      (f := fun _ => 0) (.of_forall fun p => tendsto_const_nhds.congr' ?_)).trans (by simp)
    · exact (he.aemeasurable.mul ((((hc n).sub continuous_const).measurable.comp
        measurable_fst).pow_const 2 |>.aemeasurable.mul (aemeasurable_lengthSq hm))).ennreal_ofReal
    · refine .of_forall fun p => ENNReal.ofReal_le_ofReal ?_
      refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (lengthSq_nonneg _ _ _) ?_)
        (Real.exp_pos _).le
      nlinarith [(hb n p.1).1, (hb n p.1).2]
    · filter_upwards [eventually_lt_natCast_add_one p.1] with n hn
      rw [wideBump_eq_one (by positivity) hn.le]
      simp
  · have h3 (n : ℕ × ℕ) : ((fun t => wideBump (n.1 + 1) t • u t) -
        fun t => wideBump (n.2 + 1) t • u t) =
          fun t => (wideBump (n.1 + 1) t - wideBump (n.2 + 1) t) • u t :=
      funext fun t => (sub_smul _ _ _).symm
    rw [gradientNormSq_eq_lintegral] at h2
    rw [normSq_toClass hm] at h1
    simp only [h3]
    exact tendsto_gradientNormSq_cutoff hA hu h1 h2

/-- **Smooth sections of the Sobolev space** over the round cylinder: those for which the section
and its covariant derivative are square integrable with the weight. -/
theorem toClass_mem_sobolevSpace_iff {A u : PairPath} {ε : ℝ}
    (hA : IsSmoothSection (fun _ => sphere 0 1) A) (hu : IsSmoothSection (fun _ => sphere 0 1) u) :
    toClass u ∈ sobolevSpace A ε ↔
      roundCylinder.normSq roundCylinder.norm ε (toClass u) < ⊤ ∧
        roundCylinder.gradientNormSq (fun _ _ => 1) A ε u < ⊤ :=
  ⟨fun h => ⟨h.1.2, gradientNormSq_lt_top hA hu h⟩, fun h => toClass_mem_sobolevSpace hA hu h.1 h.2⟩

end SingularInstanton.SobolevSectionsTests
