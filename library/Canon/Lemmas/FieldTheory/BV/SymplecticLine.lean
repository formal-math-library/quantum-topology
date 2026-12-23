/-
Two scalar fields on the line with a differential of order one.
-/
import Canon.FieldTheory.BV.ClassicalTheory
import Canon.Lemmas.FieldTheory.BV.Quantum.Convergence.SmoothlyMaps
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# A free theory on the line with a gauge fixing operator of order one

Two scalar fields `f` and `g` on the line with the differential `(f, g) ↦ (g', -f')`.  This is
symmetric by partial integration.  The same operator from the antifields to the fields anticommutes
with the differential to minus the second derivative, and it too is self adjoint by partial
integration only, so for fields one of which has compact support.

## Main definitions

* `BVTheory.SymplecticLine.theory`: the theory.
* `BVTheory.SymplecticLine.gauge`: the operator from the antifields to the fields.

## Main results

* `BVTheory.SymplecticLine.pairingIntegral_gauge`: it is self adjoint.
* `BVTheory.SymplecticLine.isGeneralisedLaplacian_laplacian`: the anticommutator is a generalised
  Laplacian.
-/

open scoped Manifold ContDiff Matrix
open MeasureTheory

noncomputable section

namespace BVTheory.SymplecticLine

/-- The line. -/
abbrev Line : Type := EuclideanSpace ℝ (Fin 1)

/-- The unit vector of the line. -/
def unit : Line := EuclideanSpace.single 0 1

/-- Two scalar fields on the line, in degree `0`, and their antifields. -/
abbrev fields : FieldBundle 1 Line where
  size := 4
  degree := ![0, 0, 1, 1]
  proj _ := 1
  contMDiff_proj _ _ := contMDiff_const
  proj_mul_proj _ := mul_one 1
  proj_transpose _ := Matrix.transpose_one
  proj_eq_zero _ a b h := Matrix.one_apply_ne fun hab => h (by rw [hab])

/-- The derivative of all components, followed by a matrix. -/
def derivOp (c : Matrix (Fin 4) (Fin 4) ℝ) : FieldOp fields :=
  fun u x => c *ᵥ fderiv ℝ u x unit

/-- The bundle is trivial. -/
theorem projectField_eq (u : Line → Fin 4 → ℝ) : fields.projectField u = u :=
  funext fun _ => Matrix.one_mulVec _

/-- The commutator with a function is the multiplication by its derivative. -/
theorem commutator_derivOp {c : Matrix (Fin 4) (Fin 4) ℝ} {f : Line → ℝ} {u : Line → Fin 4 → ℝ}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ f) (hu : ContMDiff (𝓡 1) 𝓘(ℝ, Fin 4 → ℝ) ∞ u) :
    commutator f (derivOp c) u = fun x => fderiv ℝ f x unit • c *ᵥ u x := by
  funext x
  show c *ᵥ fderiv ℝ (f • u) x unit - f x • c *ᵥ fderiv ℝ u x unit = _
  rw [fderiv_smul ((contMDiff_iff_contDiff.1 hf).differentiable (by simp) x)
    ((contMDiff_iff_contDiff.1 hu).differentiable (by simp) x)]
  simp [Matrix.mulVec_add, Matrix.mulVec_smul]

/-- Smooth maps go to smooth maps. -/
theorem contDiff_derivOp (c : Matrix (Fin 4) (Fin 4) ℝ) {u : Line → Fin 4 → ℝ}
    (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (derivOp c u) :=
  (Matrix.mulVecLin c).toContinuousLinearMap.contDiff.comp
    ((hu.fderiv_right (by simp)).clm_apply contDiff_const)

/-- The operator has order one. -/
theorem isDiffOpOfOrder_derivOp (c : Matrix (Fin 4) (Fin 4) ℝ) :
    IsDiffOpOfOrder (𝓡 1) 1 (derivOp c) where
  contMDiff_apply _ hu := (contDiff_derivOp c hu.contDiff).contMDiff
  map_add u v hu hv := by
    funext x
    show c *ᵥ fderiv ℝ (u + v) x unit = c *ᵥ fderiv ℝ u x unit + c *ᵥ fderiv ℝ v x unit
    rw [fderiv_add (hu.contDiff.differentiable (by simp) x)
      (hv.contDiff.differentiable (by simp) x), ← Matrix.mulVec_add]
    rfl
  map_smul t u hu := by
    funext x
    show c *ᵥ fderiv ℝ (t • u) x unit = t • c *ᵥ fderiv ℝ u x unit
    rw [fderiv_const_smul (hu.contDiff.differentiable (by simp) x), ← Matrix.mulVec_smul]
    rfl
  iteratedCommutator_eq_zero fs hl hf u hu := by
    obtain ⟨f, g, rfl⟩ := List.length_eq_two.1 hl
    have hf' := hf f (by simp)
    have hg := hf g (by simp)
    show commutator g (derivOp c) (f • u) - f • commutator g (derivOp c) u = 0
    rw [commutator_derivOp hg (hf'.smul hu), commutator_derivOp hg hu]
    funext x
    show fderiv ℝ g x unit • c *ᵥ (f x • u x) - f x • fderiv ℝ g x unit • c *ᵥ u x = 0
    rw [Matrix.mulVec_smul, smul_comm, sub_self]

/-- A matrix whose entries raise the degree by `d` gives an operator of degree `d`. -/
theorem isFieldOperator_derivOp {c : Matrix (Fin 4) (Fin 4) ℝ} {d : ℤ}
    (hc : ∀ a b, c a b ≠ 0 → fields.degree b + d = fields.degree a) :
    IsFieldOperator d (derivOp c) where
  isDiffOp := ⟨1, isDiffOpOfOrder_derivOp c⟩
  apply_projectField u _ := by rw [projectField_eq]
  projectField_apply u _ := projectField_eq _
  apply_eq_zero u hu a x h := by
    simp only [derivOp, Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : c a b = 0
    · exact mul_eq_zero_of_left hb _
    have h1 := hasFDerivAt_pi'.1 (hu.contDiff.differentiable (by simp) x).hasFDerivAt b
    have h2 : HasFDerivAt (fun y => u y b) (0 : Line →L[ℝ] ℝ) x :=
      (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => h y b (hc a b hb))
    exact mul_eq_zero_of_right _ (DFunLike.congr_fun (h1.unique h2) unit)

/-- The square of the derivative, followed by the product of the matrices. -/
theorem derivOp_derivOp (c d : Matrix (Fin 4) (Fin 4) ℝ) {u : Line → Fin 4 → ℝ}
    (hu : ContDiff ℝ ∞ u) :
    derivOp c (derivOp d u) = derivOp (c * d) (derivOp 1 u) := by
  have h (e : Matrix (Fin 4) (Fin 4) ℝ) (x : Line) : fderiv ℝ (derivOp e u) x unit =
      e *ᵥ fderiv ℝ (fun y => fderiv ℝ u y unit) x unit := by
    have h1 : DifferentiableAt ℝ (fun y => fderiv ℝ u y unit) x :=
      ((hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp) x
    exact DFunLike.congr_fun (((Matrix.mulVecLin e).toContinuousLinearMap.hasFDerivAt.comp x
      h1.hasFDerivAt).fderiv) unit
  funext x
  show c *ᵥ fderiv ℝ (derivOp d u) x unit = (c * d) *ᵥ fderiv ℝ (derivOp 1 u) x unit
  rw [h, h, Matrix.mulVec_mulVec, Matrix.one_mulVec]

/-- The differential `(f, g) ↦ (g', -f')`. -/
def differential : FieldOp fields :=
  derivOp !![0, 0, 0, 0; 0, 0, 0, 0; 0, 1, 0, 0; -1, 0, 0, 0]

/-- The gauge fixing operator `(f⁺, g⁺) ↦ (g⁺', -f⁺')`. -/
def gauge : FieldOp fields := derivOp !![0, 0, 0, 1; 0, 0, -1, 0; 0, 0, 0, 0; 0, 0, 0, 0]

/-- The zero matrix gives the zero operator. -/
theorem derivOp_zero (u : Line → Fin 4 → ℝ) : derivOp 0 u = 0 :=
  funext fun _ => Matrix.zero_mulVec _

/-- The differential squares to zero. -/
theorem differential_differential {u : Line → Fin 4 → ℝ} (hu : ContDiff ℝ ∞ u) :
    differential (differential u) = 0 := by
  rw [differential, derivOp_derivOp _ _ hu, ← derivOp_zero (derivOp 1 u)]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- A nonzero covector is not zero on the unit vector. -/
theorem fderiv_unit_ne_zero {f : Line → ℝ} {x : Line} (h : mfderiv (𝓡 1) 𝓘(ℝ, ℝ) f x ≠ 0) :
    fderiv ℝ f x unit ≠ 0 := fun h0 => by
  refine h ?_
  rw [mfderiv_eq_fderiv]
  refine ContinuousLinearMap.ext fun (y : Line) => ?_
  have hy : y = y 0 • unit := PiLp.ext fun i => by fin_cases i; simp [unit]
  show fderiv ℝ f x y = 0
  rw [hy, map_smul, h0, smul_zero]

/-- The part of the operator on one degree has order one. -/
theorem isDiffOpOfOrder_onDegree (c : Matrix (Fin 4) (Fin 4) ℝ) (p : ℤ) :
    IsDiffOpOfOrder (𝓡 1) 1 ((derivOp c).onDegree p) := by
  let P : (Fin 4 → ℝ) →L[ℝ] Fin 4 → ℝ := ContinuousLinearMap.pi fun a =>
    if fields.degree a = p then ContinuousLinearMap.proj a else 0
  have h : (derivOp c).onDegree p = fun u => derivOp c fun x => P (u x) := by
    funext u
    refine congrArg (derivOp c) (funext fun x => funext fun a => ?_)
    rw [ContinuousLinearMap.pi_apply]
    split_ifs <;> rfl
  rw [h]
  exact (isDiffOpOfOrder_derivOp c).comp (isDiffOpOfOrder_clm _)

/-- Its symbol. -/
theorem symbol_onDegree (c : Matrix (Fin 4) (Fin 4) ℝ) (p : ℤ) {f : Line → ℝ}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ f) (x : Line) (v : Fin 4 → ℝ) :
    ((derivOp c).onDegree p).symbol 1 f x v =
      fderiv ℝ f x unit • c *ᵥ fun a => if fields.degree a = p then v a else 0 := by
  have h := congrFun (commutator_derivOp (c := c) hf (contMDiff_const
    (c := fun a => if fields.degree a = p then v a else 0))) x
  refine Eq.trans ?_ h
  show derivOp c _ x - f x • derivOp c _ x = derivOp c _ x - f x • derivOp c _ x
  congr 2
  funext y a
  show (if _ then f y * v a else 0) = f y * (if _ then v a else 0)
  split_ifs <;> simp

/-- The fields form an elliptic complex. -/
theorem isEllipticComplex_differential : IsEllipticComplex differential where
  isFieldOperator := isFieldOperator_derivOp fun a b => by
    fin_cases a <;> fin_cases b <;> simp
  apply_apply u hu := differential_differential hu.contDiff
  exists_orders := by
    refine ⟨fun _ => 1, isDiffOpOfOrder_onDegree _, fun x f hf hdf p v _ hv h0 => ?_⟩
    have hs := fderiv_unit_ne_zero hdf
    rw [differential, symbol_onDegree _ _ hf] at h0
    simp only [differential, symbol_onDegree _ _ hf]
    obtain rfl | hp := eq_or_ne p 1
    · refine ⟨![-v 3 / fderiv ℝ f x unit, v 2 / fderiv ℝ f x unit, 0, 0], funext fun a => ?_⟩
      have d0 : v 0 = 0 := hv (0 : Fin 4) (by simp)
      have d1 : v 1 = 0 := hv (1 : Fin 4) (by simp)
      fin_cases a <;> simp [dotProduct, Fin.sum_univ_four, d0, d1] <;> field_simp
    · have h1 := congrFun ((smul_eq_zero.1 h0).resolve_left hs)
      have h2 : 0 = p → v 1 = 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h1 (2 : Fin 4)
      have h3 : 0 = p → v 0 = 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h1 (3 : Fin 4)
      have hv0 : v = 0 := funext fun a => by
        by_cases ha : fields.degree a = p
        · fin_cases a
          exacts [h3 ha, h2 ha, absurd ha.symm hp, absurd ha.symm hp]
        · exact hv a ha
      have h4 : (fun a => if fields.degree a = p - 1 then (0 : Fin 4 → ℝ) a else 0) = 0 :=
        funext fun a => ite_self _
      exact ⟨0, by rw [h4, Matrix.mulVec_zero, smul_zero, hv0]⟩

/-- The pairing of the fields with their antifields. -/
def pairingMatrix : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, 1, 0; 0, 0, 0, 1; -1, 0, 0, 0; 0, -1, 0, 0]

/-- The pairing in components. -/
theorem pairingIntegral_eq (u v : Line → Fin 4 → ℝ) :
    pairingIntegral (E := fields) volume (fun _ => pairingMatrix) u v =
      ∫ x, (u x 0 * v x 2 + u x 1 * v x 3 - (u x 2 * v x 0 + u x 3 * v x 1)) :=
  integral_congr_ae (Filter.Eventually.of_forall fun x => by
    simp [pairingMatrix, Fin.sum_univ_four]
    ring)

/-- Partial integration of the area form of two components. -/
theorem integral_area_fderiv (a b : Fin 4) {u v : Line → Fin 4 → ℝ} (hu : ContDiff ℝ ∞ u)
    (huc : HasCompactSupport u) (hv : ContDiff ℝ ∞ v) :
    ∫ x, (u x a * fderiv ℝ v x unit b - u x b * fderiv ℝ v x unit a) =
      -∫ x, (fderiv ℝ u x unit a * v x b - fderiv ℝ u x unit b * v x a) := by
  let B : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (.proj a) (.proj b) -
      (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (.proj b) (.proj a)
  have hi {w z : Line → Fin 4 → ℝ} (hw : Continuous w) (hwc : HasCompactSupport w)
      (hz : Continuous z) : Integrable fun x => B (w x) (z x) :=
    ((B.continuous.comp hw).clm_apply hz).integrable_of_hasCompactSupport
      (hwc.mono (Function.support_subset_iff'.2 fun x hx => by
        show B (w x) (z x) = 0
        rw [Function.notMem_support.1 hx, map_zero, zero_apply]))
  have hd {w : Line → Fin 4 → ℝ} (hw : ContDiff ℝ ∞ w) : Continuous fun x => fderiv ℝ w x unit :=
    (hw.continuous_fderiv (by simp)).clm_apply continuous_const
  exact integral_bilinear_fderiv_right_eq_neg_left_of_integrable (B := B)
    (hi (hd hu) (huc.fderiv_apply ℝ unit) hv.continuous) (hi hu.continuous huc (hd hv))
    (hi hu.continuous huc hv.continuous) (fun x _ => hu.differentiable (by simp) x)
    fun x _ => hv.differentiable (by simp) x

/-- The differential is skew for the pairing. -/
theorem pairingIntegral_differential (p : ℤ) {u v : Line → Fin 4 → ℝ} (hu : ContDiff ℝ ∞ u)
    (huc : HasCompactSupport u) (hv : ContDiff ℝ ∞ v) (h : ∀ x a, fields.degree a ≠ p → u x a = 0) :
    pairingIntegral (E := fields) volume (fun _ => pairingMatrix) (differential u) v =
      -((-1 : ℝ) ^ p *
        pairingIntegral (E := fields) volume (fun _ => pairingMatrix) u (differential v)) := by
  have e (w : Line → Fin 4 → ℝ) (x : Line) : differential w x 0 = 0 ∧ differential w x 1 = 0 ∧
      differential w x 2 = fderiv ℝ w x unit 1 ∧ differential w x 3 = -fderiv ℝ w x unit 0 := by
    simp [differential, derivOp, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have h1 := integral_area_fderiv 0 1 hu huc hv
  have l : pairingIntegral (E := fields) volume (fun _ => pairingMatrix) (differential u) v =
      ∫ x, (fderiv ℝ u x unit 0 * v x 1 - fderiv ℝ u x unit 1 * v x 0) := by
    rw [pairingIntegral_eq]
    exact integral_congr_ae (.of_forall fun x => by simp only [e]; ring)
  have r : pairingIntegral (E := fields) volume (fun _ => pairingMatrix) u (differential v) =
      ∫ x, (u x 0 * fderiv ℝ v x unit 1 - u x 1 * fderiv ℝ v x unit 0) := by
    rw [pairingIntegral_eq]
    exact integral_congr_ae (.of_forall fun x => by simp only [e]; ring)
  rw [l, r]
  by_cases hp : 0 = p
  · rw [← hp, zpow_zero, one_mul, h1, neg_neg]
  · have h2 (x) : u x 0 = 0 := h x (0 : Fin 4) hp
    have h3 (x) : u x 1 = 0 := h x (1 : Fin 4) hp
    simp only [h2, h3, zero_mul, sub_zero, integral_zero, mul_zero, neg_zero] at h1 ⊢
    linarith

/-- The gauge fixing operator is self adjoint for the pairing. -/
theorem pairingIntegral_gauge (p : ℤ) {u v : Line → Fin 4 → ℝ} (hu : ContDiff ℝ ∞ u)
    (huc : HasCompactSupport u) (hv : ContDiff ℝ ∞ v) (h : ∀ x a, fields.degree a ≠ p → u x a = 0) :
    pairingIntegral (E := fields) volume (fun _ => pairingMatrix) (gauge u) v =
      (-1 : ℝ) ^ p *
        pairingIntegral (E := fields) volume (fun _ => pairingMatrix) u (gauge v) := by
  have e (w : Line → Fin 4 → ℝ) (x : Line) : gauge w x 0 = fderiv ℝ w x unit 3 ∧
      gauge w x 1 = -fderiv ℝ w x unit 2 ∧ gauge w x 2 = 0 ∧ gauge w x 3 = 0 := by
    simp [gauge, derivOp, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have h1 := integral_area_fderiv 3 2 hu huc hv
  have l : pairingIntegral (E := fields) volume (fun _ => pairingMatrix) (gauge u) v =
      ∫ x, (fderiv ℝ u x unit 3 * v x 2 - fderiv ℝ u x unit 2 * v x 3) := by
    rw [pairingIntegral_eq]
    exact integral_congr_ae (.of_forall fun x => by simp only [e]; ring)
  have r : pairingIntegral (E := fields) volume (fun _ => pairingMatrix) u (gauge v) =
      ∫ x, (u x 3 * fderiv ℝ v x unit 2 - u x 2 * fderiv ℝ v x unit 3) := by
    rw [pairingIntegral_eq]
    exact integral_congr_ae (.of_forall fun x => by simp only [e]; ring)
  rw [l, r]
  by_cases hp : 1 = p
  · rw [← hp, zpow_one, h1, neg_one_mul, neg_neg]
  · have h2 (x) : u x 2 = 0 := h x (2 : Fin 4) hp
    have h3 (x) : u x 3 = 0 := h x (3 : Fin 4) hp
    simp only [h2, h3, zero_mul, sub_zero, integral_zero, mul_zero] at h1 ⊢
    linarith

/-- The free theory of two scalar fields on the line with the differential `(f, g) ↦ (g', -f')`. -/
abbrev theory : ClassicalTheory 1 Line where
  bundle := fields
  density := volume
  isSmoothPositiveDensity x₀ := by
    refine ⟨fun _ => 1, contDiffOn_const, fun _ _ => one_pos, ?_⟩
    simp [extChartAt, chartAt_self_eq]
  pairing _ := pairingMatrix
  coevaluation _ := !![0, 0, -1, 0; 0, 0, 0, -1; -1, 0, 0, 0; 0, -1, 0, 0]
  contMDiff_pairing _ _ := contMDiff_const
  contMDiff_coevaluation _ _ := contMDiff_const
  pairing_eq _ := by simp
  coevaluation_eq _ := by simp
  pairing_eq_zero x a b h := by
    fin_cases a <;> fin_cases b <;> simp [pairingMatrix] at h ⊢
  pairing_swap x a b := by fin_cases a <;> fin_cases b <;> simp [pairingMatrix]
  coevaluation_pairing x a c := by
    fin_cases a <;> fin_cases c <;> simp [pairingMatrix, Fin.sum_univ_four]
  differential := differential
  isEllipticComplex := isEllipticComplex_differential
  pairing_differential p _ _ hu huc hv _ :=
    pairingIntegral_differential p hu.contDiff huc hv.contDiff
  interaction := 0
  interaction_eq_zero _ _ := rfl
  isDistribution_interaction k := ⟨fun _ _ _ _ => by simp, fun _ _ _ => by simp, fun _ _ => rfl,
    fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => contDiff_const⟩
  isSymmetric_interaction _ _ _ _ := rfl
  isOfDegree_interaction _ _ _ _ := rfl
  isLocalFunctional_interaction k := ⟨fun _ _ => 0, ⟨0,
    ⟨fun _ _ => contMDiff_const, fun _ _ _ _ => by funext; simp, fun _ _ _ => by funext; simp,
      fun fs hl _ u _ => by
        obtain ⟨f, rfl⟩ := List.length_eq_one_iff.mp hl
        funext x
        simp [iteratedCommutator, commutator]⟩⟩, fun _ _ => by simp⟩
  master_equation m w _ := by
    simp [opDerivation, bracketId, crossId, castFunctional]

/-- The gauge fixing operator has degree `-1`. -/
theorem isFieldOperator_gauge : IsFieldOperator (-1) gauge :=
  isFieldOperator_derivOp fun a b => by fin_cases a <;> fin_cases b <;> simp

/-- The gauge fixing operator squares to zero. -/
theorem gauge_gauge {u : Line → Fin 4 → ℝ} (hu : ContDiff ℝ ∞ u) : gauge (gauge u) = 0 := by
  rw [gauge, derivOp_derivOp _ _ hu, ← derivOp_zero (derivOp 1 u)]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- The operator is additive in the matrix. -/
theorem derivOp_add (c d : Matrix (Fin 4) (Fin 4) ℝ) (u : Line → Fin 4 → ℝ) :
    derivOp (c + d) u = derivOp c u + derivOp d u :=
  funext fun _ => Matrix.add_mulVec _ _ _

/-- The anticommutator is minus the second derivative. -/
theorem laplacian_eq {u : Line → Fin 4 → ℝ} (hu : ContDiff ℝ ∞ u) :
    differential (gauge u) + gauge (differential u) = derivOp (-1) (derivOp 1 u) := by
  refine (congrArg₂ (· + ·) (derivOp_derivOp _ _ hu) (derivOp_derivOp _ _ hu)).trans
    ((derivOp_add _ _ _).symm.trans ?_)
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The square of the value on the unit vector, as a quadratic form on covectors. -/
def metric (x : Line) : QuadraticForm ℝ (TangentSpace (𝓡 1) x →L[ℝ] ℝ) :=
  (QuadraticMap.sq (R := ℝ)).comp (ContinuousLinearMap.apply ℝ ℝ unit).toLinearMap

/-- The anticommutator of the differential and the gauge fixing operator is a generalised
Laplacian. -/
theorem isGeneralisedLaplacian_laplacian :
    IsGeneralisedLaplacian (E := fields) fun u =>
      differential (gauge u) + gauge (differential u) := by
  have h2 : IsDiffOpOfOrder (𝓡 1) 2 fun u => differential (gauge u) + gauge (differential u) :=
    ((isDiffOpOfOrder_derivOp _).comp (isDiffOpOfOrder_derivOp _)).add
      ((isDiffOpOfOrder_derivOp _).comp (isDiffOpOfOrder_derivOp _))
  have h0 (c : Matrix (Fin 4) (Fin 4) ℝ) (hc : c = 1 ∨ c = -1) : IsFieldOperator 0 (derivOp c) :=
    isFieldOperator_derivOp fun a b hab => by
      rw [add_zero]
      refine congrArg _ (by_contra fun h => hab ?_)
      rcases hc with rfl | rfl <;> simp [Ne.symm h]
  refine ⟨⟨⟨2, h2⟩, fun u _ => by rw [projectField_eq], fun u _ => projectField_eq _,
    fun u hu a x h => ?_⟩, h2, fun x => ⟨metric x, fun φ hφ => ?_, fun f hf v => ?_⟩⟩
  · rw [laplacian_eq hu.contDiff]
    exact (h0 _ (.inr rfl)).apply_eq_zero _ (contDiff_derivOp 1 hu.contDiff).contMDiff a x
      fun y c hc => (h0 _ (.inl rfl)).apply_eq_zero u hu c y fun z b hb => h z b (by omega)
  · refine mul_self_pos.2 fun h => hφ (ContinuousLinearMap.ext fun (y : Line) => ?_)
    have hy : y = y 0 • unit := PiLp.ext fun i => by fin_cases i; simp [unit]
    show (φ : Line →L[ℝ] ℝ) y = 0
    rw [hy]
    exact ((φ : Line →L[ℝ] ℝ).map_smul _ _).trans
      ((congrArg (fun z : ℝ => y 0 • z) h).trans (smul_zero _))
  · set D : FieldOp fields := fun u => differential (gauge u) + gauge (differential u)
    have hD {u : Line → Fin 4 → ℝ} (hu : ContMDiff (𝓡 1) 𝓘(ℝ, Fin 4 → ℝ) ∞ u) :
        D u = derivOp (-1) (derivOp 1 u) := laplacian_eq hu.contDiff
    have hv : ContMDiff (𝓡 1) 𝓘(ℝ, Fin 4 → ℝ) ∞ fun _ : Line => v := contMDiff_const
    let g : Line → ℝ := fun y => fderiv ℝ f y unit
    have hg : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ g :=
      ((hf.contDiff.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).contMDiff
    have hc (c : Matrix (Fin 4) (Fin 4) ℝ) {u : Line → Fin 4 → ℝ}
        (hu : ContMDiff (𝓡 1) 𝓘(ℝ, Fin 4 → ℝ) ∞ u) :
        derivOp c (f • u) = f • derivOp c u + g • fun y => c *ᵥ u y :=
      sub_eq_iff_eq_add'.1 (commutator_derivOp hf hu)
    have h1 : derivOp 1 (fun _ => v) = 0 := funext fun y => by
      simp [derivOp]
    have h3 : derivOp 1 (f • fun _ => v) = g • fun _ => v := by
      rw [hc 1 hv, h1]
      simp
    have h4 : derivOp 1 (f • f • fun _ => v) = (2 : ℝ) • f • g • fun _ => v := by
      rw [hc 1 (hf.smul hv), h3]
      funext y a
      simp
      ring
    have h5 : D (f • f • fun _ => v) =
        (2 : ℝ) • (f • derivOp (-1) (g • fun _ => v) + g • fun y => -(g y • v)) := by
      rw [hD (hf.smul (hf.smul hv)), h4,
        (isDiffOpOfOrder_derivOp (-1)).map_smul _ _ (hf.smul (hg.smul hv)), hc (-1) (hg.smul hv)]
      simp [Matrix.neg_mulVec]
    have h6 : D (f • fun _ => v) = derivOp (-1) (g • fun _ => v) := by
      rw [hD (hf.smul hv), h3]
    have h7 : D (fun _ => v) = 0 := by
      rw [hD hv, h1]
      exact funext fun y => by simp [derivOp]
    show (D (f • f • fun _ => v) - f • D (f • fun _ => v) -
      f • (D (f • fun _ => v) - f • D fun _ => v)) x = _
    rw [h5, h6, h7]
    have hm : metric x (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) f x) = g x * g x := by
      rw [mfderiv_eq_fderiv]
      rfl
    rw [hm]
    funext a
    simp
    ring

end BVTheory.SymplecticLine

end
