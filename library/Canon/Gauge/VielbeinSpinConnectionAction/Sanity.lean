/-
Tests for the action of complex Chern–Simons theory in a spin connection and a vielbein.
-/
import Canon.Gauge.VielbeinSpinConnectionAction
import Canon.Gauge.ComplexChernSimonsAction.Sanity
import Canon.Lemmas.Gauge.ChernSimons.TorusConstantForms
import Canon.Lemmas.Manifold.DifferentialForm.CompLinear
import Canon.Lemmas.Manifold.DifferentialForm.WedgeSmooth
import Canon.Lemmas.Manifold.DifferentialForm.WedgeLeibniz

/-!
# Tests for `Gauge.vielbeinSpinConnectionAction`

* The two three-forms on tangent vectors.
* The Chern–Simons three-form of `A = w + i e` is the level form plus `2 i` times the gravity
  form plus `i` times the trace of `d (w ∧ e)`.
* The value at constant components on the flat torus; it equals the complex Chern–Simons action
  of `w + i e` there, with explicit values for `SL(2, ℂ)` and its real form `SU(2)`.
* The sign under reversal of the orientation and the default outside dimension three.
-/

namespace Gauge.VielbeinSpinConnectionActionSanity

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open Manifold Matrix vielbeinSpinConnectionAction

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} {ι : Type*} [Fintype ι]

/-- The complex components `A^a = w^a + i e^a` of the connection of the pair `(w, e)`. -/
noncomputable def complexComponents (w e : ι → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
    ι → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℂ := fun a x =>
  Complex.ofRealCLM.compContinuousAlternatingMap (w a x) +
    (Complex.I • Complex.ofRealCLM).compContinuousAlternatingMap (e a x)

omit [IsManifold I ∞ M] in
/-- The connection with the components `w^a + i e^a` is `w + i e`. -/
theorem componentForm_complexComponents (T : ι → Matrix (Fin n) (Fin n) ℂ)
    (w e : ι → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
    componentForm T (complexComponents w e) = realComponentForm T w + fun x =>
      (Complex.I • ContinuousLinearMap.id ℝ
        (Matrix (Fin n) (Fin n) ℂ)).compContinuousAlternatingMap (realComponentForm T e x) := by
  funext x
  ext1 v
  simp [complexComponents, realComponentForm, ComplexChernSimonsActionSanity.componentForm_apply,
    add_smul, Finset.sum_add_distrib, Finset.smul_sum, -Complex.coe_smul, smul_smul]

/-- The level form on three tangent vectors. -/
theorem levelForm_apply (T : ι → Matrix (Fin n) (Fin n) ℂ)
    (w e : ι → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) (x : M) (u v z : TangentSpace I x) :
    levelForm T w e x ![u, v, z] =
      let a := fun q => realComponentForm T w x ![q]
      let b := fun q => realComponentForm T e x ![q]
      let da := fun p q => Manifold.extDeriv I (realComponentForm T w) x ![p, q]
      let db := fun p q => Manifold.extDeriv I (realComponentForm T e) x ![p, q]
      (a u * da v z - a v * da u z + a z * da u v).trace -
        (b u * db v z - b v * db u z + b z * db u v).trace +
        2 * (a u * (a v * a z - a z * a v)).trace -
        2 * ((a u * (b v * b z - b z * b v)).trace - (a v * (b u * b z - b z * b u)).trace +
          (a z * (b u * b v - b v * b u)).trace) := by
  simp only [levelForm, ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply]
  rw [wedgeOne_apply_two, wedgeOne_apply_two, wedgeOne_apply_two, wedgeOne_apply_two]
  simp only [wedgeOne_apply_one, ContinuousLinearMap.mul_apply', LinearMap.coe_toContinuousLinearMap',
    Matrix.traceLinearMap_apply, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.mul_sub, Complex.real_smul]
  set a := fun q => realComponentForm T w x ![q]
  have c1 := Matrix.trace_mul_cycle (a u) (a v) (a z)
  have c2 := Matrix.trace_mul_cycle (a u) (a z) (a v)
  have c3 := Matrix.trace_mul_cycle (a v) (a z) (a u)
  have c4 := Matrix.trace_mul_cycle (a z) (a v) (a u)
  simp only [Matrix.mul_assoc, a] at c1 c2 c3 c4 ⊢
  push_cast
  linear_combination (-2 / 3 : ℂ) * c1 + (2 / 3 : ℂ) * c2 + (2 / 3 : ℂ) * c3 + (-2 / 3 : ℂ) * c4

/-- The gravity form on three tangent vectors. -/
theorem gravityForm_apply (T : ι → Matrix (Fin n) (Fin n) ℂ)
    (w e : ι → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) (x : M) (u v z : TangentSpace I x) :
    gravityForm T w e x ![u, v, z] =
      let a := fun q => realComponentForm T w x ![q]
      let b := fun q => realComponentForm T e x ![q]
      let db := fun p q => Manifold.extDeriv I (realComponentForm T e) x ![p, q]
      (a u * db v z - a v * db u z + a z * db u v).trace +
        ((a u * (a v * b z - a z * b v)).trace - (a v * (a u * b z - a z * b u)).trace +
          (a z * (a u * b v - a v * b u)).trace) -
        (b u * (b v * b z - b z * b v)).trace := by
  simp only [gravityForm, ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply]
  rw [wedgeOne_apply_two, wedgeOne_apply_two, wedgeOne_apply_two]
  simp only [wedgeOne_apply_one, ContinuousLinearMap.mul_apply', LinearMap.coe_toContinuousLinearMap',
    Matrix.traceLinearMap_apply, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.mul_sub, Complex.real_smul]
  set b := fun q => realComponentForm T e x ![q]
  have c1 := Matrix.trace_mul_cycle (b u) (b v) (b z)
  have c2 := Matrix.trace_mul_cycle (b u) (b z) (b v)
  have c3 := Matrix.trace_mul_cycle (b v) (b z) (b u)
  have c4 := Matrix.trace_mul_cycle (b z) (b v) (b u)
  simp only [Matrix.mul_assoc, b] at c1 c2 c3 c4 ⊢
  push_cast
  linear_combination (1 / 3 : ℂ) * c1 + (-1 / 3 : ℂ) * c2 + (-1 / 3 : ℂ) * c3 + (1 / 3 : ℂ) * c4

/-- The algebra of the decomposition, for six values of `w`, `e` and their derivatives. -/
theorem trace_decomposition (a₁ a₂ a₃ b₁ b₂ b₃ p₁ p₂ p₃ q₁ q₂ q₃ : Matrix (Fin n) (Fin n) ℂ) :
    ((a₁ + Complex.I • b₁) * (p₁ + Complex.I • q₁) - (a₂ + Complex.I • b₂) * (p₂ + Complex.I • q₂) +
          (a₃ + Complex.I • b₃) * (p₃ + Complex.I • q₃)).trace +
        2 * ((a₁ + Complex.I • b₁) * ((a₂ + Complex.I • b₂) * (a₃ + Complex.I • b₃) -
          (a₃ + Complex.I • b₃) * (a₂ + Complex.I • b₂))).trace =
      ((a₁ * p₁ - a₂ * p₂ + a₃ * p₃).trace - (b₁ * q₁ - b₂ * q₂ + b₃ * q₃).trace +
          2 * (a₁ * (a₂ * a₃ - a₃ * a₂)).trace -
          2 * ((a₁ * (b₂ * b₃ - b₃ * b₂)).trace - (a₂ * (b₁ * b₃ - b₃ * b₁)).trace +
            (a₃ * (b₁ * b₂ - b₂ * b₁)).trace)) +
        2 * Complex.I * ((a₁ * q₁ - a₂ * q₂ + a₃ * q₃).trace +
          ((a₁ * (a₂ * b₃ - a₃ * b₂)).trace - (a₂ * (a₁ * b₃ - a₃ * b₁)).trace +
            (a₃ * (a₁ * b₂ - a₂ * b₁)).trace) -
          (b₁ * (b₂ * b₃ - b₃ * b₂)).trace) +
        Complex.I * (p₃ * b₃ - p₂ * b₂ + p₁ * b₁ - (a₁ * q₁ - a₂ * q₂ + a₃ * q₃)).trace := by
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.mul_sub,
    Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, smul_eq_mul, smul_add,
    smul_smul, Complex.I_mul_I]
  have t := fun X Y Z : Matrix (Fin n) (Fin n) ℂ =>
    (Matrix.trace_mul_comm X (Y * Z)).trans (congrArg Matrix.trace (Matrix.mul_assoc Y Z X))
  rw [Matrix.trace_mul_comm p₁ b₁, Matrix.trace_mul_comm p₂ b₂, Matrix.trace_mul_comm p₃ b₃,
    t b₁ a₂ a₃, t b₁ a₃ a₂, ← t a₃ a₁ b₂, ← t a₂ a₁ b₃, ← t a₃ b₁ b₂, t b₁ a₂ b₃, ← t a₂ b₁ b₃,
    t b₁ a₃ b₂]
  ring_nf

/-- **The decomposition of the Lagrangian.**  For smooth `w` and `e` the Chern–Simons three-form
of `A = w + i e` is the level form plus `2 i` times the gravity form plus `i` times
`trace d (w ∧ e)`, which has integral zero over a closed manifold. -/
theorem form_complexComponents (T : ι → Matrix (Fin n) (Fin n) ℂ)
    {w e : ι → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ}
    (hw : ∀ a, IsSmoothForm I (w a)) (he : ∀ a, IsSmoothForm I (e a))
    (x : M) (u v z : TangentSpace I x) :
    complexChernSimonsAction.form T (complexComponents w e) x ![u, v, z] =
      levelForm T w e x ![u, v, z] + 2 * Complex.I * gravityForm T w e x ![u, v, z] +
        Complex.I * (Manifold.extDeriv I (Manifold.wedgeOne I
          (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)) (realComponentForm T w)
            (realComponentForm T e)) x ![u, v, z]).trace := by
  have hW : IsSmoothForm I (realComponentForm T w) :=
    ComplexChernSimonsActionSanity.isSmoothForm_componentForm T fun a =>
      Manifold.IsSmoothForm.clm_comp contMDiff_const (hw a)
  have hV : IsSmoothForm I (realComponentForm T e) :=
    ComplexChernSimonsActionSanity.isSmoothForm_componentForm T fun a =>
      Manifold.IsSmoothForm.clm_comp contMDiff_const (he a)
  obtain ⟨B, hB⟩ := ComplexChernSimonsActionSanity.exists_connection_toFun_eq_componentForm T
    (A := complexComponents w e) fun a => Manifold.IsSmoothForm.add
      (Manifold.IsSmoothForm.clm_comp contMDiff_const (hw a))
      (Manifold.IsSmoothForm.clm_comp contMDiff_const (he a))
  have hB' : ∀ (y : M) (q : Fin 1 → TangentSpace I y), B y q =
      ∑ a, complexComponents w e a y q • T a := fun y q =>
    (congrArg (fun f => f q) (congrFun hB y)).trans
      (ComplexChernSimonsActionSanity.componentForm_apply T _ y q)
  set J := Complex.I • ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℂ) with hJ
  have hBJ : B.toFun = realComponentForm T w +
      fun y => J.compContinuousAlternatingMap (realComponentForm T e y) :=
    hB.trans (componentForm_complexComponents T w e)
  have hval : ∀ q : TangentSpace I x,
      B x ![q] = realComponentForm T w x ![q] + Complex.I • realComponentForm T e x ![q] :=
    fun q => by
      show B.toFun x ![q] = _
      rw [hBJ]
      rfl
  have hd : ∀ p q : TangentSpace I x, Manifold.extDeriv I B.toFun x ![p, q] =
      Manifold.extDeriv I (realComponentForm T w) x ![p, q] +
        Complex.I • Manifold.extDeriv I (realComponentForm T e) x ![p, q] := fun p q => by
    rw [hBJ, Manifold.extDeriv_add hW (Manifold.IsSmoothForm.clm_comp contMDiff_const hV),
      Pi.add_apply, Manifold.extDeriv_comp_continuousLinearMap J hV]
    rfl
  rw [ComplexChernSimonsActionSanity.complexChernSimonsAction_form_apply T B hB', levelForm_apply,
    gravityForm_apply, extDeriv_wedgeOne_apply_one _ hW hV, hval u, hval v, hval z, hd v z,
    hd u z, hd u v]
  simp only [ContinuousLinearMap.mul_apply']
  rw [trace_decomposition]

end General

section Torus

variable {n : ℕ}

theorem realComponentForm_torusRealForm (T : Fin 3 → Matrix (Fin n) (Fin n) ℂ) (r : Fin 3 → ℝ) :
    realComponentForm T (fun a => torusRealForm (r a) a) =
      (Connection.torusDiagonal T fun a => (r a : ℂ)).toFun := by
  funext q
  refine ContinuousAlternatingMap.ext_vecCons_one (E := EuclideanSpace ℝ (Fin 3)) fun v => ?_
  refine (ComplexChernSimonsActionSanity.componentForm_apply T _ q ![v]).trans
    (Eq.trans ?_ (Connection.torusDiagonal_apply T _ q v).symm)
  refine Finset.sum_congr rfl fun a _ => ?_
  show (((r a * v a : ℝ)) : ℂ) • T a = _
  push_cast
  rfl

/-- The level form at constant components. -/
theorem levelForm_torus (T : Fin 3 → Matrix (Fin n) (Fin n) ℂ) (r s : Fin 3 → ℝ)
    (q : FlatTorus 3) (u v x : EuclideanSpace ℝ (Fin 3)) :
    levelForm T (fun a => torusRealForm (r a) a) (fun a => torusRealForm (s a) a) q ![u, v, x] =
      let a := fun p : EuclideanSpace ℝ (Fin 3) => ∑ i, ((r i : ℂ) * (p i : ℂ)) • T i
      let b := fun p : EuclideanSpace ℝ (Fin 3) => ∑ i, ((s i : ℂ) * (p i : ℂ)) • T i
      2 * (a u * (a v * a x - a x * a v)).trace -
        2 * ((a u * (b v * b x - b x * b v)).trace - (a v * (b u * b x - b x * b u)).trace +
          (a x * (b u * b v - b v * b u)).trace) := by
  refine (levelForm_apply T _ _ q u v x).trans ?_
  simp only [realComponentForm_torusRealForm]
  erw [extDeriv_torusDiagonal T _ q v x, extDeriv_torusDiagonal T _ q u x,
    extDeriv_torusDiagonal T _ q u v, extDeriv_torusDiagonal T _ q v x,
    extDeriv_torusDiagonal T _ q u x, extDeriv_torusDiagonal T _ q u v]
  simp only [mul_zero, sub_zero, add_zero, Matrix.trace_zero, zero_add]
  rw [← Connection.torusDiagonal_apply T (fun i => (r i : ℂ)) q u,
    ← Connection.torusDiagonal_apply T (fun i => (r i : ℂ)) q v,
    ← Connection.torusDiagonal_apply T (fun i => (r i : ℂ)) q x,
    ← Connection.torusDiagonal_apply T (fun i => (s i : ℂ)) q u,
    ← Connection.torusDiagonal_apply T (fun i => (s i : ℂ)) q v,
    ← Connection.torusDiagonal_apply T (fun i => (s i : ℂ)) q x]

/-- The gravity form at constant components. -/
theorem gravityForm_torus (T : Fin 3 → Matrix (Fin n) (Fin n) ℂ) (r s : Fin 3 → ℝ)
    (q : FlatTorus 3) (u v x : EuclideanSpace ℝ (Fin 3)) :
    gravityForm T (fun a => torusRealForm (r a) a) (fun a => torusRealForm (s a) a) q ![u, v, x] =
      let a := fun p : EuclideanSpace ℝ (Fin 3) => ∑ i, ((r i : ℂ) * (p i : ℂ)) • T i
      let b := fun p : EuclideanSpace ℝ (Fin 3) => ∑ i, ((s i : ℂ) * (p i : ℂ)) • T i
      ((a u * (a v * b x - a x * b v)).trace - (a v * (a u * b x - a x * b u)).trace +
          (a x * (a u * b v - a v * b u)).trace) -
        (b u * (b v * b x - b x * b v)).trace := by
  refine (gravityForm_apply T _ _ q u v x).trans ?_
  simp only [realComponentForm_torusRealForm]
  erw [extDeriv_torusDiagonal T _ q v x, extDeriv_torusDiagonal T _ q u x,
    extDeriv_torusDiagonal T _ q u v]
  simp only [mul_zero, sub_zero, add_zero, Matrix.trace_zero, zero_add]
  rw [← Connection.torusDiagonal_apply T (fun i => (r i : ℂ)) q u,
    ← Connection.torusDiagonal_apply T (fun i => (r i : ℂ)) q v,
    ← Connection.torusDiagonal_apply T (fun i => (r i : ℂ)) q x,
    ← Connection.torusDiagonal_apply T (fun i => (s i : ℂ)) q u,
    ← Connection.torusDiagonal_apply T (fun i => (s i : ℂ)) q v,
    ← Connection.torusDiagonal_apply T (fun i => (s i : ℂ)) q x]

/-- **The torus.**  For `w = ∑ r_a T_a dx_a` and `e = ∑ s_a T_a dx_a` on the flat torus, with `C`
the trace of `T₀ (T₁ T₂ - T₂ T₁)`, the action is
`C (k (r₀ r₁ r₂ - r₀ s₁ s₂ - s₀ r₁ s₂ - s₀ s₁ r₂) + i σ (r₀ r₁ s₂ + r₀ s₁ r₂ + s₀ r₁ r₂
- s₀ s₁ s₂)) / (2 π)`. -/
theorem vielbeinSpinConnectionAction_flatTorus
    {G_C G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}
    (T : complexChernSimonsAction.Generators G_C G (Fin 3)) (k : ℤ) (σ : ℝ) (r s : Fin 3 → ℝ) :
    vielbeinSpinConnectionAction (FlatTorus.orientation 3) T k σ
        (fun a => torusRealForm (r a) a) (fun a => torusRealForm (s a) a) =
      ((k : ℂ) * (r 0 * r 1 * r 2 - r 0 * s 1 * s 2 - s 0 * r 1 * s 2 - s 0 * s 1 * r 2) +
          Complex.I * σ * (r 0 * r 1 * s 2 + r 0 * s 1 * r 2 + s 0 * r 1 * r 2 -
            s 0 * s 1 * s 2)) / (2 * Real.pi) *
        (T.val 0 * (T.val 1 * T.val 2 - T.val 2 * T.val 1)).trace := by
  set q₀ := FlatTorus.proj (0 : EuclideanSpace ℝ (Fin 3))
  have hl := integral_flatTorus_constant
      (levelForm T.val (fun a => torusRealForm (r a) a) (fun a => torusRealForm (s a) a))
      (levelForm T.val (fun a => torusRealForm (r a) a) (fun a => torusRealForm (s a) a) q₀) fun z u v x =>
    (levelForm_torus T.val r s (FlatTorus.proj z) u v x).trans
      (levelForm_torus T.val r s q₀ u v x).symm
  have hg := integral_flatTorus_constant
      (gravityForm T.val (fun a => torusRealForm (r a) a) (fun a => torusRealForm (s a) a))
      (gravityForm T.val (fun a => torusRealForm (r a) a) (fun a => torusRealForm (s a) a) q₀) fun z u v x =>
    (gravityForm_torus T.val r s (FlatTorus.proj z) u v x).trans
      (gravityForm_torus T.val r s q₀ u v x).symm
  unfold vielbeinSpinConnectionAction
  rw [hl, hg]
  refine Eq.trans (congrArg₂ (fun p q : ℂ => (k : ℂ) / (4 * Real.pi) * p +
    Complex.I * (σ : ℂ) / (2 * Real.pi) * q) (levelForm_torus T.val r s q₀ _ _ _)
    (gravityForm_torus T.val r s q₀ _ _ _)) ?_
  have hs : ∀ (c : Fin 3 → ℝ) (j : Fin 3), (∑ i, ((c i : ℂ) *
      (((EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) i : ℝ) : ℂ)) • T.val i) =
      (c j : ℂ) • T.val j := fun c j => by
    fin_cases j <;> simp [Fin.sum_univ_three, PiLp.single_apply]
  simp only [hs]
  simp only [Matrix.trace_smul, Matrix.mul_sub, Matrix.trace_sub, smul_eq_mul, Matrix.smul_mul,
    Matrix.mul_smul]
  have c1 := Matrix.trace_mul_cycle (T.val 0) (T.val 1) (T.val 2)
  have c2 := Matrix.trace_mul_cycle (T.val 0) (T.val 2) (T.val 1)
  have c3 := Matrix.trace_mul_cycle (T.val 1) (T.val 2) (T.val 0)
  have c4 := Matrix.trace_mul_cycle (T.val 2) (T.val 1) (T.val 0)
  simp only [Matrix.mul_assoc] at c1 c2 c3 c4
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [c3, c4, ← c2, ← c1]
  field_simp
  ring

/-- **The action of `A = w + i e`.**  On the flat torus the action in `(w, e)` is the complex
Chern–Simons action of the components `(r_a + i s_a) dx_a` at the couplings `k + σ` and
`k - σ`, that is, at `s = -i σ`. -/
theorem vielbeinSpinConnectionAction_eq_complexChernSimonsAction
    {G_C G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}
    (T : complexChernSimonsAction.Generators G_C G (Fin 3)) (k : ℤ) (σ : ℝ) (r s : Fin 3 → ℝ) :
    vielbeinSpinConnectionAction (FlatTorus.orientation 3) T k σ
        (fun a => torusRealForm (r a) a) (fun a => torusRealForm (s a) a) =
      complexChernSimonsAction (FlatTorus.orientation 3) T k (-(Complex.I * σ))
        (complexComponents (fun a => torusRealForm (r a) a) (fun a => torusRealForm (s a) a)) := by
  rw [vielbeinSpinConnectionAction_flatTorus,
    ComplexChernSimonsActionSanity.complexChernSimonsAction_eq_ofFamily,
    ComplexChernSimonsActionSanity.complexChernSimonsAction_flatTorus T.val (k : ℂ) _
      (fun a => (r a : ℂ) + Complex.I * (s a : ℂ)) _ fun a q v => by
        show ((r a * v a : ℝ) : ℂ) + Complex.I * ((s a * v a : ℝ) : ℂ) = _
        push_cast
        ring]
  simp only [map_mul, map_add, Complex.conj_I, Complex.conj_ofReal]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring_nf
  simp only [Complex.I_sq, Complex.I_pow_three,
    show Complex.I ^ 5 = Complex.I by rw [pow_succ, Complex.I_pow_four, one_mul]]
  ring

/-- For `w^a = e^a = dx_a` and the generators of the Lie algebra of `SU(2)` the level form is
`4 √2` on the standard frame. -/
theorem levelForm_su2_ones :
    levelForm su2Generator (fun a => torusRealForm 1 a) (fun a => torusRealForm 1 a)
        (FlatTorus.proj (0 : EuclideanSpace ℝ (Fin 3)))
        ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] =
      4 * (Real.sqrt 2 : ℂ) := by
  refine (levelForm_torus su2Generator (fun _ => 1) (fun _ => 1) _ _ _ _).trans ?_
  simp [PiLp.single_apply, Matrix.mul_sub, Matrix.trace_sub]
  have h := trace_su2Generator_cubic
  simp only [Matrix.mul_sub, Matrix.trace_sub] at h
  have c1 := Matrix.trace_mul_cycle (su2Generator 0) (su2Generator 1) (su2Generator 2)
  have c2 := Matrix.trace_mul_cycle (su2Generator 0) (su2Generator 2) (su2Generator 1)
  have c3 := Matrix.trace_mul_cycle (su2Generator 1) (su2Generator 2) (su2Generator 0)
  have c4 := Matrix.trace_mul_cycle (su2Generator 2) (su2Generator 1) (su2Generator 0)
  simp only [Matrix.mul_assoc] at c1 c2 c3 c4
  rw [c3, c4, ← c2, ← c1]
  linear_combination (-4 : ℂ) * h

/-- For `w^a = e^a = dx_a` the gravity form is `-2 √2` on the standard frame. -/
theorem gravityForm_su2_ones :
    gravityForm su2Generator (fun a => torusRealForm 1 a) (fun a => torusRealForm 1 a)
        (FlatTorus.proj (0 : EuclideanSpace ℝ (Fin 3)))
        ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] =
      -2 * (Real.sqrt 2 : ℂ) := by
  refine (gravityForm_torus su2Generator (fun _ => 1) (fun _ => 1) _ _ _ _).trans ?_
  simp [PiLp.single_apply, Matrix.mul_sub, Matrix.trace_sub]
  have h := trace_su2Generator_cubic
  simp only [Matrix.mul_sub, Matrix.trace_sub] at h
  have c1 := Matrix.trace_mul_cycle (su2Generator 0) (su2Generator 1) (su2Generator 2)
  have c2 := Matrix.trace_mul_cycle (su2Generator 0) (su2Generator 2) (su2Generator 1)
  have c3 := Matrix.trace_mul_cycle (su2Generator 1) (su2Generator 2) (su2Generator 0)
  have c4 := Matrix.trace_mul_cycle (su2Generator 2) (su2Generator 1) (su2Generator 0)
  simp only [Matrix.mul_assoc] at c1 c2 c3 c4
  rw [c3, c4, ← c2, ← c1]
  linear_combination (2 : ℂ) * h

/-- **`SL(2, ℂ)` gravity on the torus.**  For the generators of the Lie algebra of `SU(2)`, the
spin connection zero and the vielbein `e^a = dx_a` give `i √2 σ / (2 π)`: the cosmological term
has a positive coefficient times the volume. -/
theorem vielbeinSpinConnectionAction_su2_vielbein
    (T : complexChernSimonsAction.Generators
      (MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ))
      (Matrix.specialUnitaryGroup (Fin 2) ℂ) (Fin 3)) (hT : T.val = su2Generator)
    (k : ℤ) (σ : ℝ) :
    vielbeinSpinConnectionAction (FlatTorus.orientation 3) T k σ
        (fun a => torusRealForm 0 a) (fun a => torusRealForm 1 a) =
      Complex.I * Real.sqrt 2 * σ / (2 * Real.pi) := by
  rw [vielbeinSpinConnectionAction_flatTorus _ k σ (fun _ => 0) (fun _ => 1)]
  rw [hT, trace_su2Generator_cubic]
  push_cast
  ring

/-- The spin connection `w^a = dx_a` with zero vielbein gives `-√2 k / (2 π)`, whatever `σ` is. -/
theorem vielbeinSpinConnectionAction_su2_spinConnection
    (T : complexChernSimonsAction.Generators
      (MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ))
      (Matrix.specialUnitaryGroup (Fin 2) ℂ) (Fin 3)) (hT : T.val = su2Generator)
    (k : ℤ) (σ : ℝ) :
    vielbeinSpinConnectionAction (FlatTorus.orientation 3) T k σ
        (fun a => torusRealForm 1 a) (fun a => torusRealForm 0 a) =
      -(Real.sqrt 2 * k / (2 * Real.pi)) := by
  rw [vielbeinSpinConnectionAction_flatTorus _ k σ (fun _ => 1) (fun _ => 0)]
  rw [hT, trace_su2Generator_cubic]
  push_cast
  ring

/-- **Not the conjugate.**  Exchanging `(w, e)` for `(w, -e)`, the conjugate connection, changes
the gravity term: for `e^a = -dx_a` the value is `-i √2 σ / (2 π)`. -/
theorem vielbeinSpinConnectionAction_su2_neg_vielbein
    (T : complexChernSimonsAction.Generators
      (MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ))
      (Matrix.specialUnitaryGroup (Fin 2) ℂ) (Fin 3)) (hT : T.val = su2Generator)
    (k : ℤ) (σ : ℝ) :
    vielbeinSpinConnectionAction (FlatTorus.orientation 3) T k σ
        (fun a => torusRealForm 0 a) (fun a => torusRealForm (-1) a) =
      -(Complex.I * Real.sqrt 2 * σ / (2 * Real.pi)) := by
  rw [vielbeinSpinConnectionAction_flatTorus _ k σ (fun _ => 0) (fun _ => -1)]
  rw [hT, trace_su2Generator_cubic]
  push_cast
  ring

/-- The tests above are not empty: `SU(2)` has generators equal to `Gauge.su2Generator`. -/
theorem exists_generators_val_eq_su2Generator :
    ∃ T : complexChernSimonsAction.Generators
      (MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ))
      (Matrix.specialUnitaryGroup (Fin 2) ℂ) (Fin 3), T.val = su2Generator :=
  ⟨ComplexChernSimonsActionSanity.su2Generators, rfl⟩

end Torus

section Conventions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {n : ℕ} {ι : Type*} [Fintype ι] {G_C G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}

/-- Reversing the orientation changes the sign. -/
theorem vielbeinSpinConnectionAction_neg_orientation (o : Manifold.Orientation I M)
    (T : complexChernSimonsAction.Generators G_C G ι) (k : ℤ) (σ : ℝ)
    (w e : ι → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
    vielbeinSpinConnectionAction (-o) T k σ w e =
      -vielbeinSpinConnectionAction o T k σ w e := by
  unfold vielbeinSpinConnectionAction
  rw [Manifold.integral_neg_orientation, Manifold.integral_neg_orientation]
  ring

/-- Convention: the value is zero unless the manifold has dimension three. -/
theorem vielbeinSpinConnectionAction_of_finrank_ne (o : Manifold.Orientation I M)
    (T : complexChernSimonsAction.Generators G_C G ι) (k : ℤ) (σ : ℝ)
    (w e : ι → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) (h : Module.finrank ℝ E ≠ 3) :
    vielbeinSpinConnectionAction o T k σ w e = 0 := by
  unfold vielbeinSpinConnectionAction
  rw [Manifold.integral_of_degree_ne I o _ (Ne.symm h),
    Manifold.integral_of_degree_ne I o _ (Ne.symm h), mul_zero, mul_zero, add_zero]

end Conventions

end Gauge.VielbeinSpinConnectionActionSanity
