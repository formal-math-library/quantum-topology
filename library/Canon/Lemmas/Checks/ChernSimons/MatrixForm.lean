import Canon.Gauge.ChernSimons
import Canon.Lemmas.FurtherTheory.ChernSimons.ExplicitForm
import Canon.Lemmas.Gauge.ChernSimons.TraceForm
import Canon.Lemmas.Geometry.Manifold.LieGroup.WessZuminoForm
import Canon.Lemmas.Manifold.DifferentialForm.CompLinear

/-!
# The Chern–Simons form of a bundle and that of a matrix of one-forms

For a connection `Θ` on a principal bundle, `PrincipalBundle.chernSimonsForm` is a form on the total
space.  For a connection on the trivial bundle of a matrix group, a matrix `A` of one-forms,
`Gauge.chernSimons` is the integral of `trace (A ∧ dA + (2 / 3) A ∧ A ∧ A)` over the base, divided
by `8 π²`.  When a smooth representation of the group in matrices carries the pullback of `Θ` by a
section to `A`, the second form is the pullback of the first, taken for the trace form.

## Main results

* `Checks.MatrixForm.exists_connection`: the matrix of one-forms of a representation.
* `Checks.MatrixForm.apply_form`: the two forms agree.
* `Checks.MatrixForm.chernSimons_eq`: the functional is the integral of the forms of the bundle.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Checks.MatrixForm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [BoundarylessManifold I G]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M]
  {EX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type} [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
  [IsManifold IX ∞ X]
  {EP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G X} [ChartedSpace HP P.E]
  [IsManifold IP ∞ P.E] {hP : P.IsSmooth IX I IP}
  {n : ℕ} {K : Submonoid (Matrix (Fin n) (Fin n) ℂ)}

/-- The trace form of a smooth representation in matrices, for a real linear function `u` of the
trace: its value on `x` and `y` is `u (trace (df x · df y))`. -/
def traceForm (f : G →* Matrix (Fin n) (Fin n) ℂ)
    (hf : ContMDiff I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞ f) (u : ℂ →L[ℝ] ℝ) :
    LieGroup.InvariantQuadraticForm I G :=
  LieGroup.pullbackTraceForm I f hf (u ∘L Gauge.traceCLM n) fun a b =>
    congrArg u (Gauge.traceCLM_mul_comm a b)

omit [FiniteDimensional ℝ E] [BoundarylessManifold I G] in
/-- A smooth representation carries the pullback of a connection by a smooth map to a matrix of
one-forms. -/
theorem exists_connection (f : G →* Matrix (Fin n) (Fin n) ℂ) (Θ : P.connections I IP hP)
    {s : M → P.E} (hs : ContMDiff IM IP ∞ s) :
    ∃ A : Gauge.Connection IM M (⊤ : Submonoid (Matrix (Fin n) (Fin n) ℂ)), ∀ m v,
      A m v = LieGroup.algebraDeriv I f (Θ.1 (s m) (mfderiv IM IP s m (v 0))) := by
  let d : E →L[ℝ] Matrix (Fin n) (Fin n) ℂ := LieGroup.algebraDeriv I f
  exact ⟨{ toFun := fun m => d.compContinuousAlternatingMap
            (LieGroup.oneForm (fun m => Θ.1 (s m) ∘L mfderiv IM IP s m) m)
           smooth' := Manifold.IsSmoothForm.clm_comp (L := fun _ => d) contMDiff_const
            (Θ.2.isSmoothForm_comp_mfderiv hs)
           mem_lieAlgebra' := fun _ _ _ => trivial }, fun _ _ => rfl⟩

/-- The identity of traces behind the comparison: `a`, `b`, `c` are the values of a matrix of
one-forms and `p`, `q`, `r` those of its exterior derivative. -/
theorem trace_identity {R : Type*} [Ring R] [Module ℝ R] (τ : R →ₗ[ℝ] ℝ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (a b c p q r : R) :
    τ (a * p - b * q + c * r) + (3 * (2 / 3) : ℝ) • τ (a * (b * c - c * b)) =
      τ (a * (p + (b * c - c * b))) - τ (b * (q + (a * c - c * a))) +
        τ (c * (r + (a * b - b * a))) - τ (a * (b * c - c * b)) := by
  have h₁ : τ (b * (c * a)) = τ (a * (b * c)) := by rw [← mul_assoc, hτ]
  have h₂ : τ (b * (a * c)) = τ (a * (c * b)) := by rw [hτ, mul_assoc]
  have h₃ : τ (c * (a * b)) = τ (a * (b * c)) := by rw [hτ, mul_assoc]
  have h₄ : τ (c * (b * a)) = τ (a * (c * b)) := by rw [← mul_assoc, hτ]
  simp only [mul_add, mul_sub, map_add, map_sub, smul_eq_mul]
  linear_combination h₂ - h₁ + h₄ - h₃

/-- **The two Chern–Simons forms agree.**  Let `Θ` be a connection on a principal bundle, `s` a
smooth map to the total space and `f` a smooth representation of the group in matrices that carries
the pullback of `Θ` by `s` to the matrix `A` of one-forms.  Then the value of `u` on the form
`trace (A ∧ dA + (2 / 3) A ∧ A ∧ A)` is the pullback of the Chern–Simons form of `Θ` for the trace
form of `f` and `u`. -/
theorem apply_form (f : G →* Matrix (Fin n) (Fin n) ℂ)
    (hf : ContMDiff I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞ f) (u : ℂ →L[ℝ] ℝ)
    (Θ : P.connections I IP hP) {s : M → P.E} (hs : ContMDiff IM IP ∞ s)
    (A : Gauge.Connection IM M K)
    (hA : ∀ m v, A m v = LieGroup.algebraDeriv I f (Θ.1 (s m) (mfderiv IM IP s m (v 0)))) (m : M)
    (v : Fin 3 → TangentSpace IM m) :
    u (Gauge.chernSimons.form A m v) =
      Manifold.pullback IM IP s (P.chernSimonsForm I IP (k := 1) (traceForm f hf u) Θ) m v := by
  let τ : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℝ := u ∘L Gauge.traceCLM n
  have hτ : ∀ a b, τ (a * b) = τ (b * a) := fun a b => congrArg u (Gauge.traceCLM_mul_comm a b)
  let d : E →L[ℝ] Matrix (Fin n) (Fin n) ℂ := LieGroup.algebraDeriv I f
  let B : ∀ m : M, TangentSpace IM m →L[ℝ] GroupLieAlgebra I G :=
    fun m => Θ.1 (s m) ∘L mfderiv IM IP s m
  have hB : Manifold.IsSmoothForm IM (LieGroup.oneForm B) := Θ.2.isSmoothForm_comp_mfderiv hs
  have hAB : A.toFun = fun m => d.compContinuousAlternatingMap (LieGroup.oneForm B m) :=
    funext fun m => ContinuousAlternatingMap.ext fun v => hA m v
  have hdA : ∀ v w, Manifold.extDeriv IM A.toFun m ![v, w] =
      d (Manifold.extDeriv IM (LieGroup.oneForm B) m ![v, w]) := fun v w => by
    rw [hAB, Manifold.extDeriv_comp_continuousLinearMap d hB]
    rfl
  have hBA : ∀ v, A m ![v] = d (B m v) := fun v => hA m ![v]
  have hc : ∀ v w, Manifold.extDeriv IM A.toFun m ![v, w] +
      (A m ![v] * A m ![w] - A m ![w] * A m ![v]) =
        LieGroup.algebraDeriv I f (LieGroup.curvatureForm I IM B m v w) := fun v w => by
    rw [hdA, hBA, hBA]
    exact ((congrArg d (ChernSimons.Universal.curvatureForm_eq_extDeriv B m v w)).trans
      ((map_add d _ _).trans (congrArg _ (LieGroup.algebraDeriv_lie f hf _ _)))).symm
  have hp : ∀ x v w, τ (A m ![x] * (Manifold.extDeriv IM A.toFun m ![v, w] +
      (A m ![v] * A m ![w] - A m ![w] * A m ![v]))) = (traceForm f hf u).trCLM (B m x)
        (LieGroup.curvatureForm I IM B m v w) := fun x v w => by
    rw [hBA x, hc]
    rfl
  have hq : ∀ x v w, τ (A m ![x] * (A m ![v] * A m ![w] - A m ![w] * A m ![v])) =
      (traceForm f hf u).trCLM (B m x) (LieGroup.lieBracketCLM I G (B m v) (B m w)) :=
    fun x v w => by
      rw [hBA, hBA, hBA]
      exact congrArg (fun r => τ (d (B m x) * r)) (LieGroup.algebraDeriv_lie f hf _ _).symm
  rw [PrincipalBundle.pullback_chernSimonsForm_eq_primitiveForm _ Θ hs, Gauge.eq_vecCons_three v]
  refine (A.csFormOf_apply hτ (2 / 3) m (v 0) (v 1) (v 2)).trans
    ((trace_identity τ.toLinearMap hτ _ _ _ _ _ _).trans (Eq.trans ?_
      (ChernSimons.Universal.primitiveForm_apply (traceForm f hf u) B m (v 0) (v 1) (v 2)).symm))
  exact congrArg₂ _ (congrArg₂ _ (congrArg₂ _ (hp _ _ _) (hp _ _ _)) (hp _ _ _)) (hq _ _ _)

/-- **The Chern–Simons functional through the forms of the bundle.**  In the situation of
`Checks.MatrixForm.apply_form` the functional of `A` is `1 / (8 π²)` times the integral of the
complex form whose real and imaginary parts are the pullbacks of the Chern–Simons forms of `Θ` for
the real and the imaginary part of the trace. -/
theorem chernSimons_eq [FiniteDimensional ℝ EM] [MeasurableSpace EM] [BorelSpace EM] [T2Space M]
    [SigmaCompactSpace M] (o : Manifold.Orientation IM M) (f : G →* Matrix (Fin n) (Fin n) ℂ)
    (hf : ContMDiff I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞ f) (Θ : P.connections I IP hP) {s : M → P.E}
    (hs : ContMDiff IM IP ∞ s) (A : Gauge.Connection IM M K)
    (hA : ∀ m v, A m v =
      LieGroup.algebraDeriv I f (Θ.1 (s m) (mfderiv IM IP s m (v 0)))) :
    Gauge.chernSimons o A = 1 / (8 * Real.pi ^ 2) * Manifold.integral IM o fun m =>
      Complex.ofRealCLM.compContinuousAlternatingMap (Manifold.pullback IM IP s
        (P.chernSimonsForm I IP (k := 1) (traceForm f hf Complex.reCLM) Θ) m) +
      Complex.I • Complex.ofRealCLM.compContinuousAlternatingMap (Manifold.pullback IM IP s
        (P.chernSimonsForm I IP (k := 1) (traceForm f hf Complex.imCLM) Θ) m) := by
  refine congrArg (fun α : (m : M) → TangentSpace IM m [⋀^Fin 3]→L[ℝ] ℂ =>
    1 / (8 * (Real.pi : ℂ) ^ 2) * Manifold.integral IM o α)
      (funext fun m => ContinuousAlternatingMap.ext fun v => ?_)
  have hr := apply_form f hf Complex.reCLM Θ hs A hA m v
  have hi := apply_form f hf Complex.imCLM Θ hs A hA m v
  refine (Complex.re_add_im (Gauge.chernSimons.form A m v)).symm.trans ?_
  rw [mul_comm]
  exact congrArg₂ (fun x y : ℝ => (x : ℂ) + Complex.I * y) hr hi

end Checks.MatrixForm
