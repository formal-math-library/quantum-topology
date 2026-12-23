/-
A kernel section whose forms lie along the orbits vanishes.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.SliceDynamics
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Span.Slice
import Canon.Lemmas.InstantonFloer.Closed.PerturbationExists

/-!
# Kernel sections and gauge orbits

Let `(φ, a)` be a decaying solution of the linearised equation with gauge fixing along a
trajectory, with `a t = d_{A t} ν t` at every time.  Then `ν' = φ` and `⟪ν, φ⟫` has the derivative
`‖φ‖² + ‖a‖²` and vanishes at both ends, so the solution is zero.  As the gradients of a space of
perturbations span the slice at an irreducible connection, a nonzero solution pairs with one of
these gradients at some time.

## Main definitions

* `FarTopology.InstantonClosed.gradientFieldForm`: a gradient as a field of forms.

## Main results

* `FarTopology.InstantonClosed.hasDerivAt_gaugePotential`: `ν' = φ`.
* `FarTopology.InstantonClosed.fieldPath_eq_zero_of_gaugeEnd`: the solution vanishes.
* `FarTopology.InstantonClosed.exists_inner_gradient_ne_zero`: the pairing.
-/

open Set Filter Topology Asymptotics InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {α β : Form M} {Z : ℝ → Form M} {u : PairPath M}

/-- The forms of a solution of the linearised equation move by the gauge action on its functions
and the Hessian on its forms. -/
theorem hasDerivAt_formProj_of_kernel (hZ : IsFlowLine P π α β Z) (hu : IsBddPairPath e u)
    (hker : ∀ t, hu.timeDeriv.fieldPath t = hessianEnd P π (hZ.1 t) (hu.fieldPath t)) (t : ℝ) :
    HasDerivAt (fun s => formProj (hu.fieldPath s))
      (gaugeEnd (hZ.1 t) (funProj (hu.fieldPath t)) +
        formHessian P π (hZ.1 t) (formProj (hu.fieldPath t))) t := by
  refine (((formProj (e := e)).mkContinuous 1 fun v =>
    (norm_formProj_le v).trans_eq (one_mul _).symm).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_fields hu t)).congr_deriv ?_
  show formProj (hu.timeDeriv.fieldPath t) = _
  rw [hker]
  conv_lhs => rw [← funProj_add_formProj (hu.fieldPath t)]
  rw [map_add (hessianEnd P π (hZ.1 t)), map_add formProj, hessianEnd_functionFields,
    formProj_coe]
  rfl

/-- The functions of a solution of the linearised equation move by the adjoint of the gauge
action. -/
theorem inner_funProj_timeDeriv_of_kernel (hZ : IsFlowLine P π α β Z) (hu : IsBddPairPath e u)
    (hker : ∀ t, hu.timeDeriv.fieldPath t = hessianEnd P π (hZ.1 t) (hu.fieldPath t)) (t : ℝ)
    (ψ : functionFields e) :
    ⟪funProj (hu.timeDeriv.fieldPath t), ψ⟫ =
      ⟪formProj (hu.fieldPath t), gaugeEnd (hZ.1 t) ψ⟫ := by
  have hf : ∀ v : PairFields e, ⟪funProj v, ψ⟫ = ⟪v, (ψ : PairFields e)⟫ := fun v => by
    conv_rhs => rw [← funProj_add_formProj v, inner_add_left, inner_form_function, add_zero]
    rw [Submodule.coe_inner]
  rw [hf, hker, inner_hessianEnd_comm, hessianEnd_functionFields]
  conv_lhs => rw [← funProj_add_formProj (hu.fieldPath t), inner_add_left,
    real_inner_comm _ (funProj (hu.fieldPath t) : PairFields e), inner_form_function, zero_add]
  rw [Submodule.coe_inner]

/-- **The potential of forms along the orbits moves by the functions.** -/
theorem hasDerivAt_gaugePotential (hZ : IsFlowLine P π α β Z) (hα : IsConnection α)
    (hβ : IsConnection β) {κ : ℝ} (hκ : 0 < κ)
    (hκd : ∀ t (ψ : functionFields e), κ * ‖ψ‖ ≤ ‖gaugeEnd (hZ.1 t) ψ‖) (hu : IsBddPairPath e u)
    (hker : ∀ t, hu.timeDeriv.fieldPath t = hessianEnd P π (hZ.1 t) (hu.fieldPath t))
    {ν : ℝ → functionFields e}
    (hν : ∀ t, formProj (hu.fieldPath t) = gaugeEnd (hZ.1 t) (ν t)) (t : ℝ) :
    HasDerivAt ν (funProj (hu.fieldPath t)) t := by
  set φ := funProj (hu.fieldPath t)
  have h1 := hasDerivAt_iff_isLittleO.1 (hasDerivAt_formProj_of_kernel hZ hu hker t)
  have h2 := hasDerivAt_iff_isLittleO.1 (hasDerivAt_gaugeEnd_flowLine hZ hα hβ (ν t) t)
  have h3 : (fun s => (s - t) • (gaugeEnd (hZ.1 s) φ - gaugeEnd (hZ.1 t) φ)) =o[𝓝 t]
      fun s => s - t := by
    have h := (isBigO_refl (fun s => s - t) (𝓝 t)).smul_isLittleO
      ((isLittleO_one_iff ℝ).2 (tendsto_sub_nhds_zero_iff.2
        (hasDerivAt_gaugeEnd_flowLine hZ hα hβ φ t).continuousAt.tendsto))
    simpa only [smul_eq_mul, mul_one] using h
  rw [hasDerivAt_iff_isLittleO]
  refine IsBigO.trans_isLittleO ?_ ((h1.sub h2).sub h3)
  refine IsBigO.of_bound κ⁻¹ (Eventually.of_forall fun s => ?_)
  rw [inv_mul_eq_div, le_div_iff₀' hκ]
  refine (hκd s _).trans_eq (congrArg norm ?_)
  simp only [φ, hν, map_sub, map_smul]
  module

/-- **A decaying solution of the linearised equation with forms along the orbits is zero.** -/
theorem fieldPath_eq_zero_of_gaugeEnd (hZ : IsFlowLine P π α β Z) (hα : IsConnection α)
    (hβ : IsConnection β) {κ : ℝ} (hκ : 0 < κ)
    (hκd : ∀ t (ψ : functionFields e), κ * ‖ψ‖ ≤ ‖gaugeEnd (hZ.1 t) ψ‖) (hu : IsBddPairPath e u)
    (hker : ∀ t, hu.timeDeriv.fieldPath t = hessianEnd P π (hZ.1 t) (hu.fieldPath t))
    (hdec : Tendsto (fun t => ‖hu.fieldPath t‖) (cocompact ℝ) (𝓝 0))
    {ν : ℝ → functionFields e}
    (hν : ∀ t, formProj (hu.fieldPath t) = gaugeEnd (hZ.1 t) (ν t)) (t : ℝ) :
    hu.fieldPath t = 0 := by
  set φ : ℝ → functionFields e := fun t => funProj (hu.fieldPath t)
  set G : ℝ → ℝ := fun t => ⟪ν t, φ t⟫
  have hG : ∀ t, HasDerivAt G (‖φ t‖ ^ 2 + ‖formProj (hu.fieldPath t)‖ ^ 2) t := fun t => by
    have hφ : HasDerivAt φ (funProj (hu.timeDeriv.fieldPath t)) t :=
      ((funProj (e := e)).mkContinuous 2 norm_funProj_le).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_fields hu t)
    refine ((hasDerivAt_gaugePotential hZ hα hβ hκ hκd hu hker hν t).inner ℝ hφ).congr_deriv ?_
    rw [real_inner_self_eq_norm_sq, real_inner_comm (funProj (hu.timeDeriv.fieldPath t)),
      inner_funProj_timeDeriv_of_kernel hZ hu hker, ← hν, real_inner_self_eq_norm_sq, add_comm]
  have hmono : Monotone G := monotone_of_deriv_nonneg (fun t => (hG t).differentiableAt)
    fun t => by rw [(hG t).deriv]; positivity
  have hlim : Tendsto G (cocompact ℝ) (𝓝 0) := by
    refine squeeze_zero_norm (fun s => (norm_inner_le_norm _ _).trans (mul_le_mul
      (b := ‖hu.fieldPath s‖ / κ) ?_ (norm_funProj_le _) (norm_nonneg _) (by positivity))) ?_
    · rw [le_div_iff₀' hκ]
      exact (hκd s _).trans ((hν s).symm ▸ norm_formProj_le _)
    · simpa using (hdec.div_const κ).mul (hdec.const_mul 2)
  have hG0 : ∀ s, G s = 0 := fun s => le_antisymm
    (hmono.ge_of_tendsto (hlim.mono_left atTop_le_cocompact) s)
    (hmono.le_of_tendsto (hlim.mono_left atBot_le_cocompact) s)
  have h0 := (hG t).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall hG0))
  obtain ⟨hφ0, ha0⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h0
  rw [← funProj_add_formProj (hu.fieldPath t),
    show funProj (hu.fieldPath t) = 0 from norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hφ0),
    show formProj (hu.fieldPath t) = 0 from norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ha0)]
  simp

variable {Q : PerturbationFamily e}

/-- The gradient at a connection, as a field of forms. -/
def gradientFieldForm (Q : PerturbationFamily e) (ρ : Q.Element) {A : Form M}
    (hA : IsConnection A) : formFields e :=
  toFormFields e (Q.gradient ρ A) (Q.isConnection_gradient ρ hA)

omit [CompactSpace M] [T2Space M] in
/-- A gradient is the difference of the vector fields with and without it. -/
theorem gradientFieldForm_eq_sub (ρ : Q.Element) {A : Form M} (hA : IsConnection A) :
    gradientFieldForm Q ρ hA = vectorFieldForm Q ρ hA - vectorFieldForm Q Q.zero hA :=
  formFields_ext (by
    have h0 : Q.gradient Q.zero A = 0 := funext fun a => funext fun x => by
      simp [PerturbationFamily.gradient, PerturbationFamily.zero]
    simp [gradientFieldForm, vectorFieldForm, toPair_toFormFields, vectorField, h0])

/-- A gradient is orthogonal to the orbit. -/
theorem inner_gradientFieldForm_gaugeEnd (ρ : Q.Element) {A : Form M} (hA : IsConnection A)
    (ψ : functionFields e) : ⟪gradientFieldForm Q ρ hA, gaugeEnd hA ψ⟫ = 0 := by
  rw [gradientFieldForm_eq_sub, inner_sub_left, inner_vectorFieldForm_gaugeEnd,
    inner_vectorFieldForm_gaugeEnd, sub_zero]

/-- **A nonzero solution pairs with a gradient** of a space of perturbations at some time. -/
theorem exists_inner_gradient_ne_zero [ConnectedSpace M] (Q : PerturbationSpace e)
    (hZ : IsFlowLine P π α β Z) (hα : IsConnection α) (hβ : IsConnection β)
    (hirr : ∀ t, IsIrreducible e (Z t)) {κ : ℝ} (hκ : 0 < κ)
    (hκd : ∀ t (ψ : functionFields e), κ * ‖ψ‖ ≤ ‖gaugeEnd (hZ.1 t) ψ‖) (hu : IsBddPairPath e u)
    (hker : ∀ t, hu.timeDeriv.fieldPath t = hessianEnd P π (hZ.1 t) (hu.fieldPath t))
    (hdec : Tendsto (fun t => ‖hu.fieldPath t‖) (cocompact ℝ) (𝓝 0))
    (hne : ∃ t, hu.fieldPath t ≠ 0) : ∃ (ρ : Q.toPerturbationFamily.Element) (t : ℝ),
      ⟪formProj (hu.fieldPath t), gradientFieldForm Q.toPerturbationFamily ρ (hZ.1 t)⟫ ≠ 0 := by
  classical
  by_contra! h
  obtain ⟨t₀, ht₀⟩ := hne
  have hν : ∀ t, ∃ ψ : functionFields e, formProj (hu.fieldPath t) = gaugeEnd (hZ.1 t) ψ := by
    intro t
    have hb : IsConnection (toPair (hu.fieldPath t)).2 := (isSmoothPair_toPair _).2.2
    obtain ⟨ξ, hξ, hre, hcov⟩ := exists_covDeriv_eq_of_orthogonal_gradients e Q (hZ.1 t) (hirr t) hb
      fun i => by
        set ρ : Q.toPerturbationFamily.Element := ⟨Pi.single i 1,
          summable_of_ne_finset_zero (s := {i}) fun j hj => by
            simp [Pi.single_eq_of_ne (Finset.notMem_singleton.1 hj)]⟩
        have h1 := h ρ t
        rw [real_inner_comm, Submodule.coe_inner] at h1
        change ⟪formField e (Q.gradient ρ (Z t)) (Q.isConnection_gradient ρ (hZ.1 t)), _⟫ = 0 at h1
        rw [inner_formField, toPair_formProj] at h1
        rw [← h1]
        refine congrArg (fun z => l2Inner e z _) (funext fun a => funext fun x => ?_)
        show _ = ∑' j, (Pi.single i 1 : ℕ → ℝ) j • Q.grad j (Z t) a x
        rw [tsum_eq_single i fun j hj => by simp [Pi.single_eq_of_ne hj]]
        simp
    have hp : IsSmoothPair ((ξ, 0) : Pair M) := ⟨hξ, hre, isConnection_trivial⟩
    refine ⟨⟨ofPair e _ hp, mem_functionFields.2 (congrArg Prod.snd (toPair_ofPair _ hp))⟩,
      formFields_ext ?_⟩
    rw [toPair_formProj, toPair_gaugeEnd, toPair_ofPair, ← hcov]
  choose ν hν using hν
  exact ht₀ (fieldPath_eq_zero_of_gaugeEnd hZ hα hβ hκ hκd hu hker hdec hν t₀)

end FarTopology.InstantonClosed
