/-
Linear boundary terms of exact forms supported in one part of the boundary.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.KernelExact
import Canon.Lemmas.Manifold.LocalCohomology.ProductAnnihilator

/-!
# Primitives of linear boundary terms

A closed form on `∂₂M`, resp. `∂₁M`, with vanishing periods is the derivative of a form supported
there, so its linear functional is a derivative.  The product of such a primitive with a linear
functional of the other part is the functional of a kernel whose periods vanish on the fields
orthogonal to the second factor.

## Main results

* `BVBFV.exists_extDeriv_eq_of_periods`: supported primitives.
* `BVBFV.exists_linearB_primitive`, `BVBFV.exists_linearA_primitive`: their functionals.
-/

open scoped Manifold ContDiff
open Module Set Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {V : ℤ → Type} [∀ g, AddCommGroup (V g)]
  [∀ g, Module ℝ (V g)]

/-- A supported cocycle is a smooth closed form. -/
theorem supportedCocycles_spec {s : Set P.N} {p : ℕ}
    {θ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin p]→L[ℝ] ℝ}
    (hθ : θ ∈ supportedCocycles (a := n) s p) :
    Manifold.IsSmoothForm (𝓡 n) θ ∧ Manifold.extDeriv (𝓡 n) θ = 0 :=
  ⟨Manifold.isSmoothForm_of_forall_contDiffWithinAt fun y => (hθ.1.1 y (mem_univ y)).1,
    funext fun y => hθ.1.2 y (mem_univ y)⟩

/-- The functional of the `𝔹`-fields is additive in the form. -/
theorem linearB_add {e : ℕ} {γ γ' : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin e]→L[ℝ] ℝ}
    (hγ : Manifold.IsSmoothForm (𝓡 n) γ) (hγ' : Manifold.IsSmoothForm (𝓡 n) γ') :
    linearB V (γ + γ') = linearB V γ + linearB V γ' := by
  funext l
  rcases l with _ | ⟨⟨i | q | q, v⟩, _ | ⟨y, l⟩⟩ <;> try exact (add_zero (0 : ℂ)).symm
  exact (congrArg Complex.ofReal (integral_wedgeForms_add_right _ v.2.1 hγ hγ')).trans
    (Complex.ofReal_add _ _)

/-- The functional of the `𝔸`-fields is additive in the form. -/
theorem linearA_add {e : ℕ} {γ γ' : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin e]→L[ℝ] ℝ}
    (hγ : Manifold.IsSmoothForm (𝓡 n) γ) (hγ' : Manifold.IsSmoothForm (𝓡 n) γ') :
    linearA V (γ + γ') = linearA V γ + linearA V γ' := by
  funext l
  rcases l with _ | ⟨⟨i | q | q, v⟩, _ | ⟨y, l⟩⟩ <;> try exact (add_zero (0 : ℂ)).symm
  exact (congrArg Complex.ofReal (integral_wedgeForms_add_left _ hγ hγ' v.2.1)).trans
    (Complex.ofReal_add _ _)

/-- The functional of the zero form on `𝔹`-fields. -/
theorem linearB_zero {e : ℕ} :
    linearB V (0 : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin e]→L[ℝ] ℝ) = 0 := by
  have h := linearB_add (V := V) (P := P) (e := e)
    (γ := 0) (γ' := 0) Manifold.isSmoothForm_zero Manifold.isSmoothForm_zero
  rw [add_zero] at h
  exact left_eq_add.1 h

/-- The functional of the zero form on `𝔸`-fields. -/
theorem linearA_zero {e : ℕ} :
    linearA V (0 : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin e]→L[ℝ] ℝ) = 0 := by
  have h := linearA_add (V := V) (P := P) (e := e)
    (γ := 0) (γ' := 0) Manifold.isSmoothForm_zero Manifold.isSmoothForm_zero
  rw [add_zero] at h
  exact left_eq_add.1 h

open Classical in
/-- **A closed form on a part with vanishing periods has a primitive there**, or is zero in
degree zero. -/
theorem exists_extDeriv_eq_of_periods {s : Set P.N} (hs : IsClopen s) {p : ℕ}
    {δ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin p]→L[ℝ] ℝ}
    (hδ : δ ∈ supportedCocycles (a := n) s p)
    (h0 : ∀ r, p + r = n → ∀ θ ∈ supportedCocycles (a := n) s r,
      boundaryWedgeIntegral δ θ = 0) :
    δ = 0 ∨ ∃ (a : ℕ) (h : a + 1 = p) (τ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin a]→L[ℝ] ℝ),
      Manifold.IsSmoothForm (𝓡 n) τ ∧ (∀ x ∉ s, τ x = 0) ∧
        castForm h (Manifold.extDeriv (𝓡 n) τ) = δ := by
  by_cases hp : p ≤ n
  swap
  · exact Or.inl (funext fun x => PolarisedManifold.alternating_eq_zero (by omega) _)
  have hfr : p + (n - p) = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]
    omega
  have hD : IsDualityDetermined (I := 𝓡 n) P.boundaryOrientation unrestricted unrestricted
      (univ : Set P.N) :=
    isDualityDetermined_of_isCompact isCompact_univ
  have hex : δ ∈ coboundariesOn (I := 𝓡 n) unrestricted univ p := by
    refine mem_coboundariesOn_of_pairing_eq_zero hD hfr hδ.1 fun θ hθ => ?_
    refine Eq.trans ?_ (h0 (n - p) (by omega) (fun x => if x ∈ s then θ x else 0)
      ⟨piecewise_mem_cocyclesOn hs hθ, fun x hx => if_neg hx⟩)
    refine congrArg (Manifold.integral (𝓡 n) P.boundaryOrientation) (funext fun x => ?_)
    by_cases hx : x ∈ s
    · simp only [Manifold.wedgeForms, if_pos hx]
      rfl
    · rw [Manifold.BoundaryKernel.wedgeForms_eq_zero_left (hδ.2 x hx),
        Manifold.BoundaryKernel.wedgeForms_eq_zero_left (hδ.2 x hx)]
  cases p with
  | zero => exact Or.inl (funext fun x => hex x (mem_univ x))
  | succ a =>
    obtain ⟨τ, hτ, hτ0, hτd⟩ := exists_supported_extDeriv_eq hs hδ.2 hex
    exact Or.inr ⟨a, rfl, τ, hτ, hτ0, hτd⟩

/-- An external product of forms supported in the parts is supported in their product. -/
theorem externalWedge_apply_eq_zero {a c : ℕ}
    {τ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin a]→L[ℝ] ℝ} (hτ : ∀ x ∉ P.bPart, τ x = 0)
    {γ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin c]→L[ℝ] ℝ} (hγ : ∀ x ∉ P.aPart, γ x = 0)
    {z : P.N × P.N} (hz : z ∉ P.bPart ×ˢ P.aPart) : externalWedge τ γ z = 0 := by
  by_cases h₁ : z.1 ∈ P.bPart
  · exact Manifold.BoundaryKernel.wedgeForms_eq_zero_right
      (Manifold.BoundaryKernel.pullback_eq_zero_apply (hγ _ fun h₂ => hz ⟨h₁, h₂⟩))
  · exact Manifold.BoundaryKernel.wedgeForms_eq_zero_left
      (Manifold.BoundaryKernel.pullback_eq_zero_apply (hτ _ h₁))

/-- **A product of linear functionals of the two parts** is the functional of a kernel, whose
periods are the products of the two periods. -/
theorem exists_kernel_mul {a c : ℕ} (hac : a + c = n)
    {τ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin a]→L[ℝ] ℝ}
    (hτ : Manifold.IsSmoothForm (𝓡 n) τ) (hτ0 : ∀ x ∉ P.bPart, τ x = 0)
    {γ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin c]→L[ℝ] ℝ}
    (hγ : Manifold.IsSmoothForm (𝓡 n) γ) (hγ0 : ∀ x ∉ P.aPart, γ x = 0) (t : ℝ) :
    ∃ k : (z : P.N × P.N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z [⋀^Fin n]→L[ℝ] ℝ,
      Manifold.IsSmoothForm ((𝓡 n).prod (𝓡 n)) k ∧
      (∀ z ∉ P.bPart ×ˢ P.aPart, k z = 0) ∧
      (t : ℂ) • mul (linearB V τ) (linearA V γ) = kernelTermFunctional V k ∧
      ∀ (r r' : ℕ) (θ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin r]→L[ℝ] ℝ)
        (φ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin r']→L[ℝ] ℝ),
        Manifold.IsSmoothForm (𝓡 n) θ → Manifold.IsSmoothForm (𝓡 n) φ →
        boundaryWedgeIntegral θ τ = 0 ∨ boundaryWedgeIntegral γ φ = 0 →
          pairIntegral k θ φ = 0 := by
  set σ : ℝ := (-1) ^ (n + 1) * (-1) ^ (a * (1 + n + c) + (n + a + c) * (n + c))
  have hps : productSign n a c = (σ : ℂ) := by
    rw [productSign]
    push_cast [σ]
    rfl
  have hσ : σ * σ = 1 := by
    simp [σ, mul_mul_mul_comm, ← mul_pow]
  refine ⟨(t * σ) • castForm hac (externalWedge τ γ),
    (isSmoothForm_castForm hac (isSmoothForm_externalWedge hτ hγ)).const_smul _, fun z hz => ?_,
    ?_, fun r r' θ φ hθ hφ h0 => ?_⟩
  · refine ContinuousAlternatingMap.ext fun v => ?_
    show (t * σ) * castForm hac (externalWedge τ γ) z v = 0
    rw [castForm_apply, externalWedge_apply_eq_zero hτ0 hγ0 hz]
    exact mul_zero _
  · rw [kernelTermFunctional_smul, kernelTermFunctional_externalWedge hac hτ hγ, hps, smul_smul,
      ← Complex.ofReal_mul, mul_assoc, hσ, mul_one]
  · rw [pairIntegral_smul, pairIntegral_castForm, pairIntegral_externalWedge hτ hγ hθ hφ]
    rcases h0 with h0 | h0 <;> simp [h0]

/-- The linear boundary functional `A` is a primitive of `B` whose products with the functionals
`K γ` of closed forms are kernels with periods vanishing on the fields orthogonal to `γ`. -/
def IsPrimitiveTerm (m : ℤ)
    (A B : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ) : Prop :=
  A ∈ formalFunctionals _ ℂ ∧ (∀ l, l.length ≠ 1 → A l = 0) ∧ HasDegree m A ∧
    (∀ (k : ℤ) (v : V k), insertion (leftPoint (boundaryFields P) v) A = 0) ∧ HasKernels A ∧
    derivation (boundaryDerivative P) A = B

/-- **Primitives of functionals of the `𝔹`-fields.** -/
theorem exists_linearB_primitive {p : ℕ} {m : ℤ} (hm : (p : ℤ) = m + 2)
    {δ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin p]→L[ℝ] ℝ}
    (hδ : δ ∈ supportedCocycles (a := n) P.bPart p)
    (h0 : ∀ r, p + r = n → ∀ θ ∈ supportedCocycles (a := n) P.bPart r,
      boundaryWedgeIntegral δ θ = 0) :
    ∃ A, IsPrimitiveTerm (P := P) (V := V) m A (linearB V δ) ∧
      ∀ {q : ℕ} {γ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ},
        γ ∈ supportedCocycles (a := n) P.aPart q → m + 1 + q = n → ∀ t : ℝ,
        ∃ k : (z : P.N × P.N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z [⋀^Fin n]→L[ℝ] ℝ,
          Manifold.IsSmoothForm ((𝓡 n).prod (𝓡 n)) k ∧
          (∀ z ∉ P.bPart ×ˢ P.aPart, k z = 0) ∧
          (t : ℂ) • mul A (linearA V γ) = kernelTermFunctional V k ∧
          ∀ (r r' : ℕ) (θ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin r]→L[ℝ] ℝ)
            (φ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin r']→L[ℝ] ℝ),
            Manifold.IsSmoothForm (𝓡 n) θ → Manifold.IsSmoothForm (𝓡 n) φ →
            boundaryWedgeIntegral γ φ = 0 → pairIntegral k θ φ = 0 := by
  rcases exists_extDeriv_eq_of_periods P.isClopen_aPart.compl hδ h0 with
    rfl | ⟨a, ha, τ, hτ, hτ0, hτd⟩
  · refine ⟨0, ⟨Submodule.zero_mem _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      hasKernels_zero, ?_⟩, fun {q γ} _ _ t => ?_⟩
    · rw [linearB_zero]
      simpa using derivation_smul (boundaryDerivative P) (0 : ℂ) (0 : List
        ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ)
    · refine ⟨0, Manifold.isSmoothForm_zero, fun _ _ => rfl, ?_, fun r r' θ φ hθ hφ _ => ?_⟩
      · rw [zero_mul', smul_zero, kernelTermFunctional_zero]
      · rw [← zero_smul ℝ (0 : (z : P.N × P.N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z
          [⋀^Fin n]→L[ℝ] ℝ), pairIntegral_smul, zero_mul]
  · subst ha
    obtain rfl : Manifold.extDeriv (𝓡 n) τ = δ := hτd
    refine ⟨((-1 : ℂ) ^ n) • linearB V τ, ⟨Submodule.smul_mem _ _ (linearB_mem hτ),
      fun l hl => by rw [Pi.smul_apply, linearB_of_length l hl, smul_zero], ?_,
      fun k v => funext fun l => ?_, (hasKernels_linearB hτ).smul _, ?_⟩,
      fun {q γ} hγ hq t => ?_⟩
    · rw [show m = (a : ℤ) - 1 by omega]
      exact hasDegree_linearB.smul _
    · show (-1 : ℂ) ^ n • linearB V τ (leftPoint _ v :: l) = 0
      rw [show linearB V τ (leftPoint _ v :: l) = 0 from congrFun (insertion_linearB k v) l,
        smul_zero]
    · rw [derivation_smul, derivation_linearB hτ, smul_smul, ← mul_pow]
      norm_num
    · obtain ⟨k, hk, hk0, hkT, hkP⟩ := exists_kernel_mul (V := V) (show a + q = n by omega) hτ hτ0
        (supportedCocycles_spec hγ).1 hγ.2 (t * (-1) ^ n)
      refine ⟨k, hk, hk0, ?_, fun r r' θ φ hθ hφ h => hkP r r' θ φ hθ hφ (Or.inr h)⟩
      rw [← hkT, smul_mul', smul_smul]
      push_cast
      rfl

/-- **Primitives of functionals of the `𝔸`-fields.** -/
theorem exists_linearA_primitive {q : ℕ} {m : ℤ} (hm : (q : ℤ) = n + m)
    {δ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ}
    (hδ : δ ∈ supportedCocycles (a := n) P.aPart q)
    (h0 : ∀ r, q + r = n → ∀ θ ∈ supportedCocycles (a := n) P.aPart r,
      boundaryWedgeIntegral δ θ = 0) :
    ∃ A, IsPrimitiveTerm (P := P) (V := V) m A (linearA V δ) ∧
      ∀ {p : ℕ} {γ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin p]→L[ℝ] ℝ},
        γ ∈ supportedCocycles (a := n) P.bPart p → (p : ℤ) + m = 1 → ∀ t : ℝ,
        ∃ k : (z : P.N × P.N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z [⋀^Fin n]→L[ℝ] ℝ,
          Manifold.IsSmoothForm ((𝓡 n).prod (𝓡 n)) k ∧
          (∀ z ∉ P.bPart ×ˢ P.aPart, k z = 0) ∧
          (t : ℂ) • mul A (linearB V γ) = kernelTermFunctional V k ∧
          ∀ (r r' : ℕ) (θ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin r]→L[ℝ] ℝ)
            (φ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin r']→L[ℝ] ℝ),
            Manifold.IsSmoothForm (𝓡 n) θ → Manifold.IsSmoothForm (𝓡 n) φ →
            boundaryWedgeIntegral θ γ = 0 → pairIntegral k θ φ = 0 := by
  rcases exists_extDeriv_eq_of_periods P.isClopen_aPart hδ h0 with
    rfl | ⟨a, ha, τ, hτ, hτ0, hτd⟩
  · refine ⟨0, ⟨Submodule.zero_mem _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      hasKernels_zero, ?_⟩, fun {p γ} _ _ t => ?_⟩
    · rw [linearA_zero]
      simpa using derivation_smul (boundaryDerivative P) (0 : ℂ) (0 : List
        ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ)
    · refine ⟨0, Manifold.isSmoothForm_zero, fun _ _ => rfl, ?_, fun r r' θ φ hθ hφ _ => ?_⟩
      · rw [zero_mul', smul_zero, kernelTermFunctional_zero]
      · rw [← zero_smul ℝ (0 : (z : P.N × P.N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z
          [⋀^Fin n]→L[ℝ] ℝ), pairIntegral_smul, zero_mul]
  · subst ha
    obtain rfl : Manifold.extDeriv (𝓡 n) τ = δ := hτd
    refine ⟨((-1 : ℂ) ^ (n + 1)) • linearA V τ, ⟨Submodule.smul_mem _ _ (linearA_mem hτ),
      fun l hl => by rw [Pi.smul_apply, linearA_of_length l hl, smul_zero], ?_,
      fun k v => funext fun l => ?_, (hasKernels_linearA hτ).smul _, ?_⟩,
      fun {p γ} hγ hp t => ?_⟩
    · rw [show m = (a : ℤ) + 1 - n by omega]
      exact hasDegree_linearA.smul _
    · show (-1 : ℂ) ^ (n + 1) • linearA V τ (leftPoint _ v :: l) = 0
      rw [show linearA V τ (leftPoint _ v :: l) = 0 from congrFun (insertion_linearA k v) l,
        smul_zero]
    · rw [derivation_smul, derivation_linearA hτ, smul_smul, ← mul_pow]
      norm_num
    · obtain ⟨k, hk, hk0, hkT, hkP⟩ := exists_kernel_mul (V := V) (show p + a = n by omega)
        (supportedCocycles_spec hγ).1 hγ.2 hτ hτ0
        (t * (-1) ^ (n + 1) * koszulSign ℝ m ((p : ℤ) - 1))
      refine ⟨k, hk, hk0, ?_, fun r r' θ φ hθ hφ h => hkP r r' θ φ hθ hφ (Or.inl h)⟩
      have hA : ∀ s, twist s (linearA V τ) = koszulSign ℂ s m • linearA V τ := fun s => by
        rw [show m = (a : ℤ) + 1 - n by omega]
        exact twist_of_hasDegree hasDegree_linearA s
      rw [← hkT, smul_mul', mul_comm_of_twist hA, twist_of_hasDegree hasDegree_linearB, smul_mul',
        smul_smul, smul_smul]
      simp [koszulSign]

end BVBFV
