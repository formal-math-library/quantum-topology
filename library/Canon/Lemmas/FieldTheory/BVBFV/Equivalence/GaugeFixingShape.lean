/-
The effective action of a gauge fixing in the shape of the comparison theorem.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.KernelExact
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.BoundaryKernel
import Canon.Lemmas.FieldTheory.BVBFV.State.MasterEquation

/-!
# The shape of the effective action

For a gauge fixing `G` the action `(i/ħ) S_G` solves the master equation, its derivative along a
residual field `[a]` of `A` kind is the functional of a closed form on `∂₂M`, along `[b]` of `B` kind
that of a closed form on `∂₁M`, and on boundary fields it is the term of the restriction of the
propagator to `∂₂M × ∂₁M`.

## Main results

* `BVBFV.GaugeFixing.isSolution_complexAction`
* `BVBFV.GaugeFixing.exists_linearB_residualA`, `exists_linearA_residualB`
* `BVBFV.GaugeFixing.complexAction_eq_kernelTermFunctional`
-/

open scoped Manifold ContDiff
open Module Manifold Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

open Classical in
/-- A closed form restricts to a supported cocycle on an open and closed part of the boundary. -/
theorem piecewise_mem_supportedCocycles {s : Set P.N} (hs : IsClopen s) {r : ℕ}
    {η : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin r]→L[ℝ] ℝ} (hη : IsSmoothForm (𝓡 n) η)
    (hd : Manifold.extDeriv (𝓡 n) η = 0) :
    (fun x => if x ∈ s then η x else 0) ∈ supportedCocycles (a := n) s r :=
  ⟨piecewise_mem_cocyclesOn hs
    ⟨IsSmoothForm.mem_smoothFormsOn_unrestricted hη _, fun z _ => congrFun hd z⟩,
    fun _ hx => if_neg hx⟩

namespace GaugeFixing

variable (G : GaugeFixing P)
  {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ} {ħ : ℝ}

/-- **The effective action times `i/ħ` solves the master equation.** -/
theorem isSolution_complexAction (hb : IsResidualPairing P b) (hħ : ħ ≠ 0) :
    IsSolution b ħ ((Complex.I / (ħ : ℂ)) • complexAction G) where
  mem := Submodule.smul_mem _ _ (complexAction_mem G)
  length l hl := by simp [complexAction, effectiveAction_of_length G hl]
  degree l hl := by simp [hasDegree_complexAction G l hl]
  kernels := (hasKernels_complexAction G).smul _
  master := actionExponential_eq G ħ ▸ quantumOperator_actionExponential G hb hħ

/-- The sign of the restricted representative of a class of `H(M, ∂₁M)`. -/
theorem koszulSign_residual_bField {p q : ℕ} (hqp : q + p = n) :
    koszulSign ℝ (1 - (p : ℤ)) ((n : ℤ) - 1 - q) * ((-1) ^ n * (-1) ^ (q * (1 + p))) =
      (-1) ^ (1 + p + n * p) := by
  subst hqp
  rw [koszulSign_eq_pow (m := 1 + p) (by
    rw [show (1 - (p : ℤ)) * (((q + p : ℕ) : ℤ) - 1 - q) - (1 + p : ℕ) =
      -((p : ℤ) * (p + 1)) + 2 * ((p : ℤ) - 1) by push_cast; ring]
    exact (Int.even_mul_succ_self _).neg.add (even_two_mul _))]
  rcases Nat.even_or_odd p with hp | hp <;> rcases Nat.even_or_odd q with hq | hq <;>
    simp [pow_add, pow_mul, hp.neg_one_pow, hq.neg_one_pow]

/-- **The derivative along a class of `H(M, ∂₁M)`** is the functional of a closed form on `∂₂M`
with the periods of its representative. -/
theorem exists_linearB_residualA (ħ : ℝ) (p : ℕ) (a : P.cohomologyA p) :
    ∃ α ∈ supportedCocycles (a := n) P.bPart p,
      insertion (leftPoint (boundaryFields P) (residualA P p a))
          ((Complex.I / (ħ : ℂ)) • complexAction G) =
        (Complex.I / (ħ : ℂ)) • linearB (ResidualFields P) α ∧
      ∀ {r : ℕ} (θ : formsOn P P.bPart r), boundaryWedgeIntegral θ.1 α =
        (-1) ^ (1 + p + n * p) * boundaryWedgeIntegral θ.1
          (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repA p a).1.1) := by
  classical
  set ja := pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repA p a).1.1
  have hja : ∀ {r : ℕ} (θ : formsOn P P.bPart r),
      boundaryWedgeIntegral θ.1 ((-1 : ℝ) ^ (1 + p + n * p) • fun x => if x ∈ P.bPart then ja x else 0) =
        (-1) ^ (1 + p + n * p) * boundaryWedgeIntegral θ.1 ja := fun θ => by
    rw [boundaryWedgeIntegral, integral_wedgeForms_smul_right]
    refine congrArg _ (congrArg (Manifold.integral _ _) (funext fun x => ?_))
    by_cases hx : x ∈ P.bPart
    · exact wedgeForms_apply_congr rfl (if_pos hx)
    · exact (BoundaryKernel.wedgeForms_eq_zero_left (θ.2.2 x hx)).trans
        (BoundaryKernel.wedgeForms_eq_zero_left (θ.2.2 x hx)).symm
  refine ⟨_, Submodule.smul_mem _ _ (piecewise_mem_supportedCocycles P.isClopen_aPart.compl
    (isSmoothForm_pullback_repA G p a) (extDeriv_pullback_repA G p a)), ?_, hja⟩
  funext l
  simp only [insertion, Pi.smul_apply]
  congr 1
  rcases l with _ | ⟨⟨⟨g⟩ | r | q, v⟩, _ | ⟨z, l⟩⟩
  · rfl
  · exact (congrArg Complex.ofReal (effectiveAction_residual_residual G _ v)).trans (by simp [linearB])
  · simp [complexAction, effectiveAction, linearB]
  · exact (congrArg Complex.ofReal (effectiveAction_residual_inl_of_compB G _
      (fun k => compB_residualA P p k a) v)).trans (by simp [linearB])
  · simp [complexAction, effectiveAction, linearB]
  · refine congrArg Complex.ofReal (Eq.trans ?_ (hja v).symm)
    rw [effectiveAction_swap G, effectiveAction_inr_residualA G v a]
    by_cases hqp : q + p = n
    · rw [← koszulSign_residual_bField hqp]
      show koszulSign ℝ (1 - (p : ℤ)) ((n : ℤ) - 1 - q) * _ = _
      ring
    · simp [ja, boundaryWedgeIntegral_eq_zero_of_degree _ _ hqp]
  · simp [complexAction, effectiveAction, linearB]

/-- **The derivative along a class of `H(M, ∂₂M)`** is the functional of a closed form on `∂₁M`
with the periods of its representative. -/
theorem exists_linearA_residualB (ħ : ℝ) (k : ℕ) (c : P.cohomologyB k) :
    ∃ β ∈ supportedCocycles (a := n) P.aPart k,
      insertion (leftPoint (boundaryFields P) (residualB P k c))
          ((Complex.I / (ħ : ℂ)) • complexAction G) =
        (Complex.I / (ħ : ℂ)) • linearA (ResidualFields P) β ∧
      ∀ {r : ℕ} (φ : formsOn P P.aPart r), boundaryWedgeIntegral β φ.1 =
        (-1) ^ (n + 1 + k * n) * boundaryWedgeIntegral
          (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repB k c).1.1) φ.1 := by
  classical
  set jb := pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repB k c).1.1
  have hjb : ∀ {r : ℕ} (φ : formsOn P P.aPart r),
      boundaryWedgeIntegral ((-1 : ℝ) ^ (n + 1 + k * n) • fun x => if x ∈ P.aPart then jb x else 0) φ.1 =
        (-1) ^ (n + 1 + k * n) * boundaryWedgeIntegral jb φ.1 := fun φ => by
    rw [boundaryWedgeIntegral, integral_wedgeForms_smul_left]
    refine congrArg _ (congrArg (Manifold.integral _ _) (funext fun x => ?_))
    by_cases hx : x ∈ P.aPart
    · exact wedgeForms_apply_congr (if_pos hx) rfl
    · exact (BoundaryKernel.wedgeForms_eq_zero_right (φ.2.2 x hx)).trans
        (BoundaryKernel.wedgeForms_eq_zero_right (φ.2.2 x hx)).symm
  refine ⟨_, Submodule.smul_mem _ _ (piecewise_mem_supportedCocycles P.isClopen_aPart
    (isSmoothForm_pullback_repB G k c) (extDeriv_pullback_repB G k c)), ?_, hjb⟩
  funext l
  simp only [insertion, Pi.smul_apply]
  congr 1
  rcases l with _ | ⟨⟨⟨g⟩ | q | r, v⟩, _ | ⟨z, l⟩⟩
  · rfl
  · exact (congrArg Complex.ofReal (effectiveAction_residual_residual G _ v)).trans (by simp [linearA])
  · simp [complexAction, effectiveAction, linearA]
  · refine congrArg Complex.ofReal (Eq.trans ?_ (hjb v).symm)
    rw [effectiveAction_residualB_inl G c v]
    by_cases hkq : k + q = n
    · refine congrArg (· * _) ?_
      subst hkq
      rcases Nat.even_or_odd k with hk | hk <;> rcases Nat.even_or_odd q with hq | hq <;>
        simp [pow_add, pow_mul, hk.neg_one_pow, hq.neg_one_pow]
    · simp [jb, boundaryWedgeIntegral_eq_zero_of_degree _ _ hkq]
  · simp [complexAction, effectiveAction, linearA]
  · exact (congrArg Complex.ofReal (effectiveAction_residual_inr_of_compA G _
      (fun j => compA_residualB P k j c) v)).trans (by simp [linearA])
  · simp [complexAction, effectiveAction, linearA]

/-- **On boundary fields the effective action is the term of the propagator** restricted to
`∂₂M × ∂₁M`. -/
theorem complexAction_eq_kernelTermFunctional (j j' : (boundaryFields P).Index)
    (v : (boundaryFields P).space j) (w : (boundaryFields P).space j') :
    complexAction G [⟨Sum.inr j, v⟩, ⟨Sum.inr j', w⟩] =
      kernelTermFunctional (ResidualFields P) (boundaryPart G.propagator)
        [⟨Sum.inr j, v⟩, ⟨Sum.inr j', w⟩] := by
  have h : ∀ {p q : ℕ} (ψ : formsOn P P.bPart p) (φ : formsOn P P.aPart q),
      boundaryKernelIntegral G.propagator ψ.1 φ.1 =
        pairIntegral (boundaryPart G.propagator) ψ.1 φ.1 := fun ψ φ =>
    boundaryKernelIntegral_eq_boundaryPart _ (formsOn_bPart_apply ψ) φ.2.2
  have hs : ∀ p q : ℕ, (-1 : ℝ) ^ ((p + n) * (1 + q) + (n + n) * q) =
      (-1) ^ ((p + n) * (1 + q)) := fun p q => by
    rw [pow_add, pow_mul (-1 : ℝ) (n + n), (Even.neg_one_pow ⟨n, rfl⟩), one_pow, mul_one]
  rcases j with q | p <;> rcases j' with q' | p' <;>
    simp [complexAction, effectiveAction, orderedAction, kernelTermFunctional, orderedKernelTerm,
      hs]
  · exact .inl (h w v)
  · exact h v w

end GaugeFixing

end BVBFV
