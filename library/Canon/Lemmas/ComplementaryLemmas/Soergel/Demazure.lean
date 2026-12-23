import Canon.RepresentationTheory.Soergel.Demazure

/-!
# Rules for the Demazure operators of a realization

For a realization whose root `α_s` is surjective: `α_s ∂_s(f) = f - s(f)`, the twisted Leibniz rule,
`∂_s` is linear over the invariants of `s`, takes values in them, and lowers the degree by one.
-/

open Module Polynomial

namespace ComplementaryLemmas

/-- The polynomials on `𝔥`, as the symmetric algebra of the dual space. -/
abbrev SymPol (k h : Type*) [CommRing k] [AddCommGroup h] [Module k h] : Type _ :=
  SymmetricAlgebra k (Dual k h)

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h] [Module k h]
  [Module.Free k h] [Module.Finite k h] (P : M.Realization k h) {W : Type*} [Group W]
  (cs : CoxeterSystem M W)

/-- A simple reflection moves a linear form by a multiple of the root. -/
theorem polyAction_simple_linear (s : B) (ξ : Dual k h) :
    P.polyAction cs (cs.simple s) (SymmetricAlgebra.ι k _ ξ) =
      SymmetricAlgebra.ι k _ ξ - ξ (P.coroot s) • SymmetricAlgebra.ι k _ (P.root s) := by
  rw [CoxeterMatrix.Realization.polyAction, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply,
    CoxeterSystem.inv_simple, CoxeterMatrix.Realization.representation_simple, ← map_smul,
    ← map_sub]
  refine congrArg _ (LinearMap.ext fun v ↦ ?_)
  simp [preReflection_apply, mul_comm]

omit [Module.Free k h] [Module.Finite k h] in
/-- A scalar multiple of the variable, evaluated. -/
private theorem eval_smul_X (c : k) (r : SymPol k h) :
    eval r (c • (X : (SymPol k h)[X])) = c • r := by
  rw [← algebraMap_smul (SymPol k h) c (X : (SymPol k h)[X]), smul_eq_C_mul, eval_mul, eval_C,
    eval_X, Algebra.smul_def]

/-- The root times the Demazure operator is the difference of a polynomial and its reflection. -/
theorem root_mul_demazure (s : B) (f : SymPol k h) :
    SymmetricAlgebra.ι k _ (P.root s) * P.demazureOperator s f =
      f - P.polyAction cs (cs.simple s) f := by
  let Ψ : SymPol k h →ₐ[k] (SymPol k h)[X] := SymmetricAlgebra.lift (
    (IsScalarTower.toAlgHom k (SymPol k h) (SymPol k h)[X]).toLinearMap ∘ₗ
    SymmetricAlgebra.ι k (Dual k h) + (Dual.eval k h (P.coroot s)).smulRight X)
  have hΨ (r : SymPol k h) (ξ : Dual k h) : aeval r (Ψ (SymmetricAlgebra.ι k _ ξ)) =
      SymmetricAlgebra.ι k _ ξ + ξ (P.coroot s) • r := by
    simp [Ψ, SymmetricAlgebra.lift_ι_apply, eval_smul_X]
  have h1 : ((aeval (-SymmetricAlgebra.ι k _ (P.root s))).restrictScalars k).comp Ψ =
      P.polyAction cs (cs.simple s) :=
    SymmetricAlgebra.algHom_ext (LinearMap.ext fun ξ ↦ (hΨ _ ξ).trans (by
      simp [polyAction_simple_linear, sub_eq_add_neg]))
  have h0 : ((aeval (0 : SymPol k h)).restrictScalars k).comp Ψ = AlgHom.id k _ :=
    SymmetricAlgebra.algHom_ext (LinearMap.ext fun ξ ↦ (hΨ _ ξ).trans (by simp))
  have key := congrArg (aeval (-SymmetricAlgebra.ι k _ (P.root s))) (X_mul_divX_add (Ψ f))
  rw [map_add, map_mul, aeval_X, aeval_C, coeff_zero_eq_aeval_zero] at key
  have h0' : aeval (0 : SymPol k h) (Ψ f) = f := AlgHom.congr_fun h0 f
  have h1' : aeval (-SymmetricAlgebra.ι k _ (P.root s)) (Ψ f) =
    P.polyAction cs (cs.simple s) f := AlgHom.congr_fun h1 f
  rw [h0', h1', Algebra.algebraMap_self, RingHom.id_apply] at key
  change _ * aeval (-SymmetricAlgebra.ι k _ (P.root s)) (divX (Ψ f)) = _
  linear_combination -key

/-- A surjective root is a non-zero-divisor. -/
theorem root_mul_eq_zero {s : B} (hs : Function.Surjective (P.root s)) {g : SymPol k h}
    (hg : SymmetricAlgebra.ι k _ (P.root s) * g = 0) : g = 0 := by
  obtain ⟨v, hv⟩ := hs 1
  let τ : SymPol k h →ₐ[k] (SymPol k h)[X] := SymmetricAlgebra.lift (
    (IsScalarTower.toAlgHom k (SymPol k h) (SymPol k h)[X]).toLinearMap ∘ₗ
    SymmetricAlgebra.ι k (Dual k h) + (Dual.eval k h v).smulRight X)
  have h0 : ((aeval (0 : SymPol k h)).restrictScalars k).comp τ = AlgHom.id k _ :=
    SymmetricAlgebra.algHom_ext (LinearMap.ext fun ξ ↦ by
      simp [τ, SymmetricAlgebra.lift_ι_apply, eval_smul_X])
  have hα : τ (SymmetricAlgebra.ι k _ (P.root s)) = X + C (SymmetricAlgebra.ι k _ (P.root s)) := by
    simp [τ, SymmetricAlgebra.lift_ι_apply, hv, add_comm]
  have hτ : τ g = 0 := by
    have := congrArg τ hg
    rwa [map_mul, hα, map_zero, (monic_X_add_C _).mul_right_eq_zero_iff] at this
  have h0' : aeval (0 : SymPol k h) (τ g) = g := AlgHom.congr_fun h0 g
  rw [← h0', hτ, map_zero]

/-- The twisted Leibniz rule of the Demazure operator. -/
theorem demazure_mul {s : B} (hs : Function.Surjective (P.root s)) (f g : SymPol k h) :
    P.demazureOperator s (f * g) =
      P.demazureOperator s f * g + P.polyAction cs (cs.simple s) f * P.demazureOperator s g := by
  rw [← sub_eq_zero]
  refine root_mul_eq_zero P hs ?_
  have h1 := root_mul_demazure P cs s (f * g)
  have h2 := root_mul_demazure P cs s f
  have h3 := root_mul_demazure P cs s g
  rw [map_mul (P.polyAction cs (cs.simple s))] at h1
  linear_combination h1 - g * h2 - P.polyAction cs (cs.simple s) f * h3

include cs in
/-- The Demazure operator on linear forms is the pairing with the coroot. -/
theorem demazure_linear {s : B} (hs : Function.Surjective (P.root s)) (ξ : Dual k h) :
    P.demazureOperator s (SymmetricAlgebra.ι k _ ξ) =
      algebraMap k (SymPol k h) (ξ (P.coroot s)) := by
  rw [← sub_eq_zero]
  refine root_mul_eq_zero P hs ?_
  rw [mul_sub, root_mul_demazure P cs, polyAction_simple_linear, Algebra.smul_def]
  ring

/-- The Demazure operator kills the invariants. -/
theorem demazure_eq_zero {s : B} (hs : Function.Surjective (P.root s)) {f : SymPol k h}
    (hf : f ∈ P.invariantSubalgebra cs s) : P.demazureOperator s f = 0 := by
  refine root_mul_eq_zero P hs ?_
  have hf' : P.polyAction cs (cs.simple s) f = f := (AlgHom.mem_equalizer _ _ _).mp hf
  rw [root_mul_demazure P cs, hf', sub_self]

/-- The Demazure operator is linear over the invariants. -/
theorem demazure_mul_of_mem {s : B} (hs : Function.Surjective (P.root s)) {f : SymPol k h}
    (hf : f ∈ P.invariantSubalgebra cs s) (g : SymPol k h) :
    P.demazureOperator s (f * g) = f * P.demazureOperator s g := by
  have hf' : P.polyAction cs (cs.simple s) f = f := (AlgHom.mem_equalizer _ _ _).mp hf
  rw [demazure_mul P cs hs, demazure_eq_zero P cs hs hf, hf', zero_mul, zero_add]

/-- A simple reflection is an involution on polynomials. -/
theorem polyAction_simple_simple (s : B) (f : SymPol k h) :
    P.polyAction cs (cs.simple s) (P.polyAction cs (cs.simple s) f) = f := by
  have h : (P.polyAction cs (cs.simple s)).comp (P.polyAction cs (cs.simple s)) = AlgHom.id k _ :=
    SymmetricAlgebra.algHom_ext (LinearMap.ext fun ξ ↦ by
      simp [polyAction_simple_linear, P.root_coroot, two_smul])
  exact AlgHom.congr_fun h f

/-- The Demazure operator takes values in the invariants. -/
theorem demazure_mem {s : B} (hs : Function.Surjective (P.root s)) (f : SymPol k h) :
    P.demazureOperator s f ∈ P.invariantSubalgebra cs s := by
  refine (AlgHom.mem_equalizer _ _ _).mpr ?_
  rw [AlgHom.id_apply, ← sub_eq_zero]
  refine root_mul_eq_zero P hs ?_
  have h := congrArg (P.polyAction cs (cs.simple s)) (root_mul_demazure P cs s f)
  rw [map_mul, map_sub, polyAction_simple_simple, polyAction_simple_linear, P.root_coroot,
    two_smul] at h
  have h' := root_mul_demazure P cs s f
  linear_combination -h - h'

include cs in
/-- The Demazure operator lowers the degree by one. -/
theorem demazure_mem_pow {s : B} (hs : Function.Surjective (P.root s)) {n : ℕ} {f : SymPol k h}
    (hf : f ∈ LinearMap.range (SymmetricAlgebra.ι k (Dual k h)) ^ (n + 1)) :
    P.demazureOperator s f ∈ LinearMap.range (SymmetricAlgebra.ι k (Dual k h)) ^ n := by
  induction n generalizing f with
  | zero =>
    rw [zero_add, pow_one] at hf
    obtain ⟨ξ, rfl⟩ := hf
    rw [demazure_linear P cs hs, pow_zero]
    exact Submodule.algebraMap_mem _
  | succ n ih =>
    rw [pow_succ'] at hf
    induction hf using Submodule.mul_induction_on' with
    | add x _ y _ hx hy => rw [map_add]; exact add_mem hx hy
    | mem_mul_mem ξ hξ y hy =>
      obtain ⟨ξ, rfl⟩ := hξ
      rw [demazure_mul P cs hs, demazure_linear P cs hs, polyAction_simple_linear, ← map_smul,
        ← map_sub, ← Algebra.smul_def]
      refine add_mem (Submodule.smul_mem _ _ hy) ?_
      rw [pow_succ']
      exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) (ih hy)

end ComplementaryLemmas
