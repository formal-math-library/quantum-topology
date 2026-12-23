/-
Descent of flatness of a finite module over a finitely generated algebra.
-/
import Canon.Lemmas.ClassicalLanglands.Coherent.Flatness.Descent
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Descent of flatness to a finitely generated subalgebra

Let `A₀` be a Noetherian ring, `R` a finitely generated `A₀`-algebra, `M` a finite `R`-module and
`A` an `A₀`-algebra with `A ⊗ M` flat over `A`. Then `B ⊗ M` is flat over `B` for every large
enough finitely generated subalgebra `B` of `A` (EGA IV, 11.2.6).

## Main results

* `ClassicalLanglands.Flatness.baseChangeQuotientEquiv`: the base change of a presented module.
* `ClassicalLanglands.Flatness.exists_fg_forall_flat_baseChange`: descent of flatness.
-/

namespace ClassicalLanglands.Flatness

open MvPolynomial Submodule TensorProduct

universe u v w

variable {A₀ : Type u} [CommRing A₀] {n m : ℕ} {M : Type w} [AddCommGroup M] [Module A₀ M]

/-- The base change of a module presented by `π` is the quotient by the extended kernel. -/
noncomputable def baseChangeQuotientEquiv (B : Type v) [CommRing B] [Algebra A₀ B]
    (π : (Fin m → MvPolynomial (Fin n) A₀) →ₗ[A₀] M) (hπ : Function.Surjective π)
    (K : Submodule (MvPolynomial (Fin n) A₀) (Fin m → MvPolynomial (Fin n) A₀))
    (hK : ∀ f, f ∈ K ↔ π f = 0) :
    ((Fin m → MvPolynomial (Fin n) B) ⧸ (extendSub B K).restrictScalars B) ≃ₗ[B] B ⊗[A₀] M :=
  let e : (B ⊗[A₀] (Fin m → MvPolynomial (Fin n) A₀)) ≃ₗ[B] (Fin m → MvPolynomial (Fin n) B) :=
    ((vecBasis A₀).baseChange B).equiv (vecBasis B) (Equiv.refl _)
  have he : ∀ (b : B) (f : Fin m → MvPolynomial (Fin n) A₀),
      e (b ⊗ₜ f) = b • extendVec B f := by
    intro b f
    have h1 : (e.toLinearMap.restrictScalars A₀).comp
        ((TensorProduct.mk A₀ B _) 1) = extendVec B := (vecBasis A₀).ext fun c => by
      show e ((1 : B) ⊗ₜ vecBasis A₀ c) = _
      rw [← Module.Basis.baseChange_apply, extendVec_vecBasis]
      exact Module.Basis.equiv_apply _ _ _ _
    rw [show b ⊗ₜ[A₀] f = b • ((1 : B) ⊗ₜ[A₀] f) by rw [smul_tmul', smul_eq_mul, mul_one],
      map_smul]
    exact congrArg _ (LinearMap.congr_fun h1 f)
  have hker : (LinearMap.ker (π.baseChange B)).map (e : _ →ₗ[B] _) =
      (extendSub B K).restrictScalars B := by
    rw [extendSub_restrictScalars]
    refine le_antisymm ?_ (span_le.2 ?_)
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨w, rfl⟩ := (lTensor_exact B (LinearMap.exact_subtype_ker_map π) hπ z).1 hz
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul b f =>
        simp only [LinearMap.lTensor_tmul, LinearEquiv.coe_coe, Submodule.coe_subtype, he]
        exact smul_mem _ _ (subset_span ⟨f, (hK _).2 f.2, rfl⟩)
      | add x y hx hy =>
        rw [map_add, map_add]
        refine add_mem (hx ?_) (hy ?_) <;>
          exact LinearMap.mem_ker.2 ((lTensor_exact B (LinearMap.exact_subtype_ker_map π) hπ _).2
            ⟨_, rfl⟩)
    · rintro _ ⟨f, hf, rfl⟩
      refine ⟨(1 : B) ⊗ₜ f, ?_, by simp [he]⟩
      show π.baseChange B ((1 : B) ⊗ₜ f) = 0
      simp [(hK f).1 hf]
  (Submodule.Quotient.equiv _ _ e hker).symm ≪≫ₗ
    LinearMap.quotKerEquivOfSurjective (π.baseChange B) (LinearMap.lTensor_surjective B hπ)

/-- **Descent of flatness.** If the base change to `A` of a finite module over a finitely
generated algebra over a Noetherian ring `A₀` is flat, then so is its base change to every large
enough finitely generated subalgebra of `A`. -/
theorem exists_fg_forall_flat_baseChange [IsNoetherianRing A₀] (R : Type*) [CommRing R]
    [Algebra A₀ R] [Algebra.FiniteType A₀ R] [Module R M] [IsScalarTower A₀ R M]
    [Module.Finite R M] (A : Type v) [CommRing A] [Algebra A₀ A]
    (hflat : Module.Flat A (A ⊗[A₀] M)) :
    ∃ B₀ : Subalgebra A₀ A, B₀.FG ∧ ∀ B : Subalgebra A₀ A, B.FG → B₀ ≤ B →
      Module.Flat B (B ⊗[A₀] M) := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1
    (inferInstance : Algebra.FiniteType A₀ R)
  let _ : Module (MvPolynomial (Fin n) A₀) M := Module.compHom M f.toRingHom
  have : IsScalarTower A₀ (MvPolynomial (Fin n) A₀) M :=
    IsScalarTower.of_algebraMap_smul fun a x => by
      show f (algebraMap A₀ _ a) • x = a • x
      rw [f.commutes, algebraMap_smul]
  obtain ⟨m, v, hv⟩ := Module.Finite.exists_fin (R := R) (M := M)
  have hv' : span (MvPolynomial (Fin n) A₀) (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ span R (Set.range v) := hv ▸ mem_top
    refine span_induction (fun y hy => subset_span hy) (zero_mem _)
      (fun a b _ _ ha hb => add_mem ha hb) (fun r y _ hy => ?_) hx
    obtain ⟨p, rfl⟩ := hf r
    exact smul_mem _ p hy
  set π := Fintype.linearCombination (MvPolynomial (Fin n) A₀) v
  have hπ : Function.Surjective π := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hv']
  obtain ⟨B₀, h₀, k₀⟩ := exists_fg_forall_flat_quotient (LinearMap.ker π)
    (Module.Flat.of_linearEquiv (baseChangeQuotientEquiv A (π.restrictScalars A₀) hπ
      (LinearMap.ker π) fun f => LinearMap.mem_ker))
  refine ⟨B₀, h₀, fun B hB hle => ?_⟩
  have := k₀ B hB hle
  exact Module.Flat.of_linearEquiv (baseChangeQuotientEquiv B (π.restrictScalars A₀) hπ
    (LinearMap.ker π) fun f => LinearMap.mem_ker).symm

end ClassicalLanglands.Flatness
