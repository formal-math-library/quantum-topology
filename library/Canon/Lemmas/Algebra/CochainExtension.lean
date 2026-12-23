import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-!
# Cochains with values in any abelian group extend along a saturated injection

If a map `δ : ℤ^T → ℤ^E` of finite rank free groups keeps divisibility by every integer (so it is
injective with torsion-free cokernel), every assignment of elements of an abelian group to `T` is
the composite of `δ` with an assignment to `E`.

* `exists_cochain_of_dvd`: the statement.
-/

/-- An integer map that reflects divisibility is split injective, so cochains extend along it. -/
theorem exists_cochain_of_dvd {T E : Type*} [Fintype T] [Fintype E] [DecidableEq T]
    (δ : (T → ℤ) →ₗ[ℤ] (E → ℤ))
    (hδ : ∀ (n : ℤ) (b : T → ℤ), (∀ e, n ∣ δ b e) → ∀ t, n ∣ b t) {A : Type*} [AddCommGroup A]
    (κ : T → A) : ∃ τ : E → A, ∀ t, κ t = ∑ e, δ (Pi.single t 1) e • τ e := by
  classical
  have hinj : Function.Injective δ := (injective_iff_map_eq_zero δ).2 fun b hb => funext fun t =>
    zero_dvd_iff.1 (hδ 0 b (fun e => by simp [hb]) t)
  let R := LinearMap.range δ
  have : Module.IsTorsionFree ℤ ((E → ℤ) ⧸ R) := ⟨fun n hn => by
    refine fun u v huv => ?_
    have hn0 : n ≠ 0 := hn.ne_zero
    obtain ⟨x, rfl⟩ := R.mkQ_surjective u
    obtain ⟨y, rfl⟩ := R.mkQ_surjective v
    have hmem : n • (x - y) ∈ R := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul, Submodule.Quotient.mk_sub,
        smul_sub]
      exact sub_eq_zero.2 huv
    obtain ⟨b, hb⟩ := hmem
    have hdiv := hδ n b fun e => by rw [hb]; exact Dvd.intro _ rfl
    choose b' hb' using hdiv
    have hb'' : b = n • b' := funext hb'
    rw [hb'', map_smul] at hb
    exact (Submodule.Quotient.eq R).2 ⟨b', smul_right_injective _ hn0 hb⟩⟩
  have : Module.Free ℤ ((E → ℤ) ⧸ R) := Module.free_of_finite_type_torsion_free'
  obtain ⟨s, hs⟩ := Module.projective_lifting_property R.mkQ LinearMap.id R.mkQ_surjective
  have hmem : ∀ x, x - s (R.mkQ x) ∈ R := fun x => by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
    exact sub_eq_zero.2 (LinearMap.congr_fun hs (R.mkQ x)).symm
  let ρ : (E → ℤ) →ₗ[ℤ] (T → ℤ) :=
    (LinearEquiv.ofInjective δ hinj).symm.toLinearMap ∘ₗ
      (LinearMap.id - s ∘ₗ R.mkQ).codRestrict R hmem
  have hρ : ∀ b, ρ (δ b) = b := fun b => by
    apply (LinearEquiv.ofInjective δ hinj).injective
    simp only [ρ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    refine Subtype.ext ?_
    have h0 : R.mkQ (δ b) = 0 := (Submodule.Quotient.mk_eq_zero R).2 ⟨b, rfl⟩
    simp [LinearEquiv.ofInjective_apply, h0]
  let K : (T → ℤ) →ₗ[ℤ] A := Fintype.linearCombination ℤ κ
  refine ⟨fun e => K (ρ (Pi.single e 1)), fun t => ?_⟩
  calc κ t = K (ρ (δ (Pi.single t 1))) := by simp [hρ, K, Fintype.linearCombination_apply,
        Pi.single_apply]
    _ = K (ρ (∑ e, δ (Pi.single t 1) e • Pi.single e 1)) := by
        congr 2
        ext e
        simp [Finset.sum_apply, Pi.single_apply]
    _ = _ := by simp only [map_sum, map_smul]
