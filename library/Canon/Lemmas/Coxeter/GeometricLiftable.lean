import Canon.RepresentationTheory.Coxeter.Realization
import Mathlib.LinearAlgebra.Reflection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# The geometric reflections satisfy the Coxeter relations

For every Coxeter matrix `M` the endomorphisms `CoxeterMatrix.geometricReflection M s` of the free
real module on the index set satisfy the relations `(σ_s σ_t)^(M s t) = 1`, so that they define
the geometric representation of the Coxeter group.
-/

namespace CoxeterSimple

open Real Polynomial Polynomial.Chebyshev

section Geometric

variable {B : Type*} (M : CoxeterMatrix B)

/-- The coefficient `-cos (π / m)` of the geometric bilinear form, with `m = M i j`; an infinite
bond (`M i j = 0`) gives `-cos 0 = -1`. -/
noncomputable def coeff (i j : B) : ℝ := -cos (π / M i j)

/-- The coefficient on the diagonal is `1`. -/
theorem coeff_self (i : B) : coeff M i i = 1 := by
  simp [coeff]

/-- The coefficients are symmetric in the two indices. -/
theorem coeff_symm (i j : B) : coeff M i j = coeff M j i := by
  simp only [coeff, M.symmetric i j]

/-- The linear form `v ↦ 2 Σ_j v_j · coeff i j` on `B →₀ ℝ`. -/
noncomputable def form (i : B) : Module.Dual ℝ (B →₀ ℝ) :=
  Finsupp.linearCombination ℝ fun j ↦ 2 * coeff M i j

/-- The form of `i` at the basis vector `e_j`. -/
theorem form_single (i j : B) : form M i (Finsupp.single j 1) = 2 * coeff M i j := by
  simp [form]

/-- The form of `i` takes the value `2` at `e_i`. -/
theorem form_single_self (i : B) : form M i (Finsupp.single i 1) = 2 := by
  rw [form_single, coeff_self, mul_one]

/-- The reflection `σ_i v = v - form i v • e_i` of the geometric representation. -/
noncomputable def refl (i : B) : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ) :=
  Module.reflection (form_single_self M i)

/-- Each reflection `σ_i` is an involution. -/
theorem refl_mul_self (i : B) : refl M i * refl M i = 1 := by
  ext v : 1
  exact Module.involutive_reflection (form_single_self M i) v

/-- The Chebyshev polynomial `S n` at `2 cos φ`, times `sin φ`, is `sin ((n + 1) φ)`. -/
theorem S_eval_two_cos_mul_sin (n : ℤ) (φ : ℝ) :
    (S ℝ n).eval (2 * cos φ) * sin φ = sin ((n + 1) * φ) := by
  rw [← U_real_cos φ n, ← S_comp_two_mul_X, eval_comp]
  simp

/-- For `i ≠ j` the product `σ_i σ_j` has order dividing `M i j`. -/
theorem refl_mul_refl_pow (i j : B) (hij : i ≠ j) : (refl M i * refl M j) ^ M i j = 1 := by
  have hm1 : M i j ≠ 1 := M.off_diagonal i j hij
  have hfy : form M i (Finsupp.single j 1) = -2 * cos (π / M i j) := by
    rw [form_single, coeff]; ring
  have hgx : form M j (Finsupp.single i 1) = -2 * cos (π / M i j) := by
    rw [form_single, coeff, M.symmetric j i]; ring
  obtain h0 | h2 | h3 : M i j = 0 ∨ M i j = 2 ∨ 3 ≤ M i j := by omega
  · rw [h0, pow_zero]
  · have hc : cos (π / M i j) = 0 := by rw [h2]; simp
    ext z : 1
    rw [refl, refl, Module.reflection_mul_reflection_pow_apply, hfy, hgx, hc, h2]
    norm_num [S_zero, S_one, S_neg_one]
    module
  · set φ : ℝ := 2 * (π / M i j) with hφ
    have hmR : (3 : ℝ) ≤ M i j := by exact_mod_cast h3
    have hmpos : (0 : ℝ) < M i j := by linarith
    have hsin : sin φ ≠ 0 := by
      refine (sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
      rw [hφ, ← mul_div_assoc, div_lt_iff₀ hmpos]
      nlinarith [pi_pos]
    have ht : 2 * cos φ = form M i (Finsupp.single j 1) * form M j (Finsupp.single i 1) - 2 := by
      rw [hfy, hgx, hφ, cos_two_mul]; ring
    have key : ∀ n : ℤ, (S ℝ n).eval (2 * cos φ) * sin φ = sin ((n + 1) * φ) :=
      fun n ↦ S_eval_two_cos_mul_sin n φ
    ext z : 1
    rw [refl, refl, Module.reflection_mul_reflection_pow_apply _ _ _ z _ ht]
    obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' (M i j)
    · have hkZ : (M i j : ℤ) = 2 * k := by exact_mod_cast hk
      have e1 : ((M i j : ℤ) - 2) / 2 = k - 1 := by omega
      have e2 : ((M i j : ℤ) - 1) / 2 = k - 1 := by omega
      have hS : (S ℝ ((k : ℤ) - 1)).eval (2 * cos φ) = 0 := by
        have h := key ((k : ℤ) - 1)
        have hkR : (M i j : ℝ) = 2 * k := by exact_mod_cast hk
        have hk0 : (k : ℝ) ≠ 0 := by intro h; rw [h] at hkR; linarith
        have : ((((k : ℤ) - 1 : ℤ) : ℝ) + 1) * φ = π := by
          rw [hφ, hkR]; push_cast; field_simp; ring
        rw [this, sin_pi] at h
        exact (mul_eq_zero.mp h).resolve_right hsin
      rw [e1, e2, hS]
      simp
    · have hkZ : (M i j : ℤ) = 2 * k + 1 := by exact_mod_cast hk
      have e1 : ((M i j : ℤ) - 2) / 2 = k - 1 := by omega
      have e2 : ((M i j : ℤ) - 1) / 2 = k := by omega
      have e3 : ((M i j : ℤ) - 3) / 2 = k - 1 := by omega
      have e4 : (M i j : ℤ) / 2 = k := by omega
      have hS : (S ℝ (k : ℤ)).eval (2 * cos φ) + (S ℝ ((k : ℤ) - 1)).eval (2 * cos φ) = 0 := by
        have h := congrArg₂ (· + ·) (key k) (key ((k : ℤ) - 1))
        have hkR : (M i j : ℝ) = 2 * k + 1 := by exact_mod_cast hk
        have : (((k : ℤ) : ℝ) + 1) * φ = 2 * π - (((k : ℤ) - 1 : ℤ) + 1) * φ := by
          rw [hφ, hkR]; push_cast; field_simp; ring
        simp only [this, sin_two_pi_sub, neg_add_cancel, ← add_mul] at h
        exact (mul_eq_zero.mp h).resolve_right hsin
      rw [e1, e2, e3, e4, hS]
      simp

/-- The reflections `σ_i` satisfy the Coxeter relations of `M`. -/
theorem isLiftable_refl : M.IsLiftable (refl M) := by
  intro i j
  by_cases hij : i = j
  · subst hij
    rw [M.diagonal, pow_one, refl_mul_self]
  · exact refl_mul_refl_pow M i j hij

/-- The geometric representation of a Coxeter system `W` on `B →₀ ℝ`. -/
noncomputable def geomRep {W : Type*} [Group W] (cs : CoxeterSystem M W) :
    W →* ((B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ)) :=
  cs.lift ⟨refl M, isLiftable_refl M⟩

/-- The geometric representation sends the simple reflection `s_i` to `σ_i`. -/
theorem geomRep_simple {W : Type*} [Group W] (cs : CoxeterSystem M W) (i : B) :
    geomRep M cs (cs.simple i) = refl M i :=
  cs.lift_apply_simple (isLiftable_refl M) i

/-- Distinct indices give distinct reflections: `σ_i e_i = -e_i` has coefficient `-1` at `i`,
while `σ_j e_i = e_i - c • e_j` has coefficient `1` there. -/
theorem refl_injective : Function.Injective (refl M) := by
  intro i j h
  by_contra hij
  have h1 := congrArg (fun e ↦ e (Finsupp.single i 1) i) h
  simp only [refl, Module.reflection_apply, form_single, coeff_self, Finsupp.coe_sub,
    Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne hij, smul_eq_mul] at h1
  norm_num at h1

end Geometric

end CoxeterSimple

namespace CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B)

/-- The linear form of the geometric reflection `σ_s` is the one of `CoxeterSimple.form`. -/
theorem geometricRoot_eq_form (s : B) : M.geometricRoot s = CoxeterSimple.form M s := by
  refine Finsupp.lhom_ext' fun r => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, CoxeterSimple.form_single]
  simp only [geometricRoot, geometricCartanMatrix, Finsupp.linearCombination_single, one_smul,
    Matrix.of_apply, CoxeterSimple.coeff, M.symmetric r s]
  split_ifs with h
  · simp [h]
  · ring

/-- The geometric reflection `σ_s` is the underlying linear map of `CoxeterSimple.refl M s`. -/
theorem geometricReflection_eq_refl (s : B) :
    M.geometricReflection s = (CoxeterSimple.refl M s).toLinearMap := by
  refine LinearMap.ext fun v => ?_
  simp [geometricReflection, geometricRoot_eq_form, CoxeterSimple.refl, Module.reflection_apply,
    Module.preReflection_apply]

/-- The geometric reflections satisfy the Coxeter relations of `M`. -/
theorem isLiftable_geometricReflection : M.IsLiftable M.geometricReflection := by
  intro s t
  simp only [geometricReflection_eq_refl]
  rw [show ((CoxeterSimple.refl M s).toLinearMap * (CoxeterSimple.refl M t).toLinearMap) =
      LinearEquiv.automorphismGroup.toLinearMapMonoidHom
        (CoxeterSimple.refl M s * CoxeterSimple.refl M t) from rfl,
    ← map_pow, CoxeterSimple.isLiftable_refl M s t, map_one]

end CoxeterMatrix
