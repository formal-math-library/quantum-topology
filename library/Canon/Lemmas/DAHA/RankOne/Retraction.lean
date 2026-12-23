/-
The nonsymmetric module retracts onto the module it is induced from.
-/
import Canon.DAHA.RankOne.InducedModule
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# The map into the localised nonsymmetric module is injective

The symmetrisation of the coefficients gives a retraction of the nonsymmetric module onto the
module over the symmetric part that it comes from. If moreover no nonzero polynomial in
`X + X⁻¹` kills an element of that module, its map into the localisation at the polynomials in
`X` is injective, as a product `f(X) f(X⁻¹)` is a polynomial in `X + X⁻¹`.

## Main results

* `DAHA.RankOne.exists_retraction_inducedModule`
* `DAHA.RankOne.exists_aeval_eq_of_invert_eq`
* `DAHA.RankOne.localizationMap_toInducedModule_injective`
-/

open Skein LaurentPolynomial
open scoped TensorProduct

noncomputable section

namespace DAHA.RankOne

variable {R : Type*} [CommRing R] [Invertible (2 : R)] {q : Rˣ} {M : Type*} [AddCommGroup M]
  [Module R M] (ρ : QuantumTorus.symmetricSubalgebra q detForm →ₐ[R] Module.End R M)

omit [Invertible (2 : R)] in
/-- The sum of the two coefficients, as a linear map of the crossed product to the quantum torus. -/
theorem exists_coefficientSum :
    ∃ cs : CrossedProduct R q →ₗ[R] QuantumTorus R q detForm, (∀ u, cs (ofTorus q u) = u) ∧
      (∀ b (w : QuantumTorus.symmetricSubalgebra q detForm),
        cs (b * ofTorus q w) = cs b * w) ∧ ∀ b, cs (b * s q) = cs b := by
  let cs : CrossedProduct R q →ₗ[R] QuantumTorus R q detForm :=
    { toFun := fun b => b.coeff 1 + b.coeff (Multiplicative.ofAdd 1)
      map_add' := fun a b => by simp [add_add_add_comm]
      map_smul' := fun r b => by simp [smul_add] }
  have hcs : ∀ g u, cs (SkewMonoidAlgebra.single g u) = u := fun g u => by
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) g.toAdd with h | h
    · obtain rfl : g = 1 := h
      simp [cs, SkewMonoidAlgebra.coeff_single]
    · obtain rfl : g = Multiplicative.ofAdd 1 := h
      simp [cs, SkewMonoidAlgebra.coeff_single]
  refine ⟨cs, hcs 1, fun b w => ?_, fun b => ?_⟩
  · refine LinearMap.congr_fun (SkewMonoidAlgebra.lhom_ext (R := R) (φ := cs.comp
      (LinearMap.mulRight R (ofTorus q (w : QuantumTorus R q detForm))))
      (ψ := (LinearMap.mulRight R (w : QuantumTorus R q detForm)).comp cs) fun g u => ?_) b
    have hg : g • (w : QuantumTorus R q detForm) = w := by
      rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) g.toAdd with h | h
      · obtain rfl : g = 1 := h
        exact one_smul _ _
      · obtain rfl : g = Multiplicative.ofAdd 1 := h
        exact QuantumTorus.mem_symmetricSubalgebra.1 w.2
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply]
    show cs (SkewMonoidAlgebra.single g u * SkewMonoidAlgebra.single 1 _) = _
    rw [SkewMonoidAlgebra.single_mul_single, mul_one, hg, hcs, hcs]
  · refine LinearMap.congr_fun (SkewMonoidAlgebra.lhom_ext (R := R)
      (φ := cs.comp (LinearMap.mulRight R (s q))) (ψ := cs) fun g u => ?_) b
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, s]
    rw [SkewMonoidAlgebra.single_mul_single, smul_one, mul_one, hcs, hcs]

/-- The nonsymmetric module retracts onto the module it comes from. -/
theorem exists_retraction_inducedModule :
    ∃ π : InducedModule ρ →ₗ[R] M, ∀ m, π (toInducedModule ρ m) = m := by
  obtain ⟨cs, hcs, hcsw, hcss⟩ := exists_coefficientSum (R := R) (q := q)
  have hcs1 : cs 1 = 1 := by rw [← map_one (ofTorus q), hcs]
  let sym : CrossedProduct R q →ₗ[R] QuantumTorus.symmetricSubalgebra q detForm :=
    (⅟2 : R) • (QuantumTorus.symmetrization q detForm).comp cs
  have hsymw : ∀ b (w : QuantumTorus.symmetricSubalgebra q detForm),
      sym (b * ofTorus q (w : QuantumTorus R q detForm)) = sym b * w := by
    intro b w
    simp only [sym, LinearMap.smul_apply, LinearMap.comp_apply, smul_mul_assoc]
    congr 1
    refine Subtype.ext ?_
    rw [Subalgebra.coe_mul, QuantumTorus.coe_symmetrization, QuantumTorus.coe_symmetrization,
      hcsw, map_mul, QuantumTorus.mem_symmetricSubalgebra.1 w.2, add_mul]
  have hsyms : ∀ b, sym (b * s q) = sym b := fun b => by simp [sym, hcss]
  let π₀ : CrossedProduct R q ⊗[R] M →ₗ[R] M := TensorProduct.lift (ρ.toLinearMap.comp sym)
  have hπ₀ : ∀ b m, π₀ (b ⊗ₜ[R] m) = ρ (sym b) m := fun b m => rfl
  have hker : ∀ x ∈ inducedRelations ρ, ∀ c : CrossedProduct R q, π₀ (c • x) = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      intro c
      rcases hx with ⟨b, w, m, rfl⟩ | ⟨b, m, rfl⟩
      · rw [smul_sub, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul,
          smul_eq_mul, map_sub, hπ₀, hπ₀, ← mul_assoc, hsymw, map_mul, Module.End.mul_apply,
          sub_self]
      · rw [smul_sub, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul,
          smul_eq_mul, map_sub, hπ₀, hπ₀, ← mul_assoc, hsyms, sub_self]
    | zero => intro c; simp
    | add x y _ _ hx hy => intro c; rw [smul_add, map_add, hx, hy, add_zero]
    | smul a x _ hx => intro c; rw [smul_smul, hx]
  refine ⟨(((inducedRelations ρ).restrictScalars R).liftQ π₀ fun x hx => ?_).comp
    (Submodule.Quotient.restrictScalarsEquiv R (inducedRelations ρ)).symm.toLinearMap, fun m => ?_⟩
  · rw [LinearMap.mem_ker]
    simpa using hker x hx 1
  · show π₀ ((1 : CrossedProduct R q) ⊗ₜ[R] m) = m
    have h1 : sym 1 = 1 := Subtype.ext <| by
      simp only [sym, LinearMap.smul_apply, LinearMap.comp_apply, hcs1, SetLike.val_smul,
        QuantumTorus.coe_symmetrization, map_one, Subalgebra.coe_one]
      rw [← two_smul R, smul_smul, invOf_mul_self, one_smul]
    rw [hπ₀, h1, map_one, Module.End.one_apply]

/-- A Laurent polynomial fixed by `T ↦ T⁻¹` is a polynomial in `T + T⁻¹`. -/
theorem exists_aeval_eq_of_invert_eq {f : R[T;T⁻¹]} (hf : invert f = f) :
    ∃ g : Polynomial R, Polynomial.aeval (T 1 + T (-1) : R[T;T⁻¹]) g = f := by
  set A := (Polynomial.aeval (R := R) (T 1 + T (-1) : R[T;T⁻¹])).range
  have hnat : ∀ n : ℕ, (T (n : ℤ) + T (-(n : ℤ)) : R[T;T⁻¹]) ∈ A := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => simpa [T_zero] using add_mem (one_mem A) (one_mem A)
    | one => exact ⟨Polynomial.X, by simp⟩
    | more n h₁ h₂ =>
      have e : (T ((n + 2 : ℕ) : ℤ) + T (-((n + 2 : ℕ) : ℤ)) : R[T;T⁻¹]) =
          (T 1 + T (-1)) * (T ((n + 1 : ℕ) : ℤ) + T (-((n + 1 : ℕ) : ℤ))) -
            (T (n : ℤ) + T (-(n : ℤ))) := by
        simp only [add_mul, mul_add, ← T_add]
        push_cast
        ring_nf
      rw [e]
      exact sub_mem (mul_mem ⟨Polynomial.X, by simp⟩ h₂) h₁
  have hall : ∀ g : R[T;T⁻¹], g + invert g ∈ A := by
    intro g
    induction g using LaurentPolynomial.induction_on' with
    | add g h hg hh =>
      rw [map_add, add_add_add_comm]
      exact add_mem hg hh
    | C_mul_T n a =>
      rw [← LaurentPolynomial.smul_eq_C_mul, map_smul, invert_T, ← smul_add]
      refine Subalgebra.smul_mem _ ?_ a
      rcases Int.natAbs_eq n with e | e
      · rw [e]
        exact hnat _
      · rw [e, neg_neg, add_comm]
        exact hnat _
  have := Subalgebra.smul_mem A (hall f) (⅟2 : R)
  rw [hf, ← two_smul R, smul_smul, invOf_mul_self, one_smul] at this
  exact this

variable [IsDomain R]

/-- If no nonzero polynomial in `X + X⁻¹` kills an element, the module embeds in the localised
nonsymmetric module. -/
theorem localizationMap_toInducedModule_injective
    (htor : ∀ g : Polynomial R, g ≠ 0 → ∀ m,
      Polynomial.aeval (ρ (QuantumTorus.threaded q detForm (1, 0))) g m = 0 → m = 0) :
    Function.Injective ((localizationMap q (InducedModule ρ) ∘ₗ toInducedModule ρ)) := by
  refine (injective_iff_map_eq_zero _).2 fun m hm => ?_
  obtain ⟨π, hπ⟩ := exists_retraction_inducedModule ρ
  have hm' : toInducedModule ρ m /ₒ (1 : polynomialsInX q) =
      (0 : InducedModule ρ) /ₒ (1 : polynomialsInX q) := hm.trans OreLocalization.zero_def
  obtain ⟨u, v, e₁, e₂⟩ := OreLocalization.oreDiv_eq_iff.1 hm'
  simp only [Submonoid.coe_one, mul_one] at e₂
  rw [← e₂, Submonoid.smul_def, smul_zero] at e₁
  obtain ⟨f, hf, hfu⟩ := (mem_polynomialsInX_iff q).1 u.2
  have hf' : invert f ≠ 0 := fun e => hf (invert.injective (e.trans (map_zero _).symm))
  obtain ⟨g, hg⟩ := exists_aeval_eq_of_invert_eq (f := invert f * f) (by
    have h : invert (invert f) = f := by
      have h := invert.apply_symm_apply f
      rwa [invert_symm] at h
    rw [map_mul, h, mul_comm])
  have hg0 : g ≠ 0 := fun e => mul_ne_zero hf' hf (by rw [← hg, e, map_zero])
  refine htor g hg0 m ?_
  have hx : evalX q (T 1 + T (-1) : R[T;T⁻¹]) =
      ofTorus q (QuantumTorus.threaded q detForm (1, 0) : QuantumTorus R q detForm) := by
    rw [map_add, evalX_T, evalX_T, ← map_add, QuantumTorus.coe_threaded]
    simp
  have hw : evalX q (invert f * f) = ofTorus q
      (Polynomial.aeval (QuantumTorus.threaded q detForm (1, 0)) g :
        QuantumTorus R q detForm) := by
    rw [← hg, ← Polynomial.aeval_algHom_apply, hx, Polynomial.aeval_subalgebra_coe,
      ← Polynomial.aeval_algHom_apply]
  have h0 : evalX q (invert f * f) • toInducedModule ρ m = 0 := by
    rw [map_mul, mul_smul, hfu, ← e₁, smul_zero]
  have hrel : evalX q (invert f * f) • toInducedModule ρ m = toInducedModule ρ
      (ρ (Polynomial.aeval (QuantumTorus.threaded q detForm (1, 0)) g) m) := by
    rw [hw]
    refine (Submodule.Quotient.eq _).2 ?_
    refine Submodule.subset_span (.inl
      ⟨1, Polynomial.aeval (QuantumTorus.threaded q detForm (1, 0)) g, m, ?_⟩)
    simp only [TensorProduct.mk_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one, one_mul]
  rw [h0, ← Polynomial.aeval_algHom_apply] at hrel
  rw [← hπ (Polynomial.aeval (ρ (QuantumTorus.threaded q detForm (1, 0))) g m), ← hrel, map_zero]

end DAHA.RankOne

end
