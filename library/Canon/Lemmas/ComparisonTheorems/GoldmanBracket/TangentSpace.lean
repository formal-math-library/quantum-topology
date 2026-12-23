/-
Derivations of the ring of characters come from cocycles.
-/
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.TraceDeformation
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.TraceKernel
import Canon.Lemmas.Skein.GoldmanCommutator

/-!
# Tangent vectors to the space of characters

At a representation in `SL₂(ℂ)` without a common eigenvector every derivation of the ring of
invariant functions is the derivative in the direction of a cocycle.

## Main results

* `ComparisonTheorems.GoldmanBracket.exists_cocycle_of_derivation`: the cocycle.
-/

open CharacterVariety Matrix

noncomputable section

namespace ComparisonTheorems.GoldmanBracket

/-- **Derivations of the ring of characters come from cocycles.**  At a representation `ρ` in
`SL₂(ℂ)` without a common eigenvector, the value of a derivation of the invariant ring on the trace
function of `γ` is `tr (u γ * ρ γ)`, for a cocycle `u` with values in the matrices of trace zero. -/
theorem exists_cocycle_of_derivation {π : Type*} [Group π] {ρ : π →* SpecialLinearGroup (Fin 2) ℂ}
    (hρ : ¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ γ, ∃ t : ℂ, (ρ γ).1 *ᵥ v = t • v)
    {E : invariantRing π →ₗ[ℂ] ℂ} (hE : ∀ a b, E (a * b) = a.1 ρ * E b + b.1 ρ * E a) :
    ∃ u : π → Matrix (Fin 2) (Fin 2) ℂ, (∀ a b, u (a * b) = u a + (ρ a).1 * u b * (ρ a)⁻¹.1) ∧
      (∀ a, (u a).trace = 0) ∧ ∀ γ, E (invariantTrace γ) = (u γ * (ρ γ).1).trace := by
  -- the values of representations on the group algebra and their traces
  let P (σ : π →* SpecialLinearGroup (Fin 2) ℂ) :
      MonoidAlgebra ℂ π →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    MonoidAlgebra.lift ℂ _ π (SpecialLinearGroup.coeMonoidHom.comp σ)
  have hP : ∀ σ γ, P σ (MonoidAlgebra.of ℂ π γ) = (σ γ).1 := fun σ γ => MonoidAlgebra.lift_of _ _
  let T : MonoidAlgebra ℂ π →ₗ[ℂ] invariantRing π :=
    (MonoidAlgebra.basis π ℂ).constr ℂ invariantTrace
  have hT : ∀ γ, T (MonoidAlgebra.of ℂ π γ) = invariantTrace γ := fun γ =>
    (MonoidAlgebra.basis π ℂ).constr_basis ℂ _ γ
  have hTP : ∀ x σ, (T x).1 σ = (P σ x).trace := fun x σ =>
    LinearMap.congr_fun (f := ((LinearMap.proj σ).comp (invariantRing π).val.toLinearMap).comp T)
      (g := (traceLinearMap (Fin 2) ℂ ℂ).comp (P σ).toLinearMap)
      ((MonoidAlgebra.basis π ℂ).ext fun γ => by
        show (T (MonoidAlgebra.of ℂ π γ)).1 σ = (P σ (MonoidAlgebra.of ℂ π γ)).trace
        rw [hT, hP]
        rfl) x
  have hsurj : Function.Surjective (P ρ) := by
    rw [← AlgHom.coe_toLinearMap, ← LinearMap.range_eq_top, ← top_le_iff, ← span_range_eq_top hρ,
      Submodule.span_le]
    rintro _ ⟨γ, rfl⟩
    exact ⟨MonoidAlgebra.of ℂ π γ, hP ρ γ⟩
  have hTcomm : ∀ x y, T (x * y) = T (y * x) := fun x y => Subtype.ext (funext fun σ => by
    rw [hTP, hTP, map_mul, map_mul, trace_mul_comm])
  have hE1 : E 1 = 0 := by simpa using hE 1 1
  have hT1 : T 1 = (2 : ℂ) • 1 := Subtype.ext (funext fun σ => by
    rw [hTP, map_one, trace_one]
    simp)
  obtain ⟨U, hU, hUt⟩ := exists_derivation_trace_eq two_ne_zero hsurj (e := E.comp T)
    (by rw [LinearMap.comp_apply, hT1, map_smul, hE1, smul_zero])
    (fun x y => congrArg E (hTcomm x y)) (fun x y z hx hy => by
      have h : T (x * y * z) + T (x * z * y) = T x * T (y * z) + T y * T (x * z) +
          T z * T (x * y) - T x * T y * T z := Subtype.ext (funext fun σ => by
        show (T (x * y * z)).1 σ + (T (x * z * y)).1 σ = (T x).1 σ * (T (y * z)).1 σ +
          (T y).1 σ * (T (x * z)).1 σ + (T z).1 σ * (T (x * y)).1 σ -
            (T x).1 σ * (T y).1 σ * (T z).1 σ
        simp only [hTP, map_mul, trace_mul_mul_add])
      have h' := congrArg E h
      rw [map_add, map_sub, map_add, map_add, hE, hE, hE, hE, hE] at h'
      have hm : ∀ f h : invariantRing π, (f * h).1 ρ = f.1 ρ * h.1 ρ := fun f h => rfl
      simp only [hm, hTP, map_mul, hx, hy, trace_zero, mul_zero, zero_mul, add_zero, zero_add,
        sub_zero] at h'
      exact h')
  have hinv : ∀ a, (ρ a).1 * (ρ a)⁻¹.1 = 1 := fun a => congrArg Subtype.val (mul_inv_cancel (ρ a))
  have hinv' : ∀ a, (ρ a)⁻¹.1 * (ρ a).1 = 1 := fun a => congrArg Subtype.val (inv_mul_cancel (ρ a))
  have hUm : ∀ a b, U (MonoidAlgebra.of ℂ π (a * b)) =
      U (MonoidAlgebra.of ℂ π a) * (ρ b).1 + (ρ a).1 * U (MonoidAlgebra.of ℂ π b) := fun a b => by
    rw [map_mul, hU, hP, hP]
  have hUt' : ∀ γ, (U (MonoidAlgebra.of ℂ π γ)).trace = E (invariantTrace γ) := fun γ => by
    rw [hUt, LinearMap.comp_apply, hT]
  refine ⟨fun γ => U (MonoidAlgebra.of ℂ π γ) * (ρ γ)⁻¹.1, fun a b => ?_, fun a => ?_, fun γ => ?_⟩
  · have h : (ρ (a * b))⁻¹.1 = (ρ b)⁻¹.1 * (ρ a)⁻¹.1 := by
      rw [map_mul, _root_.mul_inv_rev]
      rfl
    show U (MonoidAlgebra.of ℂ π (a * b)) * (ρ (a * b))⁻¹.1 = _
    rw [hUm, h, add_mul, mul_assoc, ← mul_assoc (ρ b).1, hinv, one_mul]
    simp only [mul_assoc]
  · have h := hE (invariantTrace a) (invariantTrace a)
    have h1 : E (invariantTrace 1) = 0 := by rw [← hT, map_one, hT1, map_smul, hE1, smul_zero]
    have h2 : (invariantTrace a).1 ρ = (ρ a).1.trace := rfl
    have h3 : (ρ a)⁻¹.1 = (ρ a).1.trace • 1 - (ρ a).1 := by
      refine (Matrix.SpecialLinearGroup.coe_inv (ρ a)).trans ?_
      rw [adjugate_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [trace_fin_two]
    rw [invariantTrace_mul, mul_inv_cancel, map_add, h1, add_zero, ← hUt', ← hUt', hUm, trace_add,
      trace_mul_comm (ρ a).1, h2] at h
    show (U (MonoidAlgebra.of ℂ π a) * (ρ a)⁻¹.1).trace = 0
    rw [h3, mul_sub, trace_sub, mul_smul_comm, mul_one, trace_smul, smul_eq_mul]
    linear_combination (-1 / 2 : ℂ) * h
  · rw [mul_assoc, hinv', mul_one, hUt']

end ComparisonTheorems.GoldmanBracket

end
