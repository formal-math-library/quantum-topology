/-
The trace condition at the cusps, carried to the coordinates of a cusp system.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Rigidity.TracePairing
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.CuspSystem
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.Transfer

/-!
# Orthogonality at a conjugate of a cusp translation

When a crossed homomorphism is orthogonal to a fixed vector of an element whose isometry is
conjugate in the group of the structure to a non-trivial translation of a cusp, its cocycle on
the group has vanishing last coordinate at that translation.

## Main results

* `SpineCalculus.InfinitesimalRigidity.exists_apply_two_eq_zero`
-/

noncomputable section

open Matrix Hyperbolic Hyperbolic.UpperHalfSpace
open scoped MatrixGroups

namespace SpineCalculus.InfinitesimalRigidity

/-- A crossed homomorphism at a conjugate pairs with the moved fixed vector as at the element. -/
theorem traceForm_conj_eq {G : Type*} [Group G]
    (ρ : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) {C : G → Fin 3 → ℂ}
    (hC : ∀ g h, C (g * h) = C g + adjointAct (ρ g) (C h)) (k a : G) {P : Fin 3 → ℂ}
    (hP : adjointAct (ρ a) P = P) :
    traceForm (C (k * a * k⁻¹)) (adjointAct (ρ k) P) = traceForm (C a) P := by
  have h1 : C 1 = 0 := by
    have := hC 1 1
    rw [one_mul, map_one] at this
    simpa [adjointAct] using this
  have hk : C k⁻¹ = -adjointAct (ρ k⁻¹) (C k) := by
    have := hC k⁻¹ k
    rw [inv_mul_cancel, h1] at this
    exact eq_neg_of_add_eq_zero_left this.symm
  have hfix : adjointAct (ρ (k * a * k⁻¹)) (adjointAct (ρ k) P) = adjointAct (ρ k) P := by
    rw [← adjointAct_mul, ← map_mul, inv_mul_cancel_right, map_mul, adjointAct_mul, hP]
  have hneg : ∀ q v, adjointAct q (-v) = -adjointAct q v := fun q v => mulVec_neg v _
  rw [hC, hC k, hk, hneg, ← adjointAct_mul, ← map_mul, map_add, map_add, LinearMap.add_apply,
    LinearMap.add_apply]
  have e2 : traceForm (adjointAct (ρ k) (C a)) (adjointAct (ρ k) P) = traceForm (C a) P :=
    traceForm_adjoint _ _ _
  have e3 : traceForm (-adjointAct (ρ (k * a * k⁻¹)) (C k)) (adjointAct (ρ k) P) =
      -traceForm (C k) (adjointAct (ρ k) P) := by
    rw [map_neg, LinearMap.neg_apply]
    nth_rewrite 1 [← hfix]
    exact congrArg Neg.neg (traceForm_adjoint _ _ _)
  rw [e2, e3]
  ring

variable {X : Type*} [TopologicalSpace X] {U : Set X}

/-- **The trace condition at a cusp of the system**, from orthogonality at one element of the
fundamental group. -/
theorem exists_apply_two_eq_zero (S : CompleteStructure U) (a : U)
    {ρ : FundamentalGroup X a →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (hsurj : Function.Surjective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) a))
    (C : FundamentalGroup X a → Fin 3 → ℂ)
    (hC : ∀ g h, C (g * h) = C g + adjointAct (ρ g) (C h))
    (e : FundamentalGroup U a ≃* S.Γ) {L : S.Γ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (hL : IsLift L) {c : S.Γ → Fin 3 → ℂ}
    (he : ∀ g, L (e g) = ρ (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ a g))
    (hc : ∀ g, c (e g) = C (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ a g))
    {H : SL(2, ℂ)} {g : FundamentalGroup X a} {P : Fin 3 → ℂ} {k : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hk : k ∈ S.Γ) {l : ℂ} (hconj : pslIsometry (ρ g) = k * cuspTranslation H l * k⁻¹)
    (hne : ρ g ≠ 1) (hP : adjointAct (ρ g) P = P) (hP0 : P ≠ 0) (htr : traceForm (C g) P = 0) :
    ∃ l, l ≠ 0 ∧ ∃ hl : cuspTranslation H l ∈ S.Γ, adVec H⁻¹ (c ⟨_, hl⟩) 2 = 0 := by
  set ι := FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) a
  have hiso : ∀ x, pslIsometry (ρ (ι (e.symm x))) = (x : UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
    fun x => by rw [← he, e.apply_symm_apply]; exact hL x
  obtain ⟨g', rfl⟩ := hsurj g
  set k' := ι (e.symm ⟨k, hk⟩)
  set g'' := k'⁻¹ * ι g' * k'
  have hg'' : pslIsometry (ρ g'') = cuspTranslation H l := by
    simp only [g'', k', map_mul, map_inv, hiso, hconj]
    group
  have hl0 : l ≠ 0 := by
    rintro rfl
    refine hne (pslIsometry_injective_of_moebius ?_)
    rw [hconj, map_one, cuspTranslation_zero]
    group
  have hι : g'' = ι ((e.symm ⟨k, hk⟩)⁻¹ * g' * e.symm ⟨k, hk⟩) := by
    rw [map_mul, map_mul, map_inv]
  have hl : cuspTranslation H l ∈ S.Γ := by
    rw [← hg'', hι, ← he, hL]
    exact Subtype.prop _
  refine ⟨l, hl0, hl, ?_⟩
  have hval : c ⟨_, hl⟩ = C g'' := by
    have : (⟨_, hl⟩ : S.Γ) = e ((e.symm ⟨k, hk⟩)⁻¹ * g' * e.symm ⟨k, hk⟩) := Subtype.ext <| by
      rw [← hL (e _), he, ← hι]
      exact hg''.symm
    rw [this, hc, ← hι]
  rw [hval]
  refine adVec_inv_apply_two_eq_zero hl0 hg'' (P := adjointAct (ρ k'⁻¹) P) ?_ ?_ ?_
  · rw [← adjointAct_mul, ← map_mul, mul_inv_cancel_right, map_mul, adjointAct_mul, hP]
  · intro h0
    refine hP0 ?_
    have := congrArg (adjointAct (ρ k')) h0
    rw [← adjointAct_mul, ← map_mul, mul_inv_cancel, map_one] at this
    simpa [adjointAct] using this
  · have := traceForm_conj_eq ρ hC k'⁻¹ (ι g') hP
    rw [inv_inv] at this
    rw [this, htr]

end SpineCalculus.InfinitesimalRigidity

end
