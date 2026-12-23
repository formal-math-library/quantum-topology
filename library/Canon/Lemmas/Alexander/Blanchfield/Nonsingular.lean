/-
A sesquilinear pairing with the values of a Seifert matrix is nonsingular.
-/
import Canon.Lemmas.Alexander.Blanchfield.SeifertModuleIsometry

/-!
# Nonsingularity

Let `det (V - Vᵀ) = ± 1` and let an isomorphism of the module of `V` with a module `H` carry the
form of `V` to a pairing `B`, conjugate-linear in the first variable and linear in the second.
Then `a ↦ B a` is a bijection onto the linear maps of `H` to the rational functions modulo the
Laurent polynomials: the form of `V` is nonsingular, and conjugation exchanges its variables.

## Main results

* `Alexander.bijective_of_eq_blanchfieldValue`: the bijection.
-/

open LaurentPolynomial Matrix

namespace Alexander

/-- **A pairing with the values of a Seifert matrix is nonsingular.** -/
theorem bijective_of_eq_blanchfieldValue {n : ℕ} {V : Matrix (Fin n) (Fin n) ℤ}
    (hV : IsUnit (V - V.transpose).det) {H : Type*} [AddCommGroup H]
    [_root_.Module ℤ[T;T⁻¹] H] (φ : V.seifertModule ≃ₗ[ℤ[T;T⁻¹]] H)
    (B : H →ₛₗ[(invert (R := ℤ)).toRingEquiv.toRingHom]
      (H →ₗ[ℤ[T;T⁻¹]] FractionRing ℤ[T;T⁻¹] ⧸
        LinearMap.range (Algebra.linearMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]))))
    (hB : ∀ x y, B (φ (Submodule.Quotient.mk x)) (φ (Submodule.Quotient.mk y)) =
      V.blanchfieldValue y x) :
    Function.Bijective B := by
  obtain ⟨σ, hσ⟩ := LaurentPolynomial.exists_fractionRing_invert (K := FractionRing ℤ[T;T⁻¹])
  have hσσ : ∀ v, σ (σ v) = v := by
    refine RingHom.congr_fun (f := σ.comp σ) (g := RingHom.id _)
      (IsLocalization.ringHom_ext (nonZeroDivisors ℤ[T;T⁻¹]) (RingHom.ext fun f => ?_))
    simp only [RingHom.comp_apply, RingHom.id_apply, hσ]
    congr 1
    ext m
    simp
  let θ := Submodule.quotEquivOfEq (1 : Submodule ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])) _
    Submodule.one_eq_range
  obtain ⟨β, hβ, -, -, hherm, hnd, honto⟩ := exists_hermitian_pairing_eq_of_seifertMatrix V σ hσ hV
    (φ.toLinearMap ∘ₗ Submodule.mkQ _) (φ.surjective.comp (Submodule.mkQ_surjective _))
    (by rw [LinearEquiv.ker_comp, Submodule.ker_mkQ])
  -- the pairing is `β` with its variables exchanged
  have hBβ : ∀ a b, θ (β b a) = B a b := by
    intro a b
    obtain ⟨x, rfl⟩ := φ.surjective a
    obtain ⟨y, rfl⟩ := φ.surjective b
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [hB, blanchfieldValue_eq_dotProduct hV hσ]
    exact (congrArg θ (hβ y x)).trans (Submodule.quotEquivOfEq_mk _ _ _ _)
  refine ⟨(injective_iff_map_eq_zero B).2 fun a ha => hnd a fun b => ?_, fun ψ => ?_⟩
  · have h0 : β b a = Submodule.mkQ _ (0 : FractionRing ℤ[T;T⁻¹]) := by
      apply θ.injective
      rw [map_zero, map_zero, hBβ, ha, LinearMap.zero_apply]
    rw [hherm b a 0 h0, map_zero, map_zero]
  -- conjugate the values of the linear map
  · have hrange : ∀ v w, Submodule.mkQ (1 : Submodule ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])) v =
        Submodule.mkQ _ w → Submodule.mkQ (1 : Submodule ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])) (σ v) =
          Submodule.mkQ _ (σ w) := fun v w h => by
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, Submodule.mem_one] at h ⊢
      obtain ⟨f, hf⟩ := h
      exact ⟨invert f, by rw [← hσ, hf, map_sub]⟩
    choose v hv using fun b => Submodule.mkQ_surjective _ (θ.symm (ψ b))
    obtain ⟨a, ha⟩ := honto (fun b => Submodule.mkQ _ (σ (v b)))
      (fun b b' => by
        rw [← map_add, ← map_add σ]
        exact hrange _ _ (by rw [map_add, hv, hv, hv, map_add, map_add]))
      (fun f b => by
        rw [← map_smul, show invert f • σ (v b) = σ (f • v b) by
          simp [Algebra.smul_def, hσ]]
        exact hrange _ _ (by rw [map_smul, hv, hv, map_smul, map_smul]))
    refine ⟨a, LinearMap.ext fun b => ?_⟩
    rw [← hBβ, hherm a b _ (ha b), hσσ, hv, LinearEquiv.apply_symm_apply]

end Alexander
