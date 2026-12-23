/-
The Grothendieck group of Webster's tensor product algebra, with the quantum group acting through
the other coproduct.
-/
import Canon.KLR.TensorProductK0.Proofs
import Canon.Lemmas.Supplements.TwistedShapovalov.InverseForm

/-!
# Webster's Theorem 4.38 for the coproduct `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`

The theorem identifies `K₀(T^λ)` with the integral form of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)`, the classes
`[P^κ_i]` going to the standard vectors formed with the coproduct `F_i ⊗ K_i + 1 ⊗ F_i` and the
Euler form to `⟨Θ x, y⟩_Ш`.  The quasi-R-matrix `Θ` takes these vectors to those formed with
`F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`, and this form to `⟨x, Θ⁻¹ y⟩_Ш`.  So the identification followed by `Θ` is
the same theorem for the second coproduct.

## Main result

* `Supplements.TwistedShapovalov.exists_addEquiv_k0_inverse`
-/

noncomputable section

universe u v w

open scoped TensorProduct DirectSum

namespace Supplements.TwistedShapovalov

open KLR KLR.TensorProductAlgebra QuantumGroup QuantumGroup.IntegrableModule

/-- Webster's Theorem 4.38 for the quantum group acting through `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`: there is a
bijective additive map from `K₀(T^λ)` to the integral form of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` that takes the
shift of the grading up by one to the multiplication by `q`, the classes `[P^κ_i]` to the standard
vectors for this coproduct and the Euler form to the form `⟨x, Θ⁻¹ y⟩_Ш`. -/
theorem exists_addEquiv_k0_inverse {I : Type u} [Finite I] [DecidableEq I]
    {X : Type w} [AddCommGroup X] (C : CartanDatum I) (W : WeightLattice C X)
    {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
    [Fact (IsParameterPolynomials C Q)]
    {l : ℕ} (lam : Fin l → X) (hlam : ∀ m, W.IsDominant (lam m)) :
    let n := fun (m : Fin l) (i : I) => (W.coroot i (lam m)).toNat
    let 𝒜 := fun ν : Multiset I => grading C.pairing (fun i => (C.d i : ℤ)) Q n ν
    let V := ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)
    ∃ (B : (⨁ ν, KTheory.GradedK0 (𝒜 ν)) →+ (⨁ ν, KTheory.GradedK0 (𝒜 ν)) →+
        LaurentSeries ℤ)
      (η : (⨁ ν, KTheory.GradedK0 (𝒜 ν)) ≃+ piTensorIntegralForm W lam hlam),
      K0.IsEulerForm C.pairing (fun i => (C.d i : ℤ)) Q n B ∧
      (∀ x, (η ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • x) : V) =
        (RatFunc.X : RatFunc ℚ) • (η x : V)) ∧
      (∀ (ν : Multiset I) (s : StendhalTriple n ν),
        (η (DirectSum.of (fun ν => KTheory.GradedK0 (𝒜 ν)) ν
            (KTheory.SplitK0.of (projModule C.pairing (fun i => (C.d i : ℤ)) Q n s))) : V) =
          standardVector W lam hlam s) ∧
      ∀ x y : ⨁ ν, KTheory.GradedK0 (𝒜 ν),
        (B x y).map (Int.castRingHom ℚ) =
          ((piTensorShapovalov W lam hlam (η x) (Ring.inverse (quasiR W lam hlam) (η y)) :
            RatFunc ℚ) : LaurentSeries ℚ) := by
  intro n 𝒜 V
  obtain ⟨B, η, hB, hT, hS, -, hform⟩ :=
    exists_addEquiv_k0_piTensorIntegralForm_proved C W Q lam hlam
  refine ⟨B, η.trans (integralQuasiR W lam hlam), hB, fun x => ?_, fun ν s => ?_, fun x y => ?_⟩
  · exact (congrArg (quasiR W lam hlam) (hT x)).trans (map_smul _ _ _)
  · exact (congrArg (quasiR W lam hlam) (hS ν s)).trans (quasiR_standardVector W lam hlam s)
  · rw [hform]
    exact congrArg (fun r : RatFunc ℚ => (r : LaurentSeries ℚ))
      (congrArg (piTensorShapovalov W lam hlam _) (inverse_quasiR_quasiR W lam hlam (η y))).symm

end Supplements.TwistedShapovalov

end
