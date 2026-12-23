import Canon.Lemmas.Checks.Proofs.TransposedParameters

/-!
# The specialisation of quantum symmetric pairs with the set `S` as printed

Take the set `S` of parameters by the rows of
the Cartan matrix: `s i ≠ 0` only if `i` lies in `I_ns` and `a i j` is even for every `j` in
`I_ns` other than `i`. With this set the claim that the image of `B ∩ U_A` at `q = 1` is `U(𝔨)`
fails as we read it. The witness is the split pair of type `B₂` with `a_01 = -2` and `a_10 = -1`, where `c = 1`,
`s_0 = q - 1` and `s_1 = 0`: there `K_1⁻² K_0⁻¹` lies in `B`, so the image contains `h_0 + 4 h_1`,
which the involution takes to its negative.

With the columns in place of the rows, the claim holds:
`QuantumGroup.quantumSymmetricPair_isRightCoideal_and_specialises`.

## Main results

* `Checks.TransposedParameters.not_forall_image_eq_adjoin`: the claim with the set taken by rows fails as we read it.
-/

open QuantumGroup QuantumGroup.CartanDatum
open FurtherTheory (classicalRing classicalEval)

namespace Checks.TransposedParameters

/-- **With the set `S` taken by rows, the image at `q = 1` need not be `U(𝔨)`**, even if `τ`
preserves the symmetrizers; `σ` is the twisting character that Kolb attaches to an order on the
indices. -/
theorem not_forall_image_eq_adjoin :
    ¬ ∀ (I : Type) [Fintype I] [LinearOrder I] (C : CartanDatum I), C.IsFiniteType →
      ∀ (X : Set I) (τ : Equiv.Perm I), C.IsAdmissiblePair X τ → (∀ i, C.d (τ i) = C.d i) →
      ∀ φ : Uq.ClassicalSpecialisation C ≃ₐ[ℂ] C.Enveloping,
      (∀ x, φ (Uq.specialise C (Uq.classicalGenerator C x)) =
        (UniversalEnvelopingAlgebra.ι ℂ (C.serreGenerator x) : C.Enveloping)) →
      ∀ (σ' : {σ : I → RatFunc ℂ // C.IsTwistingCharacter X τ σ}) (σ : I → ℂ),
      C.IsTwistingCharacter X τ σ →
      (∀ i ∉ X, i < τ i → σ i = Complex.I ^ C.corootSum (C.longestWordOf X) i) →
      (∀ i ∉ X, τ i < i → σ i = (-Complex.I) ^ C.corootSum (C.longestWordOf X) i) →
      ∀ θ, C.IsSymmetricPairInvolution X τ σ θ →
      ∀ c s : {i // i ∉ X} → RatFunc ℂ, (∀ i, c i ≠ 0) →
      (∀ i j : {i // i ∉ X}, τ i = j → (j : I) ≠ i → (RootDatum.rootLattice C).pairing i
        (C.satakeTheta X τ (Finsupp.single (i : I) 1)) = 0 → c i = c j) →
      (∀ i : {i // i ∉ X}, s i ≠ 0 → (τ i = i ∧ ∀ l ∈ X, C.cartan i l = 0) ∧
        ∀ j : {j // j ∉ X}, τ j = j → (∀ l ∈ X, C.cartan j l = 0) → j ≠ i →
          Even (C.cartan i j)) →
      (∀ i, ∃ a : classicalRing, (a : RatFunc ℂ) = c i ∧ classicalEval a = σ (τ i)) →
      (∀ i, ∃ a : classicalRing, (a : RatFunc ℂ) = s i ∧ classicalEval a = 0) →
      (fun x => φ (Uq.specialise C x)) '' {x |
          (x : Uq (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)
            (RootDatum.rootLattice C)) ∈
          Uq.symmetricPairSubalgebra (RatFunc ℂ)
            (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero) C X τ σ'
            (fun i => (σ'.1 (τ i))⁻¹ * c i) s} =
        (Algebra.adjoin ℂ {z : C.Enveloping | ∃ x, θ x = x ∧
          z = (UniversalEnvelopingAlgebra.ι ℂ x : C.Enveloping)} : Set C.Enveloping) := by
  intro h
  obtain ⟨hC, hp, hs, hs0, φ, θ, hφ, hθ, hne⟩ := exists_image_ne_adjoin
  refine hne ?_
  have := h (Fin 2) typeB2 hC ∅ 1 hp (fun _ => rfl) φ hφ ⟨1, isTwistingCharacter _⟩ 1
    (isTwistingCharacter _) (fun i _ h => absurd h (lt_irrefl i))
    (fun i _ h => absurd h (lt_irrefl i)) θ hθ 1 parameter (fun _ => one_ne_zero)
    (fun _ _ _ _ _ => rfl)
    (fun i hi => ⟨⟨rfl, fun _ h => absurd h (Set.notMem_empty _)⟩, fun j _ _ hj =>
      hs i hi j fun e => hj (Subtype.ext e)⟩)
    (fun _ => ⟨1, rfl, map_one _⟩) hs0
  convert this using 7
  simp

end Checks.TransposedParameters
