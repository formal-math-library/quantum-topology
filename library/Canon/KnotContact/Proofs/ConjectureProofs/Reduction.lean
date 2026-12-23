/-
The AENV conjecture reduced to its comparison of zero sets.
-/
import Canon.KnotContact.Proofs.ConjectureProofs.AugExists
import Canon.KnotContact.Proofs.ConjectureProofs.Parity
import Canon.KnotContact.Statements
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.GammaGroup.KnotClosure
import Canon.Lemmas.Homfly.SymmetricColoured.QDeformedExists

/-!
# The background clauses of the AENV conjecture

Everything `KnotContact.aenv_conjecture` asserts except the comparison of the zero sets of the two
polynomials holds for every knot. The comparison is the open conjecture and stays a hypothesis here.
-/

noncomputable section

open Polynomial KnotContact
open Homfly.SymColour (existsUnique_isSymmetricColouredHomfly exists_isQDeformedAPolynomial)
open scoped LaurentPolynomial Manifold

namespace ConjectureProofs.AENV

set_option maxSynthPendingDepth 4

/-- The statement of `KnotContact.aenv_conjecture` for a knot follows from its last clause, the
comparison of the zero sets of the augmentation polynomial and of the Q-deformed A-polynomial.
This does not prove the conjecture.

Route: the coloured invariants exist and are unique (`existsUnique_isSymmetricColouredHomfly`),
their parity gives the integer exponents (`exists_integral`), a recursion of least order gives `A`
(`exists_isQDeformedAPolynomial`) and the stability of the augmentation set under the automorphisms
of `ℂ` gives `Aug` (`exists_isAugmentationPolynomial`). -/
theorem aenv_conjecture_of_zeroLocus (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : ∀ P, Homfly.IsSymmetricColouredHomfly K P →
          let H : ℤ → ℤ → ℕ → Homfly.AQField := fun c d n =>
            ((Homfly.AQField.a ^ (c * n) * Homfly.AQField.q ^ (d * n) : Homfly.AQFieldˣ) :
              Homfly.AQField) * P n
          let Integral : ℤ → ℤ → Prop := fun c d => ∀ n, H c d n ∈ Subfield.closure
            ({(Homfly.AQField.a : Homfly.AQField) ^ 2, (Homfly.AQField.q : Homfly.AQField) ^ 2} :
              Set Homfly.AQField)
          ∀ c d, Integral c d →
          ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
            Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K →
            MvPolynomial.vanishingIdeal ℂ (augmentationSet n w) ≠ ⊥ →
            (MvPolynomial.purePart ℂ 3 (augmentationSet n w)).Nonempty →
            ∀ Aug, IsAugmentationPolynomial n w Aug →
            ∀ A, Homfly.IsQDeformedAPolynomial (H c d) A →
            ∀ A' : ℤ[T;T⁻¹][X][X], IsPartInvolvingVariable A A' →
            ∀ B' : ℤ[X][X][X],
              IsPartInvolvingVariable (MvPolynomial.aeval ![(X : ℤ[X][X][X]), C X, 1, C (C X)]
                Aug) B' →
              ∃ (m : Matrix (Fin 2) (Fin 2) ℤ) (s₁ s₂ ε : ℤˣ) (e f : ℤ),
                (m.det = 1 ∨ m.det = -1) ∧ ∀ lam μ τ : ℂˣ,
                  let atA : ℤ[T;T⁻¹] →+* ℂ :=
                    LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (τ ^ (ε : ℤ))
                  let y : ℂ := ((s₁ : ℤ) : ℂ) * ((τ ^ (2 * e) * lam ^ m 0 0 * μ ^ m 0 1 : ℂˣ) : ℂ)
                  let x : ℂ := ((s₂ : ℤ) : ℂ) * ((τ ^ (2 * f) * lam ^ m 1 0 * μ ^ m 1 1 : ℂˣ) : ℂ)
                  (A'.map (mapRingHom atA)).evalEval x y = 0 ↔
                    ((B'.map (mapRingHom (eval₂RingHom (Int.castRingHom ℂ) ((τ : ℂ) ^ 2)))).evalEval
                      (μ : ℂ) (lam : ℂ)) = 0) :
    (∃! P, Homfly.IsSymmetricColouredHomfly K P) ∧
      ∀ P, Homfly.IsSymmetricColouredHomfly K P →
      let H : ℤ → ℤ → ℕ → Homfly.AQField := fun c d n =>
        ((Homfly.AQField.a ^ (c * n) * Homfly.AQField.q ^ (d * n) : Homfly.AQFieldˣ) :
          Homfly.AQField) * P n
      let Integral : ℤ → ℤ → Prop := fun c d => ∀ n, H c d n ∈ Subfield.closure
        ({(Homfly.AQField.a : Homfly.AQField) ^ 2, (Homfly.AQField.q : Homfly.AQField) ^ 2} :
          Set Homfly.AQField)
      (∃ c d, Integral c d) ∧
      ∀ c d, Integral c d → (∃ A, Homfly.IsQDeformedAPolynomial (H c d) A) ∧
      ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
        Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K →
        MvPolynomial.vanishingIdeal ℂ (augmentationSet n w) ≠ ⊥ →
        (MvPolynomial.purePart ℂ 3 (augmentationSet n w)).Nonempty →
        (∃ Aug, IsAugmentationPolynomial n w Aug) ∧
        ∀ Aug, IsAugmentationPolynomial n w Aug →
        ∀ A, Homfly.IsQDeformedAPolynomial (H c d) A →
        ∀ A' : ℤ[T;T⁻¹][X][X], IsPartInvolvingVariable A A' →
        ∀ B' : ℤ[X][X][X],
          IsPartInvolvingVariable (MvPolynomial.aeval ![(X : ℤ[X][X][X]), C X, 1, C (C X)] Aug) B' →
          ∃ (m : Matrix (Fin 2) (Fin 2) ℤ) (s₁ s₂ ε : ℤˣ) (e f : ℤ),
            (m.det = 1 ∨ m.det = -1) ∧ ∀ lam μ τ : ℂˣ,
              let atA : ℤ[T;T⁻¹] →+* ℂ :=
                LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (τ ^ (ε : ℤ))
              let y : ℂ := ((s₁ : ℤ) : ℂ) * ((τ ^ (2 * e) * lam ^ m 0 0 * μ ^ m 0 1 : ℂˣ) : ℂ)
              let x : ℂ := ((s₂ : ℤ) : ℂ) * ((τ ^ (2 * f) * lam ^ m 1 0 * μ ^ m 1 1 : ℂˣ) : ℂ)
              (A'.map (mapRingHom atA)).evalEval x y = 0 ↔
                ((B'.map (mapRingHom (eval₂RingHom (Int.castRingHom ℂ) ((τ : ℂ) ^ 2)))).evalEval
                  (μ : ℂ) (lam : ℂ)) = 0 := by
  refine ⟨existsUnique_isSymmetricColouredHomfly K, fun P hP => ⟨exists_integral hP,
    fun c d hcd => ⟨?_, fun n w hw hne hnon =>
      ⟨exists_isAugmentationPolynomial ⟨hw.one_le, hw.sameCycle_toPerm⟩ hne,
        h P hP c d hcd n w hw hne hnon⟩⟩⟩⟩
  obtain ⟨A, hA⟩ := exists_isQDeformedAPolynomial hP (Homfly.AQField.a ^ c * Homfly.AQField.q ^ d)
  refine ⟨A, ?_⟩
  convert hA using 1
  funext m
  rw [← Units.val_pow_eq_pow_val, mul_pow, ← zpow_natCast (Homfly.AQField.a ^ c) m,
    ← zpow_natCast (Homfly.AQField.q ^ d) m, ← zpow_mul, ← zpow_mul]

end ConjectureProofs.AENV
