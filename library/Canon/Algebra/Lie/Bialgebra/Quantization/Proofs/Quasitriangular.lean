import Canon.Algebra.Lie.Bialgebra.Quantization.Statements
import Canon.Lemmas.Associator.Descent
import Canon.Lemmas.Quantization.QuasitriangularBialgebra
import Canon.Lemmas.Quantization.TwistElement

/-!
# Quantisation of quasitriangular Lie bialgebras

The proof of `LieBialgebra.exists_isQuantization_isUniversalRMatrix`: a Drinfeld associator `Φ`
over the ground field makes `Φ(t₁₂, t₂₃)`, for `t = r + r₂₁`, an associator of `(g, t)`, the tensor
structure of the fibre functor twists it to `1`, and the twisted coproduct with
`R = G₂₁ exp(h t / 2) G⁻¹` is the quantisation.
-/

noncomputable section

universe u v

open scoped TensorProduct

namespace LieBialgebra

variable (k : Type u) [Field k] [CharZero k]

/-- Proof of `exists_isQuantization_isUniversalRMatrix`.

Route: the Lie bialgebra is `LieAlgebra.exists_lieBialgebra_coboundaryCobracket` and the associator
is `Associator.exists_isDrinfeldAssociator_one_of_algebra`. Departure: the published proof passes to
the double of two finite-dimensional subalgebras given by `r` (its Lemmas 5.2 and 5.3) and to the
Verma modules of the double. Here `g`-modules are dimodules through `r`, and the tensor structure of
their coinvariants (Section 1.8 there), read on the modules themselves, gives the twist
`LieBialgebra.exists_twist`, so neither lemma is needed. The twisted coproduct and its R-matrix
(Sections 3.2 and 3.5 there) are `UniversalEnvelopingAlgebra.exists_queAlgebra_of_twist`. -/
theorem exists_isQuantization_isUniversalRMatrix_proved (g : Type v) [LieRing g] [LieAlgebra k g]
    (r : g ⊗[k] g) (hr : LieAlgebra.IsClassicalYangBaxter k r)
    (hinv : ∀ x : g, ⁅x, r + TensorProduct.comm k g g r⁆ = 0) :
    ∃ B : LieBialgebra k g, (∀ x : g, B.cobracket x = ⁅x, r⁆) ∧
      ∃ (A : QUEAlgebra k g)
        (R : ℕ → UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g),
        A.IsQuantization B.cobracket ∧
          A.IsQuasitriangular R ∧
          ∃ j : g →ₗ[k] UniversalEnvelopingAlgebra k g,
            (∀ x : g, j x = UniversalEnvelopingAlgebra.ι k x) ∧
              R 1 = TensorProduct.map j j r := by
  have : Invertible (2 : k) := invertibleOfNonzero two_ne_zero
  obtain ⟨B, hB'⟩ := LieAlgebra.exists_lieBialgebra_coboundaryCobracket r hr hinv
  have ht : LieAlgebra.IsSymmInvariantTensor k (r + TensorProduct.comm k g g r) :=
    ⟨by rw [map_add, ← LinearEquiv.trans_apply, TensorProduct.comm_trans_comm,
      LinearEquiv.refl_apply, add_comm], hinv⟩
  obtain ⟨Φ, hΦ⟩ := Associator.exists_isDrinfeldAssociator_one_of_algebra k
  obtain ⟨G, htw, hG, hl, hr', hR⟩ := exists_twist hB' hr hinv (⟨Φ, hΦ⟩ : UnitAssociator k)
  obtain ⟨A, R, -, -, hA, hU, hR1⟩ := UniversalEnvelopingAlgebra.exists_queAlgebra_of_twist G ht
    (hΦ.isAlgAssociator_eval ht) htw hG hl hr' hR B.cobracket hB'
  refine ⟨B, hB', A, R, hA, hU, _, ?_, hR1⟩
  exact fun x => rfl

end LieBialgebra

end
