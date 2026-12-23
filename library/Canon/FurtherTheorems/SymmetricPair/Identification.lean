/-
The identification of a quantum group at `q = 1` with an enveloping algebra.
-/
import Canon.QuantumGroup.SymmetricPairClassical

/-!
# The specialisation at `q = 1` as an enveloping algebra

The specialisation `U_1` of `U_q(𝔤)` at `q = 1` is identified with `U(𝔤)` by an isomorphism that has
prescribed values on generators.

## Main definition

* `FurtherTheorems.SymmetricPair.IsClassicalIdentification`: an isomorphism has these values.
-/

namespace FurtherTheorems.SymmetricPair

open QuantumGroup QuantumGroup.CartanDatum

/-- An isomorphism `φ` of the specialisation `U_1` of `U_q(𝔤)` at `q = 1` with `U(𝔤)` is the
**identification** of the two algebras: it takes the classes of `E_i`, `F_i` and
`(K_i - 1) / (q_i - 1)` to `e_i`, `f_i` and `h_i`. It is the isomorphism of the source, with
`ε_i h_i` at the class of `(K_i - 1) / (q - 1)`
(`FurtherTheorems.SymmetricPair.isClassicalIdentification_iff`), and in finite type there is exactly
one (`FurtherTheorems.SymmetricPair.existsUnique_isClassicalIdentification`).

See more: kolb-quantum-symmetric-kac p.39
Convention: the page states that such an isomorphism exists; this is the property of being it, and that exactly one exists is a clause of the theorem that uses it. The page has `ε_i h_i` at the class of `(K_i - 1) / (q - 1)`: the same, as `(q_i - 1) / (q - 1)` is `ε_i = d_i` at `q = 1`. -/
def IsClassicalIdentification {I : Type*} [DecidableEq I] (C : CartanDatum I)
    (φ : Uq.ClassicalSpecialisation C ≃ₐ[ℂ] C.Enveloping) : Prop :=
  ∀ i, φ (Uq.specialise C (Uq.classicalGenerator C (.E i))) = Enveloping.e C i ∧
    φ (Uq.specialise C (Uq.classicalGenerator C (.F i))) = Enveloping.f C i ∧
      φ (Uq.specialise C ⟨((RatFunc.X : RatFunc ℂ) ^ C.d i - 1)⁻¹ •
        (Uq.K (RatFunc ℂ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (RootDatum.rootLattice C)
          (Finsupp.single i 1) - 1),
        Algebra.subset_adjoin ⟨i, .inr (.inr (.inr (.inr rfl)))⟩⟩) = Enveloping.h C i

end FurtherTheorems.SymmetricPair
