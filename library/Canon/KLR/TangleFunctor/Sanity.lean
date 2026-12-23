import Canon.KLR.TangleFunctor
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Checks of the pieces of a tangle diagram and of the braiding functor

The pieces are the crossings, cups and caps.
-/

namespace KLR.TangleFunctorSanity

open CategoryTheory TangleFunctor

universe u v w

attribute [local instance] HasDerivedCategory.standard

variable {I : Type u} {k : Type v} [Field k] {D : QuantumGroup.CartanDatum I}
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (KLRAlgebra.IsHomogeneous D.pairing Q)] [Fintype I]
  {H : Type w} [AddCommGroup H] [Module ℂ H] {Rz : QuantumGroup.Realization D H}
  {B₀ : Rz.InvariantForm}
  {L : {L : (I → ℕ) → Module.Dual ℂ H // ∀ a i, L a (Rz.coroot i) = a i}}
  {dual : (I → ℕ) → I → ℕ} {C : CupCapFunctors D Q dual}

omit [Fintype I] in
/-- A piece is a crossing, a cup or a cap. -/
theorem piece_cases (P : Piece I) :
    (∃ i b, P = .cross i b) ∨ (∃ j cw a, P = .cup j cw a) ∨ ∃ j cw a, P = .cap j cw a := by
  cases P with
  | cross i b => exact .inl ⟨i, b, rfl⟩
  | cup j cw a => exact .inr (.inl ⟨j, cw, a, rfl⟩)
  | cap j cw a => exact .inr (.inr ⟨j, cw, a, rfl⟩)

/-- The braiding functors of a permutation are isomorphic. -/
theorem nonempty_iso_of_isBraiding {n : ℕ} {lam : Fin n → I → ℕ} {w : Equiv.Perm (Fin n)}
    {B B' : Cat D Q lam ⥤ Cat D Q (lam ∘ ⇑w⁻¹)} (h : IsBraiding Q B₀ L lam w B)
    (h' : IsBraiding Q B₀ L lam w B') : Nonempty (B ≅ B') :=
  ⟨NatIso.pi' fun ν => (h ν).some ≪≫ (h' ν).some.symm⟩

/-- A permutation has a braiding functor. -/
theorem exists_isBraiding {n : ℕ} (lam : Fin n → I → ℕ) (w : Equiv.Perm (Fin n)) :
    ∃ B : Cat D Q lam ⥤ Cat D Q (lam ∘ ⇑w⁻¹), IsBraiding Q B₀ L lam w B :=
  ⟨Functor.pi' fun ν => Pi.eval _ ν ⋙ (BraidingBimodule.gradedBimodule B₀ Q lam
    ⟨fun m => L.1 (lam m), fun m => L.2 (lam m)⟩ w ν).tensor.leftDerivedMinus,
    fun ν => ⟨Functor.pi'CompEval _ ν⟩⟩

end KLR.TangleFunctorSanity
