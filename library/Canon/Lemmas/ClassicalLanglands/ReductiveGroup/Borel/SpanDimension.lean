/-
The dimension of the span of a torus and root lines.
-/
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BorelTorusStructure
import Canon.Lemmas.StatementNotions.RegularSlice.RegularConjugate

/-!
# The dimension of the span of a torus and root lines

The span of the torus and the root lines of a set of roots has the expected dimension.
-/

noncomputable section

open Module RootPairing

universe u v

namespace HopfAlgebra.RootDecomposition

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {ι : Type v} [Finite ι] {Y : Type u} [AddCommGroup Y]
  {R : RootDatum ι X Y} (F : RootDecomposition φ R)

omit [IsAlgClosed k] in
/-- The dimension of the span of the torus and the root lines of a set of roots. -/
theorem finrank_torusRootSpan [Module.Finite ℤ X] (S : Set ι) :
    finrank k (F.torusRootSpan S) = finrank ℤ X + Nat.card S := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite S
  have h0 : finrank k (LinearMap.range (torusLieHom φ)) = finrank ℤ X := by
    rw [LinearMap.finrank_range_of_inj (torusLieHom_injective φ F.surjective),
      ← ((addMonoidHomLequivInt k : (X →+ k) ≃ₗ[k] X →ₗ[ℤ] k).symm).finrank_eq,
      ← ((Module.Free.chooseBasis ℤ X).constr k).finrank_eq, finrank_fintype_fun_eq_card,
      finrank_eq_card_basis (Module.Free.chooseBasis ℤ X)]
  have h1 : finrank k (F.rootSpan S) = Nat.card S := by
    rw [rootSpan, Set.image_eq_range, Nat.card_eq_fintype_card]
    exact finrank_span_eq_card (F.linearIndependent_rootVec.comp _ Subtype.val_injective)
  have h := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (torusLieHom φ))
    (F.rootSpan S)
  rwa [(StatementNotions.disjoint_range_torusLieHom_rootSpan F _).eq_bot, finrank_bot, h0, h1] at h

end HopfAlgebra.RootDecomposition
