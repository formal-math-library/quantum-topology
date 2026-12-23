import Canon.CategoryTheory.Bicategory.Monoidal.Fusion.Examples.Induced
import Canon.TensorCat.Suspension.Basic.Sanity

/-!
# Tests for the 2-category of module categories of a braided fusion category

Over an algebraically closed field of characteristic zero every braided fusion category `C` has a
2-category `Mod(C)`, with one monoidal structure up to equivalence. It is a fusion 2-category and
the completion of the delooping of `C` by separable algebras, whose module categories it multiplies
by the tensor product of algebras. No monoidal structure whose unit is a zero category is that of
`Mod(C)`.
-/

namespace BraidedModTwoCatSanity

universe w v u

open CategoryTheory Bicategory Limits MonoidalCategory TensorCat
open TensorCat.RelativeDeligneTensorSanity
open scoped Pseudofunctor.StrongTrans

attribute [local instance] mopPreadditive mopLinear mopMonoidalPreadditive mopMonoidalLinear

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type (max u v)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsFusion k C]

variable (k C) in
/-- Every braided fusion category has a 2-category of module categories. -/
theorem nonempty_braidedModTwoCat : Nonempty (BraidedModTwoCat k C) :=
  have ⟨M, ⟨d⟩, ⟨e⟩⟩ := exists_deloopingExtension_of_isFusion.{w, v, u} k C
  ⟨⟨M, d, e⟩⟩

/-- The monoidal structure is unique up to equivalence. -/
theorem exists_monoidalHomomorphism (M M' : BraidedModTwoCat k C) :
    ∃ L : MonoidalHomomorphism M.monoidal M'.monoidal, L.toPseudofunctor = Pseudofunctor.id _ :=
  relativeDeligneTensor_unique.{w, v, u} M.relativeDeligne M'.relativeDeligne

/-- `Mod(C)` is a fusion 2-category. -/
theorem isFusionTwoCategory (M : BraidedModTwoCat k C) : IsFusionTwoCategory k M.monoidal :=
  extension_isFusionTwoCategory.{w, v, u} M.extension

/-- `Mod(C)` is the completion of the delooping of `C` by separable algebras. -/
theorem exists_isEquivalence_completion (M : BraidedModTwoCat k C) :
    haveI : ∀ a b : MonoidalSingleObj C, IsIdempotentComplete (a ⟶ b) := (fusion_hypotheses k C).1
    ∃ completion : SeparableMonad (MonoidalSingleObj C) ⥤ᵖ
        SemisimpleModuleCat.{v, max u v} k Cᴹᵒᵖ,
      completion.IsEquivalence ∧ Bicategory.Equivalent _ M.extension.extension.toPseudofunctor
        ((HigherFusion.Suspension.completionInclusion C).comp completion) :=
  exists_completion.{w, v, u} M.extension

/-- The product of the module categories of two separable algebras is that of their tensor
product, the algebra multiplied through the braiding. -/
theorem nonempty_equivalence_tensorObj_algebraModules (M : BraidedModTwoCat k C)
    (P Q : SeparableMonad (MonoidalSingleObj C)) :
    Nonempty (Bicategory.Equivalence
      (M.monoidal.tensorObj (algebraModules.{w, v, u} k P) (algebraModules k Q))
      (algebraModules k (algebraProduct P Q))) :=
  extension_tensorObj_algebras M.extension P Q

omit [IsAlgClosed k] [CharZero k] in
/-- The unit of `Mod(C)` is no zero category. -/
theorem exists_not_isZero_unit (M : BraidedModTwoCat k C) :
    ∃ z : M.monoidal.tensorUnit.unit.carrier, ¬ IsZero z := by
  by_contra! h
  exact (isEmpty_deloopingExtension_of_isZero_unit h).false M.extension

end BraidedModTwoCatSanity
