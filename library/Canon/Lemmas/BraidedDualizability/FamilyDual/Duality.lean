/-
Families of vector spaces indexed by a type are their own dual.
-/
import Canon.BraidedDualizability.TensDuality
import Canon.Lemmas.BraidedDualizability.FamilyDual.Externals

/-!
# The self-duality of families of vector spaces

`FamilyDual.famTensDuality k I`: the tensor category of families of vector spaces indexed by
`I`, a product of copies of `Vect`, is its own dual through the families on the diagonal.
-/

namespace BraidedDualizability.FamilyDual

open CategoryTheory PrTensor

universe u

variable (k : Type u) [Field k] (I : Type u)

attribute [local instance] famPreadditive famLinear

/-- The families indexed by `I` are their own dual: the evaluation and the coevaluation are
the families indexed by `I`, acted on through the diagonal of `I × I`. -/
noncomputable def famTensDuality : TensDuality (famTens k I) (famTens k I) where
  prod := famTens k (I × I)
  prodPresentation := famProduct (Equiv.refl _)
  prod' := famTens k (I × I)
  prodPresentation' := famProduct (Equiv.refl _)
  ev := famEv k I
  coev := famCoev k I
  zigzag := ⟨_, famProduct (Equiv.refl _), famProduct (tripleLeft I), famUnitRight k I,
    famUnitLeft k I, zigzagFirst k I, zigzagSecond k I, BimodCatB.regular (famTens k I),
    isAssociatedProduct_famTensor (fun w : I × (I × I) => w.1) (fun w => w.2.1) (fun w => w.2.2),
    isRightUnitProduct_famTensorRight, isLeftUnitProduct_famTensorLeft,
    ⟨externalFirst k I⟩, ⟨externalSecond k I⟩, ⟨diagComposite k I⟩,
    ⟨Bicategory.Equivalence.id _⟩⟩
  zigzag' := ⟨_, famProduct (reverseRight I), famProduct (reverseLeft I), famUnitRight k I,
    famUnitLeft k I, zigzagFirst k I, zigzagSecond k I, BimodCatB.regular (famTens k I),
    isAssociatedProduct_famTensor (fun w : I × (I × I) => w.2.2) (fun w => w.2.1) (fun w => w.1),
    isRightUnitProduct_famTensorRight, isLeftUnitProduct_famTensorLeft,
    ⟨externalFirstReverse k I⟩, ⟨externalSecondReverse k I⟩, ⟨diagComposite k I⟩,
    ⟨Bicategory.Equivalence.id _⟩⟩

end BraidedDualizability.FamilyDual
