/-
The componentwise-signature bordism bicategory, from symmetric monoidal data.
-/
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.MonoidalCells
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.TensorUnion

/-!
# The bicategory of symmetric monoidal data

The objects, the 1-morphisms and the 2-morphisms of the bicategory of the operations are the
cells with bounding manifolds themselves.  Forgetting the bounding manifolds is a strict symmetric
monoidal homomorphism to the oriented bordism bicategory, the tensor product is the disjoint
union, the structure 1-morphisms are products and the structure 2-morphisms have weight zero, so
this is a componentwise-signature bordism bicategory.

## Main definitions

* `BordismPresentation.Signature.bordismBicategory hF`.
-/

open BordismB BordismB.CSig

noncomputable section

namespace BordismPresentation.Signature

variable {O : Operations} {hO : OperationLaws O} {T : CompanionData O}
  {P : ∀ ⦃A B : Obj⦄ ⦃f g : CSig.Hom A B⦄, TwoClass f g → Prop}
  {hP : IsClosedCompanion O T P} {hS : SumLaws O} (hF : IsClosedFamilies hO hP hS)

/-- The componentwise-signature bordism bicategory of the symmetric monoidal data. -/
def bordismBicategory : Bordism.ComponentwiseSignatureBordismBicategory where
  toSymMonBicat := (symMonData hF).toSymMonBicat
  obj := Equiv.refl _
  hom := Equiv.refl _
  hom₂ := Equiv.refl _
  cells := monoidalCells hF
  bicategoryCells := Signature.bicategoryCells hO
  boundSumInl _ _ := Sum.inl
  boundSumInr _ _ := Sum.inr
  obj_tensor a b := isDisjointUnion_sum a.as b.as
  boundTensorInl _ _ := Sum.inl
  boundTensorInr _ _ := Sum.inr
  isTensorUnion := isTensorUnion hF
  productCells := hasProductCells hF
  zeroWeightCells := hasZeroWeightCells (symMonData hF)

end BordismPresentation.Signature

end
