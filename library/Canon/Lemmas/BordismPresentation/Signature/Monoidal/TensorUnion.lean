/-
The tensor product of the signature bordism bicategory is the disjoint union.
-/
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.SymMon
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.Union

/-!
# The tensor product is the disjoint union

In the symmetric monoidal bicategory with bounding manifolds the tensor product of objects, of
1-cells and of 2-cells is the disjoint union, by the inclusions of the two summands, and the
structure 1-cells are products read through the canonical maps of summands.

## Main results

* `BordismPresentation.Signature.isTensorUnion hF`.
* `BordismPresentation.Signature.hasProductCells hF`.
-/

open CategoryTheory Bicategory BordismB BordismB.CSig
open scoped CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Signature

variable {O : Operations} {hO : OperationLaws O} {T : CompanionData O}
  {P : ∀ ⦃A B : Obj⦄ ⦃f g : CSig.Hom A B⦄, TwoClass f g → Prop}
  {hP : IsClosedCompanion O T P} {hS : SumLaws O} (hF : IsClosedFamilies hO hP hS)

/-- The tensor product of 1-cells and of 2-cells is the disjoint union. -/
theorem isTensorUnion :
    CSig.IsTensorUnion (symMonData hF).toSymMonBicat (fun a => a.as) (fun f => f) (fun η => η)
      (fun _ _ => Sum.inl) (fun _ _ => Sum.inr) (fun _ _ => Sum.inl) (fun _ _ => Sum.inr)
      (fun _ _ => Sum.inl) (fun _ _ => Sum.inr) :=
  ⟨fun f g => isDisjointUnion_homSum f g, fun η θ => isDisjointUnion_classSum η θ⟩

/-- The associator, the unitors and the symmetry are products. -/
theorem hasProductCells :
    CSig.HasProductCells (symMonData hF).toSymMonBicat (fun a => a.as) (fun f => f)
      (fun _ _ => Sum.inl) (fun _ _ => Sum.inr) :=
  ⟨fun a b c => ⟨⟨_, TightMap.isSummandMatch_sumAssoc a.as b.as c.as, T.isProductOver_data _⟩,
      ⟨_, TightMap.isSummandMatch_sumAssoc_symm a.as b.as c.as, T.isProductOver_data _⟩⟩,
    fun a => ⟨⟨_, TightMap.emptySum_inr a.as, T.isProductOver_data _⟩,
      T.isProductOver_data (TightMap.emptySum a.as).symm⟩,
    fun a => ⟨⟨_, TightMap.sumEmpty_inl a.as, T.isProductOver_data _⟩,
      T.isProductOver_data (TightMap.sumEmpty a.as).symm⟩,
    fun a b => ⟨⟨_, TightMap.isSummandSwap_sumComm a.as b.as, T.isProductOver_data _⟩,
      ⟨_, TightMap.isSummandSwap_sumComm_symm a.as b.as, T.isProductOver_data _⟩⟩⟩

end BordismPresentation.Signature

end
