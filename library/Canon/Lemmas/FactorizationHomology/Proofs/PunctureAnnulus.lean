import Canon.FactorizationHomology.MarkedPointModule.Proofs
import Canon.Lemmas.Links2.Proofs.FactorizationHomology.BoundaryAction
import Canon.Lemmas.PrTensor.RelativeUnit
import Canon.Published3.Category.RegularBraidedModule

/-!
# The monodromy round a puncture is the loop of an action of the annulus

Let `x` be a point of a closed surface.  The monodromy round `x` on the factorization homology of
the complement of `x` obeys the laws of a disc that goes once round the annulus.

## Main results

* `FactorizationHomology.IsPunctureMonodromyOf.isAnnulusModule`.
-/

universe w

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalRightAction PrTensor
  InfinityCat
open FactorizationHomology.Bridge (leftActionOfRight)

namespace FactorizationHomology

-- the morphisms of simplicial sets as in the statement, whatever the imports
attribute [local instance 10000] CategoryStruct.toQuiver

attribute [local instance] leftActionOfRight

/-- **The annulus acts on the value of a punctured surface, with the monodromy as its loop.**  Let
`Γ` be the monodromy round the point `x` of a closed connected surface, on the module category
`M = ∫_{S ∖ x} A`.  Then its inverse obeys the laws (3.4) and (3.5) of Proposition 3.10 of Ben-Zvi,
Brochier and Jordan, by which `M` is a module category over the category `∫_Ann A` of the annulus in
which a disc that goes once round the annulus acts by the inverse of `Γ`. -/
theorem IsPunctureMonodromyOf.isAnnulusModule {k : Type w} [Field k] {A : Pr.{w, w, w+1} k}
    [IsLocallyFinitelyPresentable.{w} A.carrier] [MonoidalCategory A.carrier]
    [BraidedCategory A.carrier] [Pr.IsTensorCategory k A] [HasCoequalizers A.carrier]
    [∀ X : A.carrier, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : A.carrier, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
    [LFPCat.IsTensorCategory (⟨⟨A.carrier⟩⟩ : LFPCat.{w, w, w+1} k)]
    (habelian : Nonempty (Abelian A.carrier))
    (hrigid : LFPCat.IsRigid (⟨⟨A.carrier⟩⟩ : LFPCat.{w, w, w+1} k))
    {S : Surface.{w + 1} false} [CompactSpace S] [ConnectedSpace S]
    [BoundarylessManifold S.corners S] {e : Surface.plane.{w + 1} false ⟶ S}
    {S' : Surface.{w + 1} false} {j : S' ⟶ S} {c : Surface.plane.{w + 1} false ⟶ S'}
    {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k} {M : Pr.{w, w, w+1} k}
    [MonoidalRightAction A.carrier M.carrier]
    {Γ : ∀ (m : M.carrier) (a : A.carrier), m ⊙ᵣ a ≅ m ⊙ᵣ a}
    (hΓ : IsPunctureMonodromyOf 𝔽 e j c A M Γ) :
    Supplements.IsAnnulusModule fun (a : A.carrier) (m : M.carrier) => (Γ m a).symm := by
  obtain ⟨⟨θ, hM⟩, hc, -⟩ := id hΓ
  obtain ⟨O, hO⟩ := Published2.Links.FactorizationHomology.exists_isDistinguishedObject hM
  obtain ⟨-, ⟨F⟩, h⟩ := nonempty_end_linearEquiv_reduction_proved A habelian hrigid θ
    hM.1.1.2.1 S e S' j c hc
  obtain ⟨_, μ, -, -, h⟩ := h F 𝔽 M O Γ hM hO hΓ
  have := Pr.RelativeUnit.isRightModuleCategory_self (k := k) (A := A)
  obtain ⟨⟨D, T, hT⟩, -⟩ := h A (Published3.regularBraidedModule A.carrier)
  exact hT.1

end FactorizationHomology
