/-
A product on the fibrant model with a strict unit on the right.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.BarResolution.TwoModules
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.PairProduct

/-!
# A strictly unital product

The product of a pair in the fibrant model is homotopic to one for which a given point in the
component of a unit is a strict unit on the right: pairing with the point is homotopic to the
identity, and the pairs with the point are a retract of all pairs, so the homotopy extends.

## Main results

* `HigherFusion.exists_unitalPairProduct`: the product.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading
open CobordismProgram TensorCat HigherFusion.BarResolution

noncomputable section

namespace HigherFusion

/-- **A product with a strict unit on the right** at a point in the component of a unit. -/
theorem exists_unitalPairProduct {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hD : IsSymmetricMonoidalComplete D) {u₀ : (D.obj (1 : ℕ)).Obj}
    {u : (fibrantModel (D.obj (1 : ℕ))).Obj} (hu : IsUnitObj D u₀)
    (h : SSet.π₀.mk u = SSet.π₀.mk (objMap (toFibrantModel (D.obj (1 : ℕ))) u₀)) :
    ∃ G : fibrantModel (D.obj (1 : ℕ)) ⊗ fibrantModel (D.obj (1 : ℕ)) ⟶
        fibrantModel (D.obj (1 : ℕ)),
      lift (𝟙 _) (toPointShape _ ≫ pointMap (fibrantModel (D.obj (1 : ℕ))) u) ≫ G = 𝟙 _ ∧
      SSet.π₀.mk (coherentNat.ofNatTrans (segalPairToModels D ≫ G)) =
        SSet.π₀.mk (coherentNat.ofNatTrans
          (D.map foldMorphism ≫ toFibrantModel (D.obj (1 : ℕ)))) := by
  obtain ⟨G, hG⟩ := exists_pairProduct hD
  let i := lift (𝟙 (fibrantModel (D.obj (1 : ℕ))))
    (toPointShape _ ≫ pointMap (fibrantModel (D.obj (1 : ℕ))) u)
  have : IsSplitMono i := .mk' ⟨fst _ _, lift_fst _ _⟩
  have hi : SSet.π₀.mk (coherentNat.ofNatTrans (i ≫ G)) =
      SSet.π₀.mk (coherentNat.ofNatTrans (𝟙 _)) :=
    π₀_mk_lift_const_pairProduct hD hG _ _ hu (π₀_constDiagram_congr h)
  obtain ⟨G', hG', hh⟩ := exists_extension_of_homotopic i
    (isInjectivelyFibrant_fibrantModel (hD.2 (1 : ℕ))) G _ hi
  refine ⟨G', hG', ?_⟩
  have e := congrArg (SSet.mapπ₀ (coherentNat.precomp (segalPairToModels D) _)) hh
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, coherentNat.precomp_ofNatTrans,
    coherentNat.precomp_ofNatTrans] at e
  exact e.trans hG

end HigherFusion

end
