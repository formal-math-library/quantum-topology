import Canon.CobordismSingularities.Proofs.Structured.Assembly.DatumSquare
import Canon.CobordismSingularities.Proofs.Structured.Assembly.ProductLift
import Canon.CobordismSingularities.Structured.Proofs.Collar.CollarLiftsOfDatum
import Canon.CobordismSingularities.Structured.Proofs.Excision.Comparison.ConfigSmoothingOfDatum

/-!
# The square of the products from the lifts of a datum

The lifts of configurations of the point and smoothed frames to the collar families of a datum
form a cocartesian square and families of configurations of the datum can be smoothed.  As the
encoded products with free boundary are these lifts of the suspended bordisms, the products with
smoothed fibres form one as well.

## Main results

* `CobordismSingularities.Structured.isCocartesianFor_datum_products_bord`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Topology HigherCat HigherBord
open CobordismLow (PairOrbit.map PairOrbit.desc)
open CobordismLow.Local
open CobordismSingularities.Collar

noncomputable section

namespace CobordismSingularities.Structured

variable {n k : ℕ} (X : StructuredSingularityDatum n (k + 1))
  [∀ j, T2Space (X.bundle j).Base]
  [CWComplex (univ : Set (X.bundle (Fin.last k).succ).Base)]
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- **The square of orbits of the products is cocartesian** for symmetric monoidal complete
targets with duals. -/
theorem isCocartesianFor_datum_products_bord (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) :
    IsCocartesianFor C
      (PairOrbit.desc (F := framedSuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _)
        (F' := Functor.uncurry.obj X.below.bord) X.product.1.app X.product_natural
        X.product_invariant)
      (PairOrbit.map (G := orthogonalSing (n - (k + 1))) (suspendedInclusion X)
        (𝟙 X.smoothFrames))
      (Functor.uncurry.map X.inclusion)
      (PairOrbit.desc (F := boundarySuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _)
        (F' := Functor.uncurry.obj X.bord) X.productBdry X.productBdry_natural
        X.productBdry_invariant) :=
  have hn : n = n - (k + 1) + 1 + k := by have := X.length_eq; omega
  isCocartesianFor_datum_products X hC hD (Excision.hasConfigSmoothing_ofShape X) hn
    (X.length_le : k + 1 ≤ n)
    (topCollarLowerLift_homOfLE X).symm (isCocartesianFor_topCollarLifts X hC hD)
    (encodeConfig_productBdry_eq_collarLift X hn (hasRecordedFamilies_ofShape X))

end CobordismSingularities.Structured
