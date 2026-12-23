import Canon.HigherFusion.Condensation.Proofs.Presheaves.EnrichmentSegal
import Canon.HigherFusion.Condensation.Proofs.Restriction.MorphismMaps

/-!
# Composition before as a restriction

## Main results

* `HigherFusion.Condensation.mapsAlongLevels.precomp_forget`: composition with a morphism over the
  base before is restriction of maps along its products with the shapes.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits

universe u

namespace HigherFusion.Condensation

open Canon HigherCat

variable {n : ℕ} {B : MultiSimplicialSpace.{u} (n + 1)} {x x' : Over B} (f : x ⟶ x') (z : Over B)

/-- Composition before at an index is restriction of maps out of the products with the shape. -/
theorem mapsAlongLevels.precomp_forget (k : (MultiSimplex n)ᵒᵖ) :
    (mapsAlongLevels.precomp f z).app k ≫ mapsAlongForget x z k =
      mapsAlongForget x' z k ≫ mapSpace.precomp
        (f.left ▷ mapSpace.uliftCorep (op ((zeroFirst n).obj k.unop))) z.left := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun g => ?_
  refine NatTrans.ext (funext fun j => SSet.hom_ext fun m => ?_)
  ext a
  rfl

end HigherFusion.Condensation
