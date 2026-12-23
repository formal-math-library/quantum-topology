/-
Restrictions of once-extended theories with values in Morita or completed linear bicategories.
-/
import Canon.Bordism.StablyDiffeomorphic.Proofs.Dualizable.Surface
import Canon.Bordism.StablyDiffeomorphic.Proofs.Puncture.Extendable
import Canon.Lemmas.HandleCalculus.Dualizable.RegularAlg2
import Canon.Lemmas.HandleCalculus.Dualizable.RegularCompleted

/-!
# Once-extendable theories are semisimple

Every closed surface is fully dualizable in the bordism bicategory, so the endomorphisms of the
1-cells into its value have generalised inverses, in the Morita bicategory of algebras and in
completed linear categories.  So the restrictions of once-extended theories with these values are
semisimple.

## Main results

* `BordismB.TQFT.isSemisimple_of_alg2`, `BordismB.TQFT.isSemisimple_of_completed`.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory

noncomputable section

namespace BordismB

namespace TQFT

variable {k : Type u} [Field k] {Z : TQFT 3 (ModuleCat.{u} k)}

/-- Once-extendable theories with values in the Morita bicategory are semisimple. -/
theorem isSemisimple_of_alg2
    (hZ : HandleCalculus.IsOnceExtendable Z (Morita.Alg2.symMonBicat.{u} (k := k))) :
    Z.IsSemisimple :=
  isSemisimple_of_isOnceExtendable hZ fun T b F R =>
    (HandleCalculus.dualIf_obj_closedManifold T b).exists_genInverse_alg2 F R

/-- Once-extendable theories with values in completed linear categories are semisimple. -/
theorem isSemisimple_of_completed (V : HandleCalculus.CompletedTensor.CompletedSymMonBicat k)
    (hZ : HandleCalculus.IsOnceExtendable Z V.toSymMonBicat) : Z.IsSemisimple :=
  isSemisimple_of_isOnceExtendable hZ fun T b F R =>
    (HandleCalculus.dualIf_obj_closedManifold T b).exists_genInverse_completed F R

end TQFT

end BordismB

end
