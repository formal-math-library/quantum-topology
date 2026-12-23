/-
Round discs on the surface of a gluing pattern.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.ReadingUniversal
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.PatternModel

/-!
# The round discs of the surface of a gluing pattern

The map of the round discs of a gluing pattern induces equivalences of fundamental groupoids in
every arity, as an instance.
-/

open CategoryTheory Limits MonoidalCategory
open PrTensor

noncomputable section

namespace FactorizationHomology.Bridge

universe u

open DiskFunctor

variable {n : ℕ} (P : Surface.GluingPattern n)

instance isEquivalence_roundMap_toMap (r : ℕ) :
    (FundamentalGroupoid.map
      ((DiscSystem.roundMap (ofPattern P).orientation (planeDevelop P)).toMap r)).IsEquivalence :=
  DiscSystem.isEquivalence_roundMap P r

end FactorizationHomology.Bridge

end
