/-
Semisimple four-dimensional theories do not see exotic smooth structures.
-/
import Canon.Bordism.StablyDiffeomorphic.Proofs.SemisimpleInvariance
import Canon.Bordism.SurgerySemisimple.Proofs.Components
import Canon.Bordism.SurgerySemisimple.Statements
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.Main

/-!
# Semisimple theories do not see exotic smooth structures

* `BordismB.TQFT.partitionFunction_eq_of_homeomorphPreserves_proved`: a semisimple theory has the
  same value on homeomorphic closed 4-manifolds.
-/

open CategoryTheory MonoidalCategory

universe u

namespace BordismB

namespace TQFT

/-- **Semisimple theories do not see exotic smooth structures.**

Route: as in the source, by Gompf's theorem that homeomorphic closed 4-manifolds are stably
diffeomorphic (`HandleCalculus.Gompf.isStablyDiffeomorphic_of_homeomorphPreserves`) and the
invariance of semisimple theories under that relation
(`map_eq_of_isStablyDiffeomorphic_of_hasSemisimpleFusionAlgebra`).  Manifolds which are not
connected go component by component (`partitionFunction_eq_of_forall_connected`).  Departures: the
theory is not split into indecomposable ones, multiplicative under sums; instead `S² × S²` without
two balls has a bijective value (`exists_bijective_twicePunctured_sphereProduct`), which cancels.
Gompf's theorem is proved without smoothing theory: a map close to the homeomorphism is made a local
diffeomorphism over the skeleta of a triangulation. -/
theorem partitionFunction_eq_of_homeomorphPreserves_proved {k : Type u} [Field k] [IsAlgClosed k]
    (Z : TQFT 3 (ModuleCat.{u} k)) (hZ : Z.IsSemisimple)
    (M N : BordismB (𝟙_ (ClosedOrientedManifold 3)) (𝟙_ (ClosedOrientedManifold 3)))
    (h : M.carrier ≃ₜ N.carrier) (hh : M.orientation.HomeomorphPreserves N.orientation h) :
    Z.partitionFunction M = Z.partitionFunction N := by
  refine partitionFunction_eq_of_forall_connected Z (fun X Y _ _ g hg => ?_) M N h hh
  unfold partitionFunction
  rw [map_eq_of_isStablyDiffeomorphic_of_hasSemisimpleFusionAlgebra Z hZ.2 X Y
    (HandleCalculus.Gompf.isStablyDiffeomorphic_of_homeomorphPreserves g hg)]

end TQFT

end BordismB
