/-
Semisimple four-dimensional theories on homeomorphic closed manifolds.
-/
import Canon.Bordism.SurgerySemisimple.Proofs.Chains
import Canon.Bordism.SurgerySemisimple.Proofs.Components
import Canon.Lemmas.HandleCalculus.Proofs.Wall.HomeoSurgeries
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Inertia.Homeomorph
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Inertia.Surgery

/-!
# Homeomorphic manifolds and semisimple theories

Homeomorphic closed four-manifolds have the same counts, so connected ones become equivalent by
equally many surgeries on circles, and a surgery semisimple theory does not tell them apart.

## Main results

* `BordismB.TQFT.partitionFunction_eq_of_isPlanesStable`: the theorem, given that simply
  connected manifolds are stably sums of planes.
-/

open CategoryTheory MonoidalCategory
open HandleCalculus.Wall (ClosedFour IsPlanesStable hasCounts_iff_of_isSurgeries)

noncomputable section

universe u

namespace BordismB.TQFT

/-- A surgery semisimple theory has the same value on homeomorphic closed oriented manifolds,
given that simply connected manifolds are stably sums of planes. -/
theorem partitionFunction_eq_of_isPlanesStable
    (hps : ∀ (X : ClosedFour) [SimplyConnectedSpace X.carrier], IsPlanesStable X)
    {k : Type u} [Field k] (Z : TQFT 3 (ModuleCat.{u} k)) (hZ : Z.IsSurgerySemisimple)
    (M N : BordismB (𝟙_ (ClosedOrientedManifold 3)) (𝟙_ (ClosedOrientedManifold 3)))
    (h : M.carrier ≃ₜ N.carrier) (hh : M.orientation.HomeomorphPreserves N.orientation h) :
    Z.partitionFunction M = Z.partitionFunction N := by
  refine partitionFunction_eq_of_forall_connected Z (fun X Y hX hY g hg => ?_) M N h hh
  obtain ⟨r, X', Y', hX', hY', he⟩ :=
    HandleCalculus.Wall.exists_isSurgeries_equiv hps
      (hasCounts_iff_of_isSurgeries (fun e => fun {_ _} => e.hasCounts_iff)
        fun e => fun h => h.of_equiv e) X Y
      fun hc => hc.of_homeomorph g hg
  simp only [partitionFunction]
  exact congrArg (fun f : Z.obj (𝟙_ (ClosedOrientedManifold 3)) ⟶ Z.obj _ =>
    ((Functor.LaxMonoidal.ε Z.toFunctor) ≫ f ≫ Functor.OplaxMonoidal.η Z.toFunctor).hom (1 : k))
    (map_eq_of_isSurgeries Z hZ hX' hY' he)

end BordismB.TQFT
