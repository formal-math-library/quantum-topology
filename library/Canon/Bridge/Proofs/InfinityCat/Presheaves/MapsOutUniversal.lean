import Canon.Bridge.Proofs.InfinityCat.Presheaves.PrecomposedEdgeUniversal
import Canon.Bridge.Proofs.InfinityCat.Presheaves.StrictPointsTriangle
import Canon.Lemmas.InfinityCat.CoherentMapsOut
import Canon.Lemmas.InfinityCat.KanNerveConstColimit
import Canon.Lemmas.InfinityCat.MapsOutUniversal

/-!
# The maps out of an object as points of spaces

For a simplicial category with Kan mapping objects the maps between two objects are weakly
equivalent to the maps from the point to the space of these maps.

See more: Lurie, *Higher topos theory*, Proposition 5.1.3.1.

## Main results

* `CoherentNerve.isWeakEquivalence_mapsOutPoint`
-/

universe v

open CategoryTheory MonoidalCategory Simplicial Opposite SimplicialCategory SSet InfinityCat
open CartesianMonoidalCategory (fst snd lift)

noncomputable section

namespace CoherentNerve

variable {C : Type (v + 1)} [Category.{v} C] [SimplicialCategory C]
  [∀ X Y : C, KanComplex (sHom X Y)] (V : C)

local instance : ∀ c, Unique (DiscretePoints.ptKan.{v}.obj.obj c) :=
  fun _ => SSet.stdSimplex.objEquiv.unique

/-- Simplices of maps out of an object are the points of their spaces. -/
theorem isWeakEquivalence_mapsOutPoint (S : C) :
    Canon.IsWeakEquivalence (liftedMap (mapsOutFunctor V) V S ≫
      liftedPrecomp (mapsOutPoint V DiscretePoints.ptKan.{v}) ((mapsOutFunctor V).obj S)) := by
  have : IsIso (liftedMap (mapsOutFunctor V) V S ≫
      liftedPrecomp (mapsOutPoint V DiscretePoints.ptKan.{v}) ((mapsOutFunctor V).obj S)) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro d
    rw [isIso_iff_bijective]
    refine ⟨fun f g h => ULift.ext _ _ ?_, fun w => ?_⟩
    · exact (pointValue_mapsOutPoint V f.down).symm.trans
        ((congrArg SSet.pointValue (congrArg ULift.down h)).trans (pointValue_mapsOutPoint V g.down))
    · let x : (sHom V S).obj d :=
        SSet.pointValue (Z := DiscretePoints.ptKan.{v}.obj) (X := sHom V S) w.down
      refine ⟨ULift.up x, ULift.ext _ _ ?_⟩
      refine Eq.trans (SSet.pointSimplex_pointValue (Z := DiscretePoints.ptKan.{v}.obj) _).symm
        (Eq.trans (congrArg SSet.pointSimplex ?_) (SSet.pointSimplex_pointValue _))
      exact pointValue_mapsOutPoint V x
  exact Canon.IsWeakEquivalence.of_isIso _

end CoherentNerve
