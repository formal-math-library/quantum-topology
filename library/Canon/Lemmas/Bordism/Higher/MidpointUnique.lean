import Canon.Lemmas.Bordism.Higher.ObjectPath

/-!
# The functor that reads off midpoint fibres is unique

Any two functors on the homotopy category of the bordisms cut along one direction that send objects
to their fibres and arrows to their slabs are isomorphic: they agree on arrows, and the paths of
objects, which also give morphisms of the homotopy category, are composites of arrows and inverses
of arrows.

## Main results

* `HigherBord.IsMidpointFibreFunctor.nonempty_iso`: two such functors are isomorphic.
-/

open CategoryTheory HigherCat

namespace HigherBord

variable {k : ℕ} {F F' : hoCat (OneBord k) ⥤ Unoriented.BordismB.ClosedManifold k}

/-- Every functor that reads off fibres and slabs is the functor of the values. -/
theorem IsMidpointFibreFunctor.nonempty_iso_edgeValues (h : IsMidpointFibreFunctor k F) :
    Nonempty (F ≅ (OneBord.edgeValues k).functor) := by
  obtain ⟨j, hj, hslab⟩ := h.exists_slab
  obtain ⟨η, hη⟩ := (isMidpointFibreFunctor_edgeValues k).sendsToEmbeddedCopies
    (OneBord.edgeValues k).functor.rightUnitor
  exact hoCat.nonempty_iso_of_edges (fun x => η _ x (j x) (hj x))
    (fun x x' a hs ht => hη _ _ _ x x' a hs ht _ _ (hj x) (hj x') (hslab x x' a hs ht))
    OneBord.exists_eqvGen_isMovedTo

/-- **Reading off fibres and slabs is unique**, up to isomorphism. -/
theorem IsMidpointFibreFunctor.nonempty_iso (h : IsMidpointFibreFunctor k F)
    (h' : IsMidpointFibreFunctor k F') : Nonempty (F ≅ F') := by
  obtain ⟨φ⟩ := h.nonempty_iso_edgeValues
  obtain ⟨φ'⟩ := h'.nonempty_iso_edgeValues
  exact ⟨φ ≪≫ φ'.symm⟩

end HigherBord
