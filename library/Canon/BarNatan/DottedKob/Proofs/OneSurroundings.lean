/-
The surroundings of tangles that functoriality up to sign needs.
-/
import Canon.BarNatan.DottedKob.Proofs.Functoriality
import Canon.BarNatan.DottedKob.Proofs.Tangles
import Canon.BarNatan.MovieMap.Proofs.EulerRealized
import Canon.Bridge.Proofs.BarNatan.TriangleReadings

/-!
# One surroundings is enough

Movies of tangle diagrams can be placed into all link diagrams.  For functoriality up to sign over
dotted cobordisms one of these is enough, in which the mirror image of the first tangle diagram
joins the ends.
-/

open CategoryTheory

namespace BarNatan

/-- **Functoriality up to sign for tangles, from one surroundings.**  If two movies of tangle
diagrams, placed next to the mirror image of their first diagram, whose ends are joined to theirs,
present isotopic link cobordisms, then their chain maps over dotted cobordisms are homotopic up to
sign. -/
theorem exists_homotopy_of_mirrored (R : Type) [CommRing R] {s : List Bool}
    {X Y : OrientedTangleDiagram s} {m m' : TangleMovie X Y}
    (h : ∀ M M' : TangleMovie ((mirroredContext X).fill X) ((mirroredContext X).fill Y),
      (mirroredContext X).IsPlaced m M → (mirroredContext X).IsPlaced m' M' → M.AreIsotopic M')
    (so : ∀ Z : OrientedTangleDiagram s, LinearOrder (Fin Z.numCrossings → Bool)) :
    ∃ ε : ℤˣ, Nonempty (Homotopy
      (((Cob3l.toDotted R s.length).mapMat_.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (m.map so).hom)
      (ε • ((Cob3l.toDotted R s.length).mapMat_.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (m'.map so).hom)) := by
  have hfun := toDotted_movie_map_functorial R (isFunctorialUpToSign_of_readings hasReadings)
    fun _ _ F₀ F₁ S m J h => m.eulerDegree_eq_eulerCharacteristic_of_represents F₀ J F₁ S h
  rcases toDotted_tangleMovie_map_functorial R
    (fun so _ _ _ _ _ _ _ _ _ _ hM hM' hS => (hfun so _ _ _ _ _ _ _ _ _ _ hM hM').2 hS) h so with
    h | h
  · exact ⟨1, by rwa [one_smul]⟩
  · exact ⟨-1, by rwa [Units.neg_smul, one_smul]⟩

end BarNatan
