/-
The brackets of composite tangle diagrams over `Cob³•/l` are the glued brackets of the pieces.
-/
import Canon.BarNatan.DotlKob
import Canon.BarNatan.DotlOperation
import Canon.Lemmas.BarNatan.DottedBracketOperation
import Canon.Lemmas.BarNatan.DottedUngradedMorphism

/-!
# Gluing the brackets of tangle diagrams over `Cob³•/l`

The bracket of a crossing, read over `Cob³•/l`, is its saddle between its two smoothings.
Gluing such brackets along a planar arc diagram gives the bracket of the glued tangle diagram:
the cube of saddles with its signs.

## Main result

* `BarNatan.PlanarArcDiagram.nonempty_toKobDotl_bracket_wireActOriented_iso`.
-/

open CategoryTheory

namespace BarNatan

/-- **The bracket of a composite tangle diagram over `Cob³•/l`**: for an oriented planar arc
diagram `D` and oriented tangle diagrams `T i` that fit its holes, the Khovanov bracket of the
composite, read over `Cob³•/l`, is isomorphic to the complex that `D` makes of the brackets of
the pieces read over `Cob³•/l`. -/
theorem PlanarArcDiagram.nonempty_toKobDotl_bracket_wireActOriented_iso (R : Type) [CommRing R]
    {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}
    (D : PlanarArcDiagram (Fin d) (fun i => (ss i).length) s.length)
    (hO : D.toArcDiagram.IsOrientedBy ss s) (T : ∀ i, OrientedTangleDiagram (ss i))
    (lo : LinearOrder (D.toArcDiagram.wireActOriented D.planar hO T).Crossing)
    (so : LinearOrder (D.toArcDiagram.wireActOriented D.planar hO T).State)
    (lo' : ∀ i, LinearOrder (T i).Crossing) (so' : ∀ i, LinearOrder (T i).State) :
    Nonempty ((toKobDotl R s.length).obj
        (khovanovBracket (D.toArcDiagram.wireActOriented D.planar hO T) lo so) ≅
      D.dotlComplexOp fun i =>
        (toKobDotl R (ss i).length).obj (khovanovBracket (T i) (lo' i) (so' i))) := by
  obtain ⟨a⟩ := D.toArcDiagram.nonempty_dottedKhovanovComplex_wireActOriented_iso R D.planar hO T
    lo so lo' so'
  obtain ⟨b⟩ := D.toArcDiagram.nonempty_forget_dottedComplexOp_iso R D.planar
    fun i => dottedKhovanovComplex R (T i) (lo' i) (so' i)
  have hF := D.toArcDiagram.isSlotAdditive_dotCobLift R D.planar
  have hop : IsSlotAdditive (D.toArcDiagram.dotlOp (R := R) D.planar) :=
    fun _ _ f i g h => D.toArcDiagram.dotlMap_update_add R D.planar f i g h
  exact ⟨(forgetDottedKhovanovComplexIso R _ lo so).symm ≪≫
    (komMapMat (ShiftedDotted.forget R s.length)).mapIso a ≪≫ b ≪≫
    complexOperationIso hF (fun i => forgetDottedKhovanovComplexIso R (T i) (lo' i) (so' i)) ≪≫
    complexOperationCongr hF hop (NatIso.ofComponents (fun _ => Iso.refl _) fun {X Y} f =>
      (Category.comp_id _).trans ((D.toArcDiagram.dotlMap_eq_dotCobLift_map R D.planar f).symm.trans
        (Category.id_comp _).symm)) _⟩

end BarNatan
