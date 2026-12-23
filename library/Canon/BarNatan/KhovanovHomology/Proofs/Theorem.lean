/-
The integer of a closed surface in four-space, proved.
-/
import Canon.BarNatan.KhovanovHomology.Proofs.Assembly
import Canon.BarNatan.KhovanovHomology.Statements
import Canon.BarNatan.MovieMap.Proofs.Presented
import Canon.Bridge.Proofs.BarNatan.Exist.ThirdPresented
import Canon.Bridge.Proofs.BarNatan.TriangleReadings

/-!
# Khovanov homology and closed surfaces: proof

`BarNatan.exists_natAbs_khovanovHomology_of_closed_surface_proved` proves
`BarNatan.exists_natAbs_khovanovHomology_of_closed_surface`.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

/-- Khovanov homology gives an integer invariant, up to sign, of closed surfaces.

Route: a movie of every surface, which the page takes from Carter and Saito, comes from
`BarNatan.exists_presenting_records`; independence of the movie up to sign (Jacobsson, Khovanov;
Bar-Natan, Theorem 4) is `BarNatan.isFunctorialUpToSign_of_readings`.  The maps of the Reidemeister
moves (Theorem 1) are those of `Canon.LinkHomology.ReidemeisterMove.exists_isFormalMoveMap`.  The
homology of the empty diagram is the integers (`BarNatan.nonempty_homology_zero_iso_int`), so by
`BarNatan.exists_natAbs_khovanovHomology_of_closed_surface_of` the map of a movie multiplies by an
integer, whose absolute value is the invariant.  Departure: Theorem 4 is proved without the movie
moves of Carter and Saito; a surface is cut into small columns over discs, on each of which
Bar-Natan's Lemma 8.6 (`Canon.BarNatan.isDegreeGenerator_of_single`), Lemma 8.7
(`Canon.VirtualTangleDiagram.HasGenerator.moveEquiv`) and Lemmas 8.8 and 8.9
(`Canon.VirtualTangleDiagram.HasGenerator.stripStep`) leave one map up to sign. -/
theorem exists_natAbs_khovanovHomology_of_closed_surface_proved (E : OrientedTangleDiagram [])
    (hc : E.numCrossings = 0) (hl : E.arcs.loops = 0) :
    (∀ so : LinearOrder (Fin E.numCrossings → Bool),
      Nonempty ((khovanovHomology E Fin.instLinearOrder so 0).carrier ≅ ModuleCat.of ℤ ℤ) ∧
      ∀ i : ℤ, i ≠ 0 → Limits.IsZero (khovanovHomology E Fin.instLinearOrder so i).carrier) ∧
    ∀ F₀ F₁ : Knot.Frame E.toCode, ∃ n : Knot.LinkCobordism F₀.link F₁.link → ℕ,
      (∀ (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
          (S : Knot.LinkCobordism F₀.link F₁.link) (m : Movie E E)
          (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
        m.toKnot.Represents F₀ J F₁ S →
          (∀ x, m.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so 0 x =
                (n S : ℤ) • x) ∨
            ∀ x, m.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so 0 x =
                -((n S : ℤ) • x)) ∧
      (∀ S : Knot.LinkCobordism F₀.link F₁.link,
        ∃ (m : Movie E E) (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
          m.toKnot.Represents F₀ J F₁ S) ∧
      ∀ S S' : Knot.LinkCobordism F₀.link F₁.link, S.IsotopicB S' → n S = n S' :=
  exists_natAbs_khovanovHomology_of_closed_surface_of
    (exists_presenting_records fun h => IsPresentedByRecords.of_step h fun _ => trivial)
    (isFunctorialUpToSign_of_readings hasReadings) E hc hl

end BarNatan

end
