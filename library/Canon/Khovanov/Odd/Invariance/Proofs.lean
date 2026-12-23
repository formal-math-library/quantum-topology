/-
Odd Khovanov homology is an invariant of oriented links: proof.
-/
import Canon.Khovanov.Odd.Invariance.Statements
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.Khovanov.Odd.DifferentialSquare
import Canon.Lemmas.Khovanov.Odd.EdgeDegree
import Canon.Lemmas.Khovanov.Odd.LinkInvariance
import Canon.Lemmas.Khovanov.Odd.TypeAssignments

/-!
# Proof that odd Khovanov homology is a link invariant

The cube of a diagram has well-defined edge maps, four types of faces and signs of both types;
diagrams of isotopic links are joined by moves, and each move preserves the homology.
-/

open scoped Manifold

namespace OddKhovanov

/-- **Odd Khovanov homology is a link invariant**, proved.

Route: the collapse of a split has the transfer as a section
(`OddKhovanov.transferHom_transferHom`), the split map does not depend on the preimage
(`OddKhovanov.edgeMap_collapseHom_of_isSplit`), every face has one of the four types and those of
types X and Y vanish (`OddKhovanov.face_type`), and signs of either type exist
(`OddKhovanov.exists_isTypeXAssignment`, `OddKhovanov.exists_isTypeYAssignment`).  Departure: the
source shows that the obstruction is a cocycle by inspecting the cubes of dimension three and
uses that the cube is contractible; here the signs are written down from the regions of a
checkerboard colouring (`KhovanovOdd.exists_edgeSigns`).  Two diagrams of isotopic links are
joined by Reidemeister moves (`Diagram.PD.IsDiagramOfSphere.planarChain_of_isotopic`), and the
homology does not depend on arrows, signs and type (`KhovanovOdd.nonempty_pointHomology_equiv`)
or on the first two moves (`KhovanovOdd.isPointRelated_of_orientedCurl`,
`KhovanovOdd.isPointRelated_of_orientedBigon`), by the cancellations of the source in a model on
the arcs (`OddKhovanov.exists_pointHomology_of_isAnticommuting`, which serves for arbitrary
anticommuting signs).  Departure: for the third move the
source contracts the cubes of both sides to one complex; here a bigon is added and the eight
cancelling families of the lens that it forms are removed
(`KhovanovOdd.isPointRelated_triangle`). -/
theorem nonempty_homology_addEquiv_of_isDiagramOfSphere_proved (n : ℕ)
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    (∀ (D : Diagram.PD) (o : D.Orientation) (a : Arrows D),
      (∀ (e : Edge D) (h : e.IsSplit), Function.Surjective (collapseHom ℤ e h) ∧
        ∀ ω', edgeMap ℤ a e (collapseHom ℤ e h ω') = splitDifference ℤ a e * ω') ∧
      (∀ f : Face D, IsTypeA a f ∨ IsTypeC a f ∨ IsTypeX a f ∨ IsTypeY a f) ∧
      (∀ f : Face D, IsTypeX a f ∨ IsTypeY a f → f.path ℤ a = 0 ∧ f.path' ℤ a = 0) ∧
      (∃ ε, IsTypeXAssignment a ε) ∧ (∃ ε, IsTypeYAssignment a ε) ∧
      ∀ ε, IsTypeXAssignment a ε ∨ IsTypeYAssignment a ε →
        differential ℤ a ε ∘ₗ differential ℤ a ε = 0 ∧
          ∀ i j : ℤ, (chainPiece ℤ D o i j).map (differential ℤ a ε) ≤
            chainPiece ℤ D o (i + 1) j) ∧
    (∃ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o L) ∧
    ∀ L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n, L.IsotopicB L' →
      ∀ (D D' : Diagram.PD) (o : D.Orientation) (o' : D'.Orientation),
        D.IsDiagramOfSphere o L → D'.IsDiagramOfSphere o' L' →
          ∀ (a : Arrows D) (a' : Arrows D') (ε : Edge D → ℤˣ) (ε' : Edge D' → ℤˣ),
            IsTypeXAssignment a ε ∨ IsTypeYAssignment a ε →
              IsTypeXAssignment a' ε' ∨ IsTypeYAssignment a' ε' →
                ∀ i j : ℤ,
                  Nonempty (homology ℤ D o a ε i j ≃+ homology ℤ D' o' a' ε' i j) := by
  exact ⟨fun D o a => ⟨fun e he => ⟨fun ω => ⟨transferHom ℤ D e.source e.target ω,
        (transferHom_transferHom (fun _ _ h => dartCircle_of_split e.2 he h) ω).trans
          (by rw [transferHom_self]; rfl)⟩,
      edgeMap_collapseHom_of_isSplit a e he⟩, fun f => (face_type a f).1,
      fun f => (face_type a f).2,
      exists_isTypeXAssignment a, exists_isTypeYAssignment a, fun ε hε =>
        ⟨KhovanovOdd.differential_comp_differential
          (isAnticommuting_of_isTypeXAssignment_or_isTypeYAssignment hε),
          KhovanovOdd.map_differential_chainPiece_le o a ε⟩⟩,
    Diagram.PD.exists_isDiagramOfSphere_link L, fun L' h D D' o o' hD hD' a a' ε ε' hε hε' i j =>
      (KhovanovOdd.nonempty_homologyEquiv_of_isDiagramOfSphere ℤ h hD hD'
        (isAnticommuting_of_isTypeXAssignment_or_isTypeYAssignment hε)
        (isAnticommuting_of_isTypeXAssignment_or_isTypeYAssignment hε') i j).map
        LinearEquiv.toAddEquiv⟩

end OddKhovanov
