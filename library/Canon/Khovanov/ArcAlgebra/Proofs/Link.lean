/-
The complex of a link diagram is the Khovanov complex: proof.
-/
import Canon.Khovanov.ArcAlgebra.Statements
import Canon.Lemmas.FurtherTheory.CircleTheory.ResolutionSpace
import Canon.Lemmas.Khovanov.ArcAlgebra.ArcAlgebraZero
import Canon.Lemmas.Khovanov.ArcAlgebra.LinkTangleComplex
import Canon.Lemmas.Khovanov.ChainHomology
import Canon.Lemmas.Khovanov.PieceComplex
import Canon.Lemmas.Reidemeister.Assembly

/-!
# The complex of a link diagram: proof

The summands of the complex of a link diagram viewed as a tangle diagram are spanned by the
enhanced states, the saddles have the matrices of Khovanov's edge maps, and the sign of the shift
is removed by a change of sign in each degree.
-/

open CategoryTheory TangleB RightGradedModuleCat

namespace KhovanovArc

/-- **The complex of a link diagram is the Khovanov complex**, proved.

Route: `H⁰` has one basis vector (`KhovanovArc.arcAlgebraZeroEquiv`); the group of a resolution
is the tensor power over its circles, read on the basis of labellings
(`FurtherTheory.CircleTheory.exists_resolution_equiv`); the complex is bounded
(`KhovanovArc.isZero_tangleComplex_X`); in each internal degree it is Khovanov's complex
(`KhovanovArc.nonempty_linkTangleComplex_iso`, with the saddle maps compared by
`KhovanovArc.saddleCoeff_ofLinkCode`); the homology of Khovanov's complex is the homology of the
bracket (`KhovanovB.exists_ofPieces_bracketPiece_equiv`) and does not depend on the diagram of a
link (`KhovanovB.nonempty_homologyEquiv_of_planarChain` with
`Diagram.PD.IsDiagramOf.planarChain`). -/
theorem tangleComplex_link_proved :
    (Nonempty (ArcAlgebra 0 ≃+* ℤ) ∧ ∀ x : ArcAlgebra 0, x ∈ ArcAlgebra.grading 0 0) ∧
    ∀ (D : Diagram.PD) (o : D.Orientation),
      (∀ (s : Fin (linkTangle D).numCrossings → Bool) (a c : Matching 0),
        ∃ e : (resolutionBimodule (linkTangle D) s).carrier ≃+
            (FurtherTheory.CircleTheory.space (Circle (linkTangle D) s a c)).carrier,
          ∀ (z : ℤ) (x : (resolutionBimodule (linkTangle D) s).carrier),
            x ∈ (resolutionBimodule (linkTangle D) s).deg z ↔
              e x ∈ (FurtherTheory.CircleTheory.space (Circle (linkTangle D) s a c)).part z) ∧
      (∃ N : ℕ, ∀ i : ℤ, (N : ℤ) < |i| →
        Limits.IsZero ((tangleComplex (linkTangle D) (linkTangleOrientation o)).X i)) ∧
      ∀ j : ℤ, Nonempty (linkTangleComplex D o j ≅ KhovanovB.khovanovComplex D o j) ∧
        ∀ i : ℤ, Nonempty ((linkTangleComplex D o j).homology i ≃+
            KhovanovB.khovanovHomology D o i j) ∧
          ∀ {l : ℕ} (K : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3)))
              (EuclideanSpace ℝ (Fin 3)) l), D.IsDiagramOf o K →
            Nonempty ((linkTangleComplex D o j).homology i ≃+ K.khovanovCohomology i j) := by
  refine ⟨⟨⟨arcAlgebraZeroEquiv⟩, mem_grading_zero_zero⟩, fun D o =>
    ⟨fun s a c => FurtherTheory.CircleTheory.exists_resolution_equiv _ s a c,
      ⟨(linkTangle D).numCrossings, fun i => isZero_tangleComplex_X _ _⟩, fun j => ?_⟩⟩
  obtain ⟨φ⟩ := nonempty_linkTangleComplex_iso D o j
  refine ⟨⟨φ⟩, fun i => ?_⟩
  obtain ⟨-, -, h⟩ := KhovanovB.exists_ofPieces_bracketPiece_equiv ℤ (D := D)
    (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card
    (j + 2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card -
      (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card)
    (KhovanovB.bracketPiece_condition ℤ D.isPlanar _ _).1
    (KhovanovB.bracketPiece_condition ℤ D.isPlanar _ _).2
  obtain ⟨e⟩ := h i
  have e' : (linkTangleComplex D o j).homology i ≃+ KhovanovB.bracketHomology ℤ D
      (i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)
      (j + 2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card -
        (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card) :=
    ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) i).mapIso
      φ).toLinearEquiv.toAddEquiv.trans e.toAddEquiv
  have hq : ∀ q : ℤ, q = j + 2 * (Finset.univ.filter fun c : Fin D.numCrossings =>
        D.sign o c = -1).card - (Finset.univ.filter fun c : Fin D.numCrossings =>
        D.sign o c = 1).card →
      Nonempty ((linkTangleComplex D o j).homology i ≃+ KhovanovB.bracketHomology ℤ D
        (i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card) q) := by
    rintro q rfl
    exact ⟨e'⟩
  refine ⟨hq _ (by ring), fun K hK => ?_⟩
  have hhom : Nonempty ((linkTangleComplex D o j).homology i ≃+ KhovanovB.homology ℤ D o i j) :=
    hq _ (by ring)
  obtain ⟨f⟩ := hhom
  obtain ⟨g⟩ := KhovanovB.nonempty_homologyEquiv_of_planarChain ℤ
    ((Diagram.PD.exists_isDiagramOf_link K).choose_spec.choose_spec.planarChain hK) i j
  exact ⟨f.trans g.symm.toAddEquiv⟩

end KhovanovArc
