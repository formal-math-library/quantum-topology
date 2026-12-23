/-
The action of sl₂(∧) on sutured annular Khovanov homology: proofs.
-/
import Canon.Khovanov.CurrentAlgebraAction.Statements
import Canon.Lemmas.Diagram.AnnularExists
import Canon.Lemmas.FurtherTheory.AnnularCurrent.Action
import Canon.Lemmas.Khovanov.AnnularFiltration
import Canon.Lemmas.Khovanov.AnnularInvariance
import Canon.Lemmas.Khovanov.AnnularResults

/-!
# The `sl₂(∧)` action: proofs

Every annular link has a code of a diagram, the operators induce the action, whose weights are
the annular gradings, and the weighted cubes of two diagrams of annularly isotopic links are
equivalent with the operators.
-/

open scoped Manifold

namespace KhovanovB

open FurtherTheory.AnnularCurrent

/-- Proof of `exists_isAnnularAction_and_equivariant`.

Route: an annular link gets a code from a generic projection and a transversal ray
(`Diagram.AnnularPD.exists_isDiagramOf`), and no entry of the cube raises `k`
(`KhovanovB.differential_mem_annularFiltration`).  The source's relations between the parts of the
Khovanov differential, of Lee's deformation and `sl₂` are proved on the weighted cube
(`KhovanovB.annular_currentRelations`) and give the action on homology
(`KhovanovB.exists_isAnnularAction`).  The source's larger superalgebra and the lemma on its
homology are not needed: two odd operators anticommute up to a boundary
(`KhovanovB.CurrentRelations.homologyAction_odd_odd`).  For invariance the source uses Bar-Natan's
homotopy equivalences of Reidemeister moves and functoriality; as a departure, an isotopy gives
moves of weighted Gauss codes (`Reidemeister.reducedChain_hitCode`), each of which keeps the
homology with `f` and `v₋₂` (`KhovanovB.planarEquiv_of_annularIsotopic`), and the other operators
follow from these in finite-dimensional representations
(`KhovanovB.exists_equivariant_linearEquiv`). -/
theorem exists_isAnnularAction_and_equivariant_proved {n : ℕ} :
    (∀ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, L.IsAnnular →
        ∃ (A : Diagram.AnnularPD) (o : A.toPD.Orientation), A.IsDiagramOf o L) ∧
      (∀ (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (A : Diagram.AnnularPD)
          (o : A.toPD.Orientation), A.IsDiagramOf o L →
        (∀ p : ℤ, ∀ f ∈ annularFiltration ℂ A p,
          differential ℂ A.toPD f ∈ annularFiltration ℂ A p) ∧
        annularDifferential ℂ A ∘ₗ annularDifferential ℂ A = 0 ∧
        DirectSum.IsInternal (fun t : ℤ × ℤ × ℤ => skhPiece ℂ A o t.1 t.2.1 t.2.2) ∧
        (∀ a : ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ),
          evenOperator ℂ A a.1 * annularDifferential ℂ A =
            annularDifferential ℂ A * evenOperator ℂ A a.1) ∧
        (∀ P : Module.End ℂ (EnhancedState A.toPD → ℂ),
          (P = raiseOperator A ∨ P = lowerOperator A ∨
            P = evenOperator ℂ A !![0, 1; 0, 0] * lowerOperator A -
              lowerOperator A * evenOperator ℂ A !![0, 1; 0, 0]) →
          P * annularDifferential ℂ A = -(annularDifferential ℂ A * P)) ∧
        slTwoWedge.IsModuleRepresentation (fun a : ZMod 2 =>
            ⨆ (i : ℤ) (_ : (i : ZMod 2) = a) (j : ℤ) (k : ℤ), skhPiece ℂ A o i j k)
          (annularAction A)) ∧
      ∀ (L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n), L.AnnularIsotopic L' →
        ∀ (A A' : Diagram.AnnularPD) (o : A.toPD.Orientation) (o' : A'.toPD.Orientation),
          A.IsDiagramOf o L → A'.IsDiagramOf o' L' →
            ∃ e : SKh ℂ A ≃ₗ[ℂ] SKh ℂ A',
              (∀ i j k : ℤ, (skhPiece ℂ A o i j k).map e.toLinearMap = skhPiece ℂ A' o' i j k) ∧
                ∀ x v, e (annularAction A x v) = annularAction A' x (e v) :=
  ⟨fun L hL => Diagram.AnnularPD.exists_isDiagramOf L hL,
    fun _ A o _ => ⟨fun _ _ hf => differential_mem_annularFiltration A ℂ hf,
      annularDifferential_comp_self A ℂ, isInternal_skhPiece A ℂ o,
      (annularAction_properties A o).1, (annularAction_properties A o).2.1,
      (isAnnularAction_annularAction A o).1⟩,
    fun _ _ hiso A A' o o' hA hA' => exists_equivariant_linearEquiv_of_planarEquiv
      (planarEquiv_of_annularIsotopic hiso hA hA') (isAnnularAction_annularAction A o)
      (isAnnularAction_annularAction A' o')⟩

/-- Proof of `eigenspace_annularAction_eq_skhWeightPiece`.

Route: the filtration is that of `KhovanovB.differential_mem_annularFiltration`.  The source
reads the agreement of weight and annular grading off its construction; here `h` acts on a
generator by its annular degree, so its eigenspaces on homology are the graded pieces
(`KhovanovB.eigenspace_h_eq_skhWeightPiece`).  Their invariance, which the source takes from that
of its bracket, comes from that of the weighted cube as for the action
(`KhovanovB.planarEquiv_of_annularIsotopic`). -/
theorem eigenspace_annularAction_eq_skhWeightPiece_proved {n : ℕ} :
    (∀ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, L.IsAnnular →
        ∃ (A : Diagram.AnnularPD) (o : A.toPD.Orientation), A.IsDiagramOf o L) ∧
      (∀ (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (A : Diagram.AnnularPD)
          (o : A.toPD.Orientation), A.IsDiagramOf o L →
        (∀ p : ℤ, ∀ f ∈ annularFiltration ℂ A p,
          differential ℂ A.toPD f ∈ annularFiltration ℂ A p) ∧
        annularDifferential ℂ A ∘ₗ annularDifferential ℂ A = 0 ∧
        slTwoWedge.IsModuleRepresentation (fun a : ZMod 2 =>
            ⨆ (i : ℤ) (_ : (i : ZMod 2) = a) (j : ℤ) (k : ℤ), skhPiece ℂ A o i j k)
          (annularAction A) ∧
        DirectSum.IsInternal (skhWeightPiece ℂ A) ∧
        ∀ h : ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ), h.1 = !![1, 0; 0, -1] →
          (∀ k : ℤ,
              Module.End.eigenspace (annularAction A (h, 0)) (k : ℂ) = skhWeightPiece ℂ A k) ∧
            (⨆ k : ℤ, Module.End.eigenspace (annularAction A (h, 0)) (k : ℂ)) = ⊤ ∧
            ∀ μ : ℂ, Module.End.HasEigenvalue (annularAction A (h, 0)) μ → ∃ k : ℤ, μ = k) ∧
      ∀ (L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n), L.AnnularIsotopic L' →
        ∀ (A A' : Diagram.AnnularPD) (o : A.toPD.Orientation) (o' : A'.toPD.Orientation),
          A.IsDiagramOf o L → A'.IsDiagramOf o' L' →
            ∀ k : ℤ, Nonempty (skhWeightPiece ℂ A k ≃ₗ[ℂ] skhWeightPiece ℂ A' k) :=
  ⟨fun L hL => Diagram.AnnularPD.exists_isDiagramOf L hL,
    fun _ A o _ => ⟨fun _ _ hf => differential_mem_annularFiltration A ℂ hf,
      annularDifferential_comp_self A ℂ, (isAnnularAction_annularAction A o).1,
      isInternal_skhWeightPiece A ℂ,
      (annularWeight_properties A o).2.2 _ (isAnnularAction_annularAction A o)⟩,
    fun _ _ hiso _ _ _ _ hA hA' k => nonempty_skhWeightPiece_linearEquiv_of_planarEquiv
      (planarEquiv_of_annularIsotopic hiso hA hA') k⟩

end KhovanovB
