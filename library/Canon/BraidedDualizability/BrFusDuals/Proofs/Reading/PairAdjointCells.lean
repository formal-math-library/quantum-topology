/-
Adjoints of 1-cells along pair spans.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.PairPseudofunctor
import Canon.CobordismGeneral.Algebras.Proofs.Reflect.Adjoints
import Canon.CobordismGeneral.Algebras.Proofs.Reflect.Bicategorical

/-!
# Adjoints of 1-cells along pair spans

An edge with adjoints up to paths gives both adjoints to every 1-morphism of the homotopy
bicategory over it. So a 1-cell of the apex of a pair span has adjoints when its two images
have, and then so has its image under a third leg: whiskering along a lower cell keeps adjoints.

* `BraidedDualizability.Reading.exists_adjunctions_of_hasAdjointCells`
* `BraidedDualizability.Reading.IsPairSpan.hasAdjointCells`, `IsPairSpan.hasAdjointCells_third`
-/

noncomputable section

universe v

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory CategoryTheory.Prod

namespace BraidedDualizability.Reading

/-- A 1-morphism over an edge with adjoints up to paths has a right and a left adjoint. -/
theorem exists_adjunctions_of_hasAdjointCells {Y : SimplicialObject (SimplicialObject SSet.{v})}
    {hrows : ∀ a, IsSegalSpace (Y.obj a)}
    {hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}
    (hc : IsCompleteSegalSpace (Y _⦋2⦌)) {a b : MarkedBicat (isMarked_pinned hrows hcols)}
    {F : a ⟶ b} {c : levelPoint Y 1}
    (e : SSet.π₀.mk (mapPoint (pinnedι Y) F.edge) = SSet.π₀.mk c) (h : HasAdjointCells Y c) :
    (∃ g, Nonempty (F ⊣ g)) ∧ ∃ g, Nonempty (g ⊣ F) := by
  constructor
  · obtain ⟨z, hz, hz'⟩ := h.1
    obtain ⟨ω, α, β, _, _, η, ε, hω, -, hd⟩ :=
      CobordismGeneral.Algebras.exists_pinned_adjunction_left hrows hcols hc hz F.edge
        (e.trans hz'.symm)
    obtain ⟨b', a', f, g, hf, -, ⟨adj⟩⟩ :=
      exists_adjunction (h := isMarked_pinned hrows hcols) hd
    have ef : SSet.π₀.mk f.edge = SSet.π₀.mk F.edge := hf ▸ hω
    obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    obtain ⟨a'⟩ := a'
    obtain ⟨b'⟩ := b'
    obtain rfl : b' = a := f.start_eq.symm.trans
      ((IsMarked.mark_eq_of_π₀_eq _ (IsMarked.π₀_levelMap_eq _ ef)).trans F.start_eq)
    obtain rfl : a' = b := f.end_eq.symm.trans
      ((IsMarked.mark_eq_of_π₀_eq _ (IsMarked.π₀_levelMap_eq _ ef)).trans F.end_eq)
    obtain ⟨i⟩ := HoPoint.nonempty_iso_of_π₀_eq
      (hZ := (isMarked_pinned hrows hcols).isPinned.segal 1) (p := f.point) (q := F.point) ef
    exact ⟨g, ⟨adj.ofIsoLeft (isoOfCell i)⟩⟩
  · obtain ⟨z, hz, hz'⟩ := h.2
    obtain ⟨f, g, hg, -, ⟨adj⟩⟩ :=
      exists_adjunction_of_edge hrows hcols hc F hz (hz'.trans e.symm)
    obtain ⟨i⟩ := HoPoint.nonempty_iso_of_π₀_eq
      (hZ := (isMarked_pinned hrows hcols).isPinned.segal 1) (p := g.point) (q := F.point) hg
    exact ⟨f, ⟨adj.ofIsoRight (isoOfCell i)⟩⟩

variable {n : ℕ}

/-- Two-simplices of the 1-cells of a complete fold Segal space form a complete Segal space. -/
theorem isCompleteSegalSpace_oneCells_two {X : NUpleSimplicialSpace.{v} (n + 2)}
    (hX : IsCompleteNFoldSegal X) : IsCompleteSegalSpace ((X.cells 1) _⦋2⦌) :=
  CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row (by omega) (hX.2.2 _) _

variable {P A B C : NUpleSimplicialSpace.{v} (n + 2)} {α : P ⟶ A} {β : P ⟶ B}

/-- A 1-cell of the apex of a pair span has adjoints when its two images have. -/
theorem IsPairSpan.hasAdjointCells (h : IsPairSpan α β) (c : levelPoint (P.cells 1) 1)
    (hα : HasAdjointCells (A.cells 1) (mapPoint (cellsMap 1 α) c))
    (hβ : HasAdjointCells (B.cells 1) (mapPoint (cellsMap 1 β) c)) :
    HasAdjointCells (P.cells 1) c := by
  obtain ⟨a, b, F, rfl⟩ := CobordismGeneral.Algebras.exists_markedArr_over
    (isSegalSpace_oneCells_row h.segal.1) (isSegalSpace_oneCells_column h.segal.1) c
  obtain ⟨⟨gα, ⟨Rα⟩⟩, ⟨fα, ⟨Lα⟩⟩⟩ := exists_adjunctions_of_hasAdjointCells
    (hrows := isSegalSpace_oneCells_row h.fst_complete.1.1)
    (hcols := isSegalSpace_oneCells_column h.fst_complete.1.1)
    (isCompleteSegalSpace_oneCells_two h.fst_complete)
    (F := (cellsPseudofunctor h.segal.1 h.fst_complete.1.1 α).map F)
    (congrArg SSet.π₀.mk (mapPoint_pinnedι_pinnedMap (cellsMap 1 α) F.edge)) hα
  obtain ⟨⟨gβ, ⟨Rβ⟩⟩, ⟨fβ, ⟨Lβ⟩⟩⟩ := exists_adjunctions_of_hasAdjointCells
    (hrows := isSegalSpace_oneCells_row h.snd_complete.1.1)
    (hcols := isSegalSpace_oneCells_column h.snd_complete.1.1)
    (isCompleteSegalSpace_oneCells_two h.snd_complete)
    (F := (cellsPseudofunctor h.segal.1 h.snd_complete.1.1 β).map F)
    (congrArg SSet.π₀.mk (mapPoint_pinnedι_pinnedMap (cellsMap 1 β) F.edge)) hβ
  have := h.isEquivalence_cells
  obtain ⟨g, hg, -⟩ := CobordismGeneral.Algebras.exists_rightAdjoint_of_map h.cellsPairing
    (f := F) (prodAdjunction Rα Rβ)
  obtain ⟨f, hf, -⟩ := CobordismGeneral.Algebras.exists_leftAdjoint_of_map h.cellsPairing
    (g := F) (prodAdjunction Lα Lβ)
  exact hasAdjointCells_pinnedι_of_adjunctions
    (hrows := isSegalSpace_oneCells_row h.segal.1)
    (hcols := isSegalSpace_oneCells_column h.segal.1) (f := F) rfl ⟨g, hg⟩ ⟨f, hf⟩

/-- So has then its image under a third leg. -/
theorem IsPairSpan.hasAdjointCells_third (h : IsPairSpan α β) (γ : P ⟶ C)
    (c : levelPoint (P.cells 1) 1)
    (hα : HasAdjointCells (A.cells 1) (mapPoint (cellsMap 1 α) c))
    (hβ : HasAdjointCells (B.cells 1) (mapPoint (cellsMap 1 β) c)) :
    HasAdjointCells (C.cells 1) (mapPoint (cellsMap 1 γ) c) :=
  (h.hasAdjointCells c hα hβ).map (cellsMap 1 γ)

end BraidedDualizability.Reading

end
