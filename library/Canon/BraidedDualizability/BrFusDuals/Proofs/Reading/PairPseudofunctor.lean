/-
Homotopy bicategories along pair spans.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.PairSpan
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reduction.MarkedCells
import Canon.Bridge.Proofs.HigherCat.Duals.Reflect
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.Cells
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.ConstantPins
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Product
import Canon.Lemmas.BraidedDualizability.Duals.PairedPseudofunctor

/-!
# Homotopy bicategories along pair spans

The 1-cells of a fold Segal space, with pins, have a homotopy bicategory, and maps act on it by
pseudofunctors. For a pair span the two legs are together an equivalence on 1-morphisms and
reach every pair of objects up to equivalence; so a third leg can be read as a pseudofunctor of
two variables on chosen objects over pairs.

* `BraidedDualizability.Reading.cellsPseudofunctor`: the pseudofunctor of a map.
* `BraidedDualizability.Reading.IsPairSpan.isEquivalence_cells`, `IsPairSpan.exists_cells_obj`.
* `BraidedDualizability.Reading.IsPairSpan.cellsOver`, `IsPairSpan.cellsOverEquivalence`: chosen
  objects over pairs.
-/

noncomputable section

universe v

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge HigherCat.NUpleSimplicialSpace SSet.modelCategoryQuillen
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory CategoryTheory.Prod

namespace BraidedDualizability.Reading

/-- Objects of a pinned space with marks in one path component are joined by an invertible
1-morphism. -/
theorem exists_invertible_of_π₀_mark_eq {Y : SimplicialObject (SimplicialObject SSet.{v})}
    {hrows : ∀ a, IsSegalSpace (Y.obj a)}
    {hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}
    {a b : MarkedBicat (isMarked_pinned hrows hcols)}
    (h : SSet.π₀.mk a.mark = SSet.π₀.mk b.mark) : ∃ f : a ⟶ b, IsInvertible f := by
  have := (hrows (op ⦋0⦌)).kanComplex_obj (op ⦋0⦌)
  have := fibration_pinnedι_app hrows (op ⦋0⦌) (op ⦋0⦌)
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq _
    ((congrArg SSet.π₀.mk (mapPoint_pinnedι_pinPoint a.mark)).trans h)
  obtain ⟨γ', hγ'₁, hγ'⟩ := Canon.exists_lift_edge (((pinnedι Y).app (op ⦋0⦌)).app (op ⦋0⦌))
    (pinPoint a.mark) 1 γ.edge γ.src_eq
  -- the far end of the lifted path lies over the second mark
  have hb : mapPoint (pinnedι Y) (((pinned Y _⦋0⦌) _⦋0⦌).δ 0 γ') = b.mark :=
    (SSet.δ_naturality_apply _ 0 γ').trans (hγ' ▸ γ.tgt_eq)
  obtain ⟨φ, hφ, hv⟩ := exists_pinned_lift (Y := Y) (a := op ⦋1⦌) (b := op ⦋0⦌)
    (SSet.const (levelMap (SimplexCategory.σ (0 : Fin 1)) b.mark))
    (fun v => (SSet.const (![((pinned Y _⦋0⦌) _⦋0⦌).δ 0 γ', pinPoint b.mark] v) : Δ[0] ⟶ _))
    fun v => by
      rw [SSet.const_comp, SSet.const_comp]
      refine congrArg SSet.const (Eq.trans ?_
        ((IsPinned.levelMap_levelMap (by decide +revert) b.mark).trans
          (levelMap_const_self b.mark)).symm)
      fin_cases v
      exacts [hb, mapPoint_pinnedι_pinPoint _]
  obtain ⟨p, rfl⟩ : ∃ p, φ = SSet.const p := ⟨_, eq_const_yonedaEquiv _⟩
  have hp : ∀ v, levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) p =
      ![((pinned Y _⦋0⦌) _⦋0⦌).δ 0 γ', pinPoint b.mark] v :=
    fun v => eq_of_const_eq ((SSet.const_comp _ _).symm.trans (hv v))
  let f : a ⟶ b :=
    ⟨p, (congrArg (markOf _) ((congrArg (fun θ => levelMap θ p) (by decide)).trans (hp 0))).trans
        ((IsMarked.mark_eq_of_π₀_eq _ (SSet.π₀.sound (SSet.Edge.mk γ' hγ'₁ rfl)).symm).trans
          (markOf_pinPoint a.mark)),
      (congrArg (markOf _) ((congrArg (fun θ => levelMap θ p) (by decide)).trans (hp 1))).trans
        (markOf_pinPoint b.mark)⟩
  exact ⟨f, isInvertible_of_π₀_eq_degenerate hrows hcols f b.mark
    (congrArg SSet.π₀.mk (eq_of_const_eq ((SSet.const_comp p _).symm.trans hφ)))⟩

variable {n : ℕ} {X X' : NUpleSimplicialSpace.{v} (n + 2)}

/-- The rows of the 1-cells of an n-uple Segal space are Segal spaces. -/
theorem isSegalSpace_oneCells_row (hX : IsNUpleSegal X) (a : SimplexCategoryᵒᵖ) :
    IsSegalSpace ((X.cells 1).obj a) :=
  hX.isSegalSpace_cells_row (by omega) a

/-- The columns of the 1-cells of an n-uple Segal space are Segal spaces. -/
theorem isSegalSpace_oneCells_column (hX : IsNUpleSegal X) (b : SimplexCategoryᵒᵖ) :
    IsSegalSpace (X.cells 1 ⋙ (evaluation _ _).obj b) :=
  hX.isSegalSpace_cells_column one_pos (by omega) b

/-- The pseudofunctor of a map of fold Segal spaces between homotopy bicategories of 1-cells. -/
def cellsPseudofunctor (hX : IsNUpleSegal X) (hX' : IsNUpleSegal X') (φ : X ⟶ X') :
    levelHomotopyBicat hX ⥤ᵖ levelHomotopyBicat hX' :=
  (pinnedMarkMap (cellsMap 1 φ) (isSegalSpace_oneCells_row hX)
    (isSegalSpace_oneCells_column hX)
    (isSegalSpace_oneCells_row hX')
    (isSegalSpace_oneCells_column hX')).pseudofunctor

variable {P A B : NUpleSimplicialSpace.{v} (n + 2)} {α : P ⟶ A} {β : P ⟶ B}

/-- The pseudofunctor to pairs of a pair span. -/
abbrev IsPairSpan.cellsPairing (h : IsPairSpan α β) :
    levelHomotopyBicat h.segal.1 ⥤ᵖ
      levelHomotopyBicat h.fst_complete.1.1 ×
        levelHomotopyBicat h.snd_complete.1.1 :=
  (cellsPseudofunctor h.segal.1 h.fst_complete.1.1 α).pairing
    (cellsPseudofunctor h.segal.1 h.snd_complete.1.1 β)

/-- The pseudofunctor to pairs of a pair span is an equivalence on 1-morphisms. -/
theorem IsPairSpan.isEquivalence_cells (h : IsPairSpan α β)
    (a a' : levelHomotopyBicat h.segal.1) :
    (h.cellsPairing.mapFunctor a a').IsEquivalence :=
  CobordismLow.DimensionTwo.DualPart.isEquivalence_pairFunctor (cellsMap 1 α) (cellsMap 1 β)
    (isSegalSpace_oneCells_row h.segal.1)
    (isSegalSpace_oneCells_column h.segal.1)
    (isSegalSpace_oneCells_row h.fst_complete.1.1)
    (isSegalSpace_oneCells_column h.fst_complete.1.1)
    (isSegalSpace_oneCells_row h.snd_complete.1.1)
    (isSegalSpace_oneCells_column h.snd_complete.1.1)
    (fun a b => h.weak (op ((cellIndexFunctor 1 (n + 2)).obj (a.unop, b.unop)))) a a'

/-- Every pair of objects is, up to equivalence, the pair of images of one of a pair span. -/
theorem IsPairSpan.exists_cells_obj (h : IsPairSpan α β)
    (p : levelHomotopyBicat h.fst_complete.1.1 ×
      levelHomotopyBicat h.snd_complete.1.1) :
    ∃ y, Nonempty (Bicategory.Equivalence (h.cellsPairing.obj y) p) := by
  let K := op ((cellIndexFunctor 1 (n + 2)).obj (⦋0⦌, ⦋0⦌))
  obtain ⟨c, hc⟩ := (h.weak K).bijective_mapπ₀.2
    (SSet.π₀.mk (X := A.obj K ⊗ B.obj K) (p.1.mark, p.2.mark))
  obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  obtain ⟨f₁, hf₁⟩ := exists_invertible_of_π₀_mark_eq
    (hrows := isSegalSpace_oneCells_row h.fst_complete.1.1)
    (hcols := isSegalSpace_oneCells_column h.fst_complete.1.1)
    (a := (cellsPseudofunctor h.segal.1 h.fst_complete.1.1 α).obj ⟨t⟩) (b := p.1)
    (congrArg (SSet.mapπ₀ (fst (A.obj K) (B.obj K))) hc)
  obtain ⟨f₂, hf₂⟩ := exists_invertible_of_π₀_mark_eq
    (hrows := isSegalSpace_oneCells_row h.snd_complete.1.1)
    (hcols := isSegalSpace_oneCells_column h.snd_complete.1.1)
    (a := (cellsPseudofunctor h.segal.1 h.snd_complete.1.1 β).obj ⟨t⟩) (b := p.2)
    (congrArg (SSet.mapπ₀ (snd (A.obj K) (B.obj K))) hc)
  obtain ⟨e₁, -⟩ := isInvertible_iff_exists_equivalence.1 hf₁
  obtain ⟨e₂, -⟩ := isInvertible_iff_exists_equivalence.1 hf₂
  exact ⟨⟨t⟩, ⟨prodEquivalence e₁ e₂⟩⟩

/-- A chosen object over a pair of objects. -/
def IsPairSpan.cellsOver (h : IsPairSpan α β)
    (p : levelHomotopyBicat h.fst_complete.1.1 ×
      levelHomotopyBicat h.snd_complete.1.1) : levelHomotopyBicat h.segal.1 :=
  (h.exists_cells_obj p).choose

/-- The chosen object lies over the pair. -/
def IsPairSpan.cellsOverEquivalence (h : IsPairSpan α β)
    (p : levelHomotopyBicat h.fst_complete.1.1 ×
      levelHomotopyBicat h.snd_complete.1.1) :
    Bicategory.Equivalence (h.cellsPairing.obj (h.cellsOver p)) p :=
  (h.exists_cells_obj p).choose_spec.some

end BraidedDualizability.Reading

end
