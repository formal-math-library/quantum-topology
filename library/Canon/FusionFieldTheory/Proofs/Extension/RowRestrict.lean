/-
Boundaries restricted along maps of diagrams of curves.
-/
import Canon.FusionFieldTheory.Proofs.Extension.RowValuation

/-!
# Restricted boundaries

The cells of boundaries restricted along a map of diagrams of curves are the cells at the image
curves, so pinned boxes, boundaries and values on rows over a curve are those over its image.

## Main results

* `FusionFieldTheory.Extension.isBoundary_whiskerLeft_iff`, `isRowValue_whiskerLeft_iff`.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels join joinIndex lineIndex)

noncomputable section

namespace FusionFieldTheory.Extension

variable {F G : Local.Diagram 1} {M : Local.Diagram 2} (t : F ⟶ G)

/-- The image of a curve. -/
abbrev imageCurve {d : Local.Index 1} {n : ℕ} (κ : (F.obj d) _⦋n⦌) : (G.obj d) _⦋n⦌ :=
  (t.app d).app (op ⦋n⦌) κ

/-- Cuts of image curves are images of the cuts. -/
theorem cutsAt_imageCurve {m n : ℕ} {p q : SimplexCategory} (α : p ⟶ q)
    (κ : (F.obj (lineIndex m q)) _⦋n⦌) :
    cutsAt α (imageCurve t κ) = imageCurve t (cutsAt α κ) :=
  (congrArg (fun s : F.obj (lineIndex m q) ⟶ G.obj (lineIndex m p) ↦ s.app (op ⦋n⦌) κ)
    (t.naturality (Codiagonal.lineMap m α))).symm

/-- The cells of a restricted theory are those at the image curves. -/
theorem curveCells_whiskerLeft (φ' : forgetLast ⋙ G ⟶ M) (m a b : ℕ) :
    curveCells (Functor.whiskerLeft forgetLast t ≫ φ') m a b =
      t.app _ ≫ curveCells φ' m a b :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ'.app _) (t.naturality _)).trans
    (Category.assoc _ _ _))

variable (W' : joinIndex ⋙ G ⟶ onLevels shiftLevels ⋙ M)

/-- The cells of restricted boundaries are those at the image curves. -/
theorem boxValue_restrict (m a b : ℕ) :
    boxValue (Functor.whiskerLeft joinIndex t ≫ W') m a b = t.app _ ≫ boxValue W' m a b :=
  Category.assoc _ _ _

variable {m a b n : ℕ}

/-- Pinned boxes of restricted boundaries are those at the image curves. -/
theorem isPinnedBox_whiskerLeft_iff
    {K : ((pinned (labelCells M m) _⦋a + 1⦌) _⦋b⦌) _⦋n⦌}
    {κ : (F.obj (lineIndex m (join ⦋a⦌ ⦋b⦌))) _⦋n⦌}
    {x : Fin (a + 2) → ((pinned (labelCells M m) _⦋0⦌) _⦋0⦌) _⦋n⦌} :
    IsPinnedBox (Functor.whiskerLeft joinIndex t ≫ W') K κ x ↔
      IsPinnedBox W' K (imageCurve t κ) x := by
  have h := congrArg (fun s : F.obj (lineIndex m (join ⦋a⦌ ⦋b⦌)) ⟶ _ ↦ s.app (op ⦋n⦌) κ)
    (boxValue_restrict t W' m a b)
  exact ⟨fun hK ↦ ⟨hK.image.trans h, hK.column⟩, fun hK ↦ ⟨hK.image.trans h.symm, hK.column⟩⟩

/-- Restricted boundaries at a cut are those at its image. -/
theorem isBoundary_whiskerLeft_iff {u x : levelPoint (pinned (labelCells M m)) 0}
    {κ : (F.obj (lineIndex m ⦋0⦌)) _⦋0⦌} {E : levelPoint (pinned (labelCells M m)) 1} :
    IsBoundary (Functor.whiskerLeft joinIndex t ≫ W') u κ x E ↔
      IsBoundary W' u (imageCurve t κ) x E := by
  refine (isPinnedBox_whiskerLeft_iff t W').trans ?_
  rw [← cutsAt_imageCurve]
  rfl

/-- Values on rows of restricted boundaries are those over the image curves. -/
theorem isRowValue_whiskerLeft_iff {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)}
    {e p q : LabelBicat hM m} {u : levelPoint (pinned (labelCells M m)) 0}
    {κ : (F.obj (lineIndex m ⦋1⦌)) _⦋0⦌} {Fa : e ⟶ p} {R : p ⟶ q} {Fb : e ⟶ q}
    {V : Fa ≫ R ⟶ Fb} :
    IsRowValue (Functor.whiskerLeft joinIndex t ≫ W') u κ V ↔
      IsRowValue W' u (imageCurve t κ) V := by
  have key : ∀ {ω k}, IsRowBoxes (Functor.whiskerLeft joinIndex t ≫ W') u κ (startOf R.edge)
      (endOf R.edge) ω k ↔ IsRowBoxes W' u (imageCurve t κ) (startOf R.edge) (endOf R.edge) ω k :=
    fun {ω k} ↦
      ⟨fun h ↦ ⟨by rw [cutsAt_imageCurve]; exact (isPinnedBox_whiskerLeft_iff t W').1 h.triangle,
          by rw [cutsAt_imageCurve]; exact (isPinnedBox_whiskerLeft_iff t W').1 h.square⟩,
        fun h ↦ ⟨(isPinnedBox_whiskerLeft_iff t W').2 (cutsAt_imageCurve t _ κ ▸ h.triangle),
          (isPinnedBox_whiskerLeft_iff t W').2 (cutsAt_imageCurve t _ κ ▸ h.square)⟩⟩
  simp only [IsRowValue, key]

end FusionFieldTheory.Extension
