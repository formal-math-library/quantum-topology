/-
The values on rows read off strict boundaries.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Tensor
import Canon.FusionFieldTheory.Proofs.Extension.RowBoxes
import Canon.FusionFieldTheory.Proofs.Extension.TriangleValue

/-!
# The values on rows

Strict boundaries give each pinned row a value: the cell of the pinned triangle at the cuts
`[p, p, q]` followed by the pinned square at `[p, q, q]`. With pins of the head and of the cuts it
is a function of the row, so values on rows which share cuts share their boundaries.

## Main definitions

* `FusionFieldTheory.Extension.IsRowValue`: the value on a pinned row.

## Main results

* `FusionFieldTheory.Extension.exists_isBoundary`, `IsBoundary.eq`: boundaries at cuts.
* `FusionFieldTheory.Extension.exists_isRowValue`, `IsRowValue.unique`: existence and uniqueness.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels join joinIndex inRight lineIndex)
open FusionFieldTheory.CircleValue (cellMap)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

variable {F : Local.Diagram 1} {M : Local.Diagram 2} {φ : forgetLast ⋙ F ⟶ M}
  {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M} {m : ℕ}
  {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ M.obj (Local.Index.mk m (cellIndex 0 0))}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)} {e a b : LabelBicat hM m}
  {u : levelPoint (pinned (labelCells M m)) 0}

/-- An end of a row over a curve lies over the value at its cut. -/
theorem imageAt_vertex_of_row {r : levelPoint (pinned (labelCells M m)) 1}
    {κ : (F.obj (lineIndex m ⦋1⦌)) _⦋0⦌}
    (hr : mapPoint (pinnedι _) r = (curveCells φ m 1 0).app (op ⦋0⦌) κ) (v : Fin 2) :
    imageAt (pinnedι _) (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) r) =
      (curveCells φ m 0 0).app (op ⦋0⦌) (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) κ) := by
  refine (levelMap_mapPoint (pinnedι _) _ r).symm.trans ((congrArg (levelMap _) hr).trans ?_)
  exact congrArg (fun t ↦ t.app (op ⦋0⦌) κ)
    (curveCells_map φ (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋0⦌))

/-- Boundaries are determined by the cut and the pins. -/
theorem IsBoundary.eq {x : levelPoint (pinned (labelCells M m)) 0}
    {κ : (F.obj (lineIndex m ⦋0⦌)) _⦋0⦌} {Fa Fa' : e ⟶ a} (h : IsBoundary W u κ x Fa.edge)
    (h' : IsBoundary W u κ x Fa'.edge) : Fa = Fa' := by
  obtain ⟨E, s, t⟩ := Fa
  obtain ⟨E', s', t'⟩ := Fa'
  obtain rfl : E = E' := h.unique h'
  rfl

/-- Pins over the head and over the value at a cut give the boundary at the cut. -/
theorem exists_isBoundary (hW : IsStrictBoundary φ W m h₀)
    (hu : imageAt (pinnedι _) u = headValue h₀ 0) (hue : markOf (pinnedMark _) u = e.mark)
    {x : levelPoint (pinned (labelCells M m)) 0} {κ : (F.obj (lineIndex m ⦋0⦌)) _⦋0⦌}
    (hx : imageAt (pinnedι _) x = (curveCells φ m 0 0).app (op ⦋0⦌) κ)
    (hxa : markOf (pinnedMark _) x = a.mark) :
    ∃ Fa : e ⟶ a, IsBoundary W u κ x Fa.edge := by
  obtain ⟨E, hE⟩ := exists_isPinnedBox (a := 0) (b := 0) hW
    (cutsAt (SimplexCategory.σ (0 : Fin 1)) κ) ![u, x] hu (Fin.forall_fin_one.2 (hx.trans
      (congrArg ((curveCells φ m 0 0).app (op ⦋0⦌)) ((cutsAt_cutsAt _ _ κ).trans
        ((congrArg (cutsAt · κ) (Subsingleton.elim _ (𝟙 ⦋0⦌))).trans (cutsAt_id κ))).symm)))
  have hc : ∀ v : Fin 2, levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) E =
      (![u, x] : Fin 2 → levelPoint (pinned (labelCells M m)) 0) v := fun v ↦
    (hE.column v).trans (degenerateColumn_zero _)
  refine ⟨⟨E, ?_, ?_⟩, hE⟩
  · exact (congrArg (fun θ ↦ markOf (pinnedMark _) (levelMap θ E)) (by decide :
      SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).trans
        ((congrArg (markOf _) (hc 0)).trans hue)
  · exact (congrArg (fun θ ↦ markOf (pinnedMark _) (levelMap θ E)) (by decide :
      SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).trans
        ((congrArg (markOf _) (hc 1)).trans hxa)

/-- The value on a pinned row: the cell of the pinned triangle followed by the pinned square. -/
def IsRowValue (W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M)
    (u : levelPoint (pinned (labelCells M m)) 0) (κ : (F.obj (lineIndex m ⦋1⦌)) _⦋0⦌)
    {Fa : e ⟶ a} {R : a ⟶ b} {Fb : e ⟶ b} (V : Fa ≫ R ⟶ Fb) : Prop :=
  ∃ (ω : levelPoint (pinned (labelCells M m)) 2)
    (k : ((pinned (labelCells M m) _⦋1⦌) _⦋1⦌) _⦋0⦌) (h₀₁ : edgeOf _ ω 0 1 = Fa.edge)
    (h₁₂ : edgeOf _ ω 1 2 = R.edge) (hs : edgeSource (pinned (labelCells M m) _⦋1⦌) k =
      edgeOf _ ω 0 2) (ht : edgeTarget (pinned (labelCells M m) _⦋1⦌) k = Fb.edge),
    IsRowBoxes W u κ (startOf R.edge) (endOf R.edge) ω k ∧
      V = triangleValue (h := isMarked_label hM m) (ω := ω) (i := 0) (j := 1) (k := 2) (by decide)
        (by decide) (eqToHom (congrArg HoPoint.mk h₀₁)) (eqToHom (congrArg HoPoint.mk h₁₂))
        (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) k hs ht)

variable {κ : (F.obj (lineIndex m ⦋1⦌)) _⦋0⦌} {Fa : e ⟶ a} {R : a ⟶ b} {Fb : e ⟶ b}
  {V V' : Fa ≫ R ⟶ Fb}

/-- A value determines the boundaries. -/
theorem IsRowValue.isBoundary (h : IsRowValue W u κ V) :
    IsBoundary W u (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) κ) (startOf R.edge) Fa.edge ∧
      IsBoundary W u (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) κ) (endOf R.edge) Fb.edge := by
  obtain ⟨ω, k, h₀₁, h₁₂, hs, ht, hb, -⟩ := h
  exact ⟨h₀₁ ▸ hb.first, ht ▸ hb.target⟩

/-- **Values are unique.** -/
theorem IsRowValue.unique (h : IsRowValue W u κ V) (h' : IsRowValue W u κ V') : V = V' := by
  obtain ⟨ω, k, h₀₁, h₁₂, hs, ht, hb, rfl⟩ := h
  obtain ⟨ω', k', h₀₁', h₁₂', hs', ht', hb', rfl⟩ := h'
  obtain ⟨rfl, rfl⟩ := hb.unique hb'
  rfl

/-- **Rows over curves have values.** -/
theorem exists_isRowValue (hW : IsStrictBoundary φ W m h₀)
    (hu : imageAt (pinnedι _) u = headValue h₀ 0)
    (hR : mapPoint (pinnedι _) R.edge = (curveCells φ m 1 0).app (op ⦋0⦌) κ)
    (hFa : IsBoundary W u (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) κ) (startOf R.edge) Fa.edge)
    (hFb : IsBoundary W u (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) κ) (endOf R.edge) Fb.edge) :
    ∃ V : Fa ≫ R ⟶ Fb, IsRowValue W u κ V := by
  have hs : levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) R.edge = startOf R.edge :=
    congrArg (levelMap · R.edge) (by decide)
  have ht : levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) R.edge = endOf R.edge :=
    congrArg (levelMap · R.edge) (by decide)
  obtain ⟨ω, k, hb⟩ := exists_isRowBoxes hW hu (x := startOf R.edge) (y := endOf R.edge)
    (hs ▸ imageAt_vertex_of_row hR 0) (ht ▸ imageAt_vertex_of_row hR 1)
  exact ⟨_, ω, k, hb.first.unique hFa, hb.second hW hR, hb.source, hb.target.unique hFb, hb, rfl⟩

end FusionFieldTheory.Extension
