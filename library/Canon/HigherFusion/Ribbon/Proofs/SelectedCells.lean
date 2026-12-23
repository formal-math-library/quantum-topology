import Canon.Bordism.Higher.Interval
import Canon.HigherFusion.Ribbon.Proofs.ParameterOperators

/-!
# Cells of selected intervals

Selecting intervals of a cell along injective monotone maps of the indices gives a cell with an
operator to the first.  An operator into the first whose maps of indices factor through the
selection factors through this operator.

## Main definitions

* `HigherFusion.BoxCell.select e f hf`: the cell of the selected intervals.
* `HigherFusion.BoxCell.selectOperator`: its operator.
* `HigherFusion.BoxCell.toSelect`: the factor of an operator.
-/

open CategoryTheory HigherBord

noncomputable section

namespace HigherFusion.BoxCell

variable (e : BoxCell) {q : Fin 3 → ℕ} (f : ∀ i, Fin (q i + 1) →o Fin (e.cell.len i + 1))
  (hf : ∀ i, Function.Injective (f i))

/-- The cell of the selected intervals. -/
abbrev select : BoxCell :=
  (⟨e.cell.dim, q, ⟨fun i => (e.cell.I i).reindex (f i), fun i j j' h s =>
    e.cell.2.2.2 i (f i j) (f i j') ((f i).monotone.strictMono_of_injective (hf i) h) s⟩⟩ : Cell)

/-- Its operator into the cell. -/
def selectOperator : e.select f hf ⟶ e :=
  ⟨(OrderHom.id, f), fun i j s => by
    change (e.cell.I i).a (f i j) (ExtSimplex.map id s) ≤ (e.cell.I i).a (f i j) s ∧
      (e.cell.I i).b (f i j) s ≤ (e.cell.I i).b (f i j) (ExtSimplex.map id s)
    rw [ExtSimplex.map_id]
    exact ⟨le_rfl, le_rfl⟩⟩

variable {e f hf} {c : BoxCell}

/-- An operator whose maps of indices factor through the selection, into the selected cell. -/
def toSelect (u : c ⟶ e) (w : ∀ i, Fin (c.cell.len i + 1) →o Fin (q i + 1))
    (hw : ∀ i, (f i).comp (w i) = u.1.2 i) : c ⟶ e.select f hf :=
  ⟨(u.1.1, w), fun i j s => by
    have h := u.2 i j s
    rw [← hw i] at h
    exact h⟩

/-- The operator factors. -/
theorem toSelect_comp (u : c ⟶ e) (w : ∀ i, Fin (c.cell.len i + 1) →o Fin (q i + 1))
    (hw : ∀ i, (f i).comp (w i) = u.1.2 i) :
    toSelect (hf := hf) u w hw ≫ e.selectOperator f hf = u :=
  Subtype.ext (Prod.ext rfl (funext hw))

end HigherFusion.BoxCell

end
