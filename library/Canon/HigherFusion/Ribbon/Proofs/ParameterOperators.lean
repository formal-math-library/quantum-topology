import Canon.HigherFusion.Ribbon.Proofs.BoxDetection

/-!
# Operators between restrictions of cells

An operator of cells and a commuting square of operators on parameters give an operator between
the restricted cells, with the same maps of the indices of intervals.  They compose, and commute
with the inclusions of the restricted cells.

## Main definitions

* `HigherFusion.BoxCell.param e α`: the cell restricted along an operator on parameters.
* `HigherFusion.restrictMap`: the operator between restricted cells.
* `HigherFusion.paramOp`: that of the identity of a cell.
-/

open CategoryTheory HigherBord

noncomputable section

namespace HigherFusion

variable {e e' e'' : BoxCell} {m m' m'' : ℕ}

/-- The cell restricted along an operator on its parameters, as an object of `BoxCell`. -/
abbrev BoxCell.param (e : BoxCell) (α : Fin (m + 1) →o Fin (e.cell.dim + 1)) : BoxCell :=
  e.cell.restrictParam α

/-- The operator between restricted cells of an operator and a square of parameters. -/
def restrictMap (u : e' ⟶ e) (α : Fin (m + 1) →o Fin (e.cell.dim + 1))
    (α' : Fin (m' + 1) →o Fin (e'.cell.dim + 1)) (β : Fin (m' + 1) →o Fin (m + 1))
    (h : α.comp β = u.1.1.comp α') : e'.param α' ⟶ e.param α :=
  ⟨(β, u.1.2), fun i j s => by
    have hs : ∀ s : ExtSimplex m', ExtSimplex.map α (ExtSimplex.map β s) =
        ExtSimplex.map u.1.1 (ExtSimplex.map α' s) := fun s => by
      rw [← ExtSimplex.map_comp, ← ExtSimplex.map_comp, ← OrderHom.comp_coe,
        ← OrderHom.comp_coe, h]
    change (e.cell.I i).a (u.1.2 i j) (ExtSimplex.map α (ExtSimplex.map β s)) ≤
        (e'.cell.I i).a j (ExtSimplex.map α' s) ∧
      (e'.cell.I i).b j (ExtSimplex.map α' s) ≤
        (e.cell.I i).b (u.1.2 i j) (ExtSimplex.map α (ExtSimplex.map β s))
    erw [hs s]
    exact u.2 i j _⟩

/-- Operators between restricted cells commute with the inclusions. -/
theorem restrictMap_restrictOperator (u : e' ⟶ e) {α : Fin (m + 1) →o Fin (e.cell.dim + 1)}
    {α' : Fin (m' + 1) →o Fin (e'.cell.dim + 1)} {β : Fin (m' + 1) →o Fin (m + 1)}
    (h : α.comp β = u.1.1.comp α') :
    restrictMap u α α' β h ≫ restrictOperator e.cell α = restrictOperator e'.cell α' ≫ u :=
  Subtype.ext (Prod.ext h rfl)

/-- The operator between restrictions of one cell along operators on parameters. -/
def paramOp (α : Fin (m + 1) →o Fin (e.cell.dim + 1)) (γ : Fin (m' + 1) →o Fin (e.cell.dim + 1))
    (β : Fin (m' + 1) →o Fin (m + 1)) (h : α.comp β = γ) : e.param γ ⟶ e.param α :=
  restrictMap (𝟙 e) α γ β h

/-- Operators between restrictions compose. -/
theorem paramOp_comp {α : Fin (m + 1) →o Fin (e.cell.dim + 1)}
    {γ : Fin (m' + 1) →o Fin (e.cell.dim + 1)} {δ : Fin (m'' + 1) →o Fin (e.cell.dim + 1)}
    {β : Fin (m' + 1) →o Fin (m + 1)} {β' : Fin (m'' + 1) →o Fin (m' + 1)} (h : α.comp β = γ)
    (h' : γ.comp β' = δ) :
    paramOp γ δ β' h' ≫ paramOp α γ β h =
      paramOp α δ (β.comp β') (by rw [← h', ← h]; rfl) :=
  rfl

/-- An operator of cells commutes with those between restrictions. -/
theorem paramOp_restrictMap (u : e' ⟶ e) {α' : Fin (m + 1) →o Fin (e'.cell.dim + 1)}
    {γ' : Fin (m' + 1) →o Fin (e'.cell.dim + 1)} {β : Fin (m' + 1) →o Fin (m + 1)}
    (h : α'.comp β = γ') (h' : (u.1.1.comp α').comp β = u.1.1.comp γ') :
    paramOp α' γ' β h ≫ restrictMap u (u.1.1.comp α') α' OrderHom.id rfl =
      restrictMap u (u.1.1.comp γ') γ' OrderHom.id rfl ≫
        paramOp (u.1.1.comp α') (u.1.1.comp γ') β h' :=
  rfl

end HigherFusion

end
