import Canon.HigherFusion.Ribbon.Proofs.RestedLevels
import Canon.HigherFusion.Ribbon.Proofs.TangleColumn
import Canon.Lemmas.HigherFusion.Ribbon.EndedSimplex

/-!
# Models of the levels of tangles between two configurations

In the column of tangles with one interval in each horizontal direction, a monotone map into the
two height intervals of the standard grid selects a grid at a level; the families at rest over
these grids model the levels, and selections of heights carry one model to another.

## Main definitions

* `HigherFusion.Ribbon.endedSelect g`: the selection of intervals of the standard grid.
* `HigherFusion.Ribbon.endedModel n g`: the part of a level at rest over the selected grid.
* `HigherFusion.Ribbon.endedModelMap h`: the maps between these parts.

## Main results

* `HigherFusion.Ribbon.isWeakEquivalence_endedModel_ι`, `HigherFusion.Ribbon.endedModelMap_ι`.
* `HigherFusion.Ribbon.reindex_endedBack`, `HigherFusion.Ribbon.reindex_endedSelect_mem`: the
  level `1` of the column is the standard level.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat

noncomputable section

namespace HigherFusion.Ribbon

attribute [local instance] inhabitedExtSimplexZero

variable {n n' : SimplexCategory}

/-- A selection of height intervals of the standard level as a selection of intervals. -/
def endedSelect (g : Fin (n.len + 1) →o Fin 2) :
    ∀ i : Fin 3, Fin (columnLevel ⦋1⦌ ⦋1⦌ n i + 1) →o Fin (1 + 1) :=
  Fin.cases OrderHom.id (Fin.cases OrderHom.id (Fin.cases g fun i => i.elim0))

/-- A selection of heights of a selection. -/
theorem endedSelect_comp (g : Fin (n.len + 1) →o Fin 2) (h : n' ⟶ n) :
    (fun i => (endedSelect g i).comp (heightSelect ⦋1⦌ ⦋1⦌ h i)) =
      endedSelect (g.comp h.toOrderHom) := by
  funext i
  fin_cases i <;> rfl

/-- The grid that a selection cuts out of the standard one. -/
def selectedGrid (g : Fin (n.len + 1) →o Fin 2) :
    ∀ i : Fin 3, IntSimplex (columnLevel ⦋1⦌ ⦋1⦌ n i) 0 := fun i =>
  (endedGrid i).reindex (endedSelect g i)

/-- The part of a level at rest over the selected grid. -/
abbrev endedModel (n : SimplexCategory) (g : Fin (n.len + 1) →o Fin 2) :
    SSet.Subcomplex ((tangleColumn ⦋1⦌ ⦋1⦌).obj (op n)) :=
  restedIntervals (op (columnIndex ⦋1⦌ ⦋1⦌ n)) (selectedGrid g)

/-- The selected intervals of heights have the rest profile. -/
theorem isRestLevel_selectedGrid (g : Fin (n.len + 1) →o Fin 2) :
    IsRestLevel (selectedGrid g 2) restLevel :=
  isRestLevel_restLevel fun j => by
    show (endedGrid 2).a (g j) default = -1 ∧ (endedGrid 2).b (g j) default = 0 ∨
      (endedGrid 2).a (g j) default = 1 ∧ (endedGrid 2).b (g j) default = 2
    generalize g j = c
    fin_cases c <;> simp [endedGrid]

/-- Without repetitions the selected intervals are separated. -/
theorem isSeparatedFamily_selectedGrid {g : Fin (n.len + 1) →o Fin 2} (hg : Function.Injective g)
    (i : Fin 3) : IsSeparatedFamily (selectedGrid g i) := fun a b hab s =>
  isSeparatedFamily_endedGrid i _ _
    (((endedSelect g i).monotone hab.le).lt_of_ne fun e => hab.ne <| by
      revert e
      fin_cases i
      exacts [fun e => e, fun e => e, fun e => hg e]) s

/-- Without repetitions the inclusion of the model is a weak equivalence. -/
theorem isWeakEquivalence_endedModel_ι {g : Fin (n.len + 1) →o Fin 2} (hg : Function.Injective g) :
    HigherCat.IsWeakEquivalence (endedModel n g).ι :=
  isWeakEquivalence_restedIntervals_ι (isSeparatedFamily_selectedGrid hg)
    (isRestLevel_selectedGrid g)

/-- Selections of heights carry the models to each other. -/
theorem map_mem_endedModel (g : Fin (n.len + 1) →o Fin 2) (h : n' ⟶ n) {L : SimplexCategoryᵒᵖ}
    {σ : ((tangleColumn ⦋1⦌ ⦋1⦌).obj (op n)).obj L} (hσ : σ ∈ (endedModel n g).obj L) :
    ((tangleColumn ⦋1⦌ ⦋1⦌).map h.op).app L σ ∈
      (endedModel n' (g.comp h.toOrderHom)).obj L := by
  let φ : columnIndex ⦋1⦌ ⦋1⦌ n' ⟶ columnIndex ⦋1⦌ ⦋1⦌ n := fun i =>
    SimplexCategory.Hom.mk (heightSelect ⦋1⦌ ⦋1⦌ h i)
  have key := map_mem_restedIntervals (op (columnIndex ⦋1⦌ ⦋1⦌ n)) (selectedGrid g)
    (K' := op (columnIndex ⦋1⦌ ⦋1⦌ n')) φ.op hσ
  have e : (fun i => (selectedGrid g i).reindex (φ i).toOrderHom) =
      selectedGrid (g.comp h.toOrderHom) := by
    show _ = fun i => (endedGrid i).reindex (endedSelect (g.comp h.toOrderHom) i)
    rw [← endedSelect_comp g h]
    rfl
  change _ ∈ (restedIntervals (op (columnIndex ⦋1⦌ ⦋1⦌ n'))
    (selectedGrid (g.comp h.toOrderHom))).obj L
  rw [← e]
  exact key

/-- The map of models of a selection of heights. -/
def endedModelMap (g : Fin (n.len + 1) →o Fin 2) (h : n' ⟶ n) :
    (endedModel n g : SSet.{0}) ⟶ (endedModel n' (g.comp h.toOrderHom) : SSet.{0}) :=
  SSet.Subcomplex.lift ((endedModel n g).ι ≫ (tangleColumn ⦋1⦌ ⦋1⦌).map h.op) (by
    rintro L _ ⟨σ, rfl⟩
    exact map_mem_endedModel g h σ.2)

/-- The map of models is the selection. -/
theorem endedModelMap_ι (g : Fin (n.len + 1) →o Fin 2) (h : n' ⟶ n) :
    (endedModel n g).ι ≫ (tangleColumn ⦋1⦌ ⦋1⦌).map h.op =
      endedModelMap g h ≫ (endedModel n' (g.comp h.toOrderHom)).ι :=
  (SSet.Subcomplex.lift_ι _ _).symm

/-- The standard level as the level `1` of the column. -/
def endedBack : ∀ i : Fin 3, Fin (1 + 1) →o Fin (columnLevel ⦋1⦌ ⦋1⦌ ⦋1⦌ i + 1) :=
  Fin.cases OrderHom.id (Fin.cases OrderHom.id (Fin.cases OrderHom.id fun i => i.elim0))

/-- Going to the standard level and back changes nothing. -/
theorem reindex_endedBack {l : ℕ} (σ : OrientedTangSimplex (columnLevel ⦋1⦌ ⦋1⦌ ⦋1⦌) l) :
    (σ.reindex endedBack).reindex (endedSelect (n := ⦋1⦌) OrderHom.id) = σ := by
  rw [OrientedTangSimplex.reindex_comp, show (fun i => (endedBack i).comp
    (endedSelect (n := ⦋1⦌) OrderHom.id i)) = fun _ => OrderHom.id from
      funext fun i => by fin_cases i <;> rfl, OrientedTangSimplex.reindex_id]

/-- Selections of families at rest at the standard level lie in the models. -/
theorem reindex_endedSelect_mem (g : Fin (n.len + 1) →o Fin 2) {L : SimplexCategoryᵒᵖ}
    {σ : (OrientedTang.obj endedLevel).obj L}
    (hσ : σ ∈ (restedIntervals endedLevel endedGrid).obj L) :
    OrientedTangSimplex.reindex (endedSelect g) σ ∈ (endedModel n g).obj L :=
  map_mem_restedIntervals endedLevel endedGrid (K' := op (columnIndex ⦋1⦌ ⦋1⦌ n))
    (Quiver.Hom.op (fun i => SimplexCategory.Hom.mk (endedSelect g i) :
      columnIndex ⦋1⦌ ⦋1⦌ n ⟶ fun _ => ⦋1⦌)) hσ

/-- A family at rest at the level `1` of the column is one at rest at the standard level. -/
theorem reindex_endedBack_mem {L : SimplexCategoryᵒᵖ}
    {σ : ((tangleColumn ⦋1⦌ ⦋1⦌).obj (op ⦋1⦌)).obj L}
    (hσ : σ ∈ (endedModel ⦋1⦌ OrderHom.id).obj L) :
    OrientedTangSimplex.reindex endedBack σ ∈ (restedIntervals endedLevel endedGrid).obj L := by
  have key := map_mem_restedIntervals (op (columnIndex ⦋1⦌ ⦋1⦌ ⦋1⦌))
    (selectedGrid (n := ⦋1⦌) OrderHom.id) (K' := endedLevel)
    (Quiver.Hom.op (fun i => SimplexCategory.Hom.mk (endedBack i) :
      (fun _ => ⦋1⦌) ⟶ columnIndex ⦋1⦌ ⦋1⦌ ⦋1⦌)) hσ
  have e : (fun i => (selectedGrid (n := ⦋1⦌) OrderHom.id i).reindex (endedBack i)) = endedGrid :=
    funext fun i => by fin_cases i <;> rfl
  have h : OrientedTangSimplex.reindex endedBack σ ∈
      (restedIntervals endedLevel fun i =>
        (selectedGrid (n := ⦋1⦌) OrderHom.id i).reindex (endedBack i)).obj L := key
  rwa [e] at h

end HigherFusion.Ribbon

end
