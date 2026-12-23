import Canon.CobordismGeneral.Values.Proofs.Hom.FibreAdjointable
import Canon.CobordismGeneral.Values.Proofs.Targets.Adjointable
import Canon.Lemmas.HigherCat.TensorComplete
import Canon.Lemmas.HigherCat.Contractible

/-!
# Adjoints of cells in homotopy fibres and in spaces of arrows

A homotopy fibre of a map of complete n-fold Segal spaces keeps adjoints of cells in every
degree below `n`.  The space of arrows between two objects of a complete (n+1)-fold Segal space
is such a fibre, of the map from the arrows to their ends, so the adjoints of its `j`-cells come
from those of the `(j+1)`-cells.

## Main results

* `CobordismSingularities.Looping.admitsAdjointCells_cells_hoPullback`
* `CobordismSingularities.Looping.admitsAdjointCells_cells_homSpace`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart (IsAdjointable)

noncomputable section

namespace CobordismSingularities.Looping

variable {n : ℕ}

/-- A map out of the constant bisimplicial space on a point is that of its point. -/
theorem eq_pointRows {W : SimplicialObject (SimplicialObject SSet.{0})}
    (t : terminalRows ⟶ W) : t = pointRows (mapPoint t terminalPoint) := by
  refine NatTrans.ext (funext fun a => ?_)
  have h₁ := t.naturality (SimplexCategory.const a.unop ⦋0⦌ 0).op
  refine ((Category.id_comp _).symm.trans h₁).trans ?_
  refine congrArg (· ≫ W.map _) (NatTrans.ext (funext fun b => ?_))
  have h₂ := (t.app (op ⦋0⦌)).naturality (SimplexCategory.const b.unop ⦋0⦌ 0).op
  refine ((Category.id_comp _).symm.trans h₂).trans ?_
  exact congrArg (· ≫ (W _⦋0⦌).map _)
    (SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const (mapPoint t terminalPoint)).symm)

/-- An adjointable morphism has adjoints up to paths. -/
theorem hasAdjointCells_of_isAdjointable {W : SimplicialObject (SimplicialObject SSet.{0})}
    {f : levelPoint W 1} (h : IsAdjointable W f) : HasAdjointCells W f := by
  obtain ⟨S, hf, hS⟩ := h
  obtain ⟨⟨ω, hω, e, -⟩, ⟨ω', hω', e', -⟩⟩ := hS f hf
  exact ⟨⟨ω, hω, e⟩, ⟨ω', hω', e'⟩⟩

/-- The homotopy fibre products of cells are the cells of the homotopy fibre products. -/
def cellsHoPullbackMap {A B P : NUpleSimplicialSpace.{0} n} (φ : A ⟶ B) (t : P ⟶ B) (j : ℕ) :
    hoPullbackRows (cellsMap j φ) (cellsMap j t) ⟶
      NUpleSimplicialSpace.cells j (hoPullbackFunctor φ t) where
  app a :=
    { app := fun b => 𝟙 _
      naturality := fun b b' g => by
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        rfl }
  naturality a a' g := by
    ext b : 2
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    rfl

/-- **Homotopy fibres keep adjoints of cells.**  The cells of degree `j < n` of a homotopy fibre
of a map of complete n-fold Segal spaces have adjoints up to paths when those of the source have
adjoints. -/
theorem admitsAdjointCells_cells_hoPullback {A B : NUpleSimplicialSpace.{0} n}
    (hA : IsCompleteNFoldSegal A) (hB : IsCompleteNFoldSegal B) (φ : A ⟶ B)
    (t : (Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj Δ[0] ⟶ B)
    {j : ℕ} (hj : 0 < j) (hjn : j < n) (h : AdmitsAdjoints j A) :
    AdmitsAdjointCells (NUpleSimplicialSpace.cells j (hoPullbackFunctor φ t)) := by
  have hF : AdmitsAdjointCells (hoPullbackRows (cellsMap j φ) (cellsMap j t)) := by
    have e : cellsMap j t =
        pointRows (mapPoint (cellsMap j t) terminalPoint) ≫ 𝟙 (B.cells j) :=
      (eq_pointRows (cellsMap j t)).trans (Category.comp_id _).symm
    rw [e]
    exact fun g => hasAdjointCells_of_isAdjointable
      (CobordismGeneral.Values.isAdjointable_pairFibre (s := cellsMap j φ) _
        (CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row hjn (hB.2.2 ⟨j, hjn⟩))
        (hB.1.1.isSegalSpace_cells_column hj hjn)
        (CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row hjn (hA.2.2 ⟨j, hjn⟩))
        (hA.1.1.isSegalSpace_cells_column hj hjn)
        (CobordismGeneral.Values.isAdjointable_cells hA hjn h) g)
  intro g
  exact (hF g).map (cellsHoPullbackMap φ t j)

/-- **Spaces of arrows have adjoints of cells.**  In a complete (n+1)-fold Segal space with
adjoints of `(j+1)`-cells, the spaces of arrows have adjoints of `j`-cells up to paths. -/
theorem admitsAdjointCells_cells_homSpace {X : NUpleSimplicialSpace.{0} (n + 1)}
    (hX : IsCompleteNFoldSegal X) (x y : X.Obj) {j : ℕ} (hj : 0 < j) (hjn : j < n)
    (h : AdmitsAdjoints (j + 1) X) : AdmitsAdjointCells ((X.homSpace x y).cells j) := by
  have hc : ∀ a, IsCompleteNFoldSegal (X.curry.obj (op a)) := fun a =>
    ⟨hX.1.curry_obj a, fun _ => hX.2.1 _, fun i => (hX.2.2 i.succ).curry_obj a⟩
  refine admitsAdjointCells_cells_hoPullback (hc ⦋1⦌) ((hc ⦋0⦌).tensor (hc ⦋0⦌)) _ _ hj hjn ?_
  unfold AdmitsAdjoints at h ⊢
  rw [← CobordismGeneral.Values.cells_fixFirst hj X] at h
  exact h

end CobordismSingularities.Looping
