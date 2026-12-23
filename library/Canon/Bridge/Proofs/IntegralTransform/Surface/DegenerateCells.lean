import Canon.Bridge.Proofs.IntegralTransform.Surface.BordismChains
import Canon.Lemmas.IntegralTransform.Surface.Proofs.DegenerateChains

/-!
# Chains on cells without cuts

A simplex of the diagonal bordisms whose element is pulled back from a vertex has equal cuts, and
so do all the simplices of a chain pulled back from it, whatever its chain of pointed sets.  So
the lemmas on chains without cuts apply to these chains.

## Main results

* `DerivedGeometry.SurfaceTFT.hasEqualCuts_cellTuple`
* `DerivedGeometry.SurfaceTFT.hasEqualCuts_cellChain`
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat Bundle HigherBord IntegralTransform.Surface

noncomputable section

namespace DerivedGeometry.SurfaceTFT

variable {T : Type} [TopologicalSpace T] {E : T → Type}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {d : SimplexCategoryᵒᵖ}

/-- An element pulled back from a vertex has equal cuts. -/
theorem hasEqualCuts_cellTuple {a : FinPtd.{u + 2}} (θ : op ⦋0⦌ ⟶ d)
    (z : ((gammaDiagonalDiagram (bordisms.{u} E)).obj a).obj (op ⦋0⦌)) :
    HasEqualCuts ((cellTuple E (((gammaDiagonalDiagram (bordisms.{u} E)).obj a).map θ z)).1.1 0) := by
  have h := cellTuple_map E (𝟙 a) θ z
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app] at h
  erw [h]
  exact ((hasEqualCuts_zero _).reindex _).spatial _

/-- **The simplices pulled back from one with equal cuts have equal cuts.** -/
theorem hasEqualCuts_cellChain {N : ℕ} (x : DiagonalCell.{u} E d)
    (hx : HasEqualCuts ((cellTuple E x.2).1.1 0))
    {cells : Fin (N + 1) ⥤ SimplexCategoryᵒᵖ} (ψ : (Functor.const _).obj d ⟶ cells)
    (i : Fin (N + 1)) : HasEqualCuts (((cellChain x ψ).tuple i).1.1 0) := by
  erw [show (cellChain x ψ).tuple i = cellTuple E (x.map (ψ.app i)).2 from rfl, cellTuple_map]
  exact (hx.reindex _).spatial _

end DerivedGeometry.SurfaceTFT
