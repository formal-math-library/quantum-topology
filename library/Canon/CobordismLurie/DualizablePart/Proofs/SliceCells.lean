import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.Iterated

/-!
# Adjoints in the slice at an edge and in a bar construction

For an `(m + 1)`-uple simplicial space the cells of degree `j` of its slice at the edge of the
first direction are its cells of degree `j + 1`.  In particular the adjoints of higher morphisms
of a functor from `Γ` are those of its bar construction, one degree up.

## Main results

* `CobordismLurie.DualizablePart.admitsAdjointCells_cells_slice_iff`
* `CobordismLurie.DualizablePart.admitsAdjointCells_cells_deloopingSpace_succ_iff`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge

namespace CobordismLurie.DualizablePart

/-- Adjoints up to paths for the cells of degree `j` of the slice at the edge are those for the
cells of degree `j + 1`. -/
theorem admitsAdjointCells_cells_slice_iff {m j : ℕ} (hj : 0 < j)
    (X : NUpleSimplicialSpace.{u} (m + 1)) (hX : ∀ k, SSet.KanComplex (X.obj k)) :
    AdmitsAdjointCells (NUpleSimplicialSpace.cells j
        ((Prod.sectR ⦋1⦌ _ ⋙ Canon.MultiSimplex.cons m).op ⋙ X)) ↔
      AdmitsAdjointCells (NUpleSimplicialSpace.cells (j + 1) X) :=
  admitsAdjointCells_iff_of_isWeakEquivalence
    (Functor.curry.map (Functor.whiskerLeft _
      (Functor.whiskerRight (NatTrans.op (cellIndexSuccIso j m hj).inv) X)))
    (fun _ _ ↦ hX _) (fun _ _ ↦ hX _) fun a b ↦ by
      change IsWeakEquivalence (X.map ((cellIndexSuccIso j m hj).inv.app (unop a, unop b)).op)
      exact isWeakEquivalence_of_isIso _

/-- For a functor from `Γ`, adjoints up to paths in degree `j` of its value at `⟨1⟩` are those in
degree `j + 1` of its bar construction. -/
theorem admitsAdjointCells_cells_deloopingSpace_succ_iff {n j : ℕ} (hj : 0 < j)
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (hA : ∀ m k, SSet.KanComplex ((A.obj m).obj k)) :
    AdmitsAdjointCells ((A.obj (1 : ℕ)).cells j) ↔
      AdmitsAdjointCells ((deloopingSpace A).cells (j + 1)) :=
  (admitsAdjointCells_cells_iff j (joinFirstLevel (SegalGamma.ofSimplex ⋙ A))
      (fun _ ↦ hA _ _) (fun _ ↦ hA _ _) fun _ ↦ isWeakEquivalence_id _).trans
    (admitsAdjointCells_cells_slice_iff hj (deloopingSpace A) fun _ ↦ hA _ _)

end CobordismLurie.DualizablePart
