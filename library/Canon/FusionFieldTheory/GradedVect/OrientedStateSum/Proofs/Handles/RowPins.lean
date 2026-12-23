/-
Pins of edges of rows over the cells of an n-fold Segal space.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.HomBridge
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.PinnedPoints
import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.HigherCat.LevelComponents

/-!
# Pins of rows

Behind an entry zero an n-fold Segal space does not depend, up to weak equivalence, on the later
entries.  So every point of the cells over one vertex of the first direction is joined to a
degenerate one by a path, and a cell of any length in both directions has pins at all its
vertices, with the given ones where some are given.

## Main results

* `HigherCat.Bridge.isWeakEquivalence_cells_vertex`: **the degeneracies over a vertex.**
* `HigherCat.Bridge.exists_vertexPaths`: **pins of a cell.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

universe u

noncomputable section

namespace HigherCat.Bridge

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)}

/-- **The degeneracies of the cells over one vertex are weak equivalences.** -/
theorem isWeakEquivalence_cells_vertex (hX : IsCompleteNFoldSegal X) (b : SimplexCategory) :
    IsWeakEquivalence (((X.cells 1) _⦋0⦌).map (SimplexCategory.const b ⦋0⦌ 0).op) := by
  let w := (cellIndexFunctor 1 (n + 2)).obj (⦋0⦌, b)
  have h := hX.1.2 0 w w
  have key : ∀ (y z z' : Fin (n + 2) → SimplexCategory) (_ : z' = z) (_ : z = zeroIndex (n + 2))
      (f : y ⟶ z) (f' : y ⟶ z'), IsWeakEquivalence (X.map f'.op) →
        IsWeakEquivalence (X.map f.op) := by
    rintro y _ _ rfl rfl f f' hf
    rwa [hom_zeroIndex_ext f f']
  have hw : (freezeFunctor (0 : Fin (n + 2)) w).obj w = w := funext fun j => by
    induction j using Fin.cases with
    | zero => rfl
    | succ j => rfl
  have hz : (cellIndexFunctor 1 (n + 2)).obj (⦋0⦌, ⦋0⦌) = zeroIndex (n + 2) := funext fun j => by
    induction j using Fin.cases with
    | zero => rfl
    | succ j => by_cases hj : (j : ℕ) = 0 <;> simp [cellIndexFunctor, zeroIndex, hj]
  have hz' : (freezeFunctor (0 : Fin (n + 2)) w).obj (zeroIndex (n + 2)) =
      (cellIndexFunctor 1 (n + 2)).obj (⦋0⦌, ⦋0⦌) := by
    rw [hz]
    funext j
    induction j using Fin.cases with
    | zero => rfl
    | succ j => rfl
  refine key _ _ _ hz' hz _ (eqToHom hw.symm ≫ (freezeFunctor 0 w).map (toZero w)) ?_
  rw [op_comp, X.map_comp, eqToHom_op, eqToHom_map]
  exact (show IsWeakEquivalence (X.map ((freezeFunctor 0 w).map (toZero w)).op) from h).comp
    (isWeakEquivalence_of_isIso _)

/-- **Pins of a cell.** Every cell has marks and paths from its vertices to their degeneracies,
with given ones at any vertices where they are given. -/
theorem exists_vertexPaths (hX : IsCompleteNFoldSegal X) {N a : SimplexCategoryᵒᵖ}
    (y : (((X.cells 1).obj N).obj a) _⦋0⦌) (g : Fin (N.unop.len + 1) → Prop)
    (μ : Fin (N.unop.len + 1) → levelPoint (X.cells 1) 0)
    (π : Fin (N.unop.len + 1) → (Δ[1] ⟶ ((X.cells 1) _⦋0⦌).obj a))
    (h₀ : ∀ v, g v → intervalVertex 0 ≫ π v = SSet.const (vertexOf y v))
    (h₁ : ∀ v, g v → intervalVertex 1 ≫ π v = SSet.const (degeneratePoint a (μ v))) :
    ∃ Q : VertexPaths y, ∀ v, g v → Q.mark v = μ v ∧ Q.path v = π v := by
  classical
  have hv : ∀ v, ∃ (m : levelPoint (X.cells 1) 0) (p : Δ[1] ⟶ ((X.cells 1) _⦋0⦌).obj a),
      intervalVertex 0 ≫ p = SSet.const (vertexOf y v) ∧
        intervalVertex 1 ≫ p = SSet.const (degeneratePoint a m) ∧ (g v → m = μ v ∧ p = π v) := by
    intro v
    by_cases hg : g v
    · exact ⟨μ v, π v, h₀ v hg, h₁ v hg, fun _ => ⟨rfl, rfl⟩⟩
    obtain ⟨c, hc⟩ := (isWeakEquivalence_cells_vertex hX a.unop).bijective_mapπ₀.2
      (SSet.π₀.mk (vertexOf y v))
    obtain ⟨m, rfl⟩ := SSet.π₀.mk_surjective c
    rw [SSet.mapπ₀_mk] at hc
    have : SSet.KanComplex (((X.cells 1) _⦋0⦌).obj a) := hX.2.1 _
    obtain ⟨ε⟩ := Canon.nonempty_edge_of_π₀_mk_eq hc.symm
    exact ⟨m, SSet.yonedaEquiv.symm ε.edge, intervalVertex_zero_comp_edge ε,
      intervalVertex_one_comp_edge ε, fun hg' => absurd hg' hg⟩
  choose m p hp₀ hp₁ hp using hv
  exact ⟨⟨m, p, hp₀, hp₁⟩, hp⟩

end HigherCat.Bridge
