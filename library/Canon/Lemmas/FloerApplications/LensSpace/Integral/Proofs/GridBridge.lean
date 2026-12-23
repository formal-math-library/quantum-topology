/-
The groups of the levels of a doubly pointed diagram against integral hat grid homology.
-/
import Canon.Lemmas.FloerApplications.Signs.Grid.Proofs.SignedRectangles
import Canon.Lemmas.FloerApplications.Signs.Levels.Proofs.LevelGroups
import Canon.Lemmas.FloerApplications.Signs.TopLevel.Proofs.Assembly
import Canon.Lemmas.FloerApplications.Signs.TopLevel.Proofs.TildeLevels

/-!
# From the levels of a doubly pointed diagram to grid homology

Let the torus diagram of a grid with `m + 1` columns have in every level the groups of `M` with
`m` copies.  Its levels are those of the complex of the decorations, so if no `M x` has torsion
neither does any integral hat group of the grid.

## Main results

* `FarFloer.LensSpace.isAddTorsionFree_gridHomology_of_hasLevelGroups`: no torsion.
* `FarFloer.LensSpace.isAddTorsionFree_gridHomology_of_knotDiagram`: from a diagram of the knot.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.BP FarFloer.Signs
open _root_.Grid (Diagram SignAssignment avoidingBoundary)
open Finsupp (supportedHomology)
open scoped Manifold ContDiff DirectSum

noncomputable section

namespace FarFloer.LensSpace

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

variable {M : ℤ → Type} [∀ a, AddCommGroup (M a)] {m : ℕ} {G : Diagram (m + 1)}

/-- The levels of the complex of the decorations are those of `M` with copies, moved by a
constant. -/
theorem exists_markCells_addEquiv_copiedGroup (hG : G.Presents K)
    (hlev : HasLevelGroups M ⟨Grid.torusDiagram G (Nat.succ_ne_zero m), Grid.blackPoints G⟩ m)
    (S : SignAssignment (m + 1)) :
    ∃ c : ℤ, ∀ b : ℤ, Nonempty (supportedHomology (avoidingBoundary ℤ S.sign G.markCells)
        {x | G.alexander x = fun _ => (b : ℚ)} {x | G.alexander x = fun _ => (b : ℚ)} ≃+
      copiedGroup M m (b + c)) := by
  classical
  have hn := Nat.succ_ne_zero m
  have htt : G.transpose.transpose = G := by
    cases G
    simp [_root_.Grid.Diagram.transpose]
  have hj := classesJoin_of_isKnotDiagramOf K.reverse
    (Grid.isKnotDiagramOf_torusDiagram hn (GridConcordance.presents_transpose hG))
  erw [Grid.finite_range_squareCentre_toFinset] at hj
  rw [htt] at hj
  have : Subsingleton G.Component := Fintype.card_le_one_iff_subsingleton.1 hG.card_eq.le
  obtain ⟨A, hA⟩ := exists_lineGroup_addEquiv_markCells G hn hj (hasRectangleCounts G hn) S
  obtain ⟨J, ⟨o, L, hL, hgroup⟩, hJ⟩ := hA (hlev A)
  obtain ⟨c, hc⟩ := hJ o L hL
  exact ⟨c, fun b => ⟨(hc b).some.symm.trans (hgroup (b + c)).some⟩⟩

/-- **No torsion in grid homology** when the groups of the levels have none. -/
theorem isAddTorsionFree_gridHomology_of_hasLevelGroups (hG : G.Presents K)
    (hlev : HasLevelGroups M ⟨Grid.torusDiagram G (Nat.succ_ne_zero m), Grid.blackPoints G⟩ m)
    (hM : ∀ x, IsAddTorsionFree (M x)) (S : SignAssignment (m + 1)) (i : Fin (m + 1)) (s d : ℤ) :
    IsAddTorsionFree (G.gridHomology ℤ S.sign {i} d fun _ => (s : ℚ)) := by
  obtain ⟨c, hc⟩ := exists_markCells_addEquiv_copiedGroup hG hlev S
  obtain ⟨e⟩ := hc s
  have := Function.Injective.isAddTorsionFree e.toAddMonoidHom e.injective
  exact isAddTorsionFree_gridHomology_of_markCells G hG.comp_eq S i d s

/-- **From a doubly pointed diagram of the knot.**  If the groups `M` of the levels of such a
diagram have no torsion and pairs of basepoints add copies, no integral hat group of any grid of
the knot has torsion.

Route: the torus diagram of the transpose carries the copies, and a grid and its transpose have
the same groups. -/
theorem isAddTorsionFree_gridHomology_of_knotDiagram
    (hmove : IsKeptByRigidMoves (HasLevelGroups M))
    (hdouble : IsDoubledByFingers (HasLevelGroups M))
    {D : PointedDiagram} (z : Fin D.k → D.Surface) (hk : D.k = 1)
    (hK : D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K) (hD : D.IsAdmissible)
    (hform : HasLevelGroups M ⟨D, (Set.finite_range z).toFinset⟩ 0)
    (hM : ∀ x, IsAddTorsionFree (M x)) (hG : G.Presents K) (S : SignAssignment (m + 1))
    (i : Fin (m + 1)) (s d : ℤ) :
    IsAddTorsionFree (G.gridHomology ℤ S.sign {i} d fun _ => (s : ℚ)) := by
  have := isAddTorsionFree_gridHomology_of_hasLevelGroups
    (GridConcordance.presents_transpose hG)
    (hasLevelGroups_torusDiagram hmove hdouble K D z hk hK hD hform hG) hM S (G.O i) s d
  obtain ⟨f⟩ := Diagram.nonempty_gridHomology_linearEquiv_of_inv (G := G) (G' := G.transpose)
    ℤ rfl rfl S S {i} d (s := fun _ => (s : ℚ)) (s' := fun _ => (s : ℚ)) fun _ => rfl
  rw [Finset.map_singleton] at f
  exact Function.Injective.isAddTorsionFree f.toAddEquiv.toAddMonoidHom f.injective

end FarFloer.LensSpace

end
