import Canon.CobordismLurie.CellsSegal.Statements
import Canon.CobordismGeneral.DualPart.Proofs.CellsLevels
import Canon.Lemmas.CobordismLurie.CellsSegal.Index

/-!
# The cells of a complete n-fold Segal space form a complete 2-fold Segal space

Every slice of the space of cells is a slice of the space itself, so the Segal and completeness
conditions restrict. Globularity in the first direction of the cells is globularity of the space
at its direction `j - 1`; in the second direction the maps to be inverted are isomorphisms.

## Main results

* `CobordismLurie.cellsSpace_isCompleteNFoldSegal_proved`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismLurie

variable {N : ℕ} {X : NUpleSimplicialSpace.{u} N} {j : ℕ}

/-- A row of the space of cells is the slice of `X` in the direction `j - 1`. -/
theorem cellsSpace_slice_zero (hj₀ : 0 < j) (hj : j < N) (k : Fin 2 → SimplexCategory) :
    (cellsSpace j X).slice 0 k =
      X.slice ⟨j - 1, by omega⟩ ((cellIndexFunctor j N).obj (⦋0⦌, k 1)) := by
  rw [cellsSpace_eq_comp]
  change (Prod.sectL SimplexCategory (k 1) ⋙ cellIndexFunctor j N).op ⋙ X = _
  rw [sectL_comp_cellIndexFunctor hj₀ hj]
  rfl

/-- A column of the space of cells is the slice of `X` in the direction `j`. -/
theorem cellsSpace_slice_one (hj : j < N) (k : Fin 2 → SimplexCategory) :
    (cellsSpace j X).slice 1 k =
      X.slice ⟨j, hj⟩ ((cellIndexFunctor j N).obj (k 0, ⦋0⦌)) := by
  rw [cellsSpace_eq_comp]
  change (Prod.sectR (k 0) SimplexCategory ⋙ cellIndexFunctor j N).op ⋙ X = _
  rw [sectR_comp_cellIndexFunctor hj]
  rfl

/-- A change of the index of cells does not move the directions before `j - 1`. -/
theorem isIso_cellIndexFunctor_map {p q : SimplexCategory × SimplexCategory} (f : p ⟶ q)
    (m : Fin N) (hm : (m : ℕ) + 1 < j) : IsIso (((cellIndexFunctor j N).map f) m) := by
  have e : cellIndexFunctor j N ⋙ Pi.eval (fun _ : Fin N => SimplexCategory) m =
      (Functor.const _).obj ⦋1⦌ := by
    rw [cellIndexFunctor, Functor.pi'_eval, if_pos hm]
  have h : IsIso ((cellIndexFunctor j N ⋙ Pi.eval (fun _ : Fin N => SimplexCategory) m).map f) :=
    (NatIso.isIso_map_iff (eqToIso e) f).2 (IsIso.id ⦋1⦌)
  exact h

/-- The cells of an n-fold Segal space form a 2-fold Segal space. -/
theorem isNFoldSegal_cellsSpace (hX : IsNFoldSegal X) (hj₀ : 0 < j) (hj : j < N) :
    IsNFoldSegal (cellsSpace j X) := by
  refine ⟨fun i k => ?_, fun i k m => ?_⟩
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rw [cellsSpace_slice_zero hj₀ hj]
      exact hX.1 _ _
    · rw [cellsSpace_slice_one hj]
      exact hX.1 _ _
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rw [cellsSpace_eq_comp]
      refine CobordismGeneral.DualPart.isWeakEquivalence_map_of_globular
        (i := ⟨j - 1, by omega⟩) (hX.2 _)
        ((cellIndexFunctor j N).map
          (((Pi.eval (fun _ : Fin 2 => SimplexCategory) 0).prod'
            (Pi.eval (fun _ : Fin 2 => SimplexCategory) 1)).map
              ((freezeFunctor 0 k).map (toZero m))))
        (fun l hl => isIso_cellIndexFunctor_map _ l (by simp only [Fin.lt_def] at hl; omega))
        ?_ ?_
      all_goals
        simp only [cellIndexFunctor, Functor.pi'_obj, Functor.prod'_obj]
        rw [if_neg (by omega), if_pos (by omega)]
        rfl
    · have : IsIso ((freezeFunctor 1 k).map (toZero m)) := by
        have : ∀ l, IsIso ((freezeFunctor 1 k).map (toZero m) l) := fun l => by
          obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
          · change IsIso (𝟙 (k 0))
            infer_instance
          · change IsIso (𝟙 ⦋0⦌)
            infer_instance
        exact (Pi.isoMk fun l => asIso ((freezeFunctor 1 k).map (toZero m) l)).isIso_hom
      exact isWeakEquivalence_of_isIso
        ((cellsSpace j X).map ((freezeFunctor 1 k).map (toZero m)).op)

/-- Each column of the cells is a complete Segal space, by completeness in the direction `j`. -/
theorem isCompleteSegalSpace_cellsSpace_slice_one (hX : IsCompleteNFoldSegal X) (hj : j < N)
    (k : Fin 2 → SimplexCategory) : IsCompleteSegalSpace ((cellsSpace j X).slice 1 k) := by
  have e : zeroAfter (⟨j, hj⟩ : Fin N) ((cellIndexFunctor j N).obj (k 0, ⦋0⦌)) =
      (cellIndexFunctor j N).obj (k 0, ⦋0⦌) :=
    funext fun i => by
      simp only [zeroAfter, cellIndexFunctor, Functor.pi'_obj, Fin.lt_def]
      split_ifs <;> first | rfl | omega
  rw [cellsSpace_slice_one hj, ← e]
  exact hX.2.2 _ _

/-- The row of the cells at the second index `0` is a complete Segal space, by completeness in
the direction `j - 1`. -/
theorem isCompleteSegalSpace_cellsSpace_slice_zero (hX : IsCompleteNFoldSegal X) (hj₀ : 0 < j)
    (hj : j < N) (k : Fin 2 → SimplexCategory) :
    IsCompleteSegalSpace ((cellsSpace j X).slice 0 (zeroAfter 0 k)) := by
  have e : zeroAfter (⟨j - 1, by omega⟩ : Fin N) ((cellIndexFunctor j N).obj (⦋0⦌, ⦋0⦌)) =
      (cellIndexFunctor j N).obj (⦋0⦌, ⦋0⦌) :=
    funext fun i => by
      simp only [zeroAfter, cellIndexFunctor, Functor.pi'_obj, Fin.lt_def]
      split_ifs <;> first | rfl | omega
  rw [cellsSpace_slice_zero hj₀ hj, show zeroAfter (0 : Fin 2) k 1 = ⦋0⦌ from rfl, ← e]
  exact hX.2.2 _ _

/-- Proof of `cellsSpace_isCompleteNFoldSegal`.

Route: Lurie gives no proof, as the page only defines adjoints, so this is argued from the
definitions. Slices of the cells are slices of `X` (`sectL_comp_cellIndexFunctor`,
`sectR_comp_cellIndexFunctor`), which gives the Segal conditions (`isNFoldSegal_cellsSpace`) and
completeness (`isCompleteSegalSpace_cellsSpace_slice_zero`,
`isCompleteSegalSpace_cellsSpace_slice_one`); globularity comes from
`CobordismGeneral.DualPart.isWeakEquivalence_map_of_globular`. -/
theorem cellsSpace_isCompleteNFoldSegal_proved {n : ℕ} (X : NUpleSimplicialSpace.{u} n)
    (hX : IsCompleteNFoldSegal X) (j : ℕ) (hj : 0 < j) (hjn : j < n) :
    IsCompleteNFoldSegal (cellsSpace j X) ∧
      (∀ q : SimplexCategory, IsSegalSpace (bisimplicialRow (cellsSpace j X) q)) ∧
      (∀ p : SimplexCategory, IsSegalSpace (bisimplicialColumn (cellsSpace j X) p)) ∧
      ∀ p : SimplexCategory, IsCompleteSegalSpace (bisimplicialColumn (cellsSpace j X) p) :=
  have h := isNFoldSegal_cellsSpace hX.1 hj hjn
  ⟨⟨h, fun _ => hX.2.1 _, fun i => by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact isCompleteSegalSpace_cellsSpace_slice_zero hX hj hjn
      · exact fun k => isCompleteSegalSpace_cellsSpace_slice_one hX hjn _⟩,
    fun _ => h.1 _ _, fun _ => h.1 _ _,
    fun _ => isCompleteSegalSpace_cellsSpace_slice_one hX hjn _⟩

end CobordismLurie
