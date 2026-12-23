import Canon.Lemmas.ComparisonTheorems.TCPresentation.PowerAtOne
import Canon.Lemmas.Checks.PointedMorita.Cells
import Canon.Lemmas.Checks.Proofs.PointedMorita.Sheets

/-!
# The copies that a map to the one-point set keeps

For a map `ψ` from the set of copies of a space to the one-point set, the functor `sheets` sends a
family of open subsets to the family of their copies that `ψ` keeps.

## Main results

* `FactorizationHomology.sectR_comp_sheets`
-/

universe u

open CategoryTheory TopologicalSpace InfinityCat Checks.PointedMorita

namespace FactorizationHomology

/-- Families with the same number of members and the same members are equal. -/
theorem OpenFam.eq_of_mem_eq {X : Type u} [TopologicalSpace X] {U V : OpenFam X}
    (h : U.card = V.card) (h' : ∀ i, U.mem i = V.mem (Fin.cast h i)) : U = V := by
  obtain ⟨m, U⟩ := U
  obtain ⟨n, V⟩ := V
  obtain rfl : m = n := h
  exact congrArg (OpenFam.mk m) (funext h')

/-- At a map to the one-point set the functor `sheets` gives the copies that the map keeps. -/
theorem sectR_comp_sheets (Y : Type u) [TopologicalSpace Y] {r : ℕ}
    (ψ : FinPtd.of.{u} r ⟶ FinPtd.of 1) :
    Prod.sectR (Under.mk ψ) (OpenFam Y) ⋙ sheets Y r = sheet Y ψ := by
  have : (OpenFam.index (Fin r × Y)).Faithful := ⟨fun h => Subtype.ext h⟩
  refine functor_eq_of_comp_eq (OpenFam.index _) (fun U => OpenFam.eq_of_mem_eq (one_mul _)
    fun (k : Fin (1 * U.card)) => ?_) (congrArg (OpenFam.index Y ⋙ ·) FinPtd.sectR_comp_smash)
  have h : (finProdFinEquiv.symm k).2 = Fin.cast (one_mul U.card) k :=
    Fin.ext (Nat.mod_eq_of_lt (k.2.trans_eq (one_mul U.card)))
  change sheetsOpen ψ (finProdFinEquiv.symm k).1 (U.mem (finProdFinEquiv.symm k).2) = _
  rw [h, Subsingleton.elim (finProdFinEquiv.symm k).1 0]
  rfl

end FactorizationHomology
