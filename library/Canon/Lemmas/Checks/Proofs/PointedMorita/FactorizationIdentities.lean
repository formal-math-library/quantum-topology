import Canon.Lemmas.Checks.PointedMorita.CellFaces
import Canon.Lemmas.Checks.PointedMorita.FlagGridFaces
import Canon.Lemmas.Checks.Proofs.PointedMorita.FactorizationCells
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence

/-!
# The identities of the pointed Morita category

A factorization algebra on `ℝⁿ` that is constructible for a flag of `k` subspaces is constructible for
a flag of `k + 1` subspaces too.  As a `(k + 1)`-morphism of the pointed Morita category it is the
identity of the `k`-morphism.

## Main definitions and results

* `FactorizationHomology.flagDegeneracy`: the map of shapes that gives the identities.
* `FactorizationHomology.IsFlagConstructible.succ`
* `HigherCat.PointedPresentation.IsCell.identity`
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open InfinityCat InfinityCat.CatTransfer FactorizationHomology Checks.PointedMorita

noncomputable section

namespace FactorizationHomology

/-- A factorization algebra that is constructible for a flag is constructible for every longer one. -/
theorem IsFlagConstructible.succ {n k : ℕ} {C : SymmetricMonoidalInfinityCategory.{u}}
    {F : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ C.total} (hF : IsFlagConstructible k C F) :
    IsFlagConstructible (k + 1) C F :=
  ⟨hF.1, fun _ _ h hU hW hr => hF.2 _ _ h hU hW fun r h => hr r (h.trans k.le_succ)⟩

/-- The map from the shape of a `(k + 1)`-morphism to the shape of a `k`-morphism that is constant in
the direction `k` and the identity in all other directions. -/
def flagDegeneracy (n k : ℕ) : flagIndex n (k + 1) ⟶ flagIndex n k := fun d =>
  SimplexCategory.mkHom
    ⟨fun j => ⟨min j (flagIndex n k d).len, Nat.lt_succ_of_le (min_le_right _ _)⟩,
      fun _ _ h => Fin.le_def.2 (min_le_min_right _ (Fin.le_def.1 h))⟩

/-- The flag grids for `k + 1` subspaces are flag grids for `k` subspaces. -/
def CubeFlagGrid.degeneracy (n k : ℕ) : CubeFlagGrid.{u} n (k + 1) ⥤ CubeFlagGrid.{u} n k :=
  FlagGrid.map (flagDegeneracy n k) (e := fun _ => id) (fun _ => strictMono_id) fun d j t h h' => by
    have hj : (j : ℕ) ≤ 1 := (Nat.le_of_lt_succ j.2).trans (length_flagIndex_le n (k + 1) d)
    refine ⟨(sub_le_sub_right (Nat.cast_le.2 (min_le_left _ _)) 1).trans_lt h, h'.trans_le ?_⟩
    rcases lt_or_ge (d : ℕ) k with hd | hd
    · have hl : (flagIndex n k d).len = 1 := congrArg SimplexCategory.len (if_pos hd)
      rw [flagUpper, flagUpper, if_pos hd, if_pos (hd.trans k.lt_succ_self)]
      exact Nat.cast_le.2 (le_min le_rfl (hj.trans hl.ge))
    · rw [flagUpper, flagUpper, if_neg hd.not_gt]
      split_ifs
      exacts [Nat.cast_le_one.2 hj, le_rfl]

end FactorizationHomology

namespace HigherCat

variable {m n k : ℕ} {S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m)}
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)}

/-- **The identity of the `k`-morphism that is given by a factorization algebra is given by the same
factorization algebra.** -/
theorem PointedPresentation.IsCell.identity {P : PointedPresentation S n B}
    {F : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ P.values.total}
    {f : ((B.obj (1 : ℕ)).obj (op (flagIndex (n + 1 + m) k))) _⦋0⦌} (h : P.IsCell k F f) :
    P.IsCell (k + 1) F
      (((B.obj (1 : ℕ)).map (flagDegeneracy (n + 1 + m) k).op).app (op ⦋0⦌) f) := by
  obtain ⟨M, F', hM, hF', e, hE⟩ := h
  exact ⟨nerveMap (Globular.map (flagDegeneracy n k)) ≫ M, F',
    hM.map (flagDegeneracy (n + 1 + m) k) (Fin.ext (Nat.zero_min _)), hF', e,
    areNaturallyEquivalentOver_comp_left (nerveMap (CubeFlagGrid.degeneracy n k)) hE⟩

end HigherCat
