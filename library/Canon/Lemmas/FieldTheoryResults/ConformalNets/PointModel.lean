/-
The point as a 3-category: bicategories of points are trivial.
-/
import Canon.CobordismLurie.HomotopyBicategory
import Canon.HigherCat.HoMonoidal
import Canon.Lemmas.HigherCat.GammaMonoidComplete
import Canon.Lemmas.HigherCat.LevelwiseTerminal
import Canon.Lemmas.HigherCat.TerminalLevels

/-!
# Multisimplicial spaces of points as bicategories

The homotopy 2-category of a fold Segal space whose levels are points has at most one cell of each
kind between given ones, and the constant `Γ`-object of the trivial monoid has such levels.

## Main results

* `FieldTheoryResults.ConformalNets.PointModel.subsingleton_one`, `subsingleton_two`: uniqueness of cells.
* `FieldTheoryResults.ConformalNets.PointModel.isTerminal_gammaConst_unit`: the point is the trivial monoid.
-/

open CategoryTheory Limits Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open CobordismLurie MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace FieldTheoryResults.ConformalNets.PointModel

variable {n : ℕ} {V : NUpleSimplicialSpace.{0} (n + 2)} {hV : IsNFoldSegal V}
  (hX : ∀ K, Nonempty (IsTerminal (V.obj K)))
include hX

/-- There is one 1-morphism at most. -/
theorem subsingleton_one (a b : HomotopyBicategory V hV) : Subsingleton (a ⟶ b) := by
  obtain ⟨h⟩ := nonempty_isTerminal_homSpace_obj V hX a.obj b.obj (op (zeroIndex (n + 1)))
  have := subsingleton_vertices_of_isTerminal h
  exact ⟨fun f g => congrArg HomotopyBicategory.homMk (Subsingleton.elim
    (HomotopyBicategory.Hom.arrow f) (HomotopyBicategory.Hom.arrow g))⟩

/-- There is one 2-morphism at most. -/
theorem subsingleton_two {a b : HomotopyBicategory V hV} (f g : a ⟶ b) : Subsingleton (f ⟶ g) :=
  ⟨fun u v => by
    obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective u
    obtain ⟨z', rfl⟩ := SSet.π₀.mk_surjective v
    have h := nonempty_isTerminal_homSpace_obj V hX a.obj b.obj
    obtain ⟨h0⟩ := h (op ((consFunctor n).obj (⦋0⦌, zeroIndex n)))
    obtain ⟨h1⟩ := h (op ((consFunctor n).obj (⦋1⦌, zeroIndex n)))
    have := subsingleton_vertices_of_isTerminal
      (hoPullback.isTerminal (lift ((V.homSpace a.obj b.obj).zeroSlice.map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) ((V.homSpace a.obj b.obj).zeroSlice.map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
        (lift (SSet.const ((V.homSpace a.obj b.obj).objZero (HomotopyBicategory.Hom.arrow f)))
          (SSet.const ((V.homSpace a.obj b.obj).objZero (HomotopyBicategory.Hom.arrow g))))
        h1 SSet.stdSimplex.isTerminalObj₀ (isTerminalTensor h0 h0))
    exact congrArg SSet.π₀.mk (this.elim z z')⟩

omit hX

/-- The constant object of the trivial monoid has only points. -/
theorem isTerminal_gammaConst_unit (n : ℕ) (m : SegalGamma) (K) :
    Nonempty (IsTerminal ((((gammaConst n).obj (AddCommMonCat.of Unit)).obj m).obj K)) :=
  ⟨IsTerminal.ofUniqueHom (Y := discrete.obj (Fin (show ℕ from m) → Unit))
    (fun W => { app := fun _ => ↾fun _ _ => () }) fun _ _ => by
      ext
      exact Subsingleton.elim (α := Fin (show ℕ from m) → Unit) _ _⟩

end FieldTheoryResults.ConformalNets.PointModel

end
