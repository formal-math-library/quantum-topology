import Canon.HigherCat.SegalFunctor
import Canon.InfinityCat.DeltaMonoidal
import Canon.InfinityCat.FinPointed
import Mathlib.Algebra.BigOperators.Fin

/-!
# The cut functor from `Δⁿ` to pointed finite sets

The functor from the opposite of the `n`-fold product of the simplex category to Segal's
category of pointed finite sets that sends an object to the set of its cells with a base point
added, and its nerve, along which a symmetric monoidal infinity-category is pulled back to an
infinity-category with `n` compatible tensor products.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

namespace DeltaN

variable {n : ℕ}

/-- The number of cells of the object `I = ([i₁], …, [iₙ])`: the product `i₁ ⋯ iₙ`. -/
def numCells (I : Fin n → SimplexCategory) : ℕ := ∏ k, (I k).len

/-- The numbering of the cells of `I = ([i₁], …, [iₙ])` in lexicographic order, the first
coordinate being the most significant one: the cell `(c₁, …, cₙ)` has the number
`c₁ i₂ ⋯ iₙ + c₂ i₃ ⋯ iₙ + ⋯ + cₙ`. -/
def cellEquiv (I : Fin n → SimplexCategory) : Cell I ≃ Fin (numCells I) :=
  (Equiv.piCongrLeft' (fun k => Fin (I k).len) Fin.revPerm).trans
    (finPiFinEquiv.trans (finCongr (Equiv.prod_comp Fin.revPerm.symm fun k => (I k).len)))

/-- The cell of the source of a morphism `f` of `Δⁿ` that covers a cell `c` of its target: the
cell `d` with `f k (d k) ≤ c k` and `c k + 1 ≤ f k (d k + 1)` for every coordinate `k`, if
there is one.  In each coordinate it is given by Segal's functor. -/
def cutCell {X Y : DeltaN.{u} n} (f : X ⟶ Y) (c : Cell Y.shape) : Option (Cell X.shape) :=
  if h : ∀ k, HigherCat.cutIndex (f k).toOrderHom (c k).succ ≠ 0 then
    some fun k => (HigherCat.cutIndex (f k).toOrderHom (c k).succ).pred (h k)
  else none

theorem cutCell_id (X : DeltaN.{u} n) (c : Cell X.shape) : cutCell (𝟙 X) c = some c := by
  have h : ∀ k, HigherCat.cutIndex ((𝟙 X : X ⟶ X) k).toOrderHom (c k).succ = (c k).succ :=
    fun k => HigherCat.cutIndex_id _
  rw [cutCell, dif_pos fun k => by rw [h k]; exact Fin.succ_ne_zero _]
  congr 1
  funext k
  simp only [h k, Fin.pred_succ]

theorem cutCell_comp {X Y Z : DeltaN.{u} n} (f : X ⟶ Y) (g : Y ⟶ Z) (c : Cell Z.shape) :
    cutCell (f ≫ g) c = (cutCell g c).bind (cutCell f) := by
  have hcomp : ∀ k, HigherCat.cutIndex ((f ≫ g) k).toOrderHom (c k).succ =
      HigherCat.cutIndex (f k).toOrderHom
        (HigherCat.cutIndex (g k).toOrderHom (c k).succ) :=
    fun k => HigherCat.cutIndex_comp _ _ _
  by_cases hg : ∀ k, HigherCat.cutIndex (g k).toOrderHom (c k).succ ≠ 0
  · rw [cutCell, cutCell, dif_pos hg, Option.bind_some, cutCell]
    simp only [hcomp, Fin.succ_pred]
  · rw [cutCell, cutCell, dif_neg hg, Option.bind_none, dif_neg]
    intro h
    refine hg fun k hk => h k ?_
    rw [hcomp k, hk, HigherCat.cutIndex_zero]

/-- The **cut functor** `uⁿ` from the opposite of `Δⁿ` to the category of pointed finite
sets.  It sends the object `I = ([i₁], …, [iₙ])` to the pointed set `{*, 1, …, i₁ ⋯ iₙ}` of the
cells of `I` with a base point added, the cells being numbered in lexicographic order, and a
morphism `f` from `J` to `I` of `Δⁿ` to the pointed map that sends a cell `c` of `I` to the
cell `d` of `J` with `f k (d k) ≤ c k` and `c k + 1 ≤ f k (d k + 1)` for every coordinate `k`,
and to the base point if there is no such cell.  In each coordinate this is Segal's functor
from the opposite of the simplex category, so the cut functor is the product of `n` copies of
Segal's functor followed by the smash product of pointed finite sets.

See more: haugseng-higher-morita p.83
Convention: points other than the base point are numbered from 0, and the cell with coordinates c 1, …, c n of the object with i 1, …, i n intervals has the number c 1 i 2 ⋯ i n + c 2 i 3 ⋯ i n + ⋯ + c n: the lexicographic order of the smash product of the source. -/
def cut (n : ℕ) : (DeltaN.{u} n)ᵒᵖ ⥤ FinPtd.{u} where
  obj X := FinPtd.of (numCells X.unop.shape)
  map {X Y} f := fun i =>
    (cutCell f.unop ((cellEquiv X.unop.shape).symm i)).map (cellEquiv Y.unop.shape)
  map_id X := by
    funext i
    change (cutCell (𝟙 X.unop) ((cellEquiv X.unop.shape).symm i)).map _ = some i
    rw [cutCell_id, Option.map_some, Equiv.apply_symm_apply]
  map_comp {X Y Z} f g := by
    funext i
    change (cutCell (g.unop ≫ f.unop) ((cellEquiv X.unop.shape).symm i)).map _ =
      ((cutCell f.unop ((cellEquiv X.unop.shape).symm i)).map (cellEquiv Y.unop.shape)).bind
        fun j => (cutCell g.unop ((cellEquiv Y.unop.shape).symm j)).map (cellEquiv Z.unop.shape)
    rw [cutCell_comp]
    cases cutCell f.unop ((cellEquiv X.unop.shape).symm i) with
    | none => rfl
    | some d => simp

end DeltaN

/-- The map from the nerve of the opposite of `Δⁿ` to the nerve of the category of pointed
finite sets given by the cut functor. -/
def NDelta.cut (n : ℕ) : NDelta.{u} n ⟶ NFin.{u} := nerveMap (DeltaN.cut n)

end InfinityCat
