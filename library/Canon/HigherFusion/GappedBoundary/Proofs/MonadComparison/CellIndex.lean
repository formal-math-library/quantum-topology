import Canon.HigherFusion.GappedBoundary.BarShape
import Canon.Other.Proofs.HigherCategory.SimplicialSpace.Index

/-!
# Cells of the walking monad and right module with two indices

The walking monad and right module are constant in the third direction, so their cells are indexed
by two simplices. A presheaf of sets over these cells has the product property when an element
over a cell is the same as a family of elements over its steps, the cells of index `(1, 1)` at
successive segments and successive rows.

## Main definitions

* `HigherFusion.moduleCells₂ S`: the cells with two indices.
* `HigherFusion.IsProductOverSteps p`: the product property.
* `HigherFusion.HasShape w o n m`: a step from `1` to `o` from `n` free letters to `m`.
* `HigherFusion.IsWhiskerComp a c d`: `d` is `c` whiskered by the module, then `a`.
-/

open CategoryTheory Simplicial Opposite

namespace HigherFusion

open Canon (MultiSimplex)

/-- The cells of the walking monad with two modules with all their objects in `S`, indexed by the
first two directions. -/
def moduleCells₂ (S : Set (Fin 3)) : (MultiSimplex 2)ᵒᵖ ⥤ Type where
  obj K := {w : MonadModulesCell (K.unop 0).len (K.unop 1).len // ∀ i, w.obj i ∈ S}
  map f := ↾fun w => ⟨w.1.restrict (f.unop 0) (f.unop 1), fun i => by
    exact w.2 ((f.unop 0).toOrderHom i)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The cells with two indices of a smaller set of objects, among those of a larger one. -/
def moduleCells₂Incl {S T : Set (Fin 3)} (h : S ⊆ T) :
    moduleCells₂ S ⟶ moduleCells₂ T where
  app _ := ↾fun w => ⟨w.1, fun i => h (w.2 i)⟩
  naturality _ _ _ := rfl

/-- The walking monad's cells with two indices. -/
abbrev monadCells₂ : (MultiSimplex 2)ᵒᵖ ⥤ Type :=
  moduleCells₂ {1}

/-- The walking right module's cells with two indices. -/
abbrev rightModuleCells₂ : (MultiSimplex 2)ᵒᵖ ⥤ Type :=
  moduleCells₂ {0}ᶜ

/-- The inclusion of the monad's cells in the right module's. -/
abbrev monadCells₂Incl : monadCells₂ ⟶ rightModuleCells₂ :=
  moduleCells₂Incl (by simp)

/-- The index of `a` segments and `b` steps. -/
def biIndex (a b : ℕ) : MultiSimplex 2
  | 0 => ⦋a⦌
  | 1 => ⦋b⦌

/-- The map of indices given in the two directions. -/
def biHom {a b : ℕ} {K : MultiSimplex 2} (θ : ⦋a⦌ ⟶ K 0) (φ : ⦋b⦌ ⟶ K 1) : biIndex a b ⟶ K
  | 0 => θ
  | 1 => φ

/-- The step at a segment and a row. -/
def stepAt {K : MultiSimplex 2} (i : Fin (K 0).len) (r : Fin (K 1).len) : biIndex 1 1 ⟶ K :=
  biHom (SimplexCategory.mkOfSucc i) (SimplexCategory.mkOfSucc r)

/-- **The product property.** Over every cell, an element is a family of elements over its
steps. -/
def IsProductOverSteps {D C : (MultiSimplex 2)ᵒᵖ ⥤ Type} (p : D ⟶ C) : Prop :=
  ∀ (K : MultiSimplex 2) (w : C.obj (op K))
    (x : Fin (K 0).len → Fin (K 1).len → D.obj (op (biIndex 1 1))),
    (∀ i r, p.app _ (x i r) = C.map (stepAt i r).op w) →
      ∃! y : D.obj (op K), p.app _ y = w ∧ ∀ i r, D.map (stepAt i r).op y = x i r

/-- The sub-cell between two objects and two rows. -/
def cellFaceAt {K : MultiSimplex 2} (i j : Fin ((K 0).len + 1)) (hij : i ≤ j)
    (r s : Fin ((K 1).len + 1)) (hrs : r ≤ s) : biIndex 1 1 ⟶ K :=
  biHom (SimplexCategory.mkOfLe i j hij) (SimplexCategory.mkOfLe r s hrs)

/-- The whole of a cell, as a step. -/
abbrev wholeOf (K : MultiSimplex 2) : biIndex 1 1 ⟶ K :=
  cellFaceAt 0 (Fin.last _) (Fin.zero_le _) 0 (Fin.last _) (Fin.zero_le _)

/-- The number of free letters of a row of a step: the marked letter of the module is left out. -/
def letters {a b : ℕ} (w : MonadModulesCell a b) (r : Fin (b + 1)) : ℕ :=
  w.len r 0 (Fin.last a) (Fin.zero_le _) - if w.obj (Fin.last a) = 2 then 1 else 0

/-- A step from `1` to `o` between words with `n` and with `m` free letters. -/
def HasShape (w : rightModuleCells₂.obj (op (biIndex 1 1))) (o : Fin 3) (n m : ℕ) : Prop :=
  w.1.obj (0 : Fin 2) = 1 ∧ w.1.obj (1 : Fin 2) = o ∧ letters w.1 (0 : Fin 2) = n ∧
    letters w.1 (1 : Fin 2) = m

variable {D : (MultiSimplex 2)ᵒᵖ ⥤ Type}

/-- An identity step: one that comes from a row. -/
def IsIdentityStep (e : D.obj (op (biIndex 1 1))) : Prop :=
  ∃ x : D.obj (op (biIndex 1 0)),
    D.map (biHom (K := biIndex 1 0) (𝟙 ⦋1⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).op x = e

/-- `d` is `c` whiskered by an identity of the module, followed by `a`: the whiskering is the
whole of an element with two segments, the composite that of an element with two steps. -/
def IsWhiskerComp (a c d : D.obj (op (biIndex 1 1))) : Prop :=
  ∃ (x : D.obj (op (biIndex 2 1))) (y : D.obj (op (biIndex 1 2))),
    D.map (stepAt (K := biIndex 2 1) (0 : Fin 2) (0 : Fin 1)).op x = c ∧
    IsIdentityStep (D.map (stepAt (K := biIndex 2 1) (1 : Fin 2) (0 : Fin 1)).op x) ∧
    D.map (stepAt (K := biIndex 1 2) (0 : Fin 1) (0 : Fin 2)).op y =
      D.map (wholeOf (biIndex 2 1)).op x ∧
    D.map (stepAt (K := biIndex 1 2) (0 : Fin 1) (1 : Fin 2)).op y = a ∧
    D.map (wholeOf (biIndex 1 2)).op y = d

end HigherFusion
