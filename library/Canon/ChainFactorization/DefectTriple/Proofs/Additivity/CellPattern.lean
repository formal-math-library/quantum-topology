import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.PartialGrid
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.UnitPointing
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.SmallGridFinality

/-!
# Multi-simplices with some cells occupied

A cell pattern is a multi-simplex with a finite pointed set of occupied cells. A map carries
every occupied cell with a target to an occupied one, so it has a map of occupied cells, which
is unique. Partial grids lie over their patterns. At two levels a pattern is itself and the
pattern of all its cells.

## Main definitions

* `Canon.CellPattern`, with `occupied`, `full`, `levels`
* `Canon.CellPattern.isInitialBot`
* `Canon.PartialGrid.toPattern`
-/

open CategoryTheory Limits Opposite Simplicial

namespace Canon

/-- A multi-simplex with some of its cells occupied. -/
structure CellPattern (n : ℕ) where
  /-- The multi-simplex whose tuples of edges index the cells. -/
  index : MultiSimplex n
  /-- The finite pointed set of occupied cells. -/
  size : SegalGamma
  /-- The occupied cells. -/
  cell : Fin size.card → Fin (∏ i, (index i).len)
  cell_injective : Function.Injective cell

namespace CellPattern

variable {n : ℕ}

/-- The inclusion of the occupied cells into all cells. -/
def cellHom (P : CellPattern n) : P.size ⟶ SegalGamma.mk (∏ i, (P.index i).len) :=
  ⟨fun s ↦ some (P.cell s)⟩

/-- A map of multi-simplices with the map of occupied cells it induces. -/
structure Hom (P Q : CellPattern n) where
  /-- The map of multi-simplices. -/
  base : Q.index ⟶ P.index
  /-- The map of occupied cells. -/
  map : P.size ⟶ Q.size
  comm : map ≫ Q.cellHom = P.cellHom ≫ SegalGamma.ofSimplicesHom base

theorem cellHom_cancel {Q : CellPattern n} {A : SegalGamma} {a b : A ⟶ Q.size}
    (h : a ≫ Q.cellHom = b ≫ Q.cellHom) : a = b := by
  refine SegalGamma.Hom.ext (funext fun s ↦ ?_)
  have hs : (a.toFun s).bind Q.cellHom.toFun = (b.toFun s).bind Q.cellHom.toFun :=
    congrArg (fun k ↦ k.toFun s) h
  rcases ha : a.toFun s with - | t <;> rcases hb : b.toFun s with - | t' <;>
    simp only [ha, hb, cellHom, Option.bind_some, Option.bind_none, Option.some.injEq,
      reduceCtorEq] at hs ⊢
  exact Q.cell_injective hs

/-- A map of patterns is known by its map of multi-simplices. -/
theorem Hom.ext_base {P Q : CellPattern n} {f g : Hom P Q} (h : f.base = g.base) : f = g := by
  obtain ⟨θ, a, ha⟩ := f
  obtain ⟨φ, b, hb⟩ := g
  obtain rfl : θ = φ := h
  obtain rfl : a = b := cellHom_cancel (ha.trans hb.symm)
  rfl

instance : Category (CellPattern n) where
  Hom := Hom
  id P := ⟨𝟙 P.index, 𝟙 P.size,
    (Category.id_comp _).trans ((Category.comp_id _).symm.trans
      (congrArg (P.cellHom ≫ ·) ((SegalGamma.ofSimplices n).map_id (op P.index)).symm))⟩
  comp {P Q R} f g := ⟨g.base ≫ f.base, f.map ≫ g.map, by
    rw [Category.assoc, g.comm, ← Category.assoc, f.comm, Category.assoc]
    exact congrArg (P.cellHom ≫ ·)
      ((SegalGamma.ofSimplices n).map_comp f.base.op g.base.op).symm⟩
  id_comp f := Hom.ext_base (Category.comp_id f.base)
  comp_id f := Hom.ext_base (Category.id_comp f.base)
  assoc f g h := Hom.ext_base (Category.assoc h.base g.base f.base).symm

/-- An occupied cell goes to the occupied cell under its image. -/
theorem ofSimplicesHom_cell {P Q : CellPattern n} (f : P ⟶ Q) {s : Fin P.size.card}
    {t : Fin Q.size.card} (h : f.map.toFun s = some t) :
    (SegalGamma.ofSimplicesHom f.base).toFun (P.cell s) = some (Q.cell t) := by
  have h' : (f.map.toFun s).bind Q.cellHom.toFun =
      (SegalGamma.ofSimplicesHom f.base).toFun (P.cell s) :=
    congrArg (fun k ↦ k.toFun s) f.comm
  rw [h] at h'
  exact h'.symm

/-- An occupied cell with a target has an image. -/
theorem exists_map_eq_some {P Q : CellPattern n} (f : P ⟶ Q) {s : Fin P.size.card}
    {γ : Fin (∏ i, (Q.index i).len)}
    (h : (SegalGamma.ofSimplicesHom f.base).toFun (P.cell s) = some γ) :
    ∃ t, f.map.toFun s = some t ∧ Q.cell t = γ := by
  have h' : (f.map.toFun s).bind Q.cellHom.toFun = some γ :=
    (congrArg (fun k ↦ k.toFun s) f.comm).trans h
  obtain ⟨t, ht, hγ⟩ := Option.bind_eq_some_iff.1 h'
  exact ⟨t, ht, Option.some.inj hγ⟩

variable (n) in
/-- The multi-simplex of a pattern, functorially. -/
noncomputable def toBase : CellPattern n ⥤ (MultiSimplex n)ᵒᵖ where
  obj P := op P.index
  map f := f.base.op

variable (n) in
/-- The occupied cells, functorially. -/
noncomputable def occupied : CellPattern n ⥤ SegalGamma where
  obj P := P.size
  map f := f.map

variable (n) in
/-- All cells of a multi-simplex occupied. -/
noncomputable def full : (MultiSimplex n)ᵒᵖ ⥤ CellPattern n where
  obj k := ⟨k.unop, SegalGamma.mk (∏ i, (k.unop i).len), fun β ↦ β, fun _ _ h ↦ h⟩
  map θ := ⟨θ.unop, SegalGamma.ofSimplicesHom θ.unop,
    (Category.comp_id _).trans (Category.id_comp _).symm⟩
  map_id _ := Hom.ext_base rfl
  map_comp _ _ := Hom.ext_base rfl

/-- The pattern at a level: itself at the start and that of all cells at the end. -/
noncomputable def level (P : CellPattern n) : Fin 2 → CellPattern n :=
  Fin.cases P fun _ ↦ (full n).obj (op P.index)

/-- The map of patterns between levels. -/
noncomputable def levelMap {P Q : CellPattern n} (f : P ⟶ Q) (t t' : Fin 2) (h : t ≤ t') :
    P.level t ⟶ Q.level t' :=
  match t, t', h with
  | 0, 0, _ => f
  | 0, 1, _ => ⟨f.base, P.cellHom ≫ SegalGamma.ofSimplicesHom f.base, Category.comp_id _⟩
  | 1, 0, h => absurd h (by decide)
  | 1, 1, _ => (full n).map f.base.op

variable (n) in
/-- The two levels of a pattern: the occupied cells, inserted into all. -/
noncomputable def levels : CellPattern n × Fin 2 ⥤ CellPattern n where
  obj x := x.1.level x.2
  map f := levelMap f.1 _ _ f.2.le
  map_id := fun ⟨P, t⟩ ↦ Hom.ext_base <| by
    fin_cases t <;> rfl
  map_comp {x y z} f g := Hom.ext_base <| by
    obtain ⟨P, t⟩ := x
    obtain ⟨Q, t'⟩ := y
    obtain ⟨R, t''⟩ := z
    have h : t ≤ t' := f.2.le
    have h' : t' ≤ t'' := g.2.le
    revert h h'
    fin_cases t <;> fin_cases t' <;> fin_cases t'' <;>
      intro h h' <;>
      first
      | rfl
      | (simp at h; done)
      | simp at h'

variable (n) in
/-- The pattern without cells. -/
noncomputable def bot : CellPattern n := (full n).obj (op (MultiSimplex.zero n))

theorem card_bot (hn : 1 ≤ n) : (bot n).size.card = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ (⟨0, hn⟩ : Fin n)) rfl

/-- The pattern without cells is initial. -/
noncomputable def isInitialBot (hn : 1 ≤ n) : IsInitial (bot n) :=
  IsInitial.ofUniqueHom
    (fun P ↦ ⟨MultiSimplex.toZero P.index, SegalGamma.zeroHom _ _,
      SegalGamma.Hom.ext (funext fun s ↦ (card_bot hn ▸ s : Fin 0).elim0)⟩)
    fun _ _ ↦ Hom.ext_base (funext fun _ ↦ SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)))

end CellPattern

namespace PartialGrid

variable {n : ℕ}

variable (n) in
/-- The pattern of a partial grid, functorially. -/
noncomputable def toPattern : PartialGrid n ⥤ CellPattern n where
  obj X := ⟨X.index, X.size, X.cell, X.cell_injective⟩
  map f := ⟨f.1, occupiedMap f, occupiedMap_comp_cellHom f⟩
  map_id _ := CellPattern.Hom.ext_base rfl
  map_comp _ _ := CellPattern.Hom.ext_base rfl

end PartialGrid

end Canon
