import Canon.HigherFusion.Ribbon.Category

/-!
# Cells with a second height

Over a cell with one interval in the last direction, below a height `B`, there is the cell with
the interval `[B, B + 1]` as a second one and the cell with that interval alone.  An operator
between such cells carries the two constructions to one another.

## Main definitions

* `HigherFusion.BoxCell.withUpper`, `HigherFusion.BoxCell.upper`: the two cells.
* `HigherFusion.BoxCell.lowerOperator`, `HigherFusion.BoxCell.upperOperator`: the inclusions.
* `HigherFusion.BoxCell.withUpperMap`, `HigherFusion.BoxCell.upperMap`: operators between them.
-/

open CategoryTheory HigherBord

noncomputable section

namespace HigherFusion.BoxCell

variable (e : BoxCell) (B : ℝ)

/-- Without steps in the last direction there is one index. -/
theorem eq_zero_of_len {e : BoxCell} (hl : e.cell.len 2 = 0) (j : Fin (e.cell.len 2 + 1)) :
    j = 0 :=
  Fin.ext (by have := j.isLt; simp only [Fin.val_zero]; omega)

/-- The two intervals in the last direction: the first of the cell and `[B, B + 1]`. -/
def heightPair (h : ∀ s, (e.cell.I 2).b 0 s < B) : IntSimplex 1 e.cell.dim where
  a j s := ![(e.cell.I 2).a 0 s, B] j
  b j s := ![(e.cell.I 2).b 0 s, B + 1] j
  smooth_a j := by
    fin_cases j
    exacts [(e.cell.I 2).smooth_a 0, ExtSimplex.isSmooth_const B]
  smooth_b j := by
    fin_cases j
    exacts [(e.cell.I 2).smooth_b 0, ExtSimplex.isSmooth_const (B + 1)]
  lt j s := by
    fin_cases j
    exacts [(e.cell.I 2).lt 0 s, lt_add_one B]
  a_mono i j hij s := by
    fin_cases i <;> fin_cases j
    exacts [le_rfl, (((e.cell.I 2).lt 0 s).trans (h s)).le, absurd hij (by decide), le_rfl]
  b_mono i j hij s := by
    fin_cases i <;> fin_cases j
    exacts [le_rfl, ((h s).trans (lt_add_one B)).le, absurd hij (by decide), le_rfl]

/-- The two intervals do not meet. -/
theorem heightPair_separated (h : ∀ s, (e.cell.I 2).b 0 s < B) {j j' : Fin 2} (hj : j < j')
    (s : ExtSimplex e.cell.dim) : (e.heightPair B h).b j s < (e.heightPair B h).a j' s := by
  fin_cases j <;> fin_cases j'
  exacts [absurd hj (by decide), h s, absurd hj (by decide), absurd hj (by decide)]

/-- The cell with `[B, B + 1]` as second interval in the last direction. -/
def withUpper (h : ∀ s, (e.cell.I 2).b 0 s < B) : BoxCell :=
  (⟨e.cell.dim, ![e.cell.len 0, e.cell.len 1, 1],
    ⟨Fin.cons (α := fun i => IntSimplex (![e.cell.len 0, e.cell.len 1, 1] i) e.cell.dim)
        (e.cell.I 0) (Fin.cons (e.cell.I 1) (Fin.cons (e.heightPair B h) finZeroElim)),
      fun i j j' hj s => by
        fin_cases i
        · exact e.cell.separated 0 hj s
        · exact e.cell.separated 1 hj s
        · exact e.heightPair_separated B h hj s⟩⟩ : Cell)

/-- The cell with `[B, B + 1]` as the only interval in the last direction. -/
def upper : BoxCell :=
  (⟨e.cell.dim, ![e.cell.len 0, e.cell.len 1, 0],
    ⟨Fin.cons (α := fun i => IntSimplex (![e.cell.len 0, e.cell.len 1, 0] i) e.cell.dim)
        (e.cell.I 0) (Fin.cons (e.cell.I 1)
          (Fin.cons (IntSimplex.const 0 e.cell.dim B (B + 1) (lt_add_one B)) finZeroElim)),
      fun i j j' hj s => by
        fin_cases i
        · exact e.cell.separated 0 hj s
        · exact e.cell.separated 1 hj s
        · exact absurd hj (not_lt.2 (Subsingleton.elim (α := Fin 1) j j').ge)⟩⟩ : Cell)

variable (h : ∀ s, (e.cell.I 2).b 0 s < B)

/-- The inclusion of the cell at the lower height. -/
def lowerOperator (hl : e.cell.len 2 = 0) : e ⟶ e.withUpper B h :=
  ⟨(OrderHom.id, Fin.cons OrderHom.id (Fin.cons OrderHom.id
    (Fin.cons (OrderHom.const _ 0) finZeroElim))), fun i j s => by
      fin_cases i
      · exact ⟨(congrArg ((e.cell.I 0).a j) (ExtSimplex.map_id s)).le,
          (congrArg ((e.cell.I 0).b j) (ExtSimplex.map_id s)).ge⟩
      · exact ⟨(congrArg ((e.cell.I 1).a j) (ExtSimplex.map_id s)).le,
          (congrArg ((e.cell.I 1).b j) (ExtSimplex.map_id s)).ge⟩
      · obtain rfl := eq_zero_of_len hl j
        exact ⟨(congrArg ((e.cell.I 2).a 0) (ExtSimplex.map_id s)).le,
          (congrArg ((e.cell.I 2).b 0) (ExtSimplex.map_id s)).ge⟩⟩

/-- The inclusion of the cell at the upper height. -/
def upperOperator : e.upper B ⟶ e.withUpper B h :=
  ⟨(OrderHom.id, Fin.cons OrderHom.id (Fin.cons OrderHom.id
    (Fin.cons (OrderHom.const _ 1) finZeroElim))), fun i j s => by
      fin_cases i
      · exact ⟨(congrArg ((e.cell.I 0).a j) (ExtSimplex.map_id s)).le,
          (congrArg ((e.cell.I 0).b j) (ExtSimplex.map_id s)).ge⟩
      · exact ⟨(congrArg ((e.cell.I 1).a j) (ExtSimplex.map_id s)).le,
          (congrArg ((e.cell.I 1).b j) (ExtSimplex.map_id s)).ge⟩
      · exact ⟨le_rfl, le_rfl⟩⟩

variable {e B h} {c : BoxCell} (u : c ⟶ e) (hc : ∀ s, (c.cell.I 2).b 0 s < B)

/-- An operator between cells with one interval in the last direction, with second heights. -/
def withUpperMap (hl : e.cell.len 2 = 0) : c.withUpper B hc ⟶ e.withUpper B h :=
  ⟨(u.1.1, Fin.cons (u.1.2 0) (Fin.cons (u.1.2 1) (Fin.cons OrderHom.id finZeroElim))),
    fun i j s => by
      fin_cases i
      · exact u.2 0 j s
      · exact u.2 1 j s
      · fin_cases j
        · have h0 : u.1.2 2 0 = 0 := eq_zero_of_len hl _
          have := u.2 2 0 s
          rwa [h0] at this
        · exact ⟨le_rfl, le_rfl⟩⟩

/-- An operator between cells, at the upper height. -/
def upperMap : c.upper B ⟶ e.upper B :=
  ⟨(u.1.1, Fin.cons (u.1.2 0) (Fin.cons (u.1.2 1) (Fin.cons OrderHom.id finZeroElim))),
    fun i j s => by
      fin_cases i
      · exact u.2 0 j s
      · exact u.2 1 j s
      · exact ⟨le_rfl, le_rfl⟩⟩

/-- The operators commute with the lower inclusions. -/
theorem lowerOperator_comp_withUpperMap (hl : e.cell.len 2 = 0) (hlc : c.cell.len 2 = 0) :
    c.lowerOperator B hc hlc ≫ withUpperMap (h := h) u hc hl =
      u ≫ e.lowerOperator B h hl := by
  refine Subtype.ext (Prod.ext rfl (funext fun i => OrderHom.ext _ _ (funext fun j => ?_)))
  fin_cases i <;> rfl

/-- The operators commute with the upper inclusions. -/
theorem upperMap_comp_upperOperator (hl : e.cell.len 2 = 0) :
    upperMap u ≫ e.upperOperator B h =
      c.upperOperator B hc ≫ withUpperMap (h := h) u hc hl := by
  refine Subtype.ext (Prod.ext rfl (funext fun i => OrderHom.ext _ _ (funext fun j => ?_)))
  fin_cases i <;> rfl

/-- Below a height for the target of an operator is below it for the source. -/
theorem forall_lt_of_hom (hl : e.cell.len 2 = 0) (h : ∀ s, (e.cell.I 2).b 0 s < B)
    (u : c ⟶ e) : ∀ s, (c.cell.I 2).b 0 s < B := fun s => by
  have h0 : u.1.2 2 0 = 0 := eq_zero_of_len hl _
  have := (u.2 2 0 s).2
  rw [h0] at this
  exact this.trans_lt (h _)

/-- A cell over a point is below some height. -/
theorem exists_forall_lt (hd : e.cell.dim = 0) : ∃ B : ℝ, ∀ s, (e.cell.I 2).b 0 s < B :=
  ⟨(e.cell.I 2).b 0 (ExtSimplex.vertex 0) + 1, fun s => by
    have : Subsingleton (ExtSimplex e.cell.dim) := by rw [hd]; infer_instance
    rw [Subsingleton.elim s (ExtSimplex.vertex 0)]
    exact lt_add_one _⟩

end HigherFusion.BoxCell

end
