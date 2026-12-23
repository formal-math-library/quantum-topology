import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsRule

/-!
# Cells folded along a line

A folded grid is a finite set of cells of the quadrant, some of which are inner and the others lie
on the fold, such that a cell below an inner one is inner and no two cells on the fold increase
strictly in both coordinates. An inner cell stands for two points, mirror images in the line of
the fold, and a cell on the fold for one.

## Main definitions

* `Canon.FoldGrid`, with its category structure
* `Canon.FoldGrid.count` and `Canon.FoldGrid.cellCount`
-/

open CategoryTheory

namespace Canon

/-- A finite set of cells with a staircase of cells on the fold. -/
@[ext]
structure FoldGrid : Type where
  /-- The cells. -/
  cells : Finset (ℕ × ℕ)
  /-- The cells off the fold. -/
  inner : Finset (ℕ × ℕ)
  inner_subset : inner ⊆ cells
  inner_mono : ∀ q ∈ cells, ∀ q' ∈ inner, q ≤ q' → q ∈ inner
  not_lt_lt : ∀ q ∈ cells, ∀ q' ∈ cells, q ∉ inner → q' ∉ inner → q.1 < q'.1 → q'.2 ≤ q.2

namespace FoldGrid

/-- A cell of a folded grid. -/
abbrev Cell (X : FoldGrid) : Type := {q // q ∈ X.cells}

/-- A point over a cell: a cell with a sign, which is positive on the fold. -/
abbrev Point (X : FoldGrid) : Type := {p : X.Cell × Bool // p.2 = false → p.1.1 ∈ X.inner}

/-- A partial map of cells, monotone in each coordinate, keeping the fold on the fold. -/
@[ext]
structure Hom (X Y : FoldGrid) : Type where
  /-- The cell to which a cell goes. -/
  toFun : X.Cell → Option Y.Cell
  mono_fst : ∀ q q' t t', toFun q = some t → toFun q' = some t' → q.1.1 ≤ q'.1.1 → t.1.1 ≤ t'.1.1
  mono_snd : ∀ q q' t t', toFun q = some t → toFun q' = some t' → q.1.2 ≤ q'.1.2 → t.1.2 ≤ t'.1.2
  fold : ∀ q t, toFun q = some t → t.1 ∈ Y.inner → q.1 ∈ X.inner

instance : Category FoldGrid where
  Hom := Hom
  id _ :=
    { toFun := some
      mono_fst := fun _ _ _ _ h h' e ↦ by
        obtain rfl := Option.some.inj h
        obtain rfl := Option.some.inj h'
        exact e
      mono_snd := fun _ _ _ _ h h' e ↦ by
        obtain rfl := Option.some.inj h
        obtain rfl := Option.some.inj h'
        exact e
      fold := fun _ _ h e ↦ by
        obtain rfl := Option.some.inj h
        exact e }
  comp f g :=
    { toFun := fun q ↦ (f.toFun q).bind g.toFun
      mono_fst := fun _ _ _ _ h h' e ↦ by
        obtain ⟨a, ha, ha'⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨b, hb, hb'⟩ := Option.bind_eq_some_iff.1 h'
        exact g.mono_fst _ _ _ _ ha' hb' (f.mono_fst _ _ _ _ ha hb e)
      mono_snd := fun _ _ _ _ h h' e ↦ by
        obtain ⟨a, ha, ha'⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨b, hb, hb'⟩ := Option.bind_eq_some_iff.1 h'
        exact g.mono_snd _ _ _ _ ha' hb' (f.mono_snd _ _ _ _ ha hb e)
      fold := fun _ _ h e ↦ by
        obtain ⟨a, ha, ha'⟩ := Option.bind_eq_some_iff.1 h
        exact f.fold _ _ ha (g.fold _ _ ha' e) }
  id_comp _ := rfl
  comp_id f := Hom.ext (funext fun q ↦ by
    show (f.toFun q).bind some = f.toFun q
    cases f.toFun q <;> rfl)
  assoc _ _ _ := Hom.ext (funext fun _ ↦ Option.bind_assoc _ _ _)

variable {X Y Z : FoldGrid}

theorem id_toFun (q : X.Cell) : Hom.toFun (𝟙 X) q = some q := rfl

theorem comp_toFun (f : X ⟶ Y) (g : Y ⟶ Z) (q : X.Cell) :
    (f ≫ g).toFun q = (f.toFun q).bind g.toFun :=
  rfl

/-- The numbering of the points. -/
noncomputable def index (X : FoldGrid) : X.Point ≃ Fin (Fintype.card X.Point) :=
  Fintype.equivFin _

/-- The numbering of the cells. -/
noncomputable def cellIndex (X : FoldGrid) : X.Cell ≃ Fin (Fintype.card X.Cell) :=
  Fintype.equivFin _

/-- The point to which a point goes: the sign is kept off the fold and forgotten on it. -/
def pointMap (f : X ⟶ Y) (p : X.Point) : Option Y.Point :=
  (f.toFun p.1.1).map fun t ↦
    if h : t.1 ∈ Y.inner then ⟨(t, p.1.2), fun _ ↦ h⟩ else ⟨(t, true), fun e ↦ nomatch e⟩

theorem pointMap_id (p : X.Point) : pointMap (𝟙 X) p = some p := by
  obtain ⟨⟨q, s⟩, h⟩ := p
  simp only [pointMap, id_toFun, Option.map_some]
  split_ifs with hq
  · rfl
  · cases s
    · exact absurd (h rfl) hq
    · rfl

theorem pointMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (p : X.Point) :
    pointMap (f ≫ g) p = (pointMap f p).bind (pointMap g) := by
  simp only [pointMap, comp_toFun]
  rcases ht : f.toFun p.1.1 with - | t
  · simp
  simp only [Option.bind_some, Option.map_some]
  rcases hu : g.toFun t with - | u
  · split_ifs <;> simp [pointMap, hu]
  · by_cases h : t.1 ∈ Y.inner
    · simp [pointMap, h, hu]
    · have : u.1 ∉ Z.inner := fun e ↦ h (g.fold t u hu e)
      simp [pointMap, h, hu, this]

/-- The points of folded grids: two over an inner cell, one over a cell on the fold. -/
noncomputable def count : FoldGrid ⥤ SegalGamma where
  obj X := ⟨Fintype.card X.Point⟩
  map {X Y} f := ⟨fun i ↦ (pointMap f (X.index.symm i)).map Y.index⟩
  map_id X := SegalGamma.Hom.ext (funext fun i ↦ by
    show (pointMap (𝟙 X) (X.index.symm i)).map X.index = some i
    rw [pointMap_id, Option.map_some, Equiv.apply_symm_apply])
  map_comp {X Y Z} f g := SegalGamma.Hom.ext (funext fun i ↦ by
    show (pointMap (f ≫ g) (X.index.symm i)).map Z.index =
      ((pointMap f (X.index.symm i)).map Y.index).bind
        fun j ↦ (pointMap g (Y.index.symm j)).map Z.index
    rw [pointMap_comp]
    cases pointMap f (X.index.symm i) with
    | none => rfl
    | some p => simp)

theorem count_map_toFun (f : X ⟶ Y) (p : X.Point) :
    (count.map f).toFun (X.index p) = (pointMap f p).map Y.index :=
  congrArg (fun a ↦ (pointMap f a).map Y.index) (Equiv.symm_apply_apply _ _)

/-- The cells of folded grids. -/
noncomputable def cellCount : FoldGrid ⥤ SegalGamma where
  obj X := ⟨Fintype.card X.Cell⟩
  map {X Y} f := ⟨fun i ↦ (f.toFun (X.cellIndex.symm i)).map Y.cellIndex⟩
  map_id X := SegalGamma.Hom.ext (funext fun i ↦ by
    show (Hom.toFun (𝟙 X) (X.cellIndex.symm i)).map X.cellIndex = some i
    rw [id_toFun, Option.map_some, Equiv.apply_symm_apply])
  map_comp {X Y Z} f g := SegalGamma.Hom.ext (funext fun i ↦ by
    show ((f ≫ g).toFun (X.cellIndex.symm i)).map Z.cellIndex =
      ((f.toFun (X.cellIndex.symm i)).map Y.cellIndex).bind
        fun j ↦ (g.toFun (Y.cellIndex.symm j)).map Z.cellIndex
    rw [comp_toFun]
    cases f.toFun (X.cellIndex.symm i) with
    | none => rfl
    | some p => simp)

/-- The positive point over a cell. -/
abbrev pos (q : X.Cell) : X.Point := ⟨(q, true), fun h ↦ nomatch h⟩

/-- The negative point over an inner cell. -/
abbrev neg (q : X.Cell) (h : q.1 ∈ X.inner) : X.Point := ⟨(q, false), fun _ ↦ h⟩

theorem eq_pos_or_eq_neg (p : X.Point) :
    p = pos p.1.1 ∨ ∃ h, p = neg p.1.1 h := by
  obtain ⟨⟨q, s⟩, h⟩ := p
  cases s
  · exact Or.inr ⟨h rfl, rfl⟩
  · exact Or.inl rfl

theorem pointMap_pos (f : X ⟶ Y) (q : X.Cell) : pointMap f (pos q) = (f.toFun q).map pos := by
  cases h : f.toFun q with
  | none => simp [pointMap, h]
  | some t => simp only [pointMap, h, Option.map_some]; split_ifs <;> rfl

theorem pointMap_neg (f : X ⟶ Y) (q : X.Cell) (h : q.1 ∈ X.inner) {t : Y.Cell}
    (e : f.toFun q = some t) :
    pointMap f (neg q h) = some (if ht : t.1 ∈ Y.inner then neg t ht else pos t) := by
  simp [pointMap, e, neg, pos]

theorem pointMap_eq_none_iff (f : X ⟶ Y) (p : X.Point) :
    pointMap f p = none ↔ f.toFun p.1.1 = none :=
  Option.map_eq_none_iff

theorem exists_of_pointMap_eq_some {f : X ⟶ Y} {p : X.Point} {w : Y.Point}
    (h : pointMap f p = some w) : f.toFun p.1.1 = some w.1.1 := by
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [ht]
  split_ifs <;> rfl

theorem count_map_ne_none (f : X ⟶ Y) (p : X.Point) :
    (count.map f).toFun (X.index p) ≠ none ↔ f.toFun p.1.1 ≠ none := by
  rw [count_map_toFun]
  exact not_congr (Option.map_eq_none_iff.trans (pointMap_eq_none_iff f p))

/-- Two cells on the fold are ordered by a weakly antidiagonal relation. -/
theorem antidiagonal (q q' : X.Cell) (h : q.1 ∉ X.inner) (h' : q'.1 ∉ X.inner) :
    q.1.1 ≤ q'.1.1 ∧ q'.1.2 ≤ q.1.2 ∨ q'.1.1 ≤ q.1.1 ∧ q.1.2 ≤ q'.1.2 := by
  have h₁ := X.not_lt_lt q.1 q.2 q'.1 q'.2 h h'
  have h₂ := X.not_lt_lt q'.1 q'.2 q.1 q.2 h' h
  rcases lt_trichotomy q.1.1 q'.1.1 with e | e | e
  · exact Or.inl ⟨e.le, h₁ e⟩
  · rcases le_total q.1.2 q'.1.2 with e' | e'
    · exact Or.inr ⟨e.ge, e'⟩
    · exact Or.inl ⟨e.le, e'⟩
  · exact Or.inr ⟨e.le, h₂ e⟩

end FoldGrid

end Canon
