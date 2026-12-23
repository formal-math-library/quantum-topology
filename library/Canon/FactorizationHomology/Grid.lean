import Canon.FactorizationHomology.FramedOperad
import Canon.InfinityCat.DeltaAlgebra
import Canon.InfinityCat.DeltaCut

/-!
# Grids of boxes

An algebra with `n` compatible multiplications is a diagram indexed by the opposite of the
`n`-fold product `Δⁿ` of the simplex category, and a composite algebra of shape `K` is a
diagram indexed by the opposite of `Δⁿ_{/K}`; an algebra over the little cubes, or the values
of a functor on the open subsets of a manifold, form a diagram indexed by cubes or open sets
and embeddings.  The two kinds of diagrams are compared on grids.

A grid of shape `J → K` consists, in each of the `n` directions, of pairwise disjoint open
intervals, one for each elementary interval of `J`, in increasing order; the products of these
intervals are the boxes of the grid, one for each cell of `J`.  A morphism of grids lies over a
morphism of `Δⁿ_{/K}`, and in each direction every interval has to lie in the interval that
covers it, if there is one; so the box of a cell lies in the box of the cell that covers it,
and grids in `n` directions are `n`-tuples of grids in one direction.

## Main definitions

* `FactorizationHomology.Grid K a b`: the category of grids of shape over `K`, subordinate to
  the intervals `(a d j, b d j)`: an interval of the grid for the elementary interval from `l`
  to `l + 1` starts in the interval of the image of `l` and ends in that of the image of
  `l + 1`.
* `FactorizationHomology.Grid.toOver`: the functor to the opposite of `Δⁿ_{/K}`.
* `FactorizationHomology.Grid.cells`: the functor to pointed finite sets that sends a grid to
  the set of its cells, and `FactorizationHomology.Grid.box`: the box of a cell.
* `FactorizationHomology.CubeGrid n`: the grids in the standard cube, with
  `CubeGrid.toCubes`, the functor that sends a grid to the family of its boxes, each
  regarded as a standard cube.
-/

universe w

open CategoryTheory Opposite InfinityCat

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

/-- A grid of shape over `K`, subordinate to the intervals `(a d j, b d j)`: an object
`φ : J → K` of `Δⁿ_{/K}` together with, for every direction `d` and every elementary interval
`{l, l + 1}` of `J d`, an open interval `(lo d l, hi d l)` of the real line that starts inside
the interval `(a d (φ l), b d (φ l))` and ends inside the interval
`(a d (φ (l + 1)), b d (φ (l + 1)))`, such that in every direction the intervals of the grid
are pairwise disjoint and in increasing order. -/
def Grid (K : Fin n → SimplexCategory) (a b : ∀ d, Fin ((K d).len + 1) → ℝ) : Type w :=
  {g : Σ X : Over (DeltaN.of.{w} K),
      (∀ d, Fin (X.left.shape d).len → ℝ) × (∀ d, Fin (X.left.shape d).len → ℝ) //
    (∀ d (l : Fin (g.1.left.shape d).len),
      a d ((g.1.hom d).toOrderHom l.castSucc) < g.2.1 d l ∧
      g.2.1 d l < b d ((g.1.hom d).toOrderHom l.castSucc) ∧
      a d ((g.1.hom d).toOrderHom l.succ) < g.2.2 d l ∧
      g.2.2 d l < b d ((g.1.hom d).toOrderHom l.succ) ∧ g.2.1 d l < g.2.2 d l) ∧
    ∀ d (l l' : Fin (g.1.left.shape d).len), l < l' → g.2.2 d l < g.2.1 d l'}

namespace Grid

variable {K : Fin n → SimplexCategory} {a b : ∀ d, Fin ((K d).len + 1) → ℝ}

/-- The object of `Δⁿ_{/K}` under a grid. -/
abbrev over (g : Grid.{w} K a b) : Over (DeltaN.of.{w} K) := g.1.1

/-- The shape of a grid, an object of `Δⁿ`. -/
abbrev shape (g : Grid.{w} K a b) : Fin n → SimplexCategory := g.over.left.shape

/-- The left end of the interval of a grid in the direction `d` with the number `l`. -/
abbrev lo (g : Grid.{w} K a b) (d : Fin n) (l : Fin (g.shape d).len) : ℝ := g.1.2.1 d l

/-- The right end of the interval of a grid in the direction `d` with the number `l`. -/
abbrev hi (g : Grid.{w} K a b) (d : Fin n) (l : Fin (g.shape d).len) : ℝ := g.1.2.2 d l

theorem lo_lt_hi (g : Grid.{w} K a b) (d : Fin n) (l : Fin (g.shape d).len) :
    g.lo d l < g.hi d l := (g.2.1 d l).2.2.2.2

theorem hi_lt_lo (g : Grid.{w} K a b) (d : Fin n) {l l' : Fin (g.shape d).len} (h : l < l') :
    g.hi d l < g.lo d l' := g.2.2 d l l' h

/-- A morphism from a grid `g` of shape `J → K` to a grid `g'` of shape `J' → K`: a morphism
`J' → J` of `Δⁿ_{/K}` such that in every direction each interval of `g` that is covered by an
interval of `g'` lies in it.  The covering interval is given by Segal's functor, whose value `0`
means that there is none.  In particular the box of every cell of `g` lies in the box of `g'`
for the cell that covers it; a direction constrains a morphism also when some other direction
has no covered interval. -/
def Hom (g g' : Grid.{w} K a b) : Type :=
  {f : g'.over ⟶ g.over //
    ∀ (d : Fin n) (l : Fin (g.shape d).len) (l' : Fin (g'.shape d).len),
      HigherCat.cutIndex (f.left d).toOrderHom l.succ = l'.succ →
        g'.lo d l' ≤ g.lo d l ∧ g.hi d l ≤ g'.hi d l'}

/-- The category of grids: a morphism from a grid of shape `J → K` to one of shape `J' → K` is
a morphism `J' → J` of `Δⁿ_{/K}` such that in every direction each interval of the first grid
lies in the interval of the second grid that covers it, if there is one. -/
instance instCategory : Category.{0} (Grid.{w} K a b) where
  Hom := Hom
  id g := ⟨𝟙 _, fun d l l' h => by
    change HigherCat.cutIndex OrderHom.id l.succ = l'.succ at h
    rw [HigherCat.cutIndex_id, Fin.succ_inj] at h
    subst h
    exact ⟨le_rfl, le_rfl⟩⟩
  comp {g g' g''} f f' := ⟨f'.1 ≫ f.1, fun d l l'' h => by
    change HigherCat.cutIndex ((f.1.left d).toOrderHom.comp (f'.1.left d).toOrderHom) l.succ =
      l''.succ at h
    rw [HigherCat.cutIndex_comp] at h
    have hne : HigherCat.cutIndex (f.1.left d).toOrderHom l.succ ≠ 0 := fun h0 => by
      rw [h0, HigherCat.cutIndex_zero] at h
      exact Fin.succ_ne_zero _ h.symm
    obtain ⟨l', hl'⟩ := Fin.exists_succ_eq.2 hne
    rw [← hl'] at h
    exact ⟨((f'.2 d l' l'' h).1).trans (f.2 d l l' hl'.symm).1,
      ((f.2 d l l' hl'.symm).2).trans (f'.2 d l' l'' h).2⟩⟩
  id_comp _ := Subtype.ext (Category.comp_id _)
  comp_id _ := Subtype.ext (Category.id_comp _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _).symm

/-- The functor from grids to the opposite of `Δⁿ_{/K}` that forgets the intervals. -/
def toOver : Grid.{w} K a b ⥤ (Over (DeltaN.of.{w} K))ᵒᵖ where
  obj g := op g.over
  map f := f.1.op

/-- The functor from grids to pointed finite sets that sends a grid to the pointed set of its
cells: the functor to the opposite of `Δⁿ_{/K}` followed by the forgetful functor to the
opposite of `Δⁿ` and the cut functor. -/
def cells : Grid.{w} K a b ⥤ FinPtd.{w} :=
  toOver ⋙ (Over.forget (DeltaN.of.{w} K)).op ⋙ DeltaN.cut n

/-- The left ends, in all directions, of the box of the cell with the number `i`. -/
def cellLo (g : Grid.{w} K a b) (i : Fin (DeltaN.numCells g.shape)) : Fin n → ℝ :=
  fun d => g.lo d ((DeltaN.cellEquiv g.shape).symm i d)

/-- The right ends, in all directions, of the box of the cell with the number `i`. -/
def cellHi (g : Grid.{w} K a b) (i : Fin (DeltaN.numCells g.shape)) : Fin n → ℝ :=
  fun d => g.hi d ((DeltaN.cellEquiv g.shape).symm i d)

/-- The box of the cell with the number `i` of a grid: the product of the open intervals of
the cell in the `n` directions. -/
def box (g : Grid.{w} K a b) (i : Fin (DeltaN.numCells g.shape)) : Set (Fin n → ℝ) :=
  {y | ∀ d, g.cellLo i d < y d ∧ y d < g.cellHi i d}

theorem cellLo_lt_cellHi (g : Grid.{w} K a b) (i : Fin (DeltaN.numCells g.shape)) (d : Fin n) :
    g.cellLo i d < g.cellHi i d := g.lo_lt_hi d _

theorem le_of_cells {g g' : Grid.{w} K a b} (f : g ⟶ g') {i : Fin (DeltaN.numCells g.shape)}
    {i' : Fin (DeltaN.numCells g'.shape)} (h : cells.map f i = some i') (d : Fin n) :
    g'.cellLo i' d ≤ g.cellLo i d ∧ g.cellHi i d ≤ g'.cellHi i' d := by
  change (DeltaN.cutCell f.1.left ((DeltaN.cellEquiv g.shape).symm i)).map
    (DeltaN.cellEquiv g'.shape) = some i' at h
  obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨hne, he⟩ := Option.dite_none_right_eq_some.1 hc'
  obtain rfl := Option.some.inj he
  have := f.2 d _ _ (Fin.succ_pred _ (hne d)).symm
  simpa [cellLo, cellHi] using this

theorem box_subset {g g' : Grid.{w} K a b} (f : g ⟶ g') {i : Fin (DeltaN.numCells g.shape)}
    {i' : Fin (DeltaN.numCells g'.shape)} (h : cells.map f i = some i') :
    g.box i ⊆ g'.box i' := fun _ hy d =>
  ⟨(le_of_cells f h d).1.trans_lt (hy d).1, (hy d).2.trans_le (le_of_cells f h d).2⟩

theorem disjoint_box (g : Grid.{w} K a b) {i i' : Fin (DeltaN.numCells g.shape)} (h : i ≠ i') :
    Disjoint (g.box i) (g.box i') := by
  have hc : (DeltaN.cellEquiv g.shape).symm i ≠ (DeltaN.cellEquiv g.shape).symm i' :=
    fun hh => h ((DeltaN.cellEquiv g.shape).symm.injective hh)
  obtain ⟨d, hd⟩ := Function.ne_iff.1 hc
  rw [Set.disjoint_left]
  intro y hy hy'
  rcases lt_or_gt_of_ne hd with hlt | hlt
  · have := g.hi_lt_lo d hlt
    have h1 := (hy d).2
    have h2 := (hy' d).1
    simp only [cellLo, cellHi] at h1 h2
    linarith
  · have := g.hi_lt_lo d hlt
    have h1 := (hy d).1
    have h2 := (hy' d).2
    simp only [cellLo, cellHi] at h1 h2
    linarith

theorem isOpen_box (g : Grid.{w} K a b) (i : Fin (DeltaN.numCells g.shape)) :
    IsOpen (g.box i) := by
  have : g.box i = ⋂ d, (fun y : Fin n → ℝ => y d) ⁻¹' Set.Ioo (g.cellLo i d) (g.cellHi i d) := by
    ext
    simp [box]
  rw [this]
  exact isOpen_iInter_of_finite fun d => isOpen_Ioo.preimage (continuous_apply d)

end Grid

/-- The grids in the standard cube `(-1, 1)^n`: in each direction pairwise disjoint open
subintervals of `(-1, 1)` in increasing order, one for each elementary interval of the
shape. -/
abbrev CubeGrid (n : ℕ) : Type w :=
  Grid.{w} (fun _ : Fin n => SimplexCategory.mk 0) (fun _ _ => (-1 : ℝ)) (fun _ _ => 1)

namespace CubeGrid

theorem rel_cond {g g' : CubeGrid.{w} n} (f : g ⟶ g') {i : Fin (DeltaN.numCells g.shape)}
    {i' : Fin (DeltaN.numCells g'.shape)} (h : Grid.cells.map f i = some i') (d : Fin n) :
    g'.cellLo i' d ≤ g.cellLo i d ∧ g.cellLo i d < g.cellHi i d ∧
      g.cellHi i d ≤ g'.cellHi i' d :=
  ⟨(Grid.le_of_cells f h d).1, g.cellLo_lt_cellHi i d, (Grid.le_of_cells f h d).2⟩

/-- The rectilinear embedding of one cube in one cube that describes the box of the cell `i`
of a grid `g` inside the box of the cell `i'` of a grid `g'`, the two boxes being identified
with the standard cube by the increasing affine maps. -/
def boxEmb (g g' : CubeGrid.{w} n) (i : Fin (DeltaN.numCells g.shape))
    (i' : Fin (DeltaN.numCells g'.shape)) : Emb1 (Sum.inl 1 : Piece n) (Sum.inl 1) :=
  Emb1.ofRect (RectMap.rel (g.cellLo i) (g.cellHi i) (g'.cellLo i') (g'.cellHi i'))

theorem boxEmb_self (g : CubeGrid.{w} n) (i : Fin (DeltaN.numCells g.shape)) :
    boxEmb g g i i = Emb1.id _ := by
  rw [boxEmb, RectMap.rel_self (g.cellLo_lt_cellHi i)]
  exact Emb1.ofRect_one

theorem boxEmb_comp {g g' g'' : CubeGrid.{w} n} (f : g ⟶ g') (f' : g' ⟶ g'')
    {i : Fin (DeltaN.numCells g.shape)} {i' : Fin (DeltaN.numCells g'.shape)}
    {i'' : Fin (DeltaN.numCells g''.shape)} (h : Grid.cells.map f i = some i')
    (h' : Grid.cells.map f' i' = some i'') :
    boxEmb g g'' i i'' = (boxEmb g' g'' i' i'').comp (boxEmb g g' i i') := by
  rw [boxEmb, RectMap.rel_comp (rel_cond f h) (rel_cond f' h')]
  exact Emb1.ofRect_comp _ _

theorem boxEmb_disjoint {g g' : CubeGrid.{w} n} (f : g ⟶ g')
    {i₁ i₂ : Fin (DeltaN.numCells g.shape)} {i' : Fin (DeltaN.numCells g'.shape)}
    (h₁ : Grid.cells.map f i₁ = some i') (h₂ : Grid.cells.map f i₂ = some i') (hne : i₁ ≠ i₂) :
    Disjoint (Set.range (boxEmb g g' i₁ i').map) (Set.range (boxEmb g g' i₂ i').map) := by
  rw [Set.disjoint_left]
  rintro _ ⟨⟨c₁, y₁⟩, rfl⟩ ⟨⟨c₂, y₂⟩, hy⟩
  have h3 : (RectMap.rel (g.cellLo i₂) (g.cellHi i₂) (g'.cellLo i') (g'.cellHi i')).affine y₂ =
      (RectMap.rel (g.cellLo i₁) (g.cellHi i₁) (g'.cellLo i') (g'.cellHi i')).affine y₁ :=
    congrArg (fun p : Fin 1 × Cube n => (p.2 : Fin n → ℝ)) hy
  have h4 := congrArg (RectMap.boxChart (g'.cellLo i') (g'.cellHi i')) h3
  rw [RectMap.boxChart_rel (rel_cond f h₂), RectMap.boxChart_rel (rel_cond f h₁)] at h4
  have m₁ : RectMap.boxChart (g.cellLo i₁) (g.cellHi i₁) y₁ ∈ g.box i₁ :=
    fun d => RectMap.boxChart_mem (g.cellLo_lt_cellHi i₁) y₁.2 d
  have m₂ : RectMap.boxChart (g.cellLo i₂) (g.cellHi i₂) y₂ ∈ g.box i₂ :=
    fun d => RectMap.boxChart_mem (g.cellLo_lt_cellHi i₂) y₂.2 d
  rw [h4] at m₂
  exact Set.disjoint_left.1 (g.disjoint_box hne) m₁ m₂

/-- The family of one standard cube for each box of a grid in the standard cube. -/
abbrev cubes (g : CubeGrid.{w} n) : FrFam.{w} n :=
  ⟨⟨DeltaN.numCells g.shape⟩, fun _ => Sum.inl 1⟩

theorem isDisjoint_cubes {g g' : CubeGrid.{w} n} (f : g ⟶ g') :
    FrFam.Slot.IsDisjoint (X := cubes g) (Y := cubes g') fun i =>
      FrFam.Slot.ofOption (Grid.cells.map f i) fun i' => some (boxEmb g g' i i') :=
  FrFam.Slot.isDisjoint_ofOption (X := cubes g) (Y := cubes g') _ _
    fun i₁ i₂ j ε ε' hne h₁ h₂ he he' => by
      cases he
      cases he'
      exact boxEmb_disjoint f h₁ h₂ hne

/-- The morphism of families of cubes given by a morphism of grids in the standard cube: the
cube of a box goes to the cube of the box of the covering cell, if there is one, by the
rectilinear embedding that describes the first box inside the second. -/
def cubesMap {g g' : CubeGrid.{w} n} (f : g ⟶ g') : cubes g ⟶ cubes g' :=
  (⟨fun i => FrFam.Slot.ofOption (Grid.cells.map f i) fun i' => some (boxEmb g g' i i'),
    isDisjoint_cubes f⟩ : FrFam.Hom (cubes g) (cubes g'))

theorem cubesMap_id (g : CubeGrid.{w} n) : cubesMap (𝟙 g) = 𝟙 (cubes g) :=
  Subtype.ext (funext fun i => by
    have h : Grid.cells.map (𝟙 g) i = some i := by
      rw [CategoryTheory.Functor.map_id]
      rfl
    change FrFam.Slot.ofOption (Y := cubes g) (Grid.cells.map (𝟙 g) i) _ = Sum.inr ⟨i, Emb1.id _⟩
    rw [h]
    exact FrFam.Slot.ofOption_some_of_eq_some (Y := cubes g) (congrArg some (boxEmb_self g i)))

theorem cubesMap_comp {g g' g'' : CubeGrid.{w} n} (f : g ⟶ g') (f' : g' ⟶ g'') :
    cubesMap (f ≫ f') = cubesMap f ≫ cubesMap f' :=
  Subtype.ext (funext fun i => by
    have hc : Grid.cells.map (f ≫ f') i = (Grid.cells.map f i).bind (Grid.cells.map f') := by
      rw [CategoryTheory.Functor.map_comp]
      rfl
    change FrFam.Slot.ofOption (Y := cubes g'') (Grid.cells.map (f ≫ f') i) _ =
      FrFam.Slot.comp (Y := cubes g') (Z := cubes g'')
        (fun j => FrFam.Slot.ofOption (Grid.cells.map f' j) fun i'' => some (boxEmb g' g'' j i''))
        (FrFam.Slot.ofOption (Grid.cells.map f i) fun i' => some (boxEmb g g' i i'))
    rw [hc]
    exact (FrFam.Slot.comp_ofOption (Y := cubes g') (Z := cubes g'') _ _ _
      (fun j i'' => some (boxEmb g' g'' j i'')) _
      (fun j m hj hm => congrArg some (boxEmb_comp f f' hj hm))
      (fun _ _ _ => Option.some_ne_none _)).symm)

/-- The functor from the grids in the standard cube to families of cubes: a grid goes to the
family of one standard cube for each of its boxes, and a morphism of grids to the rectilinear
embeddings that describe the boxes of the first grid inside the boxes of the second, all boxes
being identified with the standard cube by the increasing affine maps. -/
def toCubes (n : ℕ) : CubeGrid.{w} n ⥤ FrFam.{w} n where
  obj := cubes
  map := cubesMap
  map_id := cubesMap_id
  map_comp := cubesMap_comp

end CubeGrid

end FactorizationHomology
