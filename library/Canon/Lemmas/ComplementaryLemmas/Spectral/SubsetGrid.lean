import Canon.AlgebraicTopology.Quasicategory.Coalgebra
import Mathlib.CategoryTheory.Products.Basic

/-!
# Types with functions and subsets

In the category `C` of this file the objects are types, and a map from `A` to `B` is a function
`B → A` together with a subset of `B`. Subsets are pulled back and intersected. With the product of
types `C` is symmetric monoidal. The maps from the unit to `B` are the subsets of `B`.

The category of grids of types presents `C` over the finite pointed sets, in two directions.

## Main definitions

* `ComplementaryLemmas.SubsetGrid`
* `ComplementaryLemmas.SubsetGrid.proj`
-/

noncomputable section

open CategoryTheory Opposite

namespace ComplementaryLemmas

/-- A rectangular grid of types. -/
structure SubsetGrid where
  /-- The number of rows. -/
  m : ℕ
  /-- The number of columns. -/
  n : ℕ
  /-- The types. -/
  ty : Fin m → Fin n → Type

namespace SubsetGrid

/-- The value of a based map at a point other than the base point. -/
abbrev val {m n : FinBasedSet.Skel} (f : m ⟶ n) (i : Fin m) : Option (Fin n) :=
  f.hom.hom.toFun (some i)

theorem val_comp {l m n : FinBasedSet.Skel} (f : l ⟶ m) (g : m ⟶ n) {i : Fin l} {j : Fin m}
    {k : Fin n} (hi : val f i = some j) (hj : val g j = some k) : val (f ≫ g) i = some k := by
  change g.hom.hom.toFun (f.hom.hom.toFun (some i)) = some k
  rw [show f.hom.hom.toFun (some i) = some j from hi]
  exact hj

theorem exists_of_val_comp {l m n : FinBasedSet.Skel} {f : l ⟶ m} {g : m ⟶ n} {i : Fin l}
    {k : Fin n} (h : val (f ≫ g) i = some k) : ∃ j, val f i = some j ∧ val g j = some k := by
  have h' : g.hom.hom.toFun (f.hom.hom.toFun (some i)) = some k := h
  rcases h1 : f.hom.hom.toFun (some i) with _ | j
  · rw [h1, g.hom.hom.map_point] at h'
    exact absurd h'.symm (Option.some_ne_none k)
  · exact ⟨j, h1, by rw [h1] at h'; exact h'⟩

/-- A map from the grid `A` to the grid `B`, over a based map of rows and a based map of columns
backwards. For a row `i'` of `B` and a column `j` of `A` it is a map from the product of the
entries of `A` above `i'` in column `j` to the product of the entries of `B` in row `i'` above `j`:
a function backwards and a subset. -/
structure Hom (A B : SubsetGrid) where
  /-- The map of rows. -/
  row : (show FinBasedSet.Skel from A.m) ⟶ (show FinBasedSet.Skel from B.m)
  /-- The map of columns. -/
  col : (show FinBasedSet.Skel from B.n) ⟶ (show FinBasedSet.Skel from A.n)
  /-- The functions. -/
  fn (i : Fin A.m) (i' : Fin B.m) (hi : val row i = some i') (j : Fin A.n)
    (z : ∀ j' : Fin B.n, val col j' = some j → B.ty i' j') : A.ty i j
  /-- The subsets. -/
  sub (i' : Fin B.m) (j : Fin A.n) (z : ∀ j' : Fin B.n, val col j' = some j → B.ty i' j') : Prop

namespace Hom

variable {A B C D : SubsetGrid}

theorem ext' {f g : Hom A B} (hrow : f.row = g.row) (hcol : f.col = g.col)
    (hfn : ∀ i i' hi j z, f.fn i i' hi j z = g.fn i i' (hrow ▸ hi) j fun j' hj' =>
      z j' (hcol ▸ hj'))
    (hsub : ∀ i' j z, f.sub i' j z ↔ g.sub i' j fun j' hj' => z j' (hcol ▸ hj')) : f = g := by
  obtain ⟨r, c, f, s⟩ := f
  obtain ⟨r', c', f', s'⟩ := g
  obtain rfl : r = r' := hrow
  obtain rfl : c = c' := hcol
  congr
  · funext i i' hi j z
    exact hfn i i' hi j z
  · funext i' j z
    exact propext (hsub i' j z)

/-- The composite of two maps of grids. -/
def comp (f : Hom A B) (g : Hom B C) : Hom A C where
  row := f.row ≫ g.row
  col := g.col ≫ f.col
  fn i i'' hi j z := f.fn i (exists_of_val_comp hi).choose (exists_of_val_comp hi).choose_spec.1 j
    fun j' hj' => g.fn _ i'' (exists_of_val_comp hi).choose_spec.2 j' fun j'' hj'' =>
      z j'' (val_comp _ _ hj'' hj')
  sub i'' j z := (∀ j' (hj' : val f.col j' = some j), g.sub i'' j' fun j'' hj'' =>
      z j'' (val_comp _ _ hj'' hj')) ∧
    ∀ i' (hi' : val g.row i' = some i''), f.sub i' j fun j' hj' => g.fn i' i'' hi' j'
      fun j'' hj'' => z j'' (val_comp _ _ hj'' hj')

theorem comp_fn (f : Hom A B) (g : Hom B C) {i : Fin A.m} {i' : Fin B.m} {i'' : Fin C.m}
    (hi : val f.row i = some i') (hi' : val g.row i' = some i'') (j : Fin A.n)
    (z : ∀ j'' : Fin C.n, val (f.comp g).col j'' = some j → C.ty i'' j'') :
    (f.comp g).fn i i'' (val_comp _ _ hi hi') j z = f.fn i i' hi j fun j' hj' =>
      g.fn i' i'' hi' j' fun j'' hj'' => z j'' (val_comp _ _ hj'' hj') := by
  have h := (exists_of_val_comp (val_comp f.row g.row hi hi')).choose_spec
  have aux (k : Fin B.m) (h1 : val f.row i = some k) (h2 : val g.row k = some i'') :
      (f.fn i k h1 j fun j' hj' => g.fn k i'' h2 j' fun j'' hj'' =>
        z j'' (val_comp _ _ hj'' hj')) = f.fn i i' hi j fun j' hj' =>
      g.fn i' i'' hi' j' fun j'' hj'' => z j'' (val_comp _ _ hj'' hj') := by
    obtain rfl : k = i' := Option.some_injective _ (h1.symm.trans hi)
    rfl
  exact aux _ h.1 h.2

/-- The identity of a grid. -/
def id (A : SubsetGrid) : Hom A A where
  row := 𝟙 _
  col := 𝟙 _
  fn i i' hi j z := (Option.some_injective _ hi : i = i') ▸ z j rfl
  sub _ _ _ := True

theorem id_fn (A : SubsetGrid) (i : Fin A.m) (j : Fin A.n)
    (z : ∀ j' : Fin A.n, val (id A).col j' = some j → A.ty i j') :
    (id A).fn i i rfl j z = z j rfl :=
  rfl

theorem id_comp (f : Hom A B) : (id A).comp f = f :=
  ext' rfl rfl (fun i i' hi j z => comp_fn (id A) f rfl hi j z) fun i' j z =>
    ⟨fun h => h.1 j rfl, fun h => ⟨fun j' hj' => by
      obtain rfl : j' = j := Option.some_injective _ hj'
      exact h, fun _ _ => trivial⟩⟩

theorem comp_id (f : Hom A B) : f.comp (id B) = f :=
  ext' rfl rfl (fun i i' hi j z => comp_fn f (id B) hi rfl j z) fun i' j z =>
    ⟨fun h => h.2 i' rfl, fun h => ⟨fun _ _ => trivial, fun i'' hi'' => by
      obtain rfl : i'' = i' := Option.some_injective _ hi''
      exact h⟩⟩

theorem assoc (f : Hom A B) (g : Hom B C) (h : Hom C D) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  refine ext' rfl rfl (fun i i''' hi j z => ?_) fun i''' j z => ⟨fun H => ?_, fun H => ?_⟩
  · obtain ⟨i'', h1, h2⟩ := exists_of_val_comp (f := f.row ≫ g.row) hi
    obtain ⟨i', h3, h4⟩ := exists_of_val_comp h1
    refine (comp_fn (f.comp g) h h1 h2 j z).trans ((comp_fn f g h3 h4 j _).trans
      (Eq.trans ?_ (comp_fn f (g.comp h) h3 (val_comp _ _ h4 h2) j z).symm))
    exact congrArg (f.fn i i' h3 j) (funext fun j' => funext fun hj' =>
      (comp_fn g h h4 h2 j' fun j'' hj'' => z j'' (val_comp (g.comp h).col f.col hj'' hj')).symm)
  · refine ⟨fun j' hj' => ⟨fun j'' hj'' => H.1 j'' (val_comp g.col f.col hj'' hj'),
      fun i'' hi'' => (H.2 i'' hi'').1 j' hj'⟩, fun i' hi' => ?_⟩
    obtain ⟨i'', h1, h2⟩ := exists_of_val_comp (f := g.row) (g := h.row) hi'
    exact Eq.mpr (congrArg (f.sub i' j) (funext fun j' => funext fun hj' => comp_fn g h h1 h2 j'
      fun j'' hj'' => z j'' (val_comp (g.comp h).col f.col hj'' hj'))) ((H.2 i'' h2).2 i' h1)
  · refine ⟨fun j'' hj'' => ?_, fun i'' hi'' => ⟨fun j' hj' => (H.1 j' hj').2 i'' hi'',
      fun i' hi' => ?_⟩⟩
    · obtain ⟨j', h1, h2⟩ := exists_of_val_comp (f := g.col) (g := f.col) hj''
      exact (H.1 j' h2).1 j'' h1
    · exact Eq.mp (congrArg (f.sub i' j) (funext fun j' => funext fun hj' => comp_fn g h hi' hi'' j'
        fun j'' hj'' => z j'' (val_comp (g.comp h).col f.col hj'' hj')))
        (H.2 i' (val_comp g.row h.row hi' hi''))

end Hom

instance : Category SubsetGrid where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp := Hom.id_comp
  comp_id := Hom.comp_id
  assoc := Hom.assoc

/-- The grids over the finite pointed sets, by rows and by columns. -/
def proj : SubsetGrid ⥤ FinBasedSet.Skel × FinBasedSet.Skelᵒᵖ where
  obj A := (A.m, op A.n)
  map f := (f.row, f.col.op)

end SubsetGrid

end ComplementaryLemmas

end
