import Canon.Lemmas.ComplementaryLemmas.Spectral.SubsetGrid.ColumnAlgebra
import Canon.Lemmas.ComplementaryLemmas.Spectral.TypeFamily

/-!
# Families of types as commutative algebras

A finite family of types gives a grid with equal rows for every number of rows. With the diagonals
as products this is a commutative algebra of the category of types with functions and subsets.

## Main definitions

* `ComplementaryLemmas.SubsetGrid.constantAlgebra`
-/

noncomputable section

open CategoryTheory Opposite MonoidalCategory Simplicial SSet Limits
open scoped CategoryTheory.Prod

namespace ComplementaryLemmas

namespace SubsetGrid

/-- Equal maps of grids have the same functions. -/
theorem Hom.congr_fn {A B : SubsetGrid} {f g : A ⟶ B} (h : f = g) (i : Fin A.m) (i' : Fin B.m)
    (hi : val f.row i = some i') (j : Fin A.n)
    (z : ∀ j' : Fin B.n, val f.col j' = some j → B.ty i' j') :
    f.fn i i' hi j z = g.fn i i' (h ▸ hi) j fun j' hj' => z j' (h ▸ hj') := by
  subst h
  rfl

/-- Equal maps of grids have the same subsets. -/
theorem Hom.congr_sub {A B : SubsetGrid} {f g : A ⟶ B} (h : f = g) (i' : Fin B.m) (j : Fin A.n)
    (z : ∀ j' : Fin B.n, val f.col j' = some j → B.ty i' j') :
    f.sub i' j z ↔ g.sub i' j fun j' hj' => z j' (h ▸ hj') := by
  subst h
  rfl

/-- A map of grids with equal rows. -/
def constantMap {l m : FinBasedSet.Skel} (f : l ⟶ m) {A B : TypeFamily} (g : A ⟶ B) :
    (⟨l, A.n, fun _ => A.ty⟩ : SubsetGrid) ⟶ ⟨m, B.n, fun _ => B.ty⟩ :=
  ⟨f, g.base, fun _ _ _ j z => g.fn j z, fun _ _ _ => True⟩

/-- Maps of grids with equal rows compose in both directions. -/
theorem constantMap_comp {k l m : FinBasedSet.Skel} (f : k ⟶ l) (f' : l ⟶ m) {A B C : TypeFamily}
    (g : A ⟶ B) (g' : B ⟶ C) :
    constantMap (f ≫ f') (g ≫ g') = constantMap f g ≫ constantMap f' g' :=
  Hom.ext' rfl rfl (fun i i'' hi j z => by
    obtain ⟨i', h, h'⟩ := exists_of_val_comp hi
    exact (Hom.comp_fn (constantMap f g) (constantMap f' g') h h' j z).symm) fun _ _ _ =>
      ⟨fun _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩, fun _ => trivial⟩

/-- The grids with equal rows. -/
def constant : FinBasedSet.Skel × TypeFamily ⥤ SubsetGrid where
  obj p := ⟨p.1, p.2.n, fun _ => p.2.ty⟩
  map f := constantMap f.1 f.2
  map_id p := Hom.ext' rfl rfl (fun i i' hi j z => by
    obtain rfl : i = i' := Option.some_injective _ hi
    rfl) fun _ _ _ => Iff.rfl
  map_comp f g := constantMap_comp f.1 g.1 f.2 g.2

/-- An inert map of rows is coCartesian between grids with equal rows. -/
theorem existsUnique_constantMap {l m : FinBasedSet.Skel} (f : l ⟶ m) (hf : FinBasedSet.IsInert f)
    (A : TypeFamily) {B : SubsetGrid} (g : (⟨l, A.n, fun _ => A.ty⟩ : SubsetGrid) ⟶ B)
    (w : m ⟶ (show FinBasedSet.Skel from B.m)) (hw : f ≫ w = g.row) :
    ∃! h : (⟨m, A.n, fun _ => A.ty⟩ : SubsetGrid) ⟶ B, (h.row = w ∧ h.col = g.col) ∧
      constantMap f (𝟙 A) ≫ h = g := by
  obtain ⟨r, c, fn, sub⟩ := g
  obtain rfl : f ≫ w = r := hw
  have hf' (i : Fin m) : ∃ j, val f j = some i := by
    obtain ⟨x, hx, -⟩ := hf (some i) (Option.some_ne_none i)
    rcases x with _ | j
    · exact absurd (hx.symm.trans f.hom.hom.map_point) (Option.some_ne_none i)
    · exact ⟨j, hx⟩
  have hu {i : Fin m} {j j' : Fin l} (h : val f j = some i) (h' : val f j' = some i) : j = j' :=
    Option.some_injective _ ((hf (some i) (Option.some_ne_none i)).unique h h')
  have aux {i i' : Fin l} (e : i = i') (k : Fin B.m) (hi : val (f ≫ w) i = some k)
      (hi' : val (f ≫ w) i' = some k) (j : Fin A.n)
      (z : ∀ j' : Fin B.n, val c j' = some j → B.ty k j') : fn i k hi j z = fn i' k hi' j z := by
    subst e
    rfl
  refine ⟨⟨w, c, fun i k hk j z => fn (hf' i).choose k (val_comp _ _ (hf' i).choose_spec hk) j z,
    sub⟩, ⟨⟨rfl, rfl⟩, ?_⟩, ?_⟩
  · refine Hom.ext' rfl (Category.comp_id _) (fun i k hi j z => ?_) fun k j z => ?_
    · obtain ⟨i', h1, h2⟩ := exists_of_val_comp (f := f) (g := w) hi
      exact (Hom.comp_fn (constantMap f (𝟙 A)) _ h1 h2 j z).trans
        (aux (hu (hf' i').choose_spec h1) k _ _ j _)
    · refine ⟨fun h => h.1 j rfl, fun h => ⟨fun j' hj' => ?_, fun _ _ => trivial⟩⟩
      obtain rfl : j' = j := Option.some_injective _ hj'
      exact h
  · rintro ⟨r, c', fn', sub'⟩ ⟨⟨rfl, rfl⟩, h⟩
    refine Hom.ext' rfl rfl (fun i k hk j z => ?_) fun k j z => ?_
    · have h1 := (hf' i).choose_spec
      exact (Hom.comp_fn (constantMap f (𝟙 A)) ⟨r, c', fn', sub'⟩ h1 hk j z).symm.trans
        (Hom.congr_fn h _ k (val_comp f r h1 hk) j z)
    · refine Iff.trans ⟨fun h' => ⟨fun j' hj' => ?_, fun _ _ => trivial⟩, fun h' => h'.1 j rfl⟩
        (Hom.congr_sub h k j z)
      obtain rfl : j' = j := Option.some_injective _ hj'
      exact h'

/-- The family of types `A`, as a commutative algebra with the diagonal as product. -/
def constantAlgebra : TypeFamily ⥤ ColumnAlgebra proj where
  obj A :=
    { n := A.n
      toFunctor :=
        { obj m := ⟨m, A.n, fun _ => A.ty⟩
          map f := constantMap f (𝟙 A)
          map_id m := constant.map_id (m, A)
          map_comp f g := by rw [← constantMap_comp, Category.comp_id] }
      isHomLift f := .map (constantMap f (𝟙 A))
      isCocartesianEdge f hf := (isCocartesianEdge_overPairs_iff proj _).2 fun z g w hw => by
        obtain ⟨h, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := existsUnique_constantMap f hf A g w.1
          (congrArg Prod.fst hw)
        have hw' : w.2 = g.col.op := (Category.id_comp w.2).symm.trans (congrArg Prod.snd hw)
        exact ⟨h, ⟨Prod.ext h1 ((congrArg Quiver.Hom.op h2).trans hw'.symm), h3⟩, fun k hk =>
          h4 k ⟨⟨congrArg Prod.fst hk.1, congrArg Quiver.Hom.unop
            ((congrArg Prod.snd hk.1).trans hw')⟩, hk.2⟩⟩ }
  map {A B} g :=
    { base := g.base
      nat :=
        { app m := constantMap (𝟙 m) g
          naturality l m f := by
            change constantMap _ _ ≫ constantMap _ _ = constantMap _ _ ≫ constantMap _ _
            rw [← constantMap_comp, ← constantMap_comp, Category.comp_id, Category.id_comp,
              Category.comp_id, Category.id_comp] }
      isHomLift m := .map (constantMap (𝟙 m) g) }
  map_id A := ColumnAlgebra.Hom.ext rfl (NatTrans.ext (funext fun m => constant.map_id (m, A)))
  map_comp f g := ColumnAlgebra.Hom.ext rfl (NatTrans.ext (funext fun m => by
    change constantMap _ _ = constantMap _ _ ≫ constantMap _ _
    rw [← constantMap_comp, Category.comp_id]))

end SubsetGrid

end ComplementaryLemmas

end
