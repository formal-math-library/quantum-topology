import Canon.CobordismLow.DimensionOne.Proofs.Cells.IndexHom

/-!
# The class of the images of a cell

The families isomorphic to the images of a discrete cell form a class, which the cell adds to
any other as soon as its new elements go to non-isomorphic families without automorphisms.

## Main definitions

* `CobordismLow.DimensionOne.Cells.rangeClass`: the families isomorphic to images.

## Main results

* `CobordismLow.DimensionOne.Cells.isCellOf_union_rangeClass`: a cell adds its images.
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismLow.DimensionOne.Cells

open Lists

/-- An index is given by a number of labels and a number of levels. -/
theorem exists_eq_indexMk (d : Index) : ∃ m k, d = Index.mk m k :=
  ⟨d.1, (d.2.unop 0).len, Prod.ext rfl (Opposite.unop_injective (funext fun i ↦ by
    obtain rfl := Subsingleton.elim i 0
    rfl))⟩

variable {T : Index ⥤ Type} (f : T ⟶ listsCat ⋙ Cat.objects)

/-- The families isomorphic to the images of a discrete cell. -/
noncomputable def rangeClass : FamilyClass where
  Mem {m k} F := ∃ x : T.obj (Index.mk m k),
    Nonempty (familyOf f x ⟶ (F : listsCat.obj (Index.mk m k)))
  of_hom := fun g ⟨x, ⟨h⟩⟩ ↦ ⟨x, ⟨h ≫ g⟩⟩
  mem_pull := fun {m m' k k'} φ θ {F} ⟨x, ⟨g⟩⟩ ↦ by
    let u : Index.mk m k ⟶ Index.mk m' k' := indexHom φ θ
    have e : (listsCat.map u).toFunctor.obj F = F.pull φ θ := by
      change F.pull (homLabels u) θ = _
      rw [homLabels_indexHom (d := Index.mk m' k') φ θ]
    exact ⟨T.map u x,
      ⟨eqToHom (familyOf_map f u x) ≫ (listsCat.map u).toFunctor.map g ≫ eqToHom e⟩⟩

/-- Images are in the class of images. -/
theorem mem_rangeClass {d : Index} (x : T.obj d) : (rangeClass f).Mem (familyOf f x) := by
  obtain ⟨m, k, rfl⟩ := exists_eq_indexMk d
  exact ⟨x, ⟨𝟙 _⟩⟩

/-- A family in the class of images is isomorphic to an image at its index. -/
theorem exists_hom_of_mem_rangeClass {d : Index} {F : listsCat.obj d}
    (h : (rangeClass f).Mem F) : ∃ x : T.obj d, Nonempty (familyOf f x ⟶ F) := by
  obtain ⟨m, k, rfl⟩ := exists_eq_indexMk d
  exact h

/-- A discrete cell adds the class of its images. -/
theorem isCellOf_union_rangeClass {V : FamilyClass}
    (heq : ∀ {d : Index} (x y : T.obj d), ¬ V.Mem (familyOf f x) →
      (familyOf f x ⟶ familyOf f y) → x = y)
    (hsub : ∀ {d : Index} (x : T.obj d), ¬ V.Mem (familyOf f x) →
      Subsingleton (familyOf f x ⟶ familyOf f x)) :
    IsCellOf f V (V.union (rangeClass f)) where
  le := fun _ _ _ h ↦ Or.inl h
  mem x := Or.inr (mem_rangeClass f x)
  exists_hom _ hF hV := exists_hom_of_mem_rangeClass f (hF.resolve_left hV)
  eq_of_hom := heq
  subsingleton := hsub

end CobordismLow.DimensionOne.Cells
