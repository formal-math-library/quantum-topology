import Canon.Lemmas.HigherCat.HoCatSegalSpace

/-!
# The category of objects and path components of arrows

For an (n+1)-uple simplicial space `Y` whose levels `Y_{m, 0, …, 0}` form a Segal space, the
objects of `Y` and, between two of them, the path components of the level `(0, …, 0)` of their
space of arrows form a category, composed through the composition witnesses. Only the first
direction is used: the morphisms are not identified further when `n` is positive.

## Main definitions

* `CobordismLurie.FirstHoCat Y h`: the category.
* `CobordismLurie.FirstHoCat.isComposite_arrowMap`: a map sends composites to composites.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace CobordismLurie

variable {n : ℕ}

/-- The homotopy category of the first direction of an (n+1)-uple simplicial space `Y` in which
that direction is a Segal space: its objects are the objects of `Y`, and its morphisms from `a` to
`b` are the path components of the homotopy fibre over `(a, b)` of the space of arrows, composed
through the composition witnesses (`FirstHoCat.category`).

See more: calaque-scheimbauer-infinity-n-cobordisms p.5
See more: lurie-classification-tft-cobordism-hypothesis p.30
Convention: only the first direction is used, so this is the homotopy category of the Segal space `Y_{m, 0, …, 0}`, arrows identified by paths alone, also for positive `n`; for a complete (n+1)-fold Segal space `Y` two parallel arrows have one class exactly when they are isomorphic in their space of arrows. -/
structure FirstHoCat (Y : NUpleSimplicialSpace.{u} (n + 1)) (h : IsSegalSpace Y.zeroSlice) :
    Type u where
  /-- The object. -/
  obj : Y.Obj

namespace FirstHoCat

variable {Y Y' Y'' : NUpleSimplicialSpace.{u} (n + 1)} {h : IsSegalSpace Y.zeroSlice}
  {h' : IsSegalSpace Y'.zeroSlice} {h'' : IsSegalSpace Y''.zeroSlice}

/-- The morphisms: the path components of the space of arrows between two objects, which is the
level `(0, …, 0)` of `Y.homSpace` (`NUpleSimplicialSpace.homSpace_obj_zeroIndex`). -/
abbrev Hom (a b : FirstHoCat Y h) : Type u :=
  SSet.π₀ (mapSpace Y.zeroSlice (Y.objZero a.obj) (Y.objZero b.obj))

/-- Two composable classes of arrows have exactly one class of composites of witnesses. -/
theorem existsUnique_isComposite {a b c : FirstHoCat Y h} (u : a.Hom b) (v : b.Hom c) :
    ∃! w : a.Hom c, IsComposite Y.zeroSlice (x := Y.objZero a.obj) (y := Y.objZero b.obj)
      (z := Y.objZero c.obj) u v w :=
  SegalComposition.existsUnique h (x := Y.objZero a.obj) (y := Y.objZero b.obj)
    (z := Y.objZero c.obj) u v

/-- The composite: the class that a composition witness gives, of which there is exactly one. -/
noncomputable def comp {a b c : FirstHoCat Y h} (u : a.Hom b) (v : b.Hom c) : a.Hom c :=
  (existsUnique_isComposite u v).choose

/-- The composite is the class of the composite arrow of any witness. -/
theorem comp_eq {a b c : FirstHoCat Y h} {u : a.Hom b} {v : b.Hom c} {w : a.Hom c}
    (hw : IsComposite Y.zeroSlice (x := Y.objZero a.obj) (y := Y.objZero b.obj)
      (z := Y.objZero c.obj) u v w) : comp u v = w :=
  (existsUnique_isComposite u v).unique (existsUnique_isComposite u v).choose_spec.1 hw

/-- The composite is given by a witness. -/
theorem isComposite_comp {a b c : FirstHoCat Y h} (u : a.Hom b) (v : b.Hom c) :
    IsComposite Y.zeroSlice (x := Y.objZero a.obj) (y := Y.objZero b.obj) (z := Y.objZero c.obj)
      u v (comp u v) :=
  (existsUnique_isComposite u v).choose_spec.1

/-- The homotopy category of a Segal space: an identity is the class of the degenerate arrow and
`u ≫ v`, `u` followed by `v`, is the one class of the composite of a composition witness with
sides in `u` and `v`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.5
See more: lurie-classification-tft-cobordism-hypothesis p.30 -/
noncomputable instance category : Category.{u} (FirstHoCat Y h) where
  Hom := Hom
  id a := SSet.π₀.mk (mapSpace.idPoint Y.zeroSlice (Y.objZero a.obj))
  comp u v := comp u v
  id_comp u := comp_eq (SegalComposition.id_left h u)
  comp_id u := comp_eq (SegalComposition.id_right h u)
  assoc u v w := (comp_eq (SegalComposition.assoc h (isComposite_comp u v)
    (isComposite_comp _ w) (isComposite_comp v w))).symm

/-- The identity is the class of the identity arrow. -/
theorem id_eq (a : FirstHoCat Y h) : (𝟙 a : a ⟶ a) = SSet.π₀.mk (Y.idHom a.obj) :=
  congrArg SSet.π₀.mk (Y.idHom_eq_idPoint a.obj).symm

/-- The map of spaces of arrows induced at the level `(0, …, 0)`. -/
noncomputable def arrowMap (φ : Y ⟶ Y') (x y : Y.Obj) :
    mapSpace Y.zeroSlice (Y.objZero x) (Y.objZero y) ⟶
      mapSpace Y'.zeroSlice (Y'.objZero (objMap φ x)) (Y'.objZero (objMap φ y)) :=
  (homSpaceMap φ x y).app (op (zeroIndex n))

/-- The level `(0, …, 0)` of the first arrow of composition witnesses. -/
theorem compFirst_app (x y z : Y.Obj) :
    (Y.compFirst x y z).app (op (zeroIndex n)) =
      HigherCat.compSpace.first Y.zeroSlice (Y.objZero x) (Y.objZero y) (Y.objZero z) := rfl

/-- The level `(0, …, 0)` of the second arrow of composition witnesses. -/
theorem compSecond_app (x y z : Y.Obj) :
    (Y.compSecond x y z).app (op (zeroIndex n)) =
      HigherCat.compSpace.second Y.zeroSlice (Y.objZero x) (Y.objZero y) (Y.objZero z) := rfl

/-- The level `(0, …, 0)` of the composite arrow of composition witnesses. -/
theorem compComposite_app (x y z : Y.Obj) :
    (Y.compComposite x y z).app (op (zeroIndex n)) =
      HigherCat.compSpace.composite Y.zeroSlice (Y.objZero x) (Y.objZero y) (Y.objZero z) := rfl

/-- A map sends composites of classes to composites of the images. -/
theorem isComposite_arrowMap (φ : Y ⟶ Y') {a b c : FirstHoCat Y h} {u : a.Hom b} {v : b.Hom c}
    {w : a.Hom c} (hw : IsComposite Y.zeroSlice (x := Y.objZero a.obj) (y := Y.objZero b.obj)
      (z := Y.objZero c.obj) u v w) :
    IsComposite Y'.zeroSlice (x := Y'.objZero (objMap φ a.obj))
      (y := Y'.objZero (objMap φ b.obj)) (z := Y'.objZero (objMap φ c.obj))
      (SSet.mapπ₀ (arrowMap φ a.obj b.obj) u) (SSet.mapπ₀ (arrowMap φ b.obj c.obj) v)
      (SSet.mapπ₀ (arrowMap φ a.obj c.obj) w) := by
  obtain ⟨t, rfl, rfl, rfl⟩ := hw
  refine ⟨((compSpaceMap φ a.obj b.obj c.obj).app (op (zeroIndex n))).app (op ⦋0⦌) t, ?_, ?_, ?_⟩
  · rw [SSet.mapπ₀_mk, ← compFirst_app, ← compFirst_app]
    exact congrArg SSet.π₀.mk (congrArg (fun f => (f.app (op (zeroIndex n))).app (op ⦋0⦌) t)
      (compSpaceMap_comp_compFirst φ a.obj b.obj c.obj))
  · rw [SSet.mapπ₀_mk, ← compSecond_app, ← compSecond_app]
    exact congrArg SSet.π₀.mk (congrArg (fun f => (f.app (op (zeroIndex n))).app (op ⦋0⦌) t)
      (compSpaceMap_comp_compSecond φ a.obj b.obj c.obj))
  · rw [SSet.mapπ₀_mk, ← compComposite_app, ← compComposite_app]
    exact congrArg SSet.π₀.mk (congrArg (fun f => (f.app (op (zeroIndex n))).app (op ⦋0⦌) t)
      (compSpaceMap_comp_compComposite φ a.obj b.obj c.obj))

end FirstHoCat

end CobordismLurie
