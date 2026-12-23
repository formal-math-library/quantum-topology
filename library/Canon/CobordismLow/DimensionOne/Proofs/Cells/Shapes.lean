import Canon.CobordismLow.DimensionOne.Proofs.Cells.IndexHom
import Canon.CobordismLow.DimensionOne.Proofs.Cells.Levels
import Mathlib.CategoryTheory.Comma.StructuredArrow.Functor

/-!
# The cell of the families with given numbers of used slabs and of components

A choice of a shape for each of `R` labels, which turn in each of `K` slabs, gives a family over
`(⟨R⟩, [K])`, one component for each label.  The permutations of the labels which keep the shapes
act on it by renaming, so the maps out of `(⟨R⟩, [K])` with a choice of shapes form a diagram of
categories over the families.

## Main definitions

* `CobordismLow.DimensionOne.Lists.Family.renameHom`: the renaming by a permutation of names.
* `CobordismLow.DimensionOne.Cells.shapeFamily`: the family of a choice of shapes.
* `CobordismLow.DimensionOne.Cells.NewShapes`: the choices whose family is in one class and not in
  another, with the permutations of labels.
* `CobordismLow.DimensionOne.Cells.cellDiagram`, `cellToLists`: the cell and its map.
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismLow.DimensionOne.Lists

variable {m k : ℕ}

open scoped Classical in
/-- The morphism renaming a family by a permutation of names. -/
noncomputable def Family.renameHom {F G : Family m k} (g : Equiv.Perm Name)
    (h : ∀ β c, c ∈ G.lists β ↔ ∃ l ∈ F.lists β, l.map (Prod.map id g) = c) : F ⟶ G where
  toFun q := if q ∈ F.points then Prod.map id g q else q
  mark_eq q := by split_ifs <;> rfl
  outside q hq := if_neg hq
  image_lists β := by
    ext c
    refine Iff.trans ?_ (Finset.mem_coe.trans (h β c)).symm
    refine exists_congr fun l ↦ and_congr_right fun hl ↦ Eq.congr_left ?_
    exact List.map_congr_left fun q hq ↦ if_pos (Family.mem_points hl hq)
  injOn p hp q hq e := by
    simp only [if_pos hp, if_pos hq] at e
    exact Prod.map_injective.2 ⟨Function.injective_id, g.injective⟩ e

/-- The value of a renaming on the crossings of its source. -/
theorem Family.toFun_renameHom {F G : Family m k} (g : Equiv.Perm Name)
    (h : ∀ β c, c ∈ G.lists β ↔ ∃ l ∈ F.lists β, l.map (Prod.map id g) = c) {q : Pt k}
    (hq : q ∈ F.points) : Family.Hom.toFun (Family.renameHom g h) q = (q.1, g q.2) := by
  classical exact if_pos hq

end CobordismLow.DimensionOne.Lists

namespace CobordismLow.DimensionOne.Cells

open Lists

variable {K R : ℕ} {V W : FamilyClass}

/-- The levels of a composite out of an index. -/
theorem homLevels_comp {d d' : Index} (u : Index.mk R K ⟶ d) (a : d ⟶ d') :
    homLevels (u ≫ a) = (homLevels u).comp (a.2.unop 0).toOrderHom :=
  rfl

/-! ### Names and families of shapes -/

/-- The name of a place in the component of a label. -/
noncomputable def place (x : Fin R × ℕ) : Name := Family.modelName x.1 0 x.2

/-- Different places have different names. -/
theorem place_injective : Function.Injective (place (R := R)) := fun _ _ e ↦
  Prod.ext (Fin.ext (Family.modelName_inj e).1) (Family.modelName_inj e).2.2

open scoped Classical in
/-- The renaming of places along a permutation of labels. -/
noncomputable def nameMap (σ : Equiv.Perm (Fin R)) : Equiv.Perm Name :=
  Equiv.Perm.extendDomain (σ.prodCongr (Equiv.refl ℕ)) (Equiv.ofInjective place place_injective)

/-- The renaming along a permutation moves places by it. -/
theorem nameMap_place (σ : Equiv.Perm (Fin R)) (a : Fin R) (p : ℕ) :
    nameMap σ (place (a, p)) = place (σ a, p) := by
  classical
  exact Equiv.Perm.extendDomain_apply_image (σ.prodCongr (Equiv.refl ℕ))
    (Equiv.ofInjective place place_injective) (a, p)

/-- The identity permutation renames nothing. -/
theorem nameMap_refl : nameMap (Equiv.refl (Fin R)) = Equiv.refl Name := by
  classical exact Equiv.Perm.extendDomain_refl (Equiv.ofInjective place place_injective)

/-- Renamings compose as permutations. -/
theorem nameMap_trans (σ τ : Equiv.Perm (Fin R)) :
    nameMap (σ.trans τ) = (nameMap σ).trans (nameMap τ) := by
  classical
  exact (Equiv.Perm.extendDomain_trans (Equiv.ofInjective place place_injective)
    (σ.prodCongr (Equiv.refl ℕ)) (τ.prodCongr (Equiv.refl ℕ))).symm

/-- The component of a label in the family of a choice of shapes. -/
noncomputable def shapeList (L : Fin R → List (Crossing K Unit)) (a : Fin R) : List (Pt K) :=
  (L a).mapIdx fun p c ↦ (c.1, place (a, p))

/-- The family of a choice of shapes: a component for each label. -/
noncomputable def shapeFamily (L : Fin R → List (Crossing K Unit)) (hL : ∀ a, IsList (L a)) :
    Family R K :=
  Family.ofShapes (fun a ↦ [L a]) fun a _ hl ↦ List.mem_singleton.1 hl ▸ hL a

variable {L : Fin R → List (Crossing K Unit)} {hL : ∀ a, IsList (L a)}

/-- The components of the family of a choice of shapes. -/
theorem mem_lists_shapeFamily {a : Fin R} {c : List (Pt K)} :
    c ∈ (shapeFamily L hL).lists a ↔ c = shapeList L a := by
  simp [shapeFamily, Family.ofShapes, Family.modelList, shapeList, place]

/-- The component of a label has the shape chosen. -/
theorem shape_shapeList (a : Fin R) : shape (shapeList L a) = L a :=
  List.ext_getElem (by simp [shape, shapeList]) fun p _ _ ↦ by simp [shape, shapeList]

/-- The component of a label is a component. -/
theorem isList_shapeList (hL : ∀ a, IsList (L a)) (a : Fin R) : IsList (shapeList L a) :=
  (shapeFamily L hL).isList a _ (mem_lists_shapeFamily.2 rfl)

/-- The crossings in the component of a label are at its places. -/
theorem exists_place_of_mem {a : Fin R} {q : Pt K} (hq : q ∈ shapeList L a) :
    ∃ p, q.2 = place (a, p) := by
  obtain ⟨p, _, rfl⟩ := List.mem_mapIdx.1 hq
  exact ⟨p, rfl⟩

/-- The family of a choice of shapes has a component for each label. -/
theorem card_lists_shapeFamily (a : Fin R) : ((shapeFamily L hL).lists a).card = 1 :=
  Finset.card_eq_one.2 ⟨shapeList L a, Finset.ext fun c ↦ by
    rw [mem_lists_shapeFamily, Finset.mem_singleton]⟩

/-- The family of a choice of shapes has as many components as labels. -/
theorem size_shapeFamily : (shapeFamily L hL).size = R := by
  simp [Family.size, card_lists_shapeFamily]

/-- The family of a choice of shapes uses the slabs of its shapes. -/
theorem mem_usedSlabs_shapeFamily {x : ℕ} :
    x ∈ (shapeFamily L hL).usedSlabs ↔ ∃ a, x ∈ turns (L a) := by
  simp only [Family.mem_usedSlabs, mem_lists_shapeFamily, exists_eq_left]
  exact exists_congr fun a ↦ by rw [← turns_shape, shape_shapeList]

/-! ### The category of choices -/

/-- A choice of shapes which turn in every slab, with family in the class `W` outside `V`. -/
structure NewShapes (V W : FamilyClass) (K R : ℕ) where
  /-- The shape of each label. -/
  shapes : Fin R → List (Crossing K Unit)
  isList : ∀ a, IsList (shapes a)
  exists_turn : ∀ x, 1 ≤ x → x ≤ K → ∃ a, x ∈ turns (shapes a)
  mem : W.Mem (shapeFamily shapes isList)
  not_mem : ¬ V.Mem (shapeFamily shapes isList)

/-- The family of a choice. -/
noncomputable def NewShapes.family (x : NewShapes V W K R) : Family R K :=
  shapeFamily x.shapes x.isList

/-- The family of a choice uses every slab. -/
theorem NewShapes.usedSlabs_family (x : NewShapes V W K R) :
    x.family.usedSlabs = Finset.Icc 1 K := by
  refine Finset.Subset.antisymm Family.usedSlabs_subset fun i hi ↦ ?_
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.1 hi
  exact mem_usedSlabs_shapeFamily.2 (x.exists_turn i h₁ h₂)

instance : Category.{0} (NewShapes V W K R) where
  Hom x y := {σ : Equiv.Perm (Fin R) // ∀ a, y.shapes (σ a) = x.shapes a}
  id _ := ⟨Equiv.refl _, fun _ ↦ rfl⟩
  comp f g := ⟨f.1.trans g.1, fun a ↦ (g.2 (f.1 a)).trans (f.2 a)⟩

/-- Morphisms of choices with the same permutation are equal. -/
@[ext]
theorem NewShapes.hom_ext {x y : NewShapes V W K R} {f g : x ⟶ y} (h : f.1 = g.1) : f = g :=
  Subtype.ext h

/-- The map of a permutation of labels. -/
def permIndex (σ : Equiv.Perm (Fin R)) : Index.mk R K ⟶ Index.mk R K :=
  indexHom (d := Index.mk R K) (some ∘ σ) OrderHom.id

/-- The index of the choices. -/
def newShapesIndex (V W : FamilyClass) (K R : ℕ) : NewShapes V W K R ⥤ Index where
  obj _ := Index.mk R K
  map f := permIndex f.1
  map_id x := index_hom_ext (d := Index.mk R K) (by
    rw [permIndex, homLabels_indexHom]
    exact funext fun a ↦ (finSuccEquiv_succ a).symm) rfl
  map_comp {x y z} f g := index_hom_ext (d := Index.mk R K) (by
    rw [homLabels_comp, permIndex, permIndex, permIndex, homLabels_indexHom, homLabels_indexHom]
    exact funext fun β ↦
      (congrFun (homLabels_indexHom (d := Index.mk R K) (some ∘ g.1) OrderHom.id)
        (f.1 β)).symm) rfl

/-- A permutation of labels which keeps the shapes carries the component of a label to that of
its image. -/
theorem map_shapeList {x y : NewShapes V W K R} (f : x ⟶ y) (a : Fin R) :
    (shapeList x.shapes a).map (Prod.map id (nameMap f.1)) = shapeList y.shapes (f.1 a) := by
  rw [shapeList, shapeList, f.2 a]
  exact List.ext_getElem (by simp) fun p _ _ ↦ by simp [nameMap_place]

/-! ### The cell -/

/-- The cell: the maps out of the index with a choice of shapes. -/
def cellDiagram (V W : FamilyClass) (K R : ℕ) : Index ⥤ Cat.{0, 0} :=
  CostructuredArrow.functor (newShapesIndex V W K R)

/-- The map out of the index of an object of the cell. -/
def cellIndex {d : Index} (z : CostructuredArrow (newShapesIndex V W K R) d) : Index.mk R K ⟶ d :=
  z.hom

/-- The family of an object of the cell. -/
noncomputable def cellFamily {d : Index} (z : CostructuredArrow (newShapesIndex V W K R) d) :
    Family d.1 (d.2.unop 0).len :=
  z.left.family.pull (homLabels (cellIndex z)) (homLevels (cellIndex z))

/-- The labels and levels of the source of a morphism of the cell. -/
theorem cellIndex_eq {d : Index} {z z' : CostructuredArrow (newShapesIndex V W K R) d}
    (f : z ⟶ z') :
    homLabels (cellIndex z) = homLabels (cellIndex z') ∘ f.left.1 ∧
      homLevels (cellIndex z) = homLevels (cellIndex z') := by
  have e : permIndex f.left.1 ≫ cellIndex z' = cellIndex z := CostructuredArrow.w f
  refine ⟨?_, ?_⟩
  · rw [← e, homLabels_comp, permIndex, homLabels_indexHom]
    rfl
  · rw [← e]
    rw [homLevels_comp, permIndex, homLevels_indexHom]
    exact OrderHom.id_comp _

/-- The crossings of a piece of the component of a label are at its places. -/
theorem exists_place_of_mem_pieces {k : ℕ} {θ : Fin (k + 1) →o Fin (K + 1)}
    {L : Fin R → List (Crossing K Unit)} {a : Fin R} {c : List (Pt k)}
    (hc : c ∈ pieces θ (shapeList L a)) {q : Pt k} (hq : q ∈ c) : ∃ p, q.2 = place (a, p) :=
  let ⟨p, hp⟩ := exists_place_of_mem (exists_of_mem_pieces hc hq)
  ⟨p, hp⟩

/-- The renaming of a morphism of the cell. -/
noncomputable def cellHom {d : Index} {z z' : CostructuredArrow (newShapesIndex V W K R) d}
    (f : z ⟶ z') : cellFamily z ⟶ cellFamily z' :=
  Family.renameHom (nameMap f.left.1) fun β c ↦ by
    have key : ∀ a, (pieces (homLevels (cellIndex z')) (shapeList z.left.shapes a)).map
        (List.map (Prod.map id (nameMap f.left.1))) =
        pieces (homLevels (cellIndex z')) (shapeList z'.left.shapes (f.left.1 a)) := fun a ↦ by
      rw [← map_shapeList f.left a,
        Family.pieces_map_renaming _ (f := Prod.map id (nameMap f.left.1)) fun _ ↦ rfl]
      rfl
    simp only [cellFamily, (cellIndex_eq f).1, (cellIndex_eq f).2,
      Family.mem_lists_pull, NewShapes.family, mem_lists_shapeFamily, exists_eq_left,
      Function.comp_apply]
    constructor
    · rintro ⟨b, hb, hc⟩
      have h := key (f.left.1.symm b)
      rw [Equiv.apply_symm_apply] at h
      rw [← h, List.mem_map] at hc
      obtain ⟨l, hl, rfl⟩ := hc
      exact ⟨l, ⟨_, by rwa [Equiv.apply_symm_apply], hl⟩, rfl⟩
    · rintro ⟨l, ⟨a, ha, hl⟩, rfl⟩
      exact ⟨_, ha, key a ▸ List.mem_map_of_mem hl⟩

/-- The cell renames by permuting labels. -/
theorem toFun_cellHom {d : Index} {z z' : CostructuredArrow (newShapesIndex V W K R) d}
    (f : z ⟶ z') {q : Pt (d.2.unop 0).len} (hq : q ∈ (cellFamily z).points) :
    Family.Hom.toFun (cellHom f) q = (q.1, nameMap f.left.1 q.2) :=
  Family.toFun_renameHom _ _ hq

/-- The functor from the maps out of the index with a choice of shapes to families. -/
noncomputable def cellFunctor (V W : FamilyClass) (K R : ℕ) (d : Index) :
    CostructuredArrow (newShapesIndex V W K R) d ⥤ Family d.1 (d.2.unop 0).len where
  obj := cellFamily
  map := cellHom
  map_id z := Family.hom_ext fun q hq ↦ by
    rw [toFun_cellHom _ hq]
    change (q.1, nameMap (Equiv.refl _) q.2) = q
    rw [nameMap_refl]
    rfl
  map_comp f g := Family.hom_ext fun q hq ↦ by
    rw [Family.toFun_comp _ _ hq,
      toFun_cellHom _ (Family.Hom.map_point (cellHom f) hq), toFun_cellHom f hq,
      toFun_cellHom _ hq]
    exact Prod.ext rfl (DFunLike.congr_fun (nameMap_trans f.left.1 g.left.1) q.2)

/-- The families of a map of indices applied to the cell. -/
theorem cellFamily_map {d d' : Index} (a : d ⟶ d')
    (z : CostructuredArrow (newShapesIndex V W K R) d) :
    cellFamily ((CostructuredArrow.map a).obj z) =
      (cellFamily z).pull (Lists.labelMap a.1) (a.2.unop 0).toOrderHom := by
  change z.left.family.pull (homLabels (cellIndex z ≫ a))
    (homLevels (cellIndex z ≫ a)) = _
  rw [cellFamily, homLabels_comp, Family.pull_pull]
  rfl

/-- The functors of the cell commute with the maps of indices. -/
theorem map_comp_cellFunctor {d d' : Index} (a : d ⟶ d') :
    CostructuredArrow.map a ⋙ cellFunctor V W K R d' =
      cellFunctor V W K R d ⋙ pullFunctor (Lists.labelMap a.1) (a.2.unop 0).toOrderHom := by
  refine CategoryTheory.Functor.ext (cellFamily_map a) fun z z' f ↦
    Family.hom_ext fun q hq ↦ ?_
  refine Eq.trans ?_ (Family.toFun_eqToHom_comp _ _ _ q).symm
  refine (toFun_cellHom ((CostructuredArrow.map a).map f) hq).trans ?_
  have hq' := cellFamily_map a z ▸
    (show q ∈ (cellFamily ((CostructuredArrow.map a).obj z)).points from hq)
  refine Eq.trans ?_ (toFun_pullFunctor_map (cellHom f) hq').symm
  exact Prod.ext rfl
    (congrArg Prod.snd (toFun_cellHom f (Family.exists_of_mem_points_pull hq'))).symm

/-- The map of the cell into families. -/
noncomputable def cellToLists (V W : FamilyClass) (K R : ℕ) :
    cellDiagram V W K R ⟶ listsCat where
  app d := (cellFunctor V W K R d).toCatHom
  naturality _ _ a := Cat.Hom.ext (map_comp_cellFunctor a)

end CobordismLow.DimensionOne.Cells
