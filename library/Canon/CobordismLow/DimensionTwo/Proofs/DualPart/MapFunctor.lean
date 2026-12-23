import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.CellMap
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Bicategory

/-!
# The pseudofunctor of a map of marked spaces

A map of bisimplicial spaces which carries marks to marks gives a pseudofunctor between the
homotopy bicategories: edges and cells go to their images, and the composite is compared through
the image of the chosen triangle.

## Main definitions and results

* `CobordismLow.DimensionTwo.DualPart.imageCell_paste`: images commute with pasting.
* `CobordismLow.DimensionTwo.DualPart.MarkMap`: a map of spaces and of marks.
* `CobordismLow.DimensionTwo.DualPart.MarkMap.pseudofunctor`: its pseudofunctor.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open scoped Bicategory

namespace CobordismLow.DimensionTwo.DualPart

variable {W W' : SimplicialObject (SimplicialObject SSet.{u})}

section Image

variable (hW : IsPinned W) (hW' : IsPinned W') (φ : W ⟶ W') {N M : ℕ} {ω : levelPoint W N}
  {ω' : levelPoint W M} {i j k : Fin (N + 1)} {i' j' k' : Fin (M + 1)}

/-- The image of a cell between edges of two simplices. -/
noncomputable abbrev imageCell (α : hW.Cell (edgeOf W ω i j) (edgeOf W ω' i' j')) :
    hW'.Cell (edgeOf W' (mapPoint φ ω) i j) (edgeOf W' (mapPoint φ ω') i' j') :=
  hW.mapCell hW' φ (IsPinned.mapPoint_edgeOf φ ω i j) (IsPinned.mapPoint_edgeOf φ ω' i' j') α

/-- Images commute with pasting. -/
theorem imageCell_paste {hij : i ≤ j} {hjk : j ≤ k} {hij' : i' ≤ j'} {hjk' : j' ≤ k'}
    (α : hW.Cell (edgeOf W ω i j) (edgeOf W ω' i' j'))
    (β : hW.Cell (edgeOf W ω j k) (edgeOf W ω' j' k')) :
    imageCell hW hW' φ (paste hW hij hjk hij' hjk' α β) =
      paste hW' hij hjk hij' hjk' (imageCell hW hW' φ α) (imageCell hW hW' φ β) := by
  obtain ⟨w, ⟨hw₂, hw₀⟩, -⟩ := hW.existsUnique_two (IsPinned.levelMap_δ_two ω i j k)
    (IsPinned.levelMap_δ_zero ω hij hjk) (IsPinned.levelMap_δ_two ω' i' j' k')
    (IsPinned.levelMap_δ_zero ω' hij' hjk') α β
  rw [paste_eq_face hW w hw₂ hw₀]
  refine Eq.trans (hW.mapCell_face hW' φ _ _ _ _ _
    (IsPinned.levelMap_δ_one (mapPoint φ ω) hij hjk)
    (IsPinned.levelMap_δ_one (mapPoint φ ω') hij' hjk')
        (hx := IsPinned.mapPoint_triangleOf φ ω i j k)
    (hy := IsPinned.mapPoint_triangleOf φ ω' i' j' k') w) (paste_eq_face hW' _ ?_ ?_).symm
  · rw [← hw₂]
    exact (hW.mapCell_face hW' φ _ _ _ _ _ _ _ w).symm
  · rw [← hw₀]
    exact (hW.mapCell_face hW' φ _ _ _ _ _ _ _ w).symm

end Image

variable {S S' : Type u} {σ : W _⦋0⦌ ⟶ discreteSpace S} {σ' : W' _⦋0⦌ ⟶ discreteSpace S'}

/-- A map of bisimplicial spaces and a map of marks which agree on points of level `(0, 0)`. -/
structure MarkMap (h : IsMarked σ) (h' : IsMarked σ') where
  /-- The map of spaces. -/
  space : W ⟶ W'
  /-- The map of marks. -/
  marks : S → S'
  markOf_mapPoint (x : levelPoint W 0) : markOf σ' (mapPoint space x) = marks (markOf σ x)

namespace MarkMap

variable {h : IsMarked σ} {h' : IsMarked σ'} (F : MarkMap h h') {a b c d : MarkedBicat h}

/-- The image of a mark. -/
def obj (a : MarkedBicat h) : MarkedBicat h' :=
  ⟨F.marks a.mark⟩

/-- The image of an edge. -/
noncomputable def arr (f : MarkedArr h a b) : MarkedArr h' (F.obj a) (F.obj b) where
  edge := mapPoint F.space f.edge
  start_eq := (congrArg (markOf σ') (levelMap_mapPoint F.space _ f.edge)).trans
    ((F.markOf_mapPoint _).trans (congrArg F.marks f.start_eq))
  end_eq := (congrArg (markOf σ') (levelMap_mapPoint F.space _ f.edge)).trans
    ((F.markOf_mapPoint _).trans (congrArg F.marks f.end_eq))

/-- The marks of an image simplex. -/
theorem markAt_mapPoint {N : ℕ} {ω : levelPoint W N} {i : Fin (N + 1)}
    (hi : markAt σ ω i = a.mark) : markAt σ' (mapPoint F.space ω) i = (F.obj a).mark :=
  (congrArg (markOf σ') (levelMap_mapPoint F.space _ ω)).trans
    ((F.markOf_mapPoint _).trans (congrArg F.marks hi))

section Cells

variable {N : ℕ} {ω : levelPoint W N} {i j k : Fin (N + 1)}

/-- The image of a cell from an edge of a simplex to an edge. -/
noncomputable abbrev toArr {f : MarkedArr h a b} (α : h.isPinned.Cell (edgeOf W ω i j) f.edge) :
    h'.isPinned.Cell (edgeOf W' (mapPoint F.space ω) i j) (F.arr f).edge :=
  h.isPinned.mapCell h'.isPinned F.space (IsPinned.mapPoint_edgeOf F.space ω i j) rfl α

/-- The cell between the two names of the image of an edge of a simplex. -/
noncomputable def sideCell (ω : levelPoint W N) (i j : Fin (N + 1)) :
    h'.isPinned.Cell (mapPoint F.space (edgeOf W ω i j)) (edgeOf W' (mapPoint F.space ω) i j) :=
  h.isPinned.mapCell h'.isPinned F.space rfl (IsPinned.mapPoint_edgeOf F.space ω i j)
    (𝟙 (⟨edgeOf W ω i j⟩ : HoPoint (h.isPinned.segal 1)))

instance : IsIso (F.sideCell ω i j) :=
  h.isPinned.isIso_mapCell h'.isPinned F.space
    (hx := (rfl : mapPoint F.space (edgeOf W ω i j) = _))
    (hy := IsPinned.mapPoint_edgeOf F.space ω i j) (𝟙 _)

/-- The image of a cell between edges. -/
noncomputable abbrev cell {f g : MarkedArr h a b} (α : f.point ⟶ g.point) :
    (F.arr f).point ⟶ (F.arr g).point :=
  h.isPinned.mapCell h'.isPinned F.space rfl rfl α

/-- The map on cells into an arrow respects composition with a cell. -/
theorem toArr_comp {f g : MarkedArr h a b} (α : h.isPinned.Cell (edgeOf W ω i j) f.edge)
    (β : f.point ⟶ g.point) : F.toArr (α ≫ β) = F.toArr α ≫ F.cell β :=
  h.isPinned.mapCell_comp h'.isPinned F.space α β

/-- The image of an invertible cell into an arrow is invertible. -/
theorem isIso_toArr {f : MarkedArr h a b} (α : h.isPinned.Cell (edgeOf W ω i j) f.edge)
    [IsIso α] : IsIso (F.toArr α) :=
  h.isPinned.isIso_mapCell h'.isPinned F.space α

/-- The comparison of the image of a composite with the composite of the images. -/
noncomputable def compCell (f : MarkedArr h a b) (g : MarkedArr h b c) :
    (F.arr (compArr f g)).point ⟶ (compArr (F.arr f) (F.arr g)).point :=
  F.sideCell (filler f g) 0 2 ≫
    bracket (ω := mapPoint F.space (filler f g)) (i := 0) (j := 1) (k := 2) (by decide) (by decide)
      (F.toArr (fillerFirst f g).hom) (F.toArr (fillerSecond f g).hom)

instance (f : MarkedArr h a b) (g : MarkedArr h b c) : IsIso (F.compCell f g) :=
  have := F.isIso_toArr (fillerFirst f g).hom
  have := F.isIso_toArr (fillerSecond f g).hom
  have := isIso_bracket (hij := (of_decide_eq_true rfl : (0 : Fin 3) ≤ 1))
    (hjk := (of_decide_eq_true rfl : (1 : Fin 3) ≤ 2)) (F.toArr (fillerFirst f g).hom)
    (F.toArr (fillerSecond f g).hom)
  @IsIso.comp_isIso _ _ _ _ _ (F.sideCell (filler f g) 0 2) _
    (h.isPinned.isIso_mapCell h'.isPinned F.space _) _

/-- The comparison reads brackets in image simplices. -/
theorem toArr_bracket {f : MarkedArr h a b} {g : MarkedArr h b c} (hij : i ≤ j) (hjk : j ≤ k)
    (α : h.isPinned.Cell (edgeOf W ω i j) f.edge) (β : h.isPinned.Cell (edgeOf W ω j k) g.edge) :
    F.toArr (bracket hij hjk α β) ≫ F.compCell f g = bracket hij hjk (F.toArr α) (F.toArr β) := by
  refine (Category.assoc _ _ _).symm.trans ?_
  refine Eq.trans (congrArg (· ≫ _) ((h.isPinned.mapCell_comp h'.isPinned F.space _ _).symm.trans
    (congrArg _ (Category.comp_id (obj := HoPoint (h.isPinned.segal 1)) _)))) ?_
  refine Eq.trans (congrArg (· ≫ _) (imageCell_paste _ _ F.space _ _)) ?_
  rw [paste_bracket]
  refine congrArg₂ (bracket hij hjk) ?_ ?_
  · refine (h.isPinned.mapCell_comp h'.isPinned F.space _ _).symm.trans (congrArg _ ?_)
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · refine (h.isPinned.mapCell_comp h'.isPinned F.space _ _).symm.trans (congrArg _ ?_)
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The comparison of the image of an identity with the identity. -/
noncomputable def idCell (a : MarkedBicat h) :
    (F.arr (idArr a)).point ⟶ (idArr (F.obj a)).point :=
  F.sideCell (basePoint a) 0 0 ≫
    unitCell (mapPoint F.space (basePoint a)) 0 (F.markAt_mapPoint (markAt_basePoint a))

instance (a : MarkedBicat h) : IsIso (F.idCell a) :=
  @IsIso.comp_isIso _ _ _ _ _ (F.sideCell (basePoint a) 0 0) _
    (h.isPinned.isIso_mapCell h'.isPinned F.space _) _

/-- The comparison of identities reads degenerate edges in image simplices. -/
theorem toArr_unitCell (hi : markAt σ ω i = a.mark) :
    F.toArr (unitCell ω i hi) ≫ F.idCell a =
      unitCell (mapPoint F.space ω) i (F.markAt_mapPoint hi) := by
  obtain ⟨κ, hκ⟩ := exists_vertexCell_comp_unitCell (h := h') (F.markAt_mapPoint hi)
    (F.markAt_mapPoint (markAt_basePoint a))
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ hκ)
  refine congrArg (· ≫ _) (((h.isPinned.mapCell_comp h'.isPinned F.space _ _).symm.trans
    (congrArg _ (Category.comp_id (obj := HoPoint (h.isPinned.segal 1)) _))).trans ?_)
  refine (h.isPinned.mapCell_face h'.isPinned F.space _ _ _ _ _
    (levelMap_σ_vertex _ i) (levelMap_σ_vertex _ 0) (hx := (levelMap_mapPoint F.space _ ω).symm)
    (hy := (levelMap_mapPoint F.space _ _).symm) _).trans ?_
  exact congrArg (h'.isPinned.face _ _ _) (h'.isPinned.cell_zero_eq _ _)

end Cells

/-- The map on cells respects identities. -/
theorem cell_id (f : MarkedArr h a b) : F.cell (𝟙 f.point) = 𝟙 (F.arr f).point :=
  h.isPinned.mapCell_id h'.isPinned F.space

/-- The map on cells respects composition. -/
theorem cell_comp {f g k : MarkedArr h a b} (α : f.point ⟶ g.point) (β : g.point ⟶ k.point) :
    F.cell (α ≫ β) = F.cell α ≫ F.cell β :=
  h.isPinned.mapCell_comp h'.isPinned F.space α β

/-- The comparison of composites is natural. -/
theorem cell_horCell {f f' : MarkedArr h a b} {g g' : MarkedArr h b c} (φ : f.point ⟶ f'.point)
    (ψ : g.point ⟶ g'.point) :
    F.cell (horCell φ ψ) ≫ F.compCell f' g' = F.compCell f g ≫ horCell (F.cell φ) (F.cell ψ) := by
  have e : F.cell (horCell φ ψ) = F.sideCell (filler f g) 0 2 ≫ F.toArr (horCell φ ψ) :=
    (congrArg _ (Category.id_comp (obj := HoPoint (h.isPinned.segal 1)) _).symm).trans
      (h.isPinned.mapCell_comp h'.isPinned F.space _ _)
  refine (congrArg (· ≫ _) e).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (_ ≫ ·) (F.toArr_bracket (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    _ _)).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (F.sideCell (filler f g) 0 2 ≫ ·) (Eq.symm ?_)
  rw [bracket_horCell, toArr_comp, toArr_comp]

/-- The comparison of composites is compatible with the associators. -/
theorem cell_assocIso (f : MarkedArr h a b) (g : MarkedArr h b c) (k : MarkedArr h c d) :
    F.cell (assocIso f g k).hom ≫ F.compCell f (compArr g k) ≫
        horCell (𝟙 (F.arr f).point) (F.compCell g k) =
      F.compCell (compArr f g) k ≫ horCell (F.compCell f g) (𝟙 (F.arr k).point) ≫
        (assocIso (F.arr f) (F.arr g) (F.arr k)).hom := by
  have := F.isIso_toArr (leftBracketing f g k)
  refine (cancel_epi (F.toArr (leftBracketing f g k))).1 ?_
  conv_lhs => rw [← Category.assoc, ← toArr_comp, leftBracketing, bracket_bracket_associator,
    ← Category.assoc, toArr_bracket, bracket_horCell, Category.comp_id, toArr_bracket]
  conv_rhs => rw [leftBracketing, ← Category.assoc, toArr_bracket, ← Category.assoc,
    bracket_horCell, Category.comp_id, toArr_bracket, bracket_bracket_associator]

/-- The comparisons are compatible with the left unitors. -/
theorem cell_leftUnitorIso (f : MarkedArr h a b) :
    F.cell (leftUnitorIso f).hom = F.compCell (idArr a) f ≫
      horCell (F.idCell a) (𝟙 (F.arr f).point) ≫ (leftUnitorIso (F.arr f)).hom := by
  have := F.isIso_toArr (leftUnitBracket f)
  refine (cancel_epi (F.toArr (leftUnitBracket f))).1 ?_
  rw [← toArr_comp, leftUnitBracket, bracket_leftUnitor, ← Category.assoc, toArr_bracket,
    ← Category.assoc, bracket_horCell, toArr_unitCell, Category.comp_id, bracket_leftUnitor]

/-- The comparisons are compatible with the right unitors. -/
theorem cell_rightUnitorIso (f : MarkedArr h a b) :
    F.cell (rightUnitorIso f).hom = F.compCell f (idArr b) ≫
      horCell (𝟙 (F.arr f).point) (F.idCell b) ≫ (rightUnitorIso (F.arr f)).hom := by
  have := F.isIso_toArr (rightUnitBracket f)
  refine (cancel_epi (F.toArr (rightUnitBracket f))).1 ?_
  rw [← toArr_comp, rightUnitBracket, bracket_rightUnitor, ← Category.assoc, toArr_bracket,
    ← Category.assoc, bracket_horCell, toArr_unitCell, Category.comp_id, bracket_rightUnitor]

/-- The image of an edge as an edge between marks. -/
noncomputable abbrev mapHom (f : a ⟶ b) : F.obj a ⟶ F.obj b :=
  F.arr f

/-- The image of a cell between edges between marks. -/
noncomputable abbrev mapHom₂ {f g : a ⟶ b} (η : f ⟶ g) : F.mapHom f ⟶ F.mapHom g :=
  F.cell η

/-- The comparison of composites, in the bicategory. -/
noncomputable def mapCompIso (f : a ⟶ b) (g : b ⟶ c) :
    F.mapHom (f ≫ g) ≅ F.mapHom f ≫ F.mapHom g :=
  isoOfCell (asIso (F.compCell f g))

/-- The map on cells respects whiskering on the left, up to the comparison cells. -/
theorem cell_horCell_id_left {g g' : MarkedArr h b c} (f : MarkedArr h a b)
    (η : g.point ⟶ g'.point) : F.cell (horCell (𝟙 f.point) η) =
      F.compCell f g ≫ horCell (𝟙 (F.arr f).point) (F.cell η) ≫ inv (F.compCell f g') := by
  rw [← Category.assoc, IsIso.eq_comp_inv, cell_horCell, cell_id]

/-- The map on cells respects whiskering on the right, up to the comparison cells. -/
theorem cell_horCell_id_right {f f' : MarkedArr h a b} (η : f.point ⟶ f'.point)
    (g : MarkedArr h b c) : F.cell (horCell η (𝟙 g.point)) =
      F.compCell f g ≫ horCell (F.cell η) (𝟙 (F.arr g).point) ≫ inv (F.compCell f' g) := by
  rw [← Category.assoc, IsIso.eq_comp_inv, cell_horCell, cell_id]

/-- The map on cells respects associators, up to the comparison cells. -/
theorem cell_assocIso_inv (f : MarkedArr h a b) (g : MarkedArr h b c) (k : MarkedArr h c d) :
    F.cell (assocIso f g k).hom = F.compCell (compArr f g) k ≫
      horCell (F.compCell f g) (𝟙 (F.arr k).point) ≫
      (assocIso (F.arr f) (F.arr g) (F.arr k)).hom ≫
      horCell (𝟙 (F.arr f).point) (inv (F.compCell g k)) ≫ inv (F.compCell f (compArr g k)) := by
  have e : horCell (𝟙 (F.arr f).point) (F.compCell g k) ≫
      horCell (𝟙 (F.arr f).point) (inv (F.compCell g k)) = 𝟙 _ := by
    rw [horCell_comp, Category.comp_id, IsIso.hom_inv_id, horCell_id]
  have h₁ := congrArg (· ≫ horCell (𝟙 (F.arr f).point) (inv (F.compCell g k)) ≫
    inv (F.compCell f (compArr g k))) (F.cell_assocIso f g k)
  simp only [Category.assoc] at h₁
  rw [← h₁, ← Category.assoc (horCell _ (F.compCell g k)), e, Category.id_comp,
    IsIso.hom_inv_id, Category.comp_id]

/-- The pseudofunctor of a map of marked spaces. -/
noncomputable def pseudofunctor : Pseudofunctor (MarkedBicat h) (MarkedBicat h') where
  obj := F.obj
  map := F.mapHom
  map₂ α := F.mapHom₂ α
  map₂_id f := F.cell_id f
  map₂_comp α β := F.cell_comp α β
  mapId a := isoOfCell (asIso (F.idCell a))
  mapComp f g := F.mapCompIso f g
  map₂_whisker_left f _ _ η := F.cell_horCell_id_left f η
  map₂_whisker_right η g := F.cell_horCell_id_right η g
  map₂_associator f g k := F.cell_assocIso_inv f g k
  map₂_left_unitor f := F.cell_leftUnitorIso f
  map₂_right_unitor f := F.cell_rightUnitorIso f

end MarkMap

end CobordismLow.DimensionTwo.DualPart
