import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.MapFunctor
import Canon.Lemmas.FusionFieldTheory.LaxCoslice.CosliceCategory

/-!
# The functors under an object of composites of maps of marked spaces

The comparisons of composites of the pseudofunctors of maps of marked spaces compose as the maps
do, so the functors between the categories of objects under an object compose strictly.

## Main results

* `FusionFieldTheory.MarkMapComposition.cell_compCell_comp`, `cell_idCell_comp`
* `FusionFieldTheory.MarkMapComposition.map_pseudofunctor_comp`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

namespace FusionFieldTheory.MarkMapComposition

variable {W W' W'' : SimplicialObject (SimplicialObject SSet.{u})}

/-- The image of an image of a cell is its image along the composite. -/
theorem mapCell_comp_space (hW : IsPinned W) (hW' : IsPinned W') (hW'' : IsPinned W'')
    (φ : W ⟶ W') (ψ : W' ⟶ W'') {a : ℕ} {x y : levelPoint W a} {x' y' : levelPoint W' a}
    {x'' y'' : levelPoint W'' a} (hx : mapPoint φ x = x') (hy : mapPoint φ y = y')
    (hx' : mapPoint ψ x' = x'') (hy' : mapPoint ψ y' = y'')
    (hx'' : mapPoint (φ ≫ ψ) x = x'') (hy'' : mapPoint (φ ≫ ψ) y = y'') (f : hW.Cell x y) :
    hW'.mapCell hW'' ψ hx' hy' (hW.mapCell hW' φ hx hy f) =
      hW.mapCell hW'' (φ ≫ ψ) hx'' hy'' f := by
  apply HoPoint.arrow_injective
  rw [hW'.arrow_mapCell hW'' ψ, hW.arrow_mapCell hW' φ, hW.arrow_mapCell hW'' (φ ≫ ψ),
    HoArrow.map_map]
  rfl

variable {S S' S'' : Type u} {σ : W _⦋0⦌ ⟶ discreteSpace S} {σ' : W' _⦋0⦌ ⟶ discreteSpace S'}
  {σ'' : W'' _⦋0⦌ ⟶ discreteSpace S''} {h : IsMarked σ} {h' : IsMarked σ'} {h'' : IsMarked σ''}
  (F : MarkMap h h') (G : MarkMap h' h'')

/-- The composite of two maps of marked spaces. -/
def comp : MarkMap h h'' where
  space := F.space ≫ G.space
  marks := G.marks ∘ F.marks
  markOf_mapPoint x := (G.markOf_mapPoint _).trans (congrArg G.marks (F.markOf_mapPoint x))

variable {a b c : MarkedBicat h}

/-- The comparisons of composites compose as the maps do. -/
theorem cell_compCell_comp (f : MarkedArr h a b) (g : MarkedArr h b c) :
    G.cell (F.compCell f g) ≫ G.compCell (F.arr f) (F.arr g) = (comp F G).compCell f g := by
  have e : G.cell (F.compCell f g) =
      h'.isPinned.mapCell h''.isPinned G.space rfl
        (IsPinned.mapPoint_edgeOf G.space _ 0 2) (F.sideCell (filler f g) 0 2) ≫
      G.toArr (bracket (ω := mapPoint F.space (filler f g)) (i := 0) (j := 1) (k := 2)
        (by decide) (by decide) (F.toArr (fillerFirst f g).hom)
          (F.toArr (fillerSecond f g).hom)) :=
    h'.isPinned.mapCell_comp h''.isPinned G.space _ _
  refine (congrArg (· ≫ _) e).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (_ ≫ ·) (G.toArr_bracket _ _ _ _)).trans ?_
  refine congrArg₂ (· ≫ ·)
    (mapCell_comp_space h.isPinned h'.isPinned h''.isPinned F.space G.space _ _ _ _ _ _ _)
    (congrArg₂ (bracket _ _)
      (mapCell_comp_space h.isPinned h'.isPinned h''.isPinned F.space G.space _ _ _ _ _ _ _)
      (mapCell_comp_space h.isPinned h'.isPinned h''.isPinned F.space G.space _ _ _ _ _ _ _))

/-- The comparisons of identities compose as the maps do. -/
theorem cell_idCell_comp (a : MarkedBicat h) :
    G.cell (F.idCell a) ≫ G.idCell (F.obj a) = (comp F G).idCell a := by
  have e : G.cell (F.idCell a) =
      h'.isPinned.mapCell h''.isPinned G.space rfl (IsPinned.mapPoint_edgeOf G.space _ 0 0)
        (F.sideCell (basePoint a) 0 0) ≫
      G.toArr (unitCell (mapPoint F.space (basePoint a)) 0
        (F.markAt_mapPoint (markAt_basePoint a))) :=
    h'.isPinned.mapCell_comp h''.isPinned G.space _ _
  refine (congrArg (· ≫ _) e).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (_ ≫ ·) (G.toArr_unitCell _)).trans ?_
  exact congrArg (· ≫ _)
    (mapCell_comp_space h.isPinned h'.isPinned h''.isPinned F.space G.space _ _ _ _ _ _ _)

/-- The images of cells compose as the maps do. -/
theorem cell_cell_comp {f g : MarkedArr h a b} (α : f.point ⟶ g.point) :
    G.cell (F.cell α) = (comp F G).cell α :=
  mapCell_comp_space h.isPinned h'.isPinned h''.isPinned F.space G.space rfl rfl rfl rfl rfl rfl α

variable {o o' : MarkedBicat h}

/-- The image of a triangle along a composite is the image of its image. -/
theorem triangle_cell_comp {x : MarkedBicat h} (f : o ⟶ x) (g : x ⟶ o') {k : o ⟶ o'}
    (α : f ≫ g ⟶ k) :
    ((comp F G).mapCompIso f g).inv ≫ (comp F G).mapHom₂ α =
      (G.mapCompIso (F.mapHom f) (F.mapHom g)).inv ≫
        G.mapHom₂ ((F.mapCompIso f g).inv ≫ F.mapHom₂ α) := by
  refine (Iso.inv_comp_eq _).2 ?_
  have hc : G.mapHom₂ (F.mapCompIso f g).hom ≫ (G.mapCompIso (F.mapHom f) (F.mapHom g)).hom =
      ((comp F G).mapCompIso f g).hom := cell_compCell_comp F G f g
  have e₁ : G.mapHom₂ ((F.mapCompIso f g).inv ≫ F.mapHom₂ α) =
      G.mapHom₂ (F.mapCompIso f g).inv ≫ G.mapHom₂ (F.mapHom₂ α) := G.cell_comp _ _
  have e₂ : G.mapHom₂ (F.mapCompIso f g).hom ≫ G.mapHom₂ (F.mapCompIso f g).inv = 𝟙 _ :=
    (G.cell_comp _ _).symm.trans
      ((congrArg (fun t ↦ G.cell t) (F.mapCompIso f g).hom_inv_id).trans (G.cell_id _))
  refine (cell_cell_comp F G α).symm.trans ?_
  refine ((congrArg (· ≫ G.mapHom₂ (F.mapHom₂ α)) e₂).trans (Category.id_comp _)).symm.trans ?_
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) e₁.symm)).trans ?_
  refine (congrArg (_ ≫ ·)
    (Iso.hom_inv_id_assoc (G.mapCompIso (F.mapHom f) (F.mapHom g)) _).symm).trans ?_
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hc)

/-- The functors under an object compose as the maps do. -/
theorem map_pseudofunctor_comp {o' : MarkedBicat h'} {o'' : MarkedBicat h''}
    (ho : F.pseudofunctor.obj o = o') (ho' : G.pseudofunctor.obj o' = o'')
    (ho'' : (comp F G).pseudofunctor.obj o = o'') :
    BicatCoslice.map F.pseudofunctor ho ⋙ BicatCoslice.map G.pseudofunctor ho' =
      BicatCoslice.map (comp F G).pseudofunctor ho'' := by
  subst ho ho'
  refine Functor.hext (fun X ↦ rfl) ?_
  rintro X Y ⟨p⟩
  refine heq_of_eq (Quot.sound ⟨Iso.refl _, ?_⟩)
  refine (congrArg (· ≫ _) (Bicategory.whiskerLeft_id _ _)).trans ((Category.id_comp _).trans ?_)
  exact triangle_cell_comp F G X.hom p.map p.cell

variable (h) in
/-- The identity map of a marked space. -/
def idMap : MarkMap h h where
  space := 𝟙 W
  marks := id
  markOf_mapPoint _ := rfl

/-- The identity keeps cells. -/
theorem idMap_mapCell {n : ℕ} {x y x' y' : levelPoint W n} (hx : mapPoint (𝟙 W) x = x')
    (hy : mapPoint (𝟙 W) y = y') (f : h.isPinned.Cell x y) :
    HEq (h.isPinned.mapCell h.isPinned (𝟙 W) hx hy f) f := by
  subst hx hy
  exact heq_of_eq (HoPoint.arrow_injective ((h.isPinned.arrow_mapCell h.isPinned (𝟙 W) f).trans
    (HoPoint.map_id_arrow_eq _)))

/-- The comparisons of composites of the identity are identities. -/
theorem compCell_idMap (f : MarkedArr h a b) (g : MarkedArr h b c) :
    (idMap h).compCell f g = 𝟙 (compArr f g).point := by
  have e : ∀ {x y : levelPoint W 1} (hx : mapPoint (𝟙 W) x = x) (hy : mapPoint (𝟙 W) y = y)
      (u : h.isPinned.Cell x y), h.isPinned.mapCell h.isPinned (𝟙 W) hx hy u = u :=
    fun hx hy u ↦ eq_of_heq (idMap_mapCell (h := h) hx hy u)
  refine Eq.trans ?_ ((Category.id_comp _).trans (bracket_filler f g))
  exact congrArg₂ (· ≫ ·) (e _ _ _) (congrArg₂ (bracket _ _) (e _ _ _) (e _ _ _))

/-- The functor under an object of the identity is the identity. -/
theorem map_pseudofunctor_idMap {o : MarkedBicat h} (ho : (idMap h).pseudofunctor.obj o = o) :
    BicatCoslice.map (idMap h).pseudofunctor ho = 𝟭 (BicatCoslice o) := by
  refine Functor.hext (fun X ↦ rfl) ?_
  rintro X Y ⟨p⟩
  refine heq_of_eq (Quot.sound ⟨Iso.refl _, ?_⟩)
  refine (congrArg (· ≫ _) (Bicategory.whiskerLeft_id _ _)).trans ((Category.id_comp _).trans ?_)
  refine Eq.symm ((Iso.inv_comp_eq _).2 ?_)
  refine Eq.trans (eq_of_heq (idMap_mapCell (h := h) rfl rfl p.cell)) ?_
  exact ((congrArg (· ≫ _) (compCell_idMap X.hom p.map)).trans (Category.id_comp _)).symm

end FusionFieldTheory.MarkMapComposition
