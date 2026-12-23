/-
The pseudofunctor of a map of fold Segal spaces on arrows.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.PinsNaturality
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.TensorObjLabels
import Canon.FusionFieldTheory.Proofs.Boundary.LoopImages
import Canon.FusionFieldTheory.Proofs.LaxCoslice.MarkMapComposition

/-!
# Maps of fold Segal spaces on the bicategories of their arrows

A map of complete fold Segal spaces gives a pseudofunctor of the bicategories of pinned cells. On
arrows between two objects it is the map of spaces of arrows, so it is an equivalence there as
soon as that map is one on homotopy categories, and named images of cells along a composite of
maps are named images along the maps.

## Main definitions and results

* `FusionFieldTheory.Boundary.cellsMarkMap`: the map of marked spaces.
* `FusionFieldTheory.Boundary.isEquivalence_homImage_cells`: equivalences on arrows.
* `FusionFieldTheory.Boundary.imageInto_comp`: named images along composites.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Dualizable
open FusionFieldTheory.Extension (homImage homImageComp)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Boundary

universe u

section Composite

variable {W W' W'' : SimplicialObject (SimplicialObject SSet.{u})} {S S' S'' : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {σ' : W' _⦋0⦌ ⟶ discreteSpace S'}
  {σ'' : W'' _⦋0⦌ ⟶ discreteSpace S''} {h : IsMarked σ} {h' : IsMarked σ'} {h'' : IsMarked σ''}

/-- Maps of marked spaces with one map of spaces and one of marks are equal. -/
theorem markMap_ext {F G : MarkMap h h'} (e : F.space = G.space) (e' : F.marks = G.marks) :
    F = G := by
  cases F
  cases G
  subst e e'
  rfl

/-- Renaming the ends of a cell keeps its arrow. -/
theorem arrow_eqToHom_cell {a b : MarkedBicat h} {f f' g g' : a ⟶ b} (e : f' = f) (e' : g = g')
    (α : f ⟶ g) :
    HoPoint.arrow (hZ := h.isPinned.segal 1)
        (show f' ⟶ g' from eqToHom e ≫ α ≫ eqToHom e') =
      HoPoint.arrow (hZ := h.isPinned.segal 1) α := by
  subst e e'
  simp

/-- The edge of a named image is the image of the edge. -/
theorem edge_homImage (F : MarkMap h h') {a b : MarkedBicat h} {a₀ b₀ : MarkedBicat h'}
    (ha : F.pseudofunctor.obj a = a₀) (hb : F.pseudofunctor.obj b = b₀) (f : a ⟶ b) :
    ((homImage F.pseudofunctor ha hb).obj f).edge = mapPoint F.space f.edge := by
  subst ha hb
  rfl

/-- The arrow of a named image is the image of the arrow. -/
theorem arrow_homImage (F : MarkMap h h') {a b : MarkedBicat h} {a₀ b₀ : MarkedBicat h'}
    (ha : F.pseudofunctor.obj a = a₀) (hb : F.pseudofunctor.obj b = b₀) {f g : a ⟶ b}
    (α : f ⟶ g) :
    HoPoint.arrow (hZ := h'.isPinned.segal 1) ((homImage F.pseudofunctor ha hb).map α) =
      (HoPoint.arrow (hZ := h.isPinned.segal 1) α).map (F.space.app (op ⦋1⦌)) := by
  subst ha hb
  exact IsPinned.arrow_mapCell h.isPinned h'.isPinned F.space (hx := rfl) (hy := rfl) α

/-- **Named images along a composite.** -/
theorem imageInto_comp (F : MarkMap h h') (G : MarkMap h' h'') {H : MarkMap h h''}
    (e : MarkMapComposition.comp F G = H) {a b c : MarkedBicat h} {a₁ b₁ c₁ : MarkedBicat h'}
    {a₀ b₀ c₀ : MarkedBicat h''} (ha₁ : F.pseudofunctor.obj a = a₁)
    (hb₁ : F.pseudofunctor.obj b = b₁) (hc₁ : F.pseudofunctor.obj c = c₁)
    (ha : G.pseudofunctor.obj a₁ = a₀) (hb : G.pseudofunctor.obj b₁ = b₀)
    (hc : G.pseudofunctor.obj c₁ = c₀) (ha' : H.pseudofunctor.obj a = a₀)
    (hb' : H.pseudofunctor.obj b = b₀) (hc' : H.pseudofunctor.obj c = c₀) {k : a ⟶ c}
    {g : a ⟶ b} {g' : b ⟶ c} {k₁ : a₁ ⟶ c₁} {g₁ : a₁ ⟶ b₁} {g₁' : b₁ ⟶ c₁} {k₀ : a₀ ⟶ c₀}
    {g₀ : a₀ ⟶ b₀} {g₀' : b₀ ⟶ c₀}
    (hk₁ : (homImage F.pseudofunctor ha₁ hc₁).obj k = k₁)
    (hg₁ : (homImage F.pseudofunctor ha₁ hb₁).obj g = g₁)
    (hg₁' : (homImage F.pseudofunctor hb₁ hc₁).obj g' = g₁')
    (hk : (homImage G.pseudofunctor ha hc).obj k₁ = k₀)
    (hg : (homImage G.pseudofunctor ha hb).obj g₁ = g₀)
    (hg' : (homImage G.pseudofunctor hb hc).obj g₁' = g₀')
    (hk' : (homImage H.pseudofunctor ha' hc').obj k = k₀)
    (hg₂ : (homImage H.pseudofunctor ha' hb').obj g = g₀)
    (hg₂' : (homImage H.pseudofunctor hb' hc').obj g' = g₀') (α : k ⟶ g ≫ g') :
    imageInto G.pseudofunctor ha hb hc (eqToIso hk) (eqToIso hg) (eqToIso hg')
        (imageInto F.pseudofunctor ha₁ hb₁ hc₁ (eqToIso hk₁) (eqToIso hg₁) (eqToIso hg₁') α) =
      imageInto H.pseudofunctor ha' hb' hc' (eqToIso hk') (eqToIso hg₂) (eqToIso hg₂') α := by
  subst e ha₁ hb₁ hc₁ hk₁ hg₁ hg₁' ha hb hc hk hg hg'
  change 𝟙 _ ≫ G.pseudofunctor.map₂ (𝟙 _ ≫ F.pseudofunctor.map₂ α ≫
        (F.pseudofunctor.mapComp g g').hom ≫ (𝟙 _) ▷ _ ≫ _ ◁ 𝟙 _) ≫
      (G.pseudofunctor.mapComp (F.pseudofunctor.map g) (F.pseudofunctor.map g')).hom ≫
        (𝟙 _) ▷ _ ≫ _ ◁ 𝟙 _ =
    𝟙 _ ≫ (MarkMapComposition.comp F G).pseudofunctor.map₂ α ≫
      ((MarkMapComposition.comp F G).pseudofunctor.mapComp g g').hom ≫ (𝟙 _) ▷ _ ≫ _ ◁ 𝟙 _
  simp only [Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp,
    Category.comp_id, G.pseudofunctor.map₂_comp, Category.assoc]
  exact (congrArg (_ ≫ ·) (MarkMapComposition.cell_compCell_comp F G g g')).trans
    (congrArg (· ≫ (MarkMapComposition.comp F G).compCell g g')
      (MarkMapComposition.cell_cell_comp F G α))

end Composite

section Cells

variable {n : ℕ} {X X' X'' : NUpleSimplicialSpace.{u} (n + 2)} (hX : IsCompleteNFoldSegal X)
  (hX' : IsCompleteNFoldSegal X') (hX'' : IsCompleteNFoldSegal X'')

/-- The map of marked spaces of pinned cells of a map of fold Segal spaces. -/
def cellsMarkMap (φ : X ⟶ X') : MarkMap (isMarked_cells hX) (isMarked_cells hX') :=
  pinnedMarkMap (Bridge.cellsMap 1 φ) (fun a => hX.1.1.isSegalSpace_cells_row (by omega) a)
    (fun b => hX.1.1.isSegalSpace_cells_column one_pos (by omega) b)
    (fun a => hX'.1.1.isSegalSpace_cells_row (by omega) a)
    (fun b => hX'.1.1.isSegalSpace_cells_column one_pos (by omega) b)

/-- The maps of pinned cells compose as the maps do. -/
theorem comp_cellsMarkMap (φ : X ⟶ X') (ψ : X' ⟶ X'') :
    MarkMapComposition.comp (cellsMarkMap hX hX' φ) (cellsMarkMap hX' hX'' ψ) =
      cellsMarkMap hX hX'' (φ ≫ ψ) :=
  markMap_ext (Bridge.pinnedMap_comp (Bridge.cellsMap 1 φ) (Bridge.cellsMap 1 ψ))
    (funext fun x => (mapPoint_comp (Bridge.cellsMap 1 φ) (Bridge.cellsMap 1 ψ) x).symm)

variable (φ : X ⟶ X') {x y : X.Obj} {x' y' : X'.Obj} (hx : objMap φ x = x') (hy : objMap φ y = y')

include hx in
/-- Objects go to their images. -/
theorem obj_cellsMarkMap : (cellsMarkMap hX hX' φ).pseudofunctor.obj (pt hX x) = pt hX' x' :=
  congrArg MarkedBicat.mk ((mapPoint_objMark φ x).trans (congrArg (objMark X') hx))

/-- The pseudofunctor of a map on the 1-morphisms between two objects, between named images. -/
abbrev cellsHom : (pt hX x ⟶ pt hX y) ⥤ (pt hX' x' ⟶ pt hX' y') :=
  homImage (cellsMarkMap hX hX' φ).pseudofunctor (obj_cellsMarkMap hX hX' φ hx)
    (obj_cellsMarkMap hX hX' φ hy)

/-- **Arrows go to their images.** -/
theorem cellsHom_obj_arr (a : (X.homSpace x y).Obj) :
    (cellsHom hX hX' φ hx hy).obj (arr hX a) =
      arr hX' (objMap (homSpaceMapOfEq φ hx hy) a) :=
  MarkedArr.ext' ((edge_homImage _ _ _ _).trans (mapPoint_edge_arrFunctor φ hx hy hX hX' a))

/-- Classes of arrows between arrows go to their images. -/
theorem arrow_cellsHom_map {a a' : (X.homSpace x y).Obj} (α : hoCat.mk a ⟶ hoCat.mk a') :
    HoPoint.arrow (hZ := (isMarked_cells hX').isPinned.segal 1)
        ((cellsHom hX hX' φ hx hy).map ((arrFunctor hX x y).map α)) =
      HoPoint.arrow (hZ := (isMarked_cells hX').isPinned.segal 1)
        ((arrFunctor hX' x' y').map ((hoCat.map (homSpaceMapOfEq φ hx hy)).map α)) := by
  obtain ⟨t, rfl⟩ := hoCat.exists_homMk_eq
    (isCompleteSegalSpace_zeroSlice (isCompleteNFoldSegal_homSpace hX x y)).1 α
  rw [hoCat.map_map_homMk, arrow_homImage]
  refine (congrArg (HoArrow.map _) ((HoPoint.arrow_map (pairPins X x y) _).trans
    (congrArg (HoArrow.map _) (arrow_zeroFunctor_map_homMk _ t)))).trans ?_
  refine Eq.trans ?_ ((HoPoint.arrow_map (pairPins X' x' y') _).trans
    (congrArg (HoArrow.map _) (arrow_zeroFunctor_map_homMk _ _))).symm
  refine Eq.trans ?_ (congrArg (HoArrow.map _) (zeroArrow_objMap _ t)).symm
  rw [HoArrow.map_map, HoArrow.map_map]
  exact congrArg (fun F => HoArrow.map F _)
    (NatTrans.ext (funext fun b => (homSpaceMapOfEq_comp_pairPins φ hx hy b).symm))

/-- Two composites of functors with equal values on objects and arrows are isomorphic. -/
private def isoOfConjEq {C D D' E : Type*} [Category C] [Category D] [Category D'] [Category E]
    (F : C ⥤ D) (F' : D ⥤ E) (G : C ⥤ D') (G' : D' ⥤ E)
    (h : ∀ p, F'.obj (F.obj p) = G'.obj (G.obj p))
    (hm : ∀ {p q} (α : p ⟶ q),
      eqToHom (h p).symm ≫ F'.map (F.map α) ≫ eqToHom (h q) = G'.map (G.map α)) :
    F ⋙ F' ≅ G ⋙ G' :=
  NatIso.ofComponents (fun p => eqToIso (h p)) fun {p q} α => by simp [← hm α]

/-- **A map is an equivalence on arrows** as soon as its map of spaces of arrows is one. -/
theorem isEquivalence_homImage_cells
    [(hoCat.map (homSpaceMapOfEq φ hx hy)).IsEquivalence] :
    (cellsHom hX hX' φ hx hy).IsEquivalence := by
  have h : ∀ p, (cellsHom hX hX' φ hx hy).obj ((arrFunctor hX x y).obj p) =
      (arrFunctor hX' x' y').obj ((hoCat.map (homSpaceMapOfEq φ hx hy)).obj p) := fun p => by
    obtain ⟨a, rfl⟩ := hoCat.mk_bijective.2 p
    exact cellsHom_obj_arr hX hX' φ hx hy a
  let e : arrFunctor hX x y ⋙ cellsHom hX hX' φ hx hy ≅
      hoCat.map (homSpaceMapOfEq φ hx hy) ⋙ arrFunctor hX' x' y' :=
    isoOfConjEq _ _ _ _ h fun {p q} α => by
      obtain ⟨a, rfl⟩ := hoCat.mk_bijective.2 p
      obtain ⟨a', rfl⟩ := hoCat.mk_bijective.2 q
      exact HoPoint.arrow_injective ((arrow_eqToHom_cell (h _).symm (h _)
        ((cellsHom hX hX' φ hx hy).map ((arrFunctor hX x y).map α))).trans
          (arrow_cellsHom_map hX hX' φ hx hy α))
  have : (hoCat.map (homSpaceMapOfEq φ hx hy) ⋙ arrFunctor hX' x' y').IsEquivalence :=
    Functor.isEquivalence_trans _ _
  have := Functor.isEquivalence_of_iso e.symm
  exact Functor.isEquivalence_of_comp_left (arrFunctor hX x y) _

end Cells

end FusionFieldTheory.Boundary
