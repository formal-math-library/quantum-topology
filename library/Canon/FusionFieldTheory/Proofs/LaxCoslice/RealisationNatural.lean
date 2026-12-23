import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.MapFunctor
import Canon.FusionFieldTheory.Proofs.LaxCoslice.CosliceRealisation

/-!
# Naturality of the realisation of the category under a mark

A map of marked spaces gives a map of the décalages at corresponding marks. Compatible maps out
of their diagonals give a commuting square of realisations, with the functor under the marks of
the pseudofunctor, strictly.

## Main definitions and results

* `FusionFieldTheory.MarkedDecalage.spaceMap`: the map of décalages.
* `FusionFieldTheory.MarkedDecalage.realise_natural`: naturality of the realisation.
-/

universe u

open CategoryTheory Simplicial Opposite

open HigherCat HigherCat.Bridge CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace FusionFieldTheory

/-- A map of bisimplicial spaces, on diagonals. -/
def diagonalSpaceMap {Y Y' : SimplicialObject (SimplicialObject SSet.{u})} (g : Y ⟶ Y') :
    diagonalSpace Y ⟶ diagonalSpace Y' :=
  Functor.whiskerLeft (Functor.diag SimplexCategoryᵒᵖ) (Functor.uncurry.map g)

namespace MarkedDecalage

variable {W W' : SimplicialObject (SimplicialObject SSet.{u})} {S S' : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {σ' : W' _⦋0⦌ ⟶ discreteSpace S'} {h : IsMarked σ}
  {h' : IsMarked σ'} (F : MarkMap h h') {s : S} {s' : S'}

/-- Two opposite identifications of the ends cancel. -/
theorem eqToHom_conj {C : Type*} [Category C] {X Y X' Y' : C} (p : X = X') (q : Y' = Y)
    (p' : X' = X) (q' : Y = Y') (x : X ⟶ Y) :
    eqToHom p ≫ (eqToHom p' ≫ x ≫ eqToHom q') ≫ eqToHom q = x := by
  subst p q
  simp

/-- The map of constant discrete spaces of a map of marks. -/
abbrev marksMap (m : S → S') : discreteSpace S ⟶ discreteSpace S' :=
  (Functor.const SimplexCategoryᵒᵖ).map (discrete.map (↾m))

/-- A map of marked spaces commutes with the marks. -/
theorem space_app_zero_comp : F.space.app (op ⦋0⦌) ≫ σ' = σ ≫ marksMap F.marks := by
  refine NatTrans.ext (funext fun q => discrete_hom_ext fun x => ?_)
  have nat : ∀ {T : SimplicialObject SSet.{u}} {R : Type u} (k : T ⟶ discreteSpace R)
      (y : (T.obj q) _⦋0⦌), (k.app q).app (op ⦋0⦌) y = (k.app (op ⦋0⦌)).app (op ⦋0⦌)
        ((T.map (SimplexCategory.const ⦋0⦌ q.unop 0).op).app (op ⦋0⦌) y) := fun k y =>
    (congrArg (fun t => t.app (op ⦋0⦌) y)
      (k.naturality (SimplexCategory.const ⦋0⦌ q.unop 0).op)).symm
  refine (nat (F.space.app (op ⦋0⦌) ≫ σ') x).trans ?_
  refine Eq.trans ?_ (nat (σ ≫ marksMap F.marks) x).symm
  exact F.markOf_mapPoint _

variable (hs : F.marks s = s')

/-- The map of first marks. -/
theorem firstMark_naturality :
    firstMark σ ≫ (Functor.const SimplexCategoryᵒᵖ).map (marksMap F.marks) =
      Functor.whiskerLeft coneFunctor.op F.space ≫ firstMark σ' := by
  refine NatTrans.ext (funext fun a => ?_)
  change (W.map _ ≫ σ) ≫ marksMap F.marks = F.space.app _ ≫ W'.map _ ≫ σ'
  rw [Category.assoc, ← space_app_zero_comp, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ σ') (F.space.naturality _)

include hs in
/-- The mark goes to the mark. -/
theorem markPoint_naturality :
    markPoint s ≫ marksMap F.marks = 𝟙 terminalSpace.{u} ≫ markPoint s' := by
  subst hs
  refine NatTrans.ext (funext fun q => ?_)
  exact (SSet.const_comp _ _).trans (Category.id_comp _).symm

include hs in
/-- The mark goes to the mark, at all levels. -/
theorem constMarkPoint_naturality :
    (Functor.const SimplexCategoryᵒᵖ).map (markPoint s) ≫
        (Functor.const SimplexCategoryᵒᵖ).map (marksMap F.marks) =
      𝟙 _ ≫ (Functor.const SimplexCategoryᵒᵖ).map (markPoint s') :=
  ((Functor.const SimplexCategoryᵒᵖ).map_comp _ _).symm.trans
    ((congrArg (Functor.const SimplexCategoryᵒᵖ).map
      ((markPoint_naturality F hs).trans (Category.id_comp _))).trans (Category.id_comp _).symm)

/-- The map of pointed levels. -/
def pointedMap : pointed σ s ⟶ pointed σ' s' :=
  hoPullbackRows.map (Functor.whiskerLeft coneFunctor.op F.space) (𝟙 _)
    ((Functor.const SimplexCategoryᵒᵖ).map (marksMap F.marks)) (firstMark_naturality F)
    (constMarkPoint_naturality F hs)

/-- The map of pointed levels is over the map of spaces. -/
theorem pointedMap_fst :
    pointedMap F hs ≫ hoPullbackRows.fst _ _ =
      hoPullbackRows.fst _ _ ≫ Functor.whiskerLeft coneFunctor.op F.space :=
  NatTrans.ext (funext fun a => hoPullbackFunctor.map_fst _ _ _
    (congrArg (fun t => t.app a) (firstMark_naturality F))
    (congrArg (fun t => t.app a) (constMarkPoint_naturality F hs)))

/-- The map of spaces commutes with the face opposite to the first vertex. -/
theorem outerFace_naturality :
    outerFace W ≫ F.space = Functor.whiskerLeft coneFunctor.op F.space ≫ outerFace W' :=
  NatTrans.ext (funext fun a =>
    F.space.naturality (SimplexCategory.δ (0 : Fin (a.unop.len + 2))).op)

/-- The map of degenerate cells. -/
def lowerRowsMap : lowerRows W ⟶ lowerRows W' :=
  Functor.whiskerRight F.space ((evaluation _ _).obj (op ⦋0⦌) ⋙ Functor.const SimplexCategoryᵒᵖ)

/-- The map of pointed levels commutes with the face opposite to the first vertex. -/
theorem pointedFace_naturality :
    (hoPullbackRows.fst (firstMark σ) ((Functor.const SimplexCategoryᵒᵖ).map (markPoint s)) ≫
        outerFace W) ≫ F.space =
      pointedMap F hs ≫ hoPullbackRows.fst _ _ ≫ outerFace W' := by
  rw [Category.assoc, outerFace_naturality, ← Category.assoc, ← pointedMap_fst F hs,
    Category.assoc]

/-- The degeneracies commute with maps. -/
theorem lowerMap_naturality : lowerMap W ≫ F.space = lowerRowsMap F ≫ lowerMap W' :=
  NatTrans.ext (funext fun a => (constMap_naturality (F.space.app a)).symm)

/-- The map of décalages. -/
def spaceMap : space σ s ⟶ space σ' s' :=
  hoPullbackRows.map (pointedMap F hs) (lowerRowsMap F) F.space (pointedFace_naturality F hs)
    (lowerMap_naturality F)

/-- The map of décalages is over the map of spaces. -/
theorem spaceMap_forget :
    spaceMap F hs ≫ forget σ' s' = forget σ s ≫ Functor.whiskerLeft coneFunctor.op F.space := by
  have e : spaceMap F hs ≫ hoPullbackRows.fst _ _ = hoPullbackRows.fst _ _ ≫ pointedMap F hs :=
    NatTrans.ext (funext fun a => hoPullbackFunctor.map_fst _ _ _
      (congrArg (fun t => t.app a) (pointedFace_naturality F hs))
      (congrArg (fun t => t.app a) (lowerMap_naturality F)))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pointedMap_fst F hs)).trans
    (Category.assoc _ _ _).symm)

include hs in
/-- The marks of images. -/
theorem markAt_map {N : ℕ} {ω : levelPoint W N} {i : Fin (N + 1)} (hi : markAt σ ω i = s) :
    markAt σ' (mapPoint F.space ω) i = s' :=
  (F.markAt_mapPoint (a := ⟨s⟩) hi).trans hs

/-- The map of décalages carries points to points. -/
theorem mapPoint_spaceMap_point {a : ℕ} (ω : levelPoint W (a + 1))
    (hω : markOf σ (levelMap (SimplexCategory.const ⦋0⦌ ⦋a + 1⦌ 0) ω) = s)
    {ω' : levelPoint W' (a + 1)} (e : mapPoint F.space ω = ω')
    (hω' : markOf σ' (levelMap (SimplexCategory.const ⦋0⦌ ⦋a + 1⦌ 0) ω') = s') :
    mapPoint (spaceMap F hs) (point (a := a) ω hω) = point (σ := σ') ω' hω' := by
  refine pairPoint_map _ _ _ (congrArg (fun t => t.app (op ⦋a⦌)) (pointedFace_naturality F hs))
    (congrArg (fun t => t.app (op ⦋a⦌)) (lowerMap_naturality F)) _ ?_ ?_ _
  · exact pairPoint_map _ _ _ (congrArg (fun t => t.app (op ⦋a⦌)) (firstMark_naturality F))
      (congrArg (fun t => t.app (op ⦋a⦌)) (constMarkPoint_naturality F hs)) _ e
      (subsingleton_terminalSpace_point _ _) _
  · subst e
    exact (levelMap_mapPoint F.space _ ω).symm

variable {L L' : SimplicialObject SSet.{u}} (hL : IsSegalSpace L) (hL' : IsSegalSpace L')
  {φ : diagonalSpace (space σ s) ⟶ L} {φ' : diagonalSpace (space σ' s') ⟶ L'} (g : L ⟶ L')

variable (hφ : diagonalSpaceMap (spaceMap F hs) ≫ φ' = φ ≫ g)

include hφ in
/-- The map of a vertical arrow. -/
theorem verticalMap_naturality :
    (spaceMap F hs).app (op ⦋0⦌) ≫ verticalMap (space σ' s') ≫ φ' =
      (verticalMap (space σ s) ≫ φ) ≫ g := by
  rw [Category.assoc, ← hφ, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ φ') (NatTrans.ext (funext fun a => ?_))
  exact (congrArg (fun t => t.app a)
    ((spaceMap F hs).naturality (collapse a.unop).op)).symm

include hφ in
/-- The image of the object of an edge. -/
theorem map_edgeObject {e : levelPoint W 1} (he : markAt σ e 0 = s) {e' : levelPoint W' 1}
    (hee : mapPoint F.space e = e') (he' : markAt σ' e' 0 = s') :
    (HoPoint.map (hZ' := hL') g).obj (edgeObject h hL (φ := φ) he) =
      edgeObject h' hL' (φ := φ') he' :=
  congrArg HoPoint.mk ((congrArg (fun t : (space σ s) _⦋0⦌ ⟶ L' =>
    (t.app (op ⦋0⦌)).app (op ⦋0⦌) (edgePoint h e he).point)
      (verticalMap_naturality F hs g hφ).symm).trans
    (congrArg (((verticalMap (space σ' s') ≫ φ').app (op ⦋0⦌)).app (op ⦋0⦌))
      (mapPoint_spaceMap_point F hs e he hee he')))

include hφ in
/-- The image of the arrow of a cell. -/
theorem map_cellArrow {x y : levelPoint W 1} (hx : markAt σ x 0 = s) (hy : markAt σ y 0 = s)
    {x' y' : levelPoint W' 1} (ex : mapPoint F.space x = x') (ey : mapPoint F.space y = y')
    (hx' : markAt σ' x' 0 = s') (hy' : markAt σ' y' 0 = s') (c : h.isPinned.Cell x y) :
    (HoPoint.map (hZ' := hL') g).map (cellArrow h hL φ hx hy c) =
      eqToHom (map_edgeObject F hs hL hL' g hφ hx ex hx') ≫
        cellArrow h' hL' φ' hx' hy' (h.isPinned.mapCell h'.isPinned F.space ex ey c) ≫
          eqToHom (map_edgeObject F hs hL hL' g hφ hy ey hy').symm := by
  refine HoPoint.arrow_injective ?_
  rw [HoPoint.arrow_eqToHom_comp_comp_eqToHom]
  let Sm := HoPoint.map (hZ := isSegalSpace_space h s (op ⦋0⦌))
    (hZ' := isSegalSpace_space h' s' (op ⦋0⦌)) ((spaceMap F hs).app (op ⦋0⦌))
  have px : Sm.obj (edgePoint h x hx) = edgePoint h' x' hx' :=
    congrArg HoPoint.mk (mapPoint_spaceMap_point F hs x hx ex hx')
  have py : Sm.obj (edgePoint h y hy) = edgePoint h' y' hy' :=
    congrArg HoPoint.mk (mapPoint_spaceMap_point F hs y hy ey hy')
  have hc : eqToHom px.symm ≫ Sm.map (cellLift h hx hy c) ≫ eqToHom py =
      cellLift h' hx' hy' (h.isPinned.mapCell h'.isPinned F.space ex ey c) := by
    refine eq_cellLift h' hx' hy' _ _ ?_
    refine (HoPoint.arrow_map (hZ' := h'.isPinned.segal 1) _ _).trans ?_
    rw [HoPoint.arrow_eqToHom_comp_comp_eqToHom, IsPinned.arrow_mapCell]
    refine (congrArg (HoArrow.map _) (HoPoint.arrow_map _ _)).trans ?_
    refine (HoArrow.map_map _ _ _).trans ?_
    refine (congrArg (fun t => (HoPoint.arrow (cellLift h hx hy c)).map t)
      (congrArg (fun t => t.app (op ⦋0⦌)) (spaceMap_forget F hs))).trans ?_
    refine (HoArrow.map_map _ _ _).symm.trans (congrArg (HoArrow.map (F.space.app (op ⦋1⦌))) ?_)
    refine (HoPoint.arrow_map (hZ' := h.isPinned.segal 1) _ _).symm.trans
      ((congrArg HoPoint.arrow (forgetFunctor_map_cellLift h hx hy c)).trans ?_)
    exact HoPoint.arrow_eqToHom_comp_comp_eqToHom _ _ _
  rw [cellArrow, cellArrow, ← hc, HoPoint.arrow_map]
  refine Eq.trans ?_ (HoPoint.arrow_map _ _).symm
  rw [HoPoint.arrow_eqToHom_comp_comp_eqToHom]
  refine (congrArg (HoArrow.map g) (HoPoint.arrow_map _ _)).trans ?_
  refine (HoArrow.map_map _ _ _).trans ?_
  refine (congrArg (fun t => (HoPoint.arrow (cellLift h hx hy c)).map t)
    (verticalMap_naturality F hs g hφ).symm).trans ?_
  exact (HoArrow.map_map _ _ _).symm.trans
    (congrArg (HoArrow.map _) (HoPoint.arrow_map _ _).symm)

include hφ in
/-- The image of a horizontal arrow. -/
theorem map_horizontalArrow (p : HoPoint (isSegalSpace_space h s (op ⦋1⦌)))
    (q : HoPoint (isSegalSpace_space h' s' (op ⦋1⦌)))
    (e : mapPoint (spaceMap F hs) p.point = q.point) :
    (HoPoint.arrow (horizontalArrow (hY₀ := isSegalSpace_space h s (op ⦋0⦌)) φ hL p)).map g =
      HoPoint.arrow (horizontalArrow (hY₀ := isSegalSpace_space h' s' (op ⦋0⦌)) φ' hL' q) := by
  obtain ⟨q⟩ := q
  subst e
  have nat : (horizontalMap (space σ s) ≫ φ).app (op ⦋1⦌) ≫ g.app (op ⦋1⦌) =
      ((spaceMap F hs).app (op ⦋1⦌)).app (op ⦋0⦌) ≫
        (horizontalMap (space σ' s') ≫ φ').app (op ⦋1⦌) := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (congrArg (fun t => t.app (op ⦋1⦌)) hφ).symm).trans ?_)
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    exact congrArg (· ≫ φ'.app (op ⦋1⦌))
      (((spaceMap F hs).app (op ⦋1⦌)).naturality (collapse ⦋1⦌).op)
  refine ((congrArg (HoArrow.map g) (HoArrow.mk_point_eq_ofEdge _ _ _)).trans
    (HoArrow.map_ofEdge g _)).trans (Eq.trans ?_ (HoArrow.mk_point_eq_ofEdge _ _ _).symm)
  exact congrArg (fun t => HoArrow.ofEdge (X := L') (t.app (op ⦋0⦌) p.point)) nat

include hφ in
/-- The image of the arrow of a triangle. -/
theorem map_triangleArrow {N : ℕ} {ω : levelPoint W N} {i j k : Fin (N + 1)} (hij : i ≤ j)
    (hjk : j ≤ k) (hi : markAt σ ω i = s) :
    (HoPoint.map (hZ' := hL') g).map (triangleArrow h hL φ hij hjk hi) =
      eqToHom (map_edgeObject F hs hL hL' g hφ (markAt_edgeOf hij hi)
          (IsPinned.mapPoint_edgeOf F.space ω i j) (markAt_edgeOf hij (markAt_map F hs hi))) ≫
        triangleArrow h' hL' φ' hij hjk (markAt_map F hs hi) ≫
          eqToHom (map_edgeObject F hs hL hL' g hφ (markAt_edgeOf (hij.trans hjk) hi)
            (IsPinned.mapPoint_edgeOf F.space ω i k)
            (markAt_edgeOf (hij.trans hjk) (markAt_map F hs hi))).symm := by
  refine HoPoint.arrow_injective ?_
  rw [HoPoint.arrow_eqToHom_comp_comp_eqToHom, HoPoint.arrow_map, triangleArrow, triangleArrow,
    horizontalArrowOf, horizontalArrowOf, HoPoint.arrow_eqToHom_comp_comp_eqToHom,
    HoPoint.arrow_eqToHom_comp_comp_eqToHom]
  exact map_horizontalArrow F hs hL hL' g hφ _ _
    (mapPoint_spaceMap_point F hs _ _ (IsPinned.mapPoint_triangleOf F.space ω i j k) _)

variable (hpath : ∀ {x y : levelPoint W 1} (c : h.isPinned.Cell x y) [IsIso c], HoPoint.IsPath c)
  (hpath' : ∀ {x y : levelPoint W' 1} (c : h'.isPinned.Cell x y) [IsIso c], HoPoint.IsPath c)
  {a b o : MarkedBicat h}

include hφ hpath' in
/-- The image of composing with an edge, followed by a cell. -/
theorem map_composeArrow_cellArrow (ho : o.mark = s) (f : MarkedArr h o a) (e : MarkedArr h a b)
    {f' : MarkedArr h o b} (c : (compArr f e).point ⟶ f'.point) :
    (HoPoint.map (hZ' := hL') g).map
        (composeArrow h hL φ ho f e ≫ cellArrow h hL φ _ (markAt_start h ho f') c) =
      eqToHom (map_edgeObject F hs hL hL' g hφ (markAt_start h ho f) rfl
          (markAt_start h' ((congrArg F.marks ho).trans hs) (F.arr f))) ≫
        (composeArrow h' hL' φ' ((congrArg F.marks ho).trans hs) (F.arr f) (F.arr e) ≫
          cellArrow h' hL' φ' _ (markAt_start h' ((congrArg F.marks ho).trans hs) (F.arr f'))
            ((asIso (F.compCell f e)).inv ≫ F.cell c)) ≫
          eqToHom (map_edgeObject F hs hL hL' g hφ (markAt_start h ho f') rfl
            (markAt_start h' ((congrArg F.marks ho).trans hs) (F.arr f'))).symm := by
  have ho' : (F.obj o).mark = s' := (congrArg F.marks ho).trans hs
  have h01 : (0 : Fin 3) ≤ 1 := by decide
  have h12 : (1 : Fin 3) ≤ 2 := by decide
  let ω := filler f e
  have hω : markAt σ ω 0 = s := markAt_filler h ho f e
  have hω' : markAt σ' (mapPoint F.space ω) 0 = s' := markAt_map F hs hω
  have hA : IsIso (F.toArr (fillerFirst f e).hom) := F.isIso_toArr _
  have hB : IsIso (F.toArr (fillerSecond f e).hom) := F.isIso_toArr _
  have hP : IsIso (bracket (ω := mapPoint F.space ω) h01 h12 (F.toArr (fillerFirst f e).hom)
      (F.toArr (fillerSecond f e).hom)) := isIso_bracket _ _
  have key := cellArrow_comp_composeArrow h' hL' φ' hpath' ho' h01 h12 hω'
    (F.toArr (fillerFirst f e).hom) (F.toArr (fillerSecond f e).hom)
  have hfirst : h.isPinned.mapCell h'.isPinned F.space rfl
      (IsPinned.mapPoint_edgeOf F.space ω 0 1) (fillerFirst f e).inv ≫
        F.toArr (fillerFirst f e).hom = 𝟙 (F.arr f).point :=
    (h.isPinned.mapCell_comp h'.isPinned F.space _ _).symm.trans
      ((congrArg _ (fillerFirst f e).inv_hom_id).trans (h.isPinned.mapCell_id h'.isPinned F.space))
  have hcell : (asIso (F.compCell f e)).inv ≫ F.cell c = inv (bracket
      (ω := mapPoint F.space ω) h01 h12
      (F.toArr (fillerFirst f e).hom) (F.toArr (fillerSecond f e).hom)) ≫ F.toArr c := by
    refine (Iso.inv_comp_eq _).2 ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (F.sideCell ω 0 2 ≫ ·) (IsIso.hom_inv_id_assoc _ _).symm)
    exact (congrArg _ (Category.id_comp (obj := HoPoint (h.isPinned.segal 1)) _).symm).trans
      (h.isPinned.mapCell_comp h'.isPinned F.space _ _)
  refine (congrArg _ (Category.assoc _ _ _)).trans ?_
  change (HoPoint.map (hZ' := hL') g).map (cellArrow h hL φ (markAt_start h ho f)
      (markAt_edgeOf h01 hω) (fillerFirst f e).inv ≫ triangleArrow h hL φ h01 h12 hω ≫
        cellArrow h hL φ (markAt_edgeOf (h01.trans h12) hω) (markAt_start h ho f') c) = _
  rw [Functor.map_comp, Functor.map_comp,
    map_triangleArrow F hs hL hL' g hφ h01 h12 hω,
    map_cellArrow F hs hL hL' g hφ (markAt_start h ho f) (markAt_edgeOf h01 hω) rfl
      (IsPinned.mapPoint_edgeOf F.space ω 0 1) (markAt_start h' ho' (F.arr f))
      (markAt_edgeOf h01 hω')]
  refine (congrArg (_ ≫ _ ≫ ·) (map_cellArrow F hs hL hL' g hφ
    (markAt_edgeOf (h01.trans h12) hω) (markAt_start h ho f')
    (IsPinned.mapPoint_edgeOf F.space ω 0 2) rfl (markAt_edgeOf (h01.trans h12) hω')
    (markAt_start h' ho' (F.arr f')) c)).trans ?_
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  refine congrArg (eqToHom _ ≫ ·) ?_
  simp only [← Category.assoc]
  refine congrArg (· ≫ eqToHom _) ?_
  let eA := cellArrow h' hL' φ' (markAt_start h' ho' (F.arr f)) (markAt_edgeOf h01 hω')
    (h.isPinned.mapCell h'.isPinned F.space rfl (IsPinned.mapPoint_edgeOf F.space ω 0 1)
      (fillerFirst f e).inv)
  let B : h'.isPinned.Cell (edgeOf W' (mapPoint F.space ω) 0 2)
      (compArr (F.arr f) (F.arr e)).edge :=
    bracket h01 h12 (F.toArr (fillerFirst f e).hom) (F.toArr (fillerSecond f e).hom)
  have hH : composeArrow h' hL' φ' ho' (F.arr f) (F.arr e) =
      eA ≫ triangleArrow h' hL' φ' h01 h12 hω' ≫
        cellArrow h' hL' φ' (markAt_edgeOf (h01.trans h12) hω')
          (markAt_start h' ho' (compArr (F.arr f) (F.arr e))) B :=
    (Category.id_comp _).symm.trans ((congrArg (· ≫ _)
      (((cellArrow_comp h' hL' φ' _ _ _ _ _).trans
        ((congrArg (cellArrow h' hL' φ' _ _) hfirst).trans (cellArrow_id h' hL' φ' _))).symm)).trans
      ((Category.assoc _ _ _).trans (congrArg (eA ≫ ·) key)))
  refine Eq.trans ?_ (congrArg₂ (· ≫ ·) hH.symm
    (congrArg (cellArrow h' hL' φ' _ _) hcell.symm))
  refine Eq.trans ?_ (congrArg (· ≫ _) (Category.assoc eA _ _))
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg ((eA ≫ triangleArrow h' hL' φ' h01 h12 hω') ≫ ·) ?_
  refine Eq.trans ?_ (cellArrow_comp h' hL' φ' _ _ _ _ _).symm
  exact congrArg (cellArrow h' hL' φ' _ _) (IsIso.hom_inv_id_assoc B _).symm

include hφ in
/-- **The realisation is natural, strictly.** -/
theorem realise_natural (ho : o.mark = s) {o' : MarkedBicat h'}
    (hoo : F.pseudofunctor.obj o = o') (ho' : o'.mark = s') :
    BicatCoslice.map F.pseudofunctor hoo ⋙ realise h' hL' φ' hpath' ho' =
      realise h hL φ hpath ho ⋙ HoPoint.map g := by
  subst hoo
  refine CategoryTheory.Functor.ext
    (fun X => (map_edgeObject F hs hL hL' g hφ (markAt_start h ho X.hom) rfl
      (markAt_start h' ho' (F.arr X.hom))).symm) ?_
  rintro X Y p
  obtain ⟨e, c, rfl⟩ := BicatCoslice.exists_homMk p
  refine Eq.symm ((congrArg (eqToHom _ ≫ · ≫ eqToHom _)
    (map_composeArrow_cellArrow F hs hL hL' g hφ hpath' ho X.hom e c)).trans ?_)
  exact (eqToHom_conj _ _ _ _ _).trans rfl

end MarkedDecalage

end FusionFieldTheory
