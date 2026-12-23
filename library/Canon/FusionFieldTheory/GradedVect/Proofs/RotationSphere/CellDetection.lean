/-
Detection of the loop of one turn by cells of the homotopy bicategory.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.EdgePaths
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.HomBridge
import Canon.FusionFieldTheory.Proofs.Adjoints.PinnedInclusion
import Canon.FusionFieldTheory.Proofs.RotationSphere.DetectsTurnClasses

/-!
# Cells which detect the loop of one turn

Two composable 2-cells of the homotopy bicategory of a marked space detect the turn when the
classes of arrows of pinned edges do. Between two objects of a complete fold Segal space this is
detection in the space of arrows between them. So the property is invariant under maps that are
levelwise weak equivalences, also where they identify marks, and pulls back along inclusions of
components.

## Main definitions

* `FusionFieldTheory.RotationSphere.CellsDetectTurn`: the property.

## Main results

* `FusionFieldTheory.RotationSphere.CellsDetectTurn.conj`: invariance under invertible cells.
* `FusionFieldTheory.RotationSphere.detectsTurnAt_pairPins_iff`: detection among arrows.
* `FusionFieldTheory.RotationSphere.cellsDetectTurn_map_iff`: invariance under equivalences.
* `FusionFieldTheory.RotationSphere.CellsDetectTurn.of_componentInclusion`: pulling back.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge HigherCat.NUpleSimplicialSpace CobordismLow.DualLink
  CobordismLow.DimensionTwo.DualPart CobordismGeneral.Algebras FusionFieldTheory.Dualizable

noncomputable section

namespace FusionFieldTheory.RotationSphere

section Marked

variable {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {a b : MarkedBicat h}
  {f f' f'' g g' g'' : MarkedArr h a b}

/-- Two composable cells detect the turn. -/
abbrev CellsDetectTurn (φ : f ⟶ f') (ψ : f' ⟶ f'') : Prop :=
  DetectsTurnAt (p := f.point) (q := f'.point) (r := f''.point) φ ψ

/-- An invertible cell, between points of the category of edges. -/
def pointIso (α : f ≅ g) : f.point ≅ g.point where
  hom := α.hom
  inv := α.inv
  hom_inv_id := α.hom_inv_id
  inv_hom_id := α.inv_hom_id

/-- **Detection is invariant under invertible cells** when the space of edges is complete. -/
theorem CellsDetectTurn.conj (hW : IsCompleteSegalSpace (W _⦋1⦌)) {φ : f ⟶ f'} {ψ : f' ⟶ f''}
    (hd : CellsDetectTurn φ ψ) (α : f ≅ g) (β : f' ≅ g') (γ : f'' ≅ g'') :
    CellsDetectTurn (α.inv ≫ φ ≫ β.hom) (β.inv ≫ ψ ≫ γ.hom) :=
  DetectsTurnAt.conj hW hd (pointIso α) (pointIso β) (pointIso γ)

end Marked

/-- Detection at the images under equal functors. -/
theorem detectsTurnAt_map_congr {Z Z' : SimplicialObject SSet.{0}} {hZ : IsSegalSpace Z}
    {hZ' : IsSegalSpace Z'} {F G : HoPoint hZ ⥤ HoPoint hZ'} (e : F = G) {p q r : HoPoint hZ}
    (u : p ⟶ q) (v : q ⟶ r) :
    DetectsTurnAt (F.map u) (F.map v) ↔ DetectsTurnAt (G.map u) (G.map v) := by
  subst e
  rfl

/-- Detection along a commutative square with a weak equivalence and a map that keeps it. -/
theorem detectsTurnAt_map_map_iff {H Y H' Y' : SimplicialObject SSet.{0}} {hH : IsSegalSpace H}
    {hY : IsSegalSpace Y} {hH' : IsSegalSpace H'} {hY' : IsSegalSpace Y'} {α : H ⟶ Y}
    {β : Y ⟶ Y'} {γ : H ⟶ H'} {δ : H' ⟶ Y'} (w : α ≫ β = γ ≫ δ)
    (hγ : ∀ m : ℕ, IsWeakEquivalence (γ.app (op ⦋m⦌))) {p q r : HoPoint hH}
    (hδ : ∀ (u : (HoPoint.map (hZ' := hH') γ).obj p ⟶ (HoPoint.map γ).obj q)
      (v : (HoPoint.map (hZ' := hH') γ).obj q ⟶ (HoPoint.map γ).obj r),
      DetectsTurnAt ((HoPoint.map (hZ' := hY') δ).map u) ((HoPoint.map (hZ' := hY') δ).map v) ↔
        DetectsTurnAt u v)
    (u : p ⟶ q) (v : q ⟶ r) :
    DetectsTurnAt ((HoPoint.map (hZ' := hY') β).map ((HoPoint.map (hZ' := hY) α).map u))
        ((HoPoint.map (hZ' := hY') β).map ((HoPoint.map (hZ' := hY) α).map v)) ↔
      DetectsTurnAt u v := by
  have e : HoPoint.map (hZ := hH) (hZ' := hY) α ⋙ HoPoint.map (hZ' := hY') β =
      HoPoint.map (hZ' := hH') γ ⋙ HoPoint.map (hZ' := hY') δ := by
    rw [← HoPoint.map_comp, ← HoPoint.map_comp, w]
  exact (detectsTurnAt_map_congr e u v).trans ((hδ _ _).trans (detectsTurnAt_map_iff γ hγ u v))

section Pins

variable {n : ℕ} {X X' : NUpleSimplicialSpace.{0} (n + 2)} (hX : IsCompleteNFoldSegal X)
  (hX' : IsCompleteNFoldSegal X')

/-- The marks of the vertices of a pinned edge at any level are those of the edge. -/
theorem marksLeg_map {m : SimplexCategoryᵒᵖ} (θ : m ⟶ op ⦋0⦌)
    (e : (((pinned (X.cells 1)).obj (op ⦋1⦌)).obj m) _⦋0⦌) :
    (((marksLeg (X.cells 1)).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
        ((((pinned (X.cells 1)).obj (op ⦋1⦌)).map θ).app (op ⦋0⦌) e) =
      (((marksLeg (X.cells 1)).app (op ⦋1⦌)).app m).app (op ⦋0⦌) e :=
  congrArg (fun k => k.app (op ⦋0⦌) e) (((marksLeg (X.cells 1)).app (op ⦋1⦌)).naturality θ)

/-- **Arrows between two objects detect the turn** exactly when their pinned edges do. -/
theorem detectsTurnAt_pairPins_iff {x y : X.Obj}
    {p q r : HoPoint (isCompleteSegalSpace_zeroSlice (isCompleteNFoldSegal_homSpace hX x y)).1}
    (u : p ⟶ q) (v : q ⟶ r) :
    DetectsTurnAt
        ((HoPoint.map (hZ' := (isMarked_cells hX).isPinned.segal 1) (pairPins X x y)).map u)
        ((HoPoint.map (hZ' := (isMarked_cells hX).isPinned.segal 1) (pairPins X x y)).map v) ↔
      DetectsTurnAt u v :=
  ⟨fun h => h.of_componentInclusion (isComponentInclusion_pairPins X x y _)
    (isComponentInclusion_pairPins X x y _), fun h => h.map_componentInclusion
    (isComponentInclusion_pairPins X x y _) (isComponentInclusion_pairPins X x y _)
    (isComponentInclusion_pairPins X x y _) fun m e he => by
      obtain ⟨t, ht⟩ := he 0
      refine mem_range_pairPins X e
        ((marksLeg_map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op e).symm.trans ?_)
      exact (congrArg ((((marksLeg (X.cells 1)).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌))
        ht).symm.trans (marksLeg_pairPins X x y (op ⦋0⦌) t)⟩

/-- Every mark is that of an object. -/
theorem exists_pt_eq (a : MarkedBicat (isMarked_cells hX)) : ∃ x, pt hX x = a := by
  refine ⟨markObj X a.mark, congrArg MarkedBicat.mk ?_⟩
  have e : toZero ((cellIndexFunctor 1 (n + 2)).obj (⦋0⦌, ⦋0⦌)) ≫ markIndexHom n = 𝟙 _ :=
    markIndex_hom_ext _ _
  have h := congrArg (fun t => (X.map t.op).app (op ⦋0⦌) a.mark) e
  dsimp only at h
  rw [op_comp, X.map_comp, op_id] at h
  exact h.trans (congrArg (fun t => t.app (op ⦋0⦌) a.mark) (X.map_id _))

/-- The object of a mark is carried along a map. -/
theorem mapPoint_objMark (F : X ⟶ X') (x : X.Obj) :
    mapPoint (cellsMap 1 F) (objMark X x) = objMark X' (objMap F x) :=
  congrArg (fun k => k.app (op ⦋0⦌) x)
    (F.naturality (toZero ((cellIndexFunctor 1 (n + 2)).obj (⦋0⦌, ⦋0⦌))).op)

/-- The levels of the cells are natural in maps of spaces. -/
theorem placeInv_naturality (F : X ⟶ X') (a b : SimplexCategoryᵒᵖ) :
    (placeInv X a).app b ≫ ((cellsMap 1 F).app a).app b =
      ((curryMap F).app a).app ((onePlace n).op.obj b) ≫ (placeInv X' a).app b :=
  F.naturality (cellPlaceIso (n := n) a.unop b.unop).inv.op

/-- The ends of edges are natural in maps of spaces. -/
theorem endsInv_naturality (F : X ⟶ X') (b : SimplexCategoryᵒᵖ) :
    (endsInv X).app b ≫
        (vertexPower.obj (op ⦋1⦌)).map (((cellsMap 1 F).app (op ⦋0⦌)).app b) =
      ((curryMap F).app (op ⦋0⦌) ⊗ₘ (curryMap F).app (op ⦋0⦌)).app ((onePlace n).op.obj b) ≫
        (endsInv X').app b := by
  refine vertexPower.hom_ext fun v : Fin 2 => ?_
  fin_cases v
  · exact congrArg (fst _ _ ≫ ·) (placeInv_naturality F (op ⦋0⦌) b)
  · exact congrArg (snd _ _ ≫ ·) (placeInv_naturality F (op ⦋0⦌) b)

/-- The marks of two objects are natural in maps of spaces. -/
theorem pairMark_naturality (F : X ⟶ X') (x y : X.Obj) (b : SimplexCategoryᵒᵖ) :
    (pairMark X x y).app b ≫ ((vertexRowsMap
        (pointsSpaceMap ((cellsMap 1 F).app (op ⦋0⦌)))).app (op ⦋1⦌)).app b =
      (pairMark X' (objMap F x) (objMap F y)).app b := by
  refine (SSet.const_comp _ _).trans (congrArg SSet.const (funext fun v : Fin 2 => ?_))
  fin_cases v
  · exact mapPoint_objMark F x
  · exact mapPoint_objMark F y

/-- Arrows between two objects as pinned edges, naturally in maps of spaces. -/
theorem pairPins_naturality (F : X ⟶ X') (x y : X.Obj) :
    pairPins X x y ≫ (pinnedMap (cellsMap 1 F)).app (op ⦋1⦌) =
      levelsMap (homSpaceMap F x y) ≫ pairPins X' (objMap F x) (objMap F y) := by
  refine NatTrans.ext (funext fun b => ?_)
  change ((pairPins X x y).app b) ≫ ((pinnedMap (cellsMap 1 F)).app (op ⦋1⦌)).app b =
    (homSpaceMap F x y).app ((onePlace n).op.obj b) ≫
      (pairPins X' (objMap F x) (objMap F y)).app b
  unfold pairPins homSpaceMap Bridge.pinnedMap
  dsimp only [hoPullbackRows.map, hoPullbackFunctor.map]
  refine (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans
    (Eq.trans ?_ (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).symm)
  exact hoPullback.map_congr _ _ (placeInv_naturality F (op ⦋1⦌) b)
    ((pairMark_naturality F x y b).trans (Category.id_comp _).symm) (endsInv_naturality F b)

include hX hX' in
/-- The map of spaces of arrows of an equivalence is one. -/
theorem isWeakEquivalence_levelsMap {F : X ⟶ X'} (hF : ∀ K, IsWeakEquivalence (F.app K))
    (x y : X.Obj) (m : ℕ) :
    IsWeakEquivalence ((levelsMap (homSpaceMap F x y)).app (op ⦋m⦌)) :=
  isWeakEquivalence_homSpaceMapOfEq_app F rfl rfl hX.1.kanComplex_level
    hX'.1.kanComplex_level hF _

/-- Arrows between two objects detect the turn exactly when the images of their pinned edges
under an equivalence do. -/
theorem detectsTurnAt_pinnedMap_pairPins_iff {F : X ⟶ X'}
    (hF : ∀ K, IsWeakEquivalence (F.app K)) {x y : X.Obj}
    {p q r : HoPoint (isCompleteSegalSpace_zeroSlice (isCompleteNFoldSegal_homSpace hX x y)).1}
    (u : p ⟶ q) (v : q ⟶ r) :
    DetectsTurnAt
        ((HoPoint.map (hZ := (isMarked_cells hX).isPinned.segal 1)
          (hZ' := (isMarked_cells hX').isPinned.segal 1)
          ((pinnedMap (cellsMap 1 F)).app (op ⦋1⦌))).map
            ((HoPoint.map (hZ' := (isMarked_cells hX).isPinned.segal 1) (pairPins X x y)).map u))
        ((HoPoint.map (hZ := (isMarked_cells hX).isPinned.segal 1)
          (hZ' := (isMarked_cells hX').isPinned.segal 1)
          ((pinnedMap (cellsMap 1 F)).app (op ⦋1⦌))).map
            ((HoPoint.map (hZ' := (isMarked_cells hX).isPinned.segal 1) (pairPins X x y)).map v)) ↔
      DetectsTurnAt u v :=
  detectsTurnAt_map_map_iff (pairPins_naturality F x y)
    (isWeakEquivalence_levelsMap hX hX' hF x y)
    (fun u v => detectsTurnAt_pairPins_iff hX' u v) u v

end Pins

section Marked

variable {W W' : SimplicialObject (SimplicialObject SSet.{0})} {S S' : Type}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {σ' : W' _⦋0⦌ ⟶ discreteSpace S'} {h : IsMarked σ}
  {h' : IsMarked σ'} {a b : MarkedBicat h}

/-- The image of a cell, in the category of edges. -/
theorem homFunctor_map_eq (F : MarkMap h h') {f g : MarkedArr h a b} (φ : f ⟶ g) :
    (F.homFunctor a b).map φ =
      ((HoPoint.map (hZ := h.isPinned.segal 1) (hZ' := h'.isPinned.segal 1)
        (F.space.app (op ⦋1⦌))).map (show f.point ⟶ g.point from φ)) :=
  HoPoint.arrow_injective (h.isPinned.arrow_mapCell h'.isPinned F.space (hx := rfl) (hy := rfl) φ)

/-- Detection at images of cells, in the category of edges. -/
theorem cellsDetectTurn_homFunctor_iff (F : MarkMap h h') {f f' f'' : MarkedArr h a b}
    (φ : f ⟶ f') (ψ : f' ⟶ f'') :
    CellsDetectTurn ((F.homFunctor a b).map φ) ((F.homFunctor a b).map ψ) ↔
      DetectsTurnAt
        ((HoPoint.map (hZ := h.isPinned.segal 1) (hZ' := h'.isPinned.segal 1)
          (F.space.app (op ⦋1⦌))).map (show f.point ⟶ f'.point from φ))
        ((HoPoint.map (hZ := h.isPinned.segal 1) (hZ' := h'.isPinned.segal 1)
          (F.space.app (op ⦋1⦌))).map (show f'.point ⟶ f''.point from ψ)) := by
  rw [homFunctor_map_eq, homFunctor_map_eq]
  rfl

end Marked

section Equivalence

variable {n : ℕ} {X X' : NUpleSimplicialSpace.{0} (n + 2)} (hX : IsCompleteNFoldSegal X)
  (hX' : IsCompleteNFoldSegal X')

include hX' in
/-- **Detection is invariant under levelwise weak equivalences**, whatever they do to marks. -/
theorem cellsDetectTurn_map_iff (F : X ⟶ X') (hF : ∀ K, IsWeakEquivalence (F.app K))
    (hs) (hs') (hs₁) (hs₁')
    {a b : MarkedBicat (isMarked_cells hX)} {f f' f'' : MarkedArr (isMarked_cells hX) a b}
    (φ : f ⟶ f') (ψ : f' ⟶ f'') :
    CellsDetectTurn (((pinnedMarkMap (cellsMap 1 F) hs hs' hs₁ hs₁').homFunctor a b).map φ)
        (((pinnedMarkMap (cellsMap 1 F) hs hs' hs₁ hs₁').homFunctor a b).map ψ) ↔
      CellsDetectTurn φ ψ := by
  obtain ⟨x, rfl⟩ := exists_pt_eq hX a
  obtain ⟨y, rfl⟩ := exists_pt_eq hX b
  obtain ⟨p, rfl⟩ := exists_arrFunctor_obj_eq hX x y f
  obtain ⟨q, rfl⟩ := exists_arrFunctor_obj_eq hX x y f'
  obtain ⟨r, rfl⟩ := exists_arrFunctor_obj_eq hX x y f''
  obtain ⟨u, rfl⟩ := (bijective_map_pairPins hX x y _ _).2 φ
  obtain ⟨v, rfl⟩ := (bijective_map_pairPins hX x y _ _).2 ψ
  refine (cellsDetectTurn_homFunctor_iff
    (pinnedMarkMap (cellsMap 1 F) hs hs' hs₁ hs₁') _ _).trans ?_
  exact (detectsTurnAt_pinnedMap_pairPins_iff hX hX' hF u v).trans
    (detectsTurnAt_pairPins_iff hX u v).symm

end Equivalence

section Inclusion

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{0})}

/-- **Detection pulls back along inclusions of components.** -/
theorem CellsDetectTurn.of_componentInclusion {F : Y' ⟶ Y}
    (hF : ∀ a b, IsComponentInclusion ((F.app a).app b))
    (hr' : ∀ a, IsSegalSpace (Y'.obj a))
    (hc' : ∀ b, IsSegalSpace (Y' ⋙ (evaluation _ _).obj b))
    (hr : ∀ a, IsSegalSpace (Y.obj a)) (hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))
    {a b : MarkedBicat (isMarked_pinned hr' hc')}
    {f f' f'' : MarkedArr (isMarked_pinned hr' hc') a b} {φ : f ⟶ f'} {ψ : f' ⟶ f''}
    (h : CellsDetectTurn (((pinnedMarkMap F hr' hc' hr hc).homFunctor a b).map φ)
      (((pinnedMarkMap F hr' hc' hr hc).homFunctor a b).map ψ)) :
    CellsDetectTurn φ ψ :=
  DetectsTurnAt.of_componentInclusion (φ := (pinnedMap F).app (op ⦋1⦌))
    (hZ := (isPinned_pinned hr' hc').segal 1) (hZ' := (isPinned_pinned hr hc).segal 1) h
    (isComponentInclusion_pinnedMap hF _ _) (isComponentInclusion_pinnedMap hF _ _)

end Inclusion

end FusionFieldTheory.RotationSphere
