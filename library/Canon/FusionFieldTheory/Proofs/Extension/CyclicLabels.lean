/-
Two different arrows in a truncation read in the spaces of 2-morphisms.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.TwoSymmetry
import Canon.FusionFieldTheory.Proofs.Extension.CellClasses
import Canon.FusionFieldTheory.Proofs.Extension.ExchangeTransfer

/-!
# Two different arrows on labels

In the truncation of a symmetric monoidal complete 3-fold Segal space, two parallel 2-morphisms
between 1-morphisms have two different arrows exactly when the spaces of 2-morphisms have two
morphisms between them which no isomorphisms of their ends carry into each other; so exactly when
they have two different morphisms, as soon as one is fixed by these isomorphisms. On labels of a
presentation the zero morphism is one.

## Main results

* `FusionFieldTheory.Extension.hasTwoCells_iff_hasTwoClasses`, `hasTwoCells_iff_nontrivial`
* `FusionFieldTheory.Extension.exists_labelEdge_eq`, `exists_labelArrow_eq`: every edge and cell.
* `FusionFieldTheory.Extension.hasTwoCells_label_iff_nontrivial`: **on labels.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink HigherCat.NUpleSimplicialSpace
  FusionFieldTheory.Dualizable

noncomputable section

namespace FusionFieldTheory.Extension

universe w

section Arrows

variable {C AR : SegalGamma ⥤ NUpleSimplicialSpace.{w} 2} {hC : IsSymmetricMonoidalComplete C}
  (hA : IsSymmetricMonoidalComplete AR) {i : C ⟶ AR} {s t : AR ⟶ C}

/-- A map of targets on the pinned cells over one label. -/
abbrev targetCellsMap {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{w} 2} (F : C ⟶ C') :
    pinned ((C.obj oneLabel).cells 1) ⟶ pinned ((C'.obj oneLabel).cells 1) :=
  pinnedMap (cellsMap 1 (F.app oneLabel))

/-- Cells that differ by identifications of their ends have one arrow. -/
theorem cellArrowOf_eqToHom {a b : LabelBicat hC oneLabel} {f g f' g' : a ⟶ b} (p : f ⟶ g)
    (e : f' = f) (e' : g = g') :
    cellArrowOf hC (eqToHom e ≫ p ≫ eqToHom e') = cellArrowOf hC p := by
  subst e e'
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The ends of an identity arrow are identified by equalities. -/
theorem endIso_app (hs : i ≫ s = 𝟙 C) (a b : LabelBicat hC oneLabel) (f : a ⟶ b) :
    ∃ e, (endIso hA hs a b).hom.app f = eqToHom e ∧
      (endIso hA hs a b).inv.app f = eqToHom e.symm := by
  unfold endIso targetHomTrans targetHomOfEqId
  rw [eqToIso_trans, eqToIso.hom, eqToIso.inv]
  exact ⟨_, eqToHom_app _ _, eqToHom_app _ _⟩

/-- **Two different arrows as two arrows of the target of arrows with the given ends.** -/
theorem hasTwoCells_iff_exists_hoArrow (hs : i ≫ s = 𝟙 C) (ht : i ≫ t = 𝟙 C)
    {a b : LabelBicat hC oneLabel} {f g : a ⟶ b} (p q : f ⟶ g) :
    HasTwoCells hA hs ht p q ↔
      ∃ U U' : HoArrow ((pinned ((AR.obj oneLabel).cells 1)).obj (op ⦋1⦌)), U ≠ U' ∧
        ∀ V, V = U ∨ V = U' →
          V.src = mapPoint (targetCellsMap i) f.edge ∧ V.tgt = mapPoint (targetCellsMap i) g.edge ∧
          V.map ((targetCellsMap s).app (op ⦋1⦌)) = cellArrowOf hC p ∧
          V.map ((targetCellsMap t).app (op ⦋1⦌)) = cellArrowOf hC q := by
  let F := idCells hA i a b
  have hF : ∀ h : a ⟶ b, (F.obj h).edge = mapPoint (targetCellsMap i) h.edge := fun h =>
    edge_targetHom i rfl rfl h
  have key : ∀ {r : AR ⟶ C} (hr : i ≫ r = 𝟙 C) (θ : F.obj f ⟶ F.obj g) (z : f ⟶ g),
      (endCells hA hr a b).map θ =
          (endIso hA hr a b).hom.app f ≫ z ≫ (endIso hA hr a b).inv.app g ↔
        (cellArrowOf hA θ).map ((targetCellsMap r).app (op ⦋1⦌)) = cellArrowOf hC z := by
    intro r hr θ z
    obtain ⟨e, he, -⟩ := endIso_app hA hr a b f
    obtain ⟨e', -, he'⟩ := endIso_app hA hr a b g
    rw [he, he', ← cellArrowOf_targetHom r (end_obj hr a) (end_obj hr b) θ,
      ← cellArrowOf_eqToHom z e e'.symm]
    exact ⟨fun h => by rw [h], fun h => HoPoint.arrow_injective h⟩
  constructor
  · rintro ⟨θ, θ', hne, h₁, h₂, h₃, h₄⟩
    refine ⟨cellArrowOf hA θ, cellArrowOf hA θ', fun e => hne (HoPoint.arrow_injective e), ?_⟩
    rintro V (rfl | rfl)
    · exact ⟨hF f, hF g, (key hs θ p).1 h₁, (key ht θ q).1 h₃⟩
    · exact ⟨hF f, hF g, (key hs θ' p).1 h₂, (key ht θ' q).1 h₄⟩
  · rintro ⟨U, U', hne, h⟩
    have lift : ∀ V, V = U ∨ V = U' → ∃ θ : F.obj f ⟶ F.obj g, cellArrowOf hA θ = V := fun V hV =>
      HoPoint.exists_arrow_eq V (p := MarkedArr.point (F.obj f)) (q := MarkedArr.point (F.obj g))
        ((h V hV).1.trans (hF f).symm) ((h V hV).2.1.trans (hF g).symm)
    obtain ⟨θ, hθ⟩ := lift U (Or.inl rfl)
    obtain ⟨θ', hθ'⟩ := lift U' (Or.inr rfl)
    exact ⟨θ, θ', fun e => hne (hθ.symm.trans ((congrArg _ e).trans hθ')),
      (key hs θ p).2 (hθ ▸ (h U (Or.inl rfl)).2.2.1),
      (key hs θ' p).2 (hθ' ▸ (h U' (Or.inr rfl)).2.2.1),
      (key ht θ q).2 (hθ ▸ (h U (Or.inl rfl)).2.2.2),
      (key ht θ' q).2 (hθ' ▸ (h U' (Or.inr rfl)).2.2.2)⟩

end Arrows

section Last

/-- Maps of pinned cells compose. -/
theorem pinnedMap_cellsMap_comp_app {X Y Z : NUpleSimplicialSpace.{w} 2} (F : X ⟶ Y) (G : Y ⟶ Z) :
    (pinnedMap (cellsMap 1 (F ≫ G))).app (op ⦋1⦌) =
      (pinnedMap (cellsMap 1 F)).app (op ⦋1⦌) ≫ (pinnedMap (cellsMap 1 G)).app (op ⦋1⦌) := by
  rw [← NatTrans.comp_app, Bridge.pinnedMap_comp]
  rfl

/-- Edges under composites of maps. -/
theorem mapPoint_pinnedMap_cellsMap_comp {X Y Z : NUpleSimplicialSpace.{w} 2} (F : X ⟶ Y)
    (G : Y ⟶ Z)
    (e : levelPoint (pinned (X.cells 1)) 1) :
    mapPoint (pinnedMap (cellsMap 1 (F ≫ G))) e =
      mapPoint (pinnedMap (cellsMap 1 G)) (mapPoint (pinnedMap (cellsMap 1 F)) e) := by
  refine Eq.trans ?_ (mapPoint_comp _ _ _)
  rw [Bridge.pinnedMap_comp]
  rfl

variable (D : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3)

/-- The space with last index `⦋0⦌` as the truncation, over one label. -/
abbrev truncMap :
    atLast ⦋0⦌ (D.obj oneLabel) ⟶ (D ⋙ NUpleSimplicialSpace.truncation 2 1).obj oneLabel :=
  (eqToHom (fixLast_zero D)).app oneLabel

/-- The truncation as the space with last index `⦋0⦌`, over one label. -/
abbrev untruncMap :
    (D ⋙ NUpleSimplicialSpace.truncation 2 1).obj oneLabel ⟶ atLast ⦋0⦌ (D.obj oneLabel) :=
  (eqToHom (fixLast_zero D).symm).app oneLabel

/-- The two identifications are inverse to each other. -/
theorem truncMap_untruncMap : truncMap D ≫ untruncMap D = 𝟙 _ := by
  rw [truncMap, untruncMap, ← NatTrans.comp_app, eqToHom_trans, eqToHom_refl, NatTrans.id_app]
  rfl

/-- The edge of a 1-morphism of a 3-fold space in the truncation. -/
def labelEdge {x y : (D.obj oneLabel).Obj} (u : ((D.obj oneLabel).homSpace x y).Obj) :
    levelPoint (pinned (((D ⋙ NUpleSimplicialSpace.truncation 2 1).obj oneLabel).cells 1)) 1 :=
  mapPoint (pinnedMap (cellsMap 1 (truncMap D))) (cellEnd ⦋0⦌ x y u)

variable {x y : (D.obj oneLabel).Obj} {u v : ((D.obj oneLabel).homSpace x y).Obj}

/-- The arrow of a point at the last index `⦋0⦌` in the truncation. -/
def labelArrow (w : (cellPoints ⦋0⦌ u v).Obj) :
    HoArrow ((pinned (((D ⋙ NUpleSimplicialSpace.truncation 2 1).obj oneLabel).cells 1)).obj
      (op ⦋1⦌)) :=
  (cellArrow ⦋0⦌ u v w).map ((pinnedMap (cellsMap 1 (truncMap D))).app (op ⦋1⦌))

/-- An identity arrow on an edge is the edge with the last index changed. -/
theorem mapPoint_identityArrow_labelEdge (u : ((D.obj oneLabel).homSpace x y).Obj) :
    mapPoint (targetCellsMap (identityArrow D)) (labelEdge D u) = cellEnd ⦋1⦌ x y u := by
  refine Eq.trans ?_ (mapPoint_cellEnd (SimplexCategory.σ (0 : Fin 1)) u)
  refine (mapPoint_pinnedMap_cellsMap_comp _ _ _).symm.trans ?_
  refine congrArg (fun F => mapPoint (pinnedMap (cellsMap 1 F)) _) ?_
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (truncMap_untruncMap D)).trans (Category.id_comp _))

/-- An end of an arrow of a point is the arrow of its image. -/
theorem map_end_cellArrow {r : arrows D ⟶ D ⋙ NUpleSimplicialSpace.truncation 2 1}
    {δ : ⦋0⦌ ⟶ ⦋1⦌} (hr : r.app oneLabel = lastMap (D.obj oneLabel) δ ≫ truncMap D)
    (w : (cellPoints ⦋1⦌ u v).Obj) :
    (cellArrow ⦋1⦌ u v w).map ((targetCellsMap r).app (op ⦋1⦌)) =
      labelArrow D (objMap (lastMap (((D.obj oneLabel).homSpace x y).homSpace u v) δ) w) := by
  rw [labelArrow, ← map_cellArrow, HoArrow.map_map, ← pinnedMap_cellsMap_comp_app, ← hr]

variable (hD : IsSymmetricMonoidalComplete D)

include hD in
/-- Two points give one arrow of the truncation exactly when they lie in one component. -/
theorem labelArrow_eq_iff (w w' : (cellPoints ⦋0⦌ u v).Obj) :
    labelArrow D w = labelArrow D w' ↔
      SSet.π₀.mk (X := (cellPoints ⦋0⦌ u v).core) w = SSet.π₀.mk w' := by
  refine Iff.trans ⟨fun h => ?_, fun h => congrArg (fun V => HoArrow.map _ V) h⟩
    (cellArrow_eq_iff ⦋0⦌ (hD.2 oneLabel))
  have h' := congrArg (HoArrow.map ((pinnedMap (cellsMap 1 (untruncMap D))).app (op ⦋1⦌))) h
  simp only [labelArrow, HoArrow.map_map, ← pinnedMap_cellsMap_comp_app, truncMap_untruncMap] at h'
  have e : (pinnedMap (cellsMap 1 (𝟙 (atLast ⦋0⦌ (D.obj oneLabel))))).app (op ⦋1⦌) = 𝟙 _ := by
    rw [show cellsMap 1 (𝟙 (atLast ⦋0⦌ (D.obj oneLabel))) = 𝟙 _ from rfl, Bridge.pinnedMap_id]
    rfl
  rwa [e, HoPoint.map_id_arrow_eq, HoPoint.map_id_arrow_eq] at h'

include hD in
/-- **Two different arrows are two classes of morphisms between 2-morphisms.** -/
theorem hasTwoCells_iff_hasTwoClasses
    {hC : IsSymmetricMonoidalComplete (D ⋙ NUpleSimplicialSpace.truncation 2 1)}
    {hA : IsSymmetricMonoidalComplete (arrows D)} {a b : LabelBicat hC oneLabel} {f g : a ⟶ b}
    (p q : f ⟶ g) (hf : f.edge = labelEdge D u) (hg : g.edge = labelEdge D v)
    {P Q : (((D.obj oneLabel).homSpace x y).homSpace u v).Obj}
    (hp : cellArrowOf hC p = labelArrow D (appendObj ⦋0⦌ _ P))
    (hq : cellArrowOf hC q = labelArrow D (appendObj ⦋0⦌ _ Q)) :
    HasTwoCells hA (identityArrow_arrowSource D) (identityArrow_arrowTarget D) p q ↔
      HasTwoClasses (hoCat.mk P) (hoCat.mk Q) := by
  have hX := hD.2 oneLabel
  have hW := isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace hX x y) u v
  refine (hasTwoCells_iff_exists_hoArrow hA _ _ p q).trans
    (Iff.trans ?_ (exists_components_iff_hasTwoClasses hW P Q))
  rw [hf, hg, mapPoint_identityArrow_labelEdge, mapPoint_identityArrow_labelEdge, hp, hq]
  have hs := fun w => map_end_cellArrow D (r := arrowSource D) (u := u) (v := v)
    (δ := SimplexCategory.δ (1 : Fin 2)) rfl w
  have ht := fun w => map_end_cellArrow D (r := arrowTarget D) (u := u) (v := v)
    (δ := SimplexCategory.δ (0 : Fin 2)) rfl w
  constructor
  · rintro ⟨U, U', hne, h⟩
    obtain ⟨w, rfl⟩ := exists_cellArrow_eq (a := u) (b := v) ⦋1⦌ U (h U (Or.inl rfl)).1
      (h U (Or.inl rfl)).2.1
    obtain ⟨w', rfl⟩ := exists_cellArrow_eq (a := u) (b := v) ⦋1⦌ U' (h U' (Or.inr rfl)).1
      (h U' (Or.inr rfl)).2.1
    refine ⟨w, w', fun e => hne ((cellArrow_eq_iff ⦋1⦌ hX).2 e), fun z hz => ?_⟩
    obtain ⟨-, -, h₁, h₂⟩ := h (cellArrow ⦋1⦌ u v z) (hz.imp (congrArg _) (congrArg _))
    exact ⟨(labelArrow_eq_iff D hD _ _).1 ((hs z).symm.trans h₁),
      (labelArrow_eq_iff D hD _ _).1 ((ht z).symm.trans h₂)⟩
  · rintro ⟨w, w', hne, h⟩
    refine ⟨cellArrow ⦋1⦌ u v w, cellArrow ⦋1⦌ u v w',
      fun e => hne ((cellArrow_eq_iff ⦋1⦌ hX).1 e), ?_⟩
    have hV : ∀ z, z = w ∨ z = w' → _ := fun z hz => And.intro (src_cellArrow ⦋1⦌ u v z)
      (And.intro (tgt_cellArrow ⦋1⦌ u v z)
        (And.intro ((hs z).trans ((labelArrow_eq_iff D hD _ _).2 (h z hz).1))
          ((ht z).trans ((labelArrow_eq_iff D hD _ _).2 (h z hz).2))))
    rintro V (rfl | rfl)
    · exact hV w (Or.inl rfl)
    · exact hV w' (Or.inr rfl)

/-- Every point at the last index `⦋0⦌` is that of an object. -/
theorem exists_appendObj_zero_eq {n : ℕ} (Z : NUpleSimplicialSpace.{w} (n + 1))
    (z : NUpleSimplicialSpace.Obj (n := n) ((appendIndex (n := n) ⦋0⦌).op ⋙ Z)) :
    ∃ X : Z.Obj, appendObj ⦋0⦌ Z X = z := by
  let ι : zeroIndex (n + 1) ⟶ (appendIndex (n := n) ⦋0⦌).obj (zeroIndex n) :=
    fun j => SimplexCategory.const (zeroIndex (n + 1) j) _ 0
  refine ⟨(Z.map ι.op).app (op ⦋0⦌) z, ?_⟩
  have e : toZero ((appendIndex (n := n) ⦋0⦌).obj (zeroIndex n)) ≫ ι = 𝟙 _ := by
    funext j
    have hj : (appendIndex (n := n) ⦋0⦌).obj (zeroIndex n) j = ⦋0⦌ := by
      change (appendEntry ⦋0⦌ j).obj (zeroIndex n) = ⦋0⦌
      induction j using Fin.lastCases with
      | last => rw [appendEntry_last]; rfl
      | cast j => rw [appendEntry_castSucc]; rfl
    exact (SimplexCategory.isTerminalZero.ofIso (eqToIso hj.symm)).hom_ext _ _
  refine (NatTrans.comp_app_apply _ _ _ _).symm.trans ?_
  rw [← Z.map_comp, ← op_comp]
  exact congrArg (fun t => t.app (op ⦋0⦌) z) ((congrArg (fun k => Z.map k.op) e).trans (Z.map_id _))

/-- The pinned identifications are inverse to each other on edges. -/
theorem mapPoint_pinned_trunc_untrunc
    (e : levelPoint (pinned (((D ⋙ NUpleSimplicialSpace.truncation 2 1).obj oneLabel).cells 1)) 1) :
    mapPoint (pinnedMap (cellsMap 1 (truncMap D)))
        (mapPoint (pinnedMap (cellsMap 1 (untruncMap D))) e) =
      e := by
  have h : untruncMap D ≫ truncMap D = 𝟙 _ := by
    rw [truncMap, untruncMap, ← NatTrans.comp_app, eqToHom_trans, eqToHom_refl, NatTrans.id_app]
  refine (mapPoint_pinnedMap_cellsMap_comp _ _ e).symm.trans ?_
  rw [h,
    show cellsMap 1 (𝟙 ((D ⋙ NUpleSimplicialSpace.truncation 2 1).obj oneLabel)) = 𝟙 _ from rfl,
    Bridge.pinnedMap_id]
  rfl

include hD in
/-- **Every edge between two objects is the edge of a 1-morphism between them.** -/
theorem exists_labelEdge_eq
    {hC : IsSymmetricMonoidalComplete (D ⋙ NUpleSimplicialSpace.truncation 2 1)}
    {a b : LabelBicat hC oneLabel} {x y : (D.obj oneLabel).Obj}
    (ha : a.mark = mapPoint (cellsMap 1 (truncMap D))
      (objMark (n := 0) (atLast ⦋0⦌ (D.obj oneLabel)) (appendObj ⦋0⦌ _ x)))
    (hb : b.mark = mapPoint (cellsMap 1 (truncMap D))
      (objMark (n := 0) (atLast ⦋0⦌ (D.obj oneLabel)) (appendObj ⦋0⦌ _ y)))
    (f : a ⟶ b) : ∃ u : ((D.obj oneLabel).homSpace x y).Obj, f.edge = labelEdge D u := by
  let e := mapPoint (pinnedMap (cellsMap 1 (untruncMap D))) f.edge
  have hX := isCompleteNFoldSegal_appendIndex (hD.2 oneLabel) ⦋0⦌
  have hback : ∀ m : levelPoint ((atLast ⦋0⦌ (D.obj oneLabel)).cells 1) 0,
      mapPoint (cellsMap 1 (untruncMap D)) (mapPoint (cellsMap 1 (truncMap D)) m) = m := fun m => by
    refine (mapPoint_comp _ _ _).symm.trans ?_
    rw [show cellsMap 1 (truncMap D) ≫ cellsMap 1 (untruncMap D) =
      cellsMap 1 (truncMap D ≫ untruncMap D) from rfl, truncMap_untruncMap]
    rfl
  have he : marksOf e = ![objMark (n := 0) (atLast ⦋0⦌ (D.obj oneLabel)) (appendObj ⦋0⦌ _ x),
      objMark (n := 0) (atLast ⦋0⦌ (D.obj oneLabel)) (appendObj ⦋0⦌ _ y)] := by
    funext k
    refine (marksOf_mapPoint f.edge k).trans ?_
    have hk : marksOf f.edge k = ![a.mark, b.mark] k := congrFun
      (marksOf_edge (isSegalSpace_cells_row hC oneLabel) (isSegalSpace_cells_column hC oneLabel)
        f) k
    rw [hk, ha, hb]
    fin_cases k
    · exact hback _
    · exact hback _
  obtain ⟨t, ht⟩ := mem_range_pairPins (n := 0) (atLast ⦋0⦌ (D.obj oneLabel)) e he
  obtain ⟨r, rfl⟩ := objZero_surjective _ t
  have : IsIso ((homSpaceAppend ⦋0⦌ (D.obj oneLabel) x y).app (op (zeroIndex 1))) := inferInstance
  obtain ⟨r₀, rfl⟩ := (epi_iff_surjective
    (((homSpaceAppend ⦋0⦌ (D.obj oneLabel) x y).app (op (zeroIndex 1))).app (op ⦋0⦌))).1
      inferInstance r
  obtain ⟨u, rfl⟩ := exists_appendObj_zero_eq _ r₀
  refine ⟨u, (mapPoint_pinned_trunc_untrunc D f.edge).symm.trans (congrArg (mapPoint _) ?_)⟩
  exact ht.symm.trans (congrArg _ (zeroSlice_objZero_map _ _).symm)

/-- **Every cell between edges of 1-morphisms is that of a 2-morphism.** -/
theorem exists_labelArrow_eq
    {hC : IsSymmetricMonoidalComplete (D ⋙ NUpleSimplicialSpace.truncation 2 1)}
    {a b : LabelBicat hC oneLabel} {f g : a ⟶ b} (p : f ⟶ g) (hf : f.edge = labelEdge D u)
    (hg : g.edge = labelEdge D v) :
    ∃ P, cellArrowOf hC p = labelArrow D (u := u) (v := v) (appendObj ⦋0⦌ _ P) := by
  have hE : ∀ e, mapPoint (pinnedMap (cellsMap 1 (untruncMap D)))
      (mapPoint (pinnedMap (cellsMap 1 (truncMap D))) e) = e := fun e => by
    refine (mapPoint_pinnedMap_cellsMap_comp _ _ e).symm.trans ?_
    rw [truncMap_untruncMap, show cellsMap 1 (𝟙 (atLast ⦋0⦌ (D.obj oneLabel))) = 𝟙 _ from rfl,
      Bridge.pinnedMap_id]
    rfl
  obtain ⟨w, hw⟩ := exists_cellArrow_eq (a := u) (b := v) ⦋0⦌
    ((cellArrowOf hC p).map ((pinnedMap (cellsMap 1 (untruncMap D))).app (op ⦋1⦌)))
    ((congrArg (mapPoint _) hf).trans (hE _)) ((congrArg (mapPoint _) hg).trans (hE _))
  obtain ⟨P, rfl⟩ := exists_appendObj_zero_eq _ w
  refine ⟨P, ?_⟩
  rw [labelArrow, hw, HoArrow.map_map, ← pinnedMap_cellsMap_comp_app]
  have h : untruncMap D ≫ truncMap D = 𝟙 _ := by
    rw [truncMap, untruncMap, ← NatTrans.comp_app, eqToHom_trans, eqToHom_refl, NatTrans.id_app]
  rw [h,
    show cellsMap 1 (𝟙 ((D ⋙ NUpleSimplicialSpace.truncation 2 1).obj oneLabel)) = 𝟙 _ from rfl,
    Bridge.pinnedMap_id]
  exact (HoPoint.map_id_arrow_eq _).symm

end Last

section Fixed

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3} (hD : IsSymmetricMonoidalComplete D)
  {hC : IsSymmetricMonoidalComplete (D ⋙ NUpleSimplicialSpace.truncation 2 1)}
  {hA : IsSymmetricMonoidalComplete (arrows D)} {x y : (D.obj oneLabel).Obj}
  {u v : ((D.obj oneLabel).homSpace x y).Obj} {a b : LabelBicat hC oneLabel} {f g : a ⟶ b}

include hD in
/-- **Two different arrows are two different morphisms between 2-morphisms**, when one morphism
is fixed by the isomorphisms of the ends. -/
theorem hasTwoCells_iff_nontrivial (p q : f ⟶ g) (hf : f.edge = labelEdge D u)
    (hg : g.edge = labelEdge D v) {P Q : (((D.obj oneLabel).homSpace x y).homSpace u v).Obj}
    (hp : cellArrowOf hC p = labelArrow D (appendObj ⦋0⦌ _ P))
    (hq : cellArrowOf hC q = labelArrow D (appendObj ⦋0⦌ _ Q))
    (z : hoCat.mk P ⟶ hoCat.mk Q)
    (hz : ∀ (i : hoCat.mk P ≅ hoCat.mk P) (j : hoCat.mk Q ≅ hoCat.mk Q), i.hom ≫ z ≫ j.hom = z) :
    HasTwoCells hA (identityArrow_arrowSource D) (identityArrow_arrowTarget D) p q ↔
      Nontrivial (hoCat.mk P ⟶ hoCat.mk Q) :=
  (hasTwoCells_iff_hasTwoClasses D hD p q hf hg hp hq).trans (hasTwoClasses_iff_nontrivial z hz)

end Fixed

section Labels

open TensorCat

variable {k : Type w} [Field k] [PerfectField k] {D : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  (L : TCPresentation k D) (hD : IsSymmetricMonoidalComplete D)
  {hC : IsSymmetricMonoidalComplete (D ⋙ NUpleSimplicialSpace.truncation 2 1)}
  {hA : IsSymmetricMonoidalComplete (arrows D)}
  {A B : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k A B}
  {a b : LabelBicat hC oneLabel} {f g : a ⟶ b}

include hD in
/-- Two different arrows between cells of labels are two different morphisms. -/
theorem hasTwoCells_label_iff_nontrivial (p q : f ⟶ g)
    (hf : f.edge = labelEdge D (L.one M)) (hg : g.edge = labelEdge D (L.one N))
    {P Q : (((D.obj oneLabel).homSpace (L.obj A) (L.obj B)).homSpace
      (L.one M) (L.one N)).Obj}
    (hp : cellArrowOf hC p = labelArrow D (appendObj ⦋0⦌ _ P))
    (hq : cellArrowOf hC q = labelArrow D (appendObj ⦋0⦌ _ Q)) :
    HasTwoCells hA (identityArrow_arrowSource D) (identityArrow_arrowTarget D) p q ↔
      Nontrivial (hoCat.mk P ⟶ hoCat.mk Q) := by
  have := isEquivalence_threeFunctor L M N
  obtain ⟨z, hz⟩ := exists_forall_conj_eq (threeFunctor L M N) (hoCat.mk P) (hoCat.mk Q)
  exact hasTwoCells_iff_nontrivial hD p q hf hg hp hq z hz

end Labels

end FusionFieldTheory.Extension
