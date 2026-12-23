/-
A coupon between parallel strands as a drawn diagram, with its figure and value.
-/
import Canon.Lemmas.DefectTQFT.FRS.Slicing.CouponSlide
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Value

/-!
# The drawn coupon between strands

For words `l`, `a`, `b`, `r` and a morphism between the products of `a` and `b`, the expression
`(id l ⊗ coupon a b g) ⊗ id r` is drawn by a diagram with straight strands, two sets of legs and
one rectangle, all at known places, and its value is the morphism between passive strands.

## Main results

* `DefectTQFT.FrobeniusNetwork.exists_middle`: the diagram, its places, figure and value.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB Autonomous
open TangleB.RibbonCat (signedObj)
open RibbonDiagramB (rowY rowEnd listRow legShape rowListIso)
open RibbonGraphB.RowPicture (rowPos)

noncomputable section

namespace DefectTQFT.FrobeniusNetwork

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The places of the boundary of a row. -/
theorem places_boundary (Z : FreeMonoidalCategory (C × Bool)) :
    places (RibbonDiagramB.boundary Z) = List.ofFn (rowY Z) := by
  rw [places, ← (RibbonDiagramB.boundary Z).eq_pointList
    (l := List.ofFn fun j => (((1 / 2 : ℝ), rowY Z j), ((1 : ℝ), (0 : ℝ)), (rowEnd Z j).1,
      (rowEnd Z j).2))
    (List.pairwise_ofFn.2 fun i j h => Or.inl (RibbonDiagramB.strictMono_rowY Z h))
    fun a => by rw [List.mem_ofFn, RibbonDiagramB.mem_boundary_pts_iff]; simp only [eq_comm],
    List.map_ofFn]
  rfl

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The places of the boundary of the row of a list. -/
theorem places_boundary_listRow (l : List (C × Bool)) :
    places (RibbonDiagramB.boundary (listRow l)) = List.ofFn (rowPos l) := by
  rw [places_boundary]
  exact List.ofFn_congr (congrArg List.length (RibbonDiagramB.ends_listRow l)) _

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The places of a juxtaposition. -/
theorem places_tensor (U V : Boundary C) :
    places (U.tensor V) = (places U).map (fun y => y / 2) ++
      (places V).map fun y => 1 / 2 + y / 2 := by
  simp only [places, Boundary.pointList_tensor, List.map_append, List.map_map]
  congr 1 <;>
    refine List.map_congr_left fun a _ => ?_ <;>
    simp [Boundary.movePt, Block.lHalf, Block.rHalf, Block.app_rect] <;> ring

/-- The comparison of a juxtaposed row with the product of its entries is the juxtaposition of
the comparisons. -/
theorem rowListIso_tensor (U V : FreeMonoidalCategory (C × Bool)) :
    (rowListIso (U.tensor V)).hom ≫
        (appIso signedObj (RibbonDiagramB.ends U) (RibbonDiagramB.ends V)).hom =
      ((rowListIso U).hom ⊗ₘ (rowListIso V).hom :
        RibbonDiagramB.obj U ⊗ RibbonDiagramB.obj V ⟶ _) := by
  let A₁ : tensorList (RibbonDiagramB.endObjs U) ⟶ listObj signedObj (RibbonDiagramB.ends U) :=
    eqToHom (congrArg tensorList (RibbonDiagramB.endObjs_eq_map' U)) ≫
      (tensorListIso signedObj (RibbonDiagramB.ends U)).hom
  let A₂ : tensorList (RibbonDiagramB.endObjs V) ⟶ listObj signedObj (RibbonDiagramB.ends V) :=
    eqToHom (congrArg tensorList (RibbonDiagramB.endObjs_eq_map' V)) ≫
      (tensorListIso signedObj (RibbonDiagramB.ends V)).hom
  let A₃ : tensorList (RibbonDiagramB.endObjs U ++ RibbonDiagramB.endObjs V) ⟶
      listObj signedObj (RibbonDiagramB.ends U ++ RibbonDiagramB.ends V) :=
    eqToHom (congrArg tensorList (RibbonDiagramB.endObjs_eq_map' (U.tensor V))) ≫
      (tensorListIso signedObj (RibbonDiagramB.ends U ++ RibbonDiagramB.ends V)).hom
  have h : (RibbonGraphB.tensorListAppend (RibbonDiagramB.endObjs U)
      (RibbonDiagramB.endObjs V)).hom ≫ A₃ ≫
        (appIso signedObj (RibbonDiagramB.ends U) (RibbonDiagramB.ends V)).hom =
      (A₁ ⊗ₘ A₂) := by
    refine Eq.trans ?_ (RibbonGraphB.Boundary.tensorListIso_append_of_eq signedObj
      (RibbonDiagramB.endObjs_eq_map' U) (RibbonDiagramB.endObjs_eq_map' V)
      (RibbonDiagramB.endObjs_eq_map' (U.tensor V)) rfl rfl)
    exact congrArg (_ ≫ ·) ((congrArg (A₃ ≫ ·) (Category.id_comp _).symm).trans
      (Category.id_comp _).symm)
  have e : (RibbonDiagramB.tensorListAppend (RibbonDiagramB.endObjs U)
      (RibbonDiagramB.endObjs V)).inv =
      (RibbonGraphB.tensorListAppend (RibbonDiagramB.endObjs U)
        (RibbonDiagramB.endObjs V)).hom :=
    ((Iso.comp_hom_eq_id _).1 (RibbonDiagramB.tensorListAppend_comp_tensorListAppend _ _)).symm
  show ((((RibbonDiagramB.rowIso U).inv ⊗ₘ (RibbonDiagramB.rowIso V).inv) ≫
    (RibbonDiagramB.tensorListAppend (RibbonDiagramB.endObjs U)
      (RibbonDiagramB.endObjs V)).inv) ≫ A₃) ≫ _ =
        (((RibbonDiagramB.rowIso U).inv ≫ A₁) ⊗ₘ ((RibbonDiagramB.rowIso V).inv ≫ A₂))
  rw [e, Category.assoc, Category.assoc, ← tensorHom_comp_tensorHom]
  exact congrArg (((RibbonDiagramB.rowIso U).inv ⊗ₘ (RibbonDiagramB.rowIso V).inv) ≫ ·) h

omit [RightRigidCategory C] in
/-- Passive factors on both sides, put in one after the other or at once. -/
theorem whiskerRight_listWhiskerLeft {L : Type*} (o : L → C) (w : List L) {u v : List L}
    (r : List L) (F : listObj o u ⟶ listObj o v) :
    (appIso o (w ++ u) r).hom ≫ listWhiskerLeft o w F ▷ listObj o r ≫
        (appIso o (w ++ v) r).inv =
      (castIso o (List.append_assoc w u r)).hom ≫
        listWhiskerLeft o w ((appIso o u r).hom ≫ F ▷ listObj o r ≫ (appIso o v r).inv) ≫
          (castIso o (List.append_assoc w v r)).inv := by
  induction w with
  | nil => simp [listWhiskerLeft]
  | cons x w ih =>
    have h₁ : (castIso o (List.append_assoc (x :: w) u r)).hom =
        o x ◁ (castIso o (List.append_assoc w u r)).hom :=
      castIso_cons o x (List.append_assoc w u r)
    have h₂ : (castIso o (List.append_assoc (x :: w) v r)).inv =
        o x ◁ (castIso o (List.append_assoc w v r)).inv := by
      rw [castIso_inv, castIso_inv]
      exact castIso_cons o x (List.append_assoc w v r).symm
    have ih' := congrArg (o x ◁ ·) ih
    simp only [MonoidalCategory.whiskerLeft_comp] at ih'
    simp only [h₁, h₂, listWhiskerLeft_cons]
    rw [← ih']
    show (o x ◁ (appIso o (w ++ u) r).hom ≫ (α_ _ _ _).inv) ≫
        (o x ◁ listWhiskerLeft o w F) ▷ listObj o r ≫
          (α_ _ _ _).hom ≫ o x ◁ (appIso o (w ++ v) r).inv = _
    monoidal

/-- A morphism between two juxtaposed rows is, between the products of their entries, the
morphism between passive factors. -/
theorem rowListIso_conj_middle (W U V R : FreeMonoidalCategory (C × Bool))
    (f : RibbonDiagramB.obj U ⟶ RibbonDiagramB.obj V) :
    (rowListIso ((W.tensor U).tensor R)).inv ≫
        (((𝟙 (RibbonDiagramB.obj W) ⊗ₘ f) ⊗ₘ 𝟙 (RibbonDiagramB.obj R) :
          (RibbonDiagramB.obj W ⊗ RibbonDiagramB.obj U) ⊗ RibbonDiagramB.obj R ⟶
            (RibbonDiagramB.obj W ⊗ RibbonDiagramB.obj V) ⊗ RibbonDiagramB.obj R)) ≫
          (rowListIso ((W.tensor V).tensor R)).hom =
      (castIso signedObj (List.append_assoc _ _ _)).hom ≫
        listWhiskerLeft signedObj (RibbonDiagramB.ends W)
          ((appIso signedObj (RibbonDiagramB.ends U) (RibbonDiagramB.ends R)).hom ≫
            ((rowListIso U).inv ≫ f ≫ (rowListIso V).hom) ▷
              listObj signedObj (RibbonDiagramB.ends R) ≫
              (appIso signedObj (RibbonDiagramB.ends V) (RibbonDiagramB.ends R)).inv) ≫
          (castIso signedObj (List.append_assoc _ _ _).symm).hom := by
  have hd : ∀ Z Z' : FreeMonoidalCategory (C × Bool), rowListIso (Z.tensor Z') =
      (rowListIso Z ⊗ᵢ rowListIso Z') ≪≫
        (appIso signedObj (RibbonDiagramB.ends Z) (RibbonDiagramB.ends Z')).symm := fun Z Z' =>
    Iso.ext ((Iso.eq_comp_inv _).2 (rowListIso_tensor Z Z'))
  have key : ∀ {w u v r w' u' v' r' wu wv : C} (eW : w ≅ w') (eU : u ≅ u') (eV : v ≅ v')
      (eR : r ≅ r') (a : wu ≅ w' ⊗ u') (b : wv ≅ w' ⊗ v') (f : u ⟶ v) {T T' : C}
      (P : T ≅ wu ⊗ r') (Q : T' ≅ wv ⊗ r'),
      ((((eW ⊗ᵢ eU) ≪≫ a.symm) ⊗ᵢ eR) ≪≫ P.symm).inv ≫ ((𝟙 w ⊗ₘ f) ⊗ₘ 𝟙 r) ≫
        ((((eW ⊗ᵢ eV) ≪≫ b.symm) ⊗ᵢ eR) ≪≫ Q.symm).hom =
      P.hom ≫ (a.hom ≫ w' ◁ (eU.inv ≫ f ≫ eV.hom) ≫ b.inv) ▷ r' ≫ Q.inv := by
    intros
    simp only [← id_tensorHom, ← tensorHom_id, Iso.trans_inv, Iso.trans_hom, tensorIso_hom,
      tensorIso_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc, tensorHom_comp_tensorHom_assoc,
      Category.id_comp, Iso.inv_hom_id]
  rw [hd (W.tensor U) R, hd (W.tensor V) R, hd W U, hd W V]
  refine (key _ _ _ _ _ _ f _ _).trans ?_
  refine (congrArg (fun Φ => (appIso signedObj _ _).hom ≫ Φ ▷ _ ≫
    (appIso signedObj _ _).inv) (listWhiskerLeft_eq signedObj _ _).symm).trans ?_
  refine (whiskerRight_listWhiskerLeft signedObj (RibbonDiagramB.ends W)
    (RibbonDiagramB.ends R) _).trans ?_
  rw [castIso_inv]

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [Preadditive C]
  [MonoidalPreadditive C] [BraidedCategory C] in
/-- The places of the boundary of a coupon between strands. -/
theorem places_boundary_middle (l a r : List (C × Bool)) :
    places (RibbonDiagramB.boundary (((listRow l).tensor (listRow a)).tensor (listRow r))) =
      (List.ofFn fun i => rowPos l i / 4) ++ ((List.ofFn fun i => 1 / 4 + rowPos a i / 4) ++
        List.ofFn fun i => 1 / 2 + rowPos r i / 2) := by
  show places (((RibbonDiagramB.boundary (listRow l)).tensor
    (RibbonDiagramB.boundary (listRow a))).tensor (RibbonDiagramB.boundary (listRow r))) = _
  simp only [places_tensor, places_boundary_listRow, List.map_append, List.map_ofFn,
    List.append_assoc]
  refine congrArg₂ (· ++ ·) (congrArg List.ofFn (funext fun i => ?_))
    (congrArg₂ (· ++ ·) (congrArg List.ofFn (funext fun i => ?_)) rfl) <;>
    simp only [Function.comp_apply] <;> ring

/-- **A coupon between parallel strands, drawn.** -/
theorem exists_middle (hθ : TensorCat.IsRibbon θ) (l a b r : List (C × Bool))
    (g : tensorList (a.map signedObj) ⟶ tensorList (b.map signedObj)) :
    ∃ (X' Y' : Boundary C) (hX' : X'.IsCentred) (hY' : Y'.IsCentred)
      (eX : X'.colWord = l ++ (a ++ r)) (eY : Y'.colWord = l ++ (b ++ r)) (E : Diagram X' Y'),
      (places X' = (List.ofFn fun i => rowPos l i / 4) ++
        ((List.ofFn fun i => 1 / 4 + rowPos a i / 4) ++
          List.ofFn fun i => 1 / 2 + rowPos r i / 2)) ∧
      (places Y' = (List.ofFn fun i => rowPos l i / 4) ++
        ((List.ofFn fun i => 1 / 4 + rowPos b i / 4) ++
          List.ofFn fun i => 1 / 2 + rowPos r i / 2)) ∧
      (∀ z, z ∈ E.figure.1 ↔
        (∃ i, z ∈ (planarFigure (Icc 0 1) (fun _ => rowPos l i / 4) (l.get i)).1) ∨
        (∃ i, z ∈ (planarFigure (Icc 0 (1 / 3)) (fun h => legShape false (rowPos a i) h / 2)
          (a.get i)).1) ∨
        (∃ i, z ∈ (planarFigure (Icc (2 / 3) 1) (fun h => legShape true (rowPos b i) h / 2)
          (b.get i)).1) ∨
        ∃ i, z ∈ (planarFigure (Icc 0 1) (fun _ => 1 / 2 + rowPos r i / 2) (r.get i)).1) ∧
      E.figure.2 = {(unitSquare.domRestrict fun q => (1 / 2, 5 / 16 + q.1 / 8, 1 / 3 + q.2 / 3),
        Arrow.mk g)} ∧
      planarValue hθ E hX' hY' = (castIso signedObj eX).hom ≫
        listWhiskerLeft signedObj l ((appIso signedObj a r).hom ≫
          ((tensorListIso signedObj a).inv ≫ g ≫ (tensorListIso signedObj b).hom) ▷
            listObj signedObj r ≫ (appIso signedObj b r).inv) ≫
          (castIso signedObj eY).inv := by
  have eo : ∀ w : List (C × Bool), RibbonDiagramB.endObjs (listRow w) = w.map signedObj := fun w =>
    (RibbonDiagramB.endObjs_eq_map' _).trans
      (congrArg (List.map signedObj) (RibbonDiagramB.ends_listRow w))
  let f : RibbonDiagramB.obj (listRow a) ⟶ RibbonDiagramB.obj (listRow b) :=
    (RibbonDiagramB.rowIso (listRow a)).inv ≫ (eqToHom (congrArg tensorList (eo a)) ≫ g ≫
      eqToHom (congrArg tensorList (eo b).symm)) ≫ (RibbonDiagramB.rowIso (listRow b)).hom
  let T := ((RibbonDiagramB.id (listRow l)).tensor
    (RibbonDiagramB.coupon (listRow a) (listRow b) f)).tensor (RibbonDiagramB.id (listRow r))
  obtain ⟨E, hE⟩ := RibbonDiagramB.isDrawn T
  have ew : ∀ w : List (C × Bool), RibbonDiagramB.ends (((listRow l).tensor (listRow w)).tensor
      (listRow r)) = l ++ (w ++ r) := fun w => by
    show (RibbonDiagramB.ends (listRow l) ++ RibbonDiagramB.ends (listRow w)) ++
      RibbonDiagramB.ends (listRow r) = _
    simp only [RibbonDiagramB.ends_listRow, List.append_assoc]
  refine ⟨_, _, RibbonDiagramB.isCentred_boundary _, RibbonDiagramB.isCentred_boundary _,
    (RibbonDiagramB.colWord_boundary _).trans (ew a),
    (RibbonDiagramB.colWord_boundary _).trans (ew b), E, places_boundary_middle l a r,
    places_boundary_middle l b r, fun z => ?_, ?_, ?_⟩
  · rw [hE]
    have e : T.figure = ((RibbonDiagramB.id (listRow l)).tensor
        (RibbonDiagramB.coupon (listRow a) (listRow b) f)).figure.map
          (planarMap (fun _ y => y / 2) fun h => h) ⊔
        (RibbonDiagramB.boundary (listRow r)).cylinder.map
          (planarMap (fun _ y => 1 / 2 + y / 2) fun h => h) := by
      rw [← RibbonDiagramB.tube_lHalf_eq, ← RibbonDiagramB.tube_rHalf_eq]
      rfl
    have hl : ∀ (I : Set ℝ) (p : ℝ → ℝ) (hp : Differentiable ℝ p) (c : C × Bool),
        (planarFigure I p c).map (planarMap (fun _ y => y / 2) fun h => h) =
          planarFigure I (fun h => p h / 2) c := fun I p hp c => by
      rw [RowPicture.map_planarFigure (f' := fun h => p h / 2) (by fun_prop) differentiable_fun_id
        (by simp) hp (hp.div_const 2) fun h => rfl, image_id']
    have hr : ∀ (I : Set ℝ) (p : ℝ → ℝ) (hp : Differentiable ℝ p) (c : C × Bool),
        (planarFigure I p c).map (planarMap (fun _ y => 1 / 2 + y / 2) fun h => h) =
          planarFigure I (fun h => 1 / 2 + p h / 2) c := fun I p hp c => by
      rw [RowPicture.map_planarFigure (f' := fun h => 1 / 2 + p h / 2) (by fun_prop)
        differentiable_fun_id (by simp) hp ((hp.div_const 2).const_add _) fun h => rfl, image_id']
    have hs : ∀ top y, Differentiable ℝ (legShape top y) := fun top y =>
      (RibbonDiagramB.contDiff_legShape top y).differentiable (by simp)
    have e1 := fun j => congrArg Prod.fst (hl (Icc 0 1) (fun _ => rowY (listRow l) j / 2)
      (differentiable_const _) (rowEnd (listRow l) j))
    have e2 := fun j => congrArg Prod.fst (hl (Icc 0 (1 / 3))
      (legShape false (rowY (listRow a) j)) (hs _ _) (rowEnd (listRow a) j))
    have e3 := fun j => congrArg Prod.fst (hl (Icc (2 / 3) 1)
      (legShape true (rowY (listRow b) j)) (hs _ _) (rowEnd (listRow b) j))
    have e4 := fun j => congrArg Prod.fst (hr (Icc 0 1) (fun _ => rowY (listRow r) j)
      (differentiable_const _) (rowEnd (listRow r) j))
    simp only [Figure.map] at e1 e2 e3 e4
    have eS : ((RibbonDiagramB.id (listRow l)).tensor
        (RibbonDiagramB.coupon (listRow a) (listRow b) f)).figure.1 =
        (⋃ j, (planarFigure (Icc 0 1) (fun _ => rowY (listRow l) j / 2)
          (rowEnd (listRow l) j)).1) ∪
        ((⋃ j, (planarFigure (Icc 0 (1 / 3)) (legShape false (rowY (listRow a) j))
          (rowEnd (listRow a) j)).1) ∪
        ⋃ j, (planarFigure (Icc (2 / 3) 1) (legShape true (rowY (listRow b) j))
          (rowEnd (listRow b) j)).1) := by
      ext w
      simp only [RibbonDiagramB.mem_figure_id_tensor_coupon_iff, mem_union, mem_iUnion]
    have eR : (RibbonDiagramB.boundary (listRow r)).cylinder.1 =
        ⋃ j, (planarFigure (Icc 0 1) (fun _ => rowY (listRow r) j) (rowEnd (listRow r) j)).1 := by
      ext w
      simp only [RibbonDiagramB.mem_cylinder_boundary_iff, mem_iUnion]
      rfl
    rw [e]
    simp only [Prod.fst_sup, sup_eq_union, Figure.map, eS, eR, image_union, image_iUnion, e1, e2,
      e3, e4, mem_union, mem_iUnion, or_assoc]
    refine or_congr ?_ (or_congr ?_ (or_congr ?_ ?_))
    · refine (RowPicture.exists_rowY_iff l (p := fun y c =>
        z ∈ (planarFigure (Icc 0 1) (fun _ => y / 2 / 2) c).1)).trans ?_
      simp only [div_div]
      norm_num
    · exact RowPicture.exists_rowY_iff a (p := fun y c =>
        z ∈ (planarFigure (Icc 0 (1 / 3)) (fun h => legShape false y h / 2) c).1)
    · exact RowPicture.exists_rowY_iff b (p := fun y c =>
        z ∈ (planarFigure (Icc (2 / 3) 1) (fun h => legShape true y h / 2) c).1)
    · exact RowPicture.exists_rowY_iff r (p := fun y c =>
        z ∈ (planarFigure (Icc 0 1) (fun _ => 1 / 2 + y / 2) c).1)
  · rw [hE]
    have e : T.figure.2 = (fun w => ((Block.tube fun _ => Block.lHalf) ∘ w.1, w.2)) ''
        ((RibbonDiagramB.id (listRow l)).tensor
          (RibbonDiagramB.coupon (listRow a) (listRow b) f)).figure.2 ∪
        (fun w => ((Block.tube fun _ => Block.rHalf) ∘ w.1, w.2)) ''
          (RibbonDiagramB.boundary (listRow r)).cylinder.2 := rfl
    rw [e, RibbonDiagramB.figure_id_tensor_coupon_snd, RibbonDiagramB.tube_lHalf_eq,
      show (RibbonDiagramB.boundary (listRow r)).cylinder.2 = ∅ from rfl, image_empty, union_empty,
      image_singleton]
    refine congrArg _ (Prod.ext (funext fun q => ?_) ?_)
    · simp only [Function.comp_apply, domRestrict_apply, planarMap]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      ring
    · simp only [f, Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
      exact Arrow.ext (congrArg tensorList (eo a)) (congrArg tensorList (eo b))
        (by simp)
  · have hv := RibbonDiagramB.hasValue_presentedVal hθ T E hE
    have hx : ∀ Z : FreeMonoidalCategory (C × Bool),
        (RibbonDiagramB.boundary Z).evalObjIso.inv ≫ (RibbonDiagramB.rowEval Z).hom =
          (castIso signedObj (RibbonDiagramB.colWord_boundary Z)).hom ≫ (rowListIso Z).inv :=
      fun Z => by
        rw [Iso.inv_comp_eq, ← Category.assoc, RibbonDiagramB.evalObjIso_comp_castIso]
        simp
    have hy : ∀ Z : FreeMonoidalCategory (C × Bool),
        (RibbonDiagramB.rowEval Z).inv ≫ (RibbonDiagramB.boundary Z).evalObjIso.hom =
          (rowListIso Z).hom ≫ (castIso signedObj (RibbonDiagramB.colWord_boundary Z)).inv :=
      fun Z => by
        rw [Iso.inv_comp_eq, ← Category.assoc, ← RibbonDiagramB.evalObjIso_comp_castIso]
        simp
    have hf : (rowListIso (listRow a)).inv ≫ f ≫ (rowListIso (listRow b)).hom =
        (castIso signedObj (RibbonDiagramB.ends_listRow a)).hom ≫
          ((tensorListIso signedObj a).inv ≫ g ≫ (tensorListIso signedObj b).hom) ≫
            (castIso signedObj (RibbonDiagramB.ends_listRow b)).inv := by
      have key : ∀ {L L' : List C} {w w' x x' : List (C × Bool)} (h₁ : L = w'.map signedObj)
          (h₂ : L' = x'.map signedObj) (hw : w' = w) (hx : x' = x)
          (g : tensorList (w.map signedObj) ⟶ tensorList (x.map signedObj))
          (p : L = w.map signedObj) (q : x.map signedObj = L'),
          ((tensorListIso signedObj w').inv ≫ eqToHom (congrArg tensorList h₁.symm)) ≫
              (eqToHom (congrArg tensorList p) ≫ g ≫ eqToHom (congrArg tensorList q)) ≫
            (eqToHom (congrArg tensorList h₂) ≫ (tensorListIso signedObj x').hom) =
            (castIso signedObj hw).hom ≫
              ((tensorListIso signedObj w).inv ≫ g ≫ (tensorListIso signedObj x).hom) ≫
                (castIso signedObj hx).inv := by
        intros
        subst_vars
        simp
      refine Eq.trans ?_ (key (RibbonDiagramB.endObjs_eq_map' (listRow a))
        (RibbonDiagramB.endObjs_eq_map' (listRow b)) (RibbonDiagramB.ends_listRow a)
        (RibbonDiagramB.ends_listRow b) g (eo a) (eo b).symm)
      simp only [f, rowListIso, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom,
        eqToIso.hom, eqToIso.inv, Category.assoc, Iso.hom_inv_id_assoc]
    have cast_middle : ∀ {l' a' b' r' : List (C × Bool)} (el : l' = l) (ea : a' = a) (eb : b' = b)
        (er : r' = r) (G : listObj signedObj a ⟶ listObj signedObj b)
        {VX VY : List (C × Bool)} (hx : VX = l' ++ (a' ++ r')) (hy : VY = l' ++ (b' ++ r'))
        (kx : VX = l ++ (a ++ r)) (ky : VY = l ++ (b ++ r)),
        (castIso signedObj hx).hom ≫ listWhiskerLeft signedObj l'
            ((appIso signedObj a' r').hom ≫ ((castIso signedObj ea).hom ≫ G ≫
              (castIso signedObj eb).inv) ▷ listObj signedObj r' ≫
                (appIso signedObj b' r').inv) ≫ (castIso signedObj hy).inv =
          (castIso signedObj kx).hom ≫ listWhiskerLeft signedObj l
            ((appIso signedObj a r).hom ≫ G ▷ listObj signedObj r ≫
              (appIso signedObj b r).inv) ≫ (castIso signedObj ky).inv := by
      intros
      subst_vars
      simp
    have hm := rowListIso_conj_middle (listRow l) (listRow a) (listRow b) (listRow r) f
    rw [hf] at hm
    refine Eq.trans ?_ (cast_middle (RibbonDiagramB.ends_listRow l)
      (RibbonDiagramB.ends_listRow a) (RibbonDiagramB.ends_listRow b)
      (RibbonDiagramB.ends_listRow r) _
      ((RibbonDiagramB.colWord_boundary _).trans (List.append_assoc _ _ _))
      ((RibbonDiagramB.colWord_boundary _).trans (List.append_assoc _ _ _)) _ _)
    have glue : ∀ {A A' B B' P Q L M N N' : C} (i : A ⟶ A') (e : A' ⟶ P) (m : P ⟶ Q)
        (e' : Q ⟶ B') (j : B' ⟶ B) (c : A ⟶ L) (ri : L ⟶ P) (ro : Q ⟶ M) (c' : M ⟶ B)
        (d : L ⟶ N) (n : N ⟶ N') (d' : N' ⟶ M), i ≫ e = c ≫ ri → e' ≫ j = ro ≫ c' →
        ri ≫ m ≫ ro = d ≫ n ≫ d' →
        i ≫ (e ≫ m ≫ e') ≫ j = (c ≫ d) ≫ n ≫ d' ≫ c' := by
      intro _ _ _ _ _ _ _ _ _ _ i e m e' j c ri ro c' d n d' h₁ h₂ h₃
      rw [Category.assoc, Category.assoc, h₂, reassoc_of% h₁, reassoc_of% h₃, Category.assoc]
    refine (congrArg (fun Φ => _ ≫ Φ ≫ _) hv).trans
      ((glue _ _ _ _ _ _ _ _ _ _ _ _ (hx _) (hy _) hm).trans ?_)
    refine congrArg₂ (· ≫ ·) (castIso_hom_trans signedObj _ _) (congrArg (_ ≫ ·) ?_)
    rw [castIso_inv, castIso_inv]
    exact castIso_hom_trans signedObj _ _

end DefectTQFT.FrobeniusNetwork

end
