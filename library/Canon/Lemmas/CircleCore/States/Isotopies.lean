/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Fillings.Isotopy
import Canon.Lemmas.CircleCore.States.SurfaceStacks
import Canon.Lemmas.CircleCore.States.SurfaceValues

/-!
# Values of moving states

When a surface moves together with a state on it, the state on the circles at its lower end and the
one on the bounding circle stay the same. So their values are compared in the same way by the
surface in all its positions.

## Main definitions and results

* `AdditionalLemmas.CircleCore.IsMovingState`: a surface that moves with a state.
* `AdditionalLemmas.CircleCore.movingLabel`: the path of sheets over the surface with the state.
* `AdditionalLemmas.CircleCore.levelAt_eq_of_isMovingState`: the values at the ends of the surface are
  compared in the same way in all positions.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherBord
  HigherCat HigherCat.NUpleSimplicialSpace HigherFusion Set
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}
  {x : (R.obj (1 : ℕ)).Obj}

/-- A vertex of an interval. -/
theorem intervalVertex_eq_map (k : Fin 2) :
    intervalVertex k = SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ k) := by
  refine SSet.yonedaEquiv.injective ?_
  rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_map]
  refine SSet.stdSimplex.objEquiv.injective ?_
  ext j : 3
  rfl

/-- The vertices of a path of objects. -/
theorem const_map_comp_simplexMap {X : NUpleSimplicialSpace.{0} 1}
    (t : (X.obj (op (zeroIndex 1))) _⦋1⦌) (k : Fin 2) :
    (Functor.const _).map (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ k)) ≫
      simplexMap X t = constHom ((X.obj _).δ k.rev t) _ := by
  have e : SimplexCategory.const ⦋0⦌ ⦋1⦌ k = SimplexCategory.δ k.rev := by
    fin_cases k <;> ext j : 3 <;> fin_cases j <;> rfl
  rw [e]
  exact intervalEnd_comp_edgeHom k.rev t

section Points

variable {W Y : NUpleSimplicialSpace.{0} 1} {C : Type*} (F : SimplexFamily C W Y)

theorem simplexPoint_app_zeroIndex (w : W.Obj) (l : ℕ) :
    (simplexPoint w l).app (op (zeroIndex 1)) = lift (𝟙 _) (SSet.const w) := by
  have h : toZero (zeroIndex 1) = 𝟙 _ := hom_zeroIndex_ext _ _
  change lift (𝟙 _) (SSet.const ((W.map (toZero (zeroIndex 1)).op).app _ w)) = _
  rw [h, op_id, W.map_id]
  rfl

theorem simplexPoint_comp_map (c c' : C) (w : W.Obj) :
    (simplexPoint w 1 ≫ F.map ![c, c']).app (op (zeroIndex 1)) = F.pathAt c c' w :=
  congrArg (· ≫ _) (simplexPoint_app_zeroIndex w 1)

theorem simplexPoint_comp_map_const (c : C) (w : W.Obj) :
    (simplexPoint w 0 ≫ F.map fun _ => c).app (op (zeroIndex 1)) =
      SSet.const (objMap (F.obj c) w) := by
  refine (congrArg (· ≫ _) (simplexPoint_app_zeroIndex w 0)).trans
    (Eq.trans ?_ (SSet.const_comp w ((F.obj c).app _)))
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · simp

end Points

/-- A straight path between two points gives the isomorphism of their values. -/
theorem SimplexCover.pathHom_eq_iso {I V : Type*} {W Y : NUpleSimplicialSpace.{0} 1}
    {S : SimplexCover I V W Y} {i j : I} {c c' : S.carrier i} {d : S.carrier j}
    (hd : (c' : V) = d) {w : W.Obj} {γ : Δ[1] ⟶ Y.obj (op (zeroIndex 1))}
    (hγ : γ = (S.family i).pathAt c c' w) {y y' : Y.Obj} (g : objMap ((S.family i).obj c) w = y)
    (g' : objMap ((S.family j).obj d) w = y') (e : intervalVertex 0 ≫ γ = SSet.const y)
    (e' : intervalVertex 1 ≫ γ = SSet.const y') :
    pathHom (X := Y) γ e e' = (SimplexCover.iso g g').hom := by
  have h : objMap ((S.family i).obj c') w = y' := objMap_eq hd.symm g'
  rw [iso_eq g g' hd h, SimplexFamily.isoAt_self]
  exact (pathHom_congr hγ e e').trans (Category.comp_id _).symm

/-- The isomorphism that a path of objects gives. -/
def pathIso {Y : NUpleSimplicialSpace.{0} 1} {γ : Δ[1] ⟶ Y.obj (op (zeroIndex 1))} {y y' : Y.Obj}
    (e : intervalVertex 0 ≫ γ = SSet.const y) (e' : intervalVertex 1 ≫ γ = SSet.const y') :
    hoCat.mk y ≅ hoCat.mk y' :=
  @asIso _ _ _ _ (pathHom γ e e') (isIso_pathHom _ _ _)

/-- A path of objects whose image is straight. -/
theorem SimplexCover.heq_map_pathIso {I V : Type*} {W Y Y' : NUpleSimplicialSpace.{0} 1}
    {S : SimplexCover I V W Y} {i j : I} {c c' : S.carrier i} {d : S.carrier j}
    (hd : (c' : V) = d) {w : W.Obj} (g : Y' ⟶ Y) {γ : Δ[1] ⟶ Y'.obj (op (zeroIndex 1))}
    {y y' : Y'.Obj} (e : intervalVertex 0 ≫ γ = SSet.const y)
    (e' : intervalVertex 1 ≫ γ = SSet.const y')
    (hγ : γ ≫ g.app (op (zeroIndex 1)) = (S.family i).pathAt c c' w)
    (h : objMap g y = objMap ((S.family i).obj c) w)
    (h' : objMap g y' = objMap ((S.family j).obj d) w) :
    HEq ((hoCat.map g).map (pathIso e e').hom) (iso (c := c) (d := d) (w := w) rfl rfl).hom := by
  have key {z z' : Y.Obj} (k : objMap ((S.family i).obj c) w = z)
      (k' : objMap ((S.family j).obj d) w = z') :
      HEq (iso k k').hom (iso (c := c) (d := d) (w := w) rfl rfl).hom := by
    subst k k'
    rfl
  have h₁ {k} {z : Y'.Obj} (hz : intervalVertex k ≫ γ = SSet.const z) :
      intervalVertex k ≫ γ ≫ g.app (op (zeroIndex 1)) = SSet.const (objMap g z) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hz).trans (SSet.const_comp _ _))
  exact (heq_of_eq ((map_pathHom g γ e e' (h₁ e) (h₁ e')).trans
    (pathHom_eq_iso hd hγ h.symm h'.symm (h₁ e) (h₁ e')))).trans (key _ _)

/-- A path of labels that is straight without the level `i`. -/
theorem SheetOver.heq_map_pathIso {b : ℕ} (h : IsAdapted f x) {s s₁ : (Discs.Bord 1 (b + 1)).Obj}
    {s' : (Discs.Bord 1 b).Obj} {i : Fin (b + 2)}
    {hs : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ i)) s = s'}
    {hs₁ : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ i)) s₁ = s'} (e : SheetOver s)
    (e₁ : SheetOver s₁) {T : (Fill f s).Obj} {T₁ : (Fill f s₁).Obj} {t : (Fill f s').Obj}
    (ht : objMap (Fill.face f i hs) T = t) (ht₁ : objMap (Fill.face f i hs₁) T₁ = t)
    {γ : Δ[1] ⟶ ((labelledWells (b + 1)).space x ⦋1⦌).obj (op (zeroIndex 1))}
    (hγ₀ : intervalVertex 0 ≫ γ = SSet.const (objMap (e.label h) T))
    (hγ₁ : intervalVertex 1 ≫ γ = SSet.const (objMap (e₁.label h) T₁))
    (c : (e.face hs).1.Sheets) (hc : c.1 = (e₁.face hs₁).2.1)
    (hγ : γ ≫ (labelledWells.face i).app (op (zeroIndex 1)) =
      ((h.cover s').family (e.face hs).1).pathAt (e.face hs).2 c t) :
    HEq ((hoCat.map (labelledWells.face i)).map (pathIso hγ₀ hγ₁).hom)
      ((e.face hs).changeAt h (e₁.face hs₁) t).hom := by
  have key := SimplexCover.heq_map_pathIso (S := h.cover s') (c := (e.face hs).2) hc
    (labelledWells.face i) hγ₀ hγ₁ hγ (e.objMap_label h hs ht) (e₁.objMap_label h hs₁ ht₁)
  unfold SheetOver.label at key
  unfold SheetOver.changeAt SheetOver.label
  with_reducible exact key

/-- **Values along surfaces whose labels are joined by a path** that is straight at both ends. -/
theorem SheetOver.levelAt_of_path (h : IsAdapted f x) {B : Type*} [Category* B]
    (F : hoCat (strictGrids x ⦋1⦌ ⦋1⦌) ⥤ B) {s s' : (Discs.Bord 1 1).Obj}
    {s₀ s₁ : (Discs.Bord 1 0).Obj}
    (h₀ : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ 0)) s = s₀)
    (h₁ : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ 1)) s = s₁)
    (h₀' : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ 0)) s' = s₀)
    (h₁' : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ 1)) s' = s₁)
    (e : SheetOver s) (e' : SheetOver s') (e₀ : SheetOver s₀) (e₁ : SheetOver s₁)
    {T : (Fill f s).Obj} {T' : (Fill f s').Obj} {t₀ : (Fill f s₀).Obj} {t₁ : (Fill f s₁).Obj}
    (ht₀ : objMap (Fill.face f 0 h₀) T = t₀) (ht₁ : objMap (Fill.face f 1 h₁) T = t₁)
    (ht₀' : objMap (Fill.face f 0 h₀') T' = t₀) (ht₁' : objMap (Fill.face f 1 h₁') T' = t₁)
    {γ : Δ[1] ⟶ ((labelledWells 1).space x ⦋1⦌).obj (op (zeroIndex 1))}
    (hγ : intervalVertex 0 ≫ γ = SSet.const (objMap (e.label h) T))
    (hγ' : intervalVertex 1 ≫ γ = SSet.const (objMap (e'.label h) T'))
    (c : (e.face h₀).1.Sheets) (hc : c.1 = (e'.face h₀').2.1)
    (hγ₀ : γ ≫ (labelledWells.face 0).app (op (zeroIndex 1)) =
      ((h.cover s₀).family (e.face h₀).1).pathAt (e.face h₀).2 c t₀)
    (d : (e.face h₁).1.Sheets) (hd : d.1 = (e'.face h₁').2.1)
    (hγ₁ : γ ≫ (labelledWells.face 1).app (op (zeroIndex 1)) =
      ((h.cover s₁).family (e.face h₁).1).pathAt (e.face h₁).2 d t₁) :
    e.levelAt h F h₀ h₁ e₀ e₁ T ht₀ ht₁ = e'.levelAt h F h₀' h₁' e₀ e₁ T' ht₀' ht₁' := by
  refine levelAt_of_map h F h₀ h₁ e e₀ e₁ ht₀ ht₁ h₀' h₁' e' ht₀' ht₁' (pathIso hγ hγ') ?_ ?_
  · with_reducible exact heq_map_pathIso (b := 0) h e e' ht₀ ht₀' hγ hγ' c hc hγ₀
  · with_reducible exact heq_map_pathIso (b := 0) h e e' ht₁ ht₁' hγ hγ' d hd hγ₁

section Labels

open Discs.SurfaceFamily

variable {P : Discs.SurfaceFamily 1} {s : Fin 2 → (Discs.Bord 1 1).Obj}

variable (P) in
/-- The path `t` of states over the moving surface `P` runs from `w 0` to `w 1` and does not move
the states at the ends of the surface. -/
structure IsMovingState (w : ∀ k, (Fill f (s k)).Obj)
    (t : (((grids R).obj ((1 : ℕ), op ⦋1⦌, op ⦋2⦌)).obj (op (zeroIndex 1))) _⦋1⦌) : Prop where
  vertex : ∀ k : Fin 2, (((grids R).obj _).obj _).δ k.rev t = (w k).1
  upper : ((gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ (0 : Fin 3))).app _).app _ t =
    (((gridsHom f).app _).app _).app _ P.bordism
  face : ∀ i : Fin 2, ((gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ i.succ)).app _).app _ t ∈
      SSet.degenerate _ 1 ∧
    ((gridsMap (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 _)).app _).app _ t ∈
      (unitCells R _ _).obj _

namespace IsMovingState

variable {w : ∀ k, (Fill f (s k)).Obj}
  {t : (((grids R).obj ((1 : ℕ), op ⦋1⦌, op ⦋2⦌)).obj (op (zeroIndex 1))) _⦋1⦌}
  (ht : IsMovingState P w t)

include ht in
/-- A face where the states do not move. -/
theorem simplexMap_comp {j} (g : (grids R).obj ((1 : ℕ), op ⦋1⦌, op ⦋2⦌) ⟶ (grids R).obj j)
    (hg : (g.app _).app _ t ∈ SSet.degenerate _ 1) :
    simplexMap _ t ≫ g = constHom (objMap (fillingsι _ ≫ g) (w 0)) _ := by
  refine (CircleCore.simplexMap_comp _ _).trans
    ((edgeHom_eq_constHom hg).trans (congrArg (constHom · _) ?_))
  refine (NatTrans.naturality_apply (g.app _) (SimplexCategory.δ (1 : Fin 2)).op t).symm.trans ?_
  exact congrArg ((g.app _).app _) (ht.vertex 0)

variable (h₀ : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L))

/-- The path of states below the moving surface. -/
def states : States x 1 1
    (cellMap f (Stack.Motion.bordism (C := P.motion 0) (M := P.height) P.height_mem)) where
  cell := simplexMap _ t
  upper := (CircleCore.simplexMap_comp _ _).trans
    (congrArg (simplexMap _) (ht.upper.trans (by rw [P.bordism_motion 0])))
  low := by
    let J (n : SimplexCategory) : SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ :=
      ((1 : ℕ), op ⦋1⦌, op n)
    let p : J ⦋2⦌ ⟶ J ⦋1⦌ := 𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.δ (2 : Fin 3)).op
    let q : J ⦋1⦌ ⟶ J ⦋0⦌ := 𝟙 _ ×ₘ 𝟙 _ ×ₘ vertices 1 0
    have e : p ≫ q = 𝟙 _ ×ₘ 𝟙 _ ×ₘ vertices 2 0 :=
      Prod.ext (Category.id_comp _) (Prod.ext (Category.id_comp _)
        (congrArg Quiver.Hom.op (SimplexCategory.Hom.ext _ _ rfl)))
    have e' := (congrArg (grids R).map e).symm.trans ((grids R).map_comp p q)
    refine (congrArg (simplexMap _ t ≫ ·) e').trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (ht.simplexMap_comp ((grids R).map p) (ht.face 1).1)).trans
        ((constHom_comp _ _).trans ((congrArg (constHom · _) ?_).trans
          (constAt_collapse h₀ _ _)))))
    exact (congrArg (fun g => objMap (fillingsι _ ≫ g) (w 0)) e').symm.trans
      ((congrArg (fun g => objMap g (w 0)) (fillingsι_row (exists_unique_of_subsingleton x h₀)
        _)).trans (objMap_constHom _ (w 0)))
  wall v := by
    obtain ⟨i, rfl⟩ : ∃ i, v = SimplexCategory.const ⦋0⦌ ⦋1⦌ i := ⟨v.toOrderHom 0, by
      ext j : 3
      obtain rfl := Fin.fin_one_eq_zero j
      rfl⟩
    exact (CircleCore.simplexMap_comp _ _).trans ((edgeHom_eq_unit
      (exists_unique_of_subsingleton x h₀) (ht.face i).2).trans (constAt_collapse h₀ _ _))

end IsMovingState

variable (hs : ∀ k, (P.colouring k).bordism 0 = s k)

/-- The ends of a moving surface as surfaces of a height. -/
def movingChart (k : Fin 2) : Chart (s k) where
  stack := P.stack k
  colouring := P.colouring k
  bordism_eq := hs k
  ground := (P.colouring k).wholePlate

variable {w : ∀ k, (Fill f (s k)).Obj}
  {t : (((grids R).obj ((1 : ℕ), op ⦋1⦌, op ⦋2⦌)).obj (op (zeroIndex 1))) _⦋1⦌}
  (ht : IsMovingState P w t) (h₀ : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L)) {N : ℕ}
  (hf : IsConstantOnSheets f x) (hc : IsConstantOnClusters f N) (hN : 1 ≤ N)
  (v : ∀ k, (movingChart hs k).Sheets)
  (hv : ∀ k, ∀ q ∈ innerPlate, (v k).1.2 q = P.height k q)

/-- The pits of the sheets over a moving surface. -/
abbrev movingSite (P : Discs.SurfaceFamily 1) : Site 1 :=
  (P.colouring 0).site fun _ => 𝟙 ⦋1⦌

theorem innerPlate_subset_pit : innerPlate ⊆ (movingSite P).pit ∧
    innerPlate ⊆ (movingSite P).left (Fin.last 1) ∧ innerPlate ⊆ (movingSite P).right 0 := by
  have hK (q) (hq : q ∈ innerPlate) : q ∈ plate := interior_subset (innerPlate_subset hq)
  exact ⟨fun q hq => mem_iUnion.2 ⟨0, hK q hq⟩, fun q hq => mem_iUnion₂.2 ⟨0, rfl, hK q hq⟩,
    fun q hq => mem_iUnion₂.2 ⟨0, rfl, hK q hq⟩⟩

/-- The sheets over the ends of a moving surface. -/
def movingSheet (k : Fin 2) : ((P.motion 0).over (movingSite P)).space.carrier :=
  ⟨(v k).1, Stack.Motion.isSurface_over (C := P.motion 0) (Z' := P.stack k) rfl (P.height_mem k)
    (v k).2 (hv k)⟩

/-- **The path of labels along a moving surface** with a state. -/
def movingLabel : (Functor.const _).obj Δ[1] ⟶ (labelledWells 1).space x ⦋1⦌ :=
  Stack.Motion.label (ht.states h₀) hf hc hN innerPlate_subset_pit.1 innerPlate_subset_pit.2.1
    innerPlate_subset_pit.2.2 (movingSheet hs v hv) hv

theorem vertex_comp_movingLabel (k : Fin 2) :
    intervalVertex k ≫ (movingLabel hs ht h₀ hf hc hN v hv).app (op (zeroIndex 1)) = SSet.const
      (objMap (((sheetCover h₀ hf hc hN (s k)).family (movingChart hs k)).obj (v k)) (w k)) := by
  have h := Stack.Motion.vertex_label h₀ hf hc hN (hs k) (w k) (i := k) (M := P.height) rfl
    (ht.states h₀) (X := movingSite P) rfl innerPlate_subset_pit.1 innerPlate_subset_pit.2.1
    innerPlate_subset_pit.2.2 (movingSheet hs v hv) hv (v := v k) rfl
    ((const_map_comp_simplexMap t k).trans (congrArg (constHom · _) (ht.vertex k)))
  exact (congrArg (· ≫ _) (intervalVertex_eq_map k)).trans
    ((congrArg (fun g => g.app (op (zeroIndex 1))) h).trans (simplexPoint_comp_map_const _ _ _))

section Face

variable (i : Fin 2) {s' : (Discs.Bord 1 0).Obj}
  (h : ∀ k, objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ i)) (s k) = s')

/-- The sheets over the ends of a moving surface lie over the same surface at a fixed level. -/
def movingFaceSheet (k : Fin 2) : ((movingChart hs 0).face i (h 0)).Sheets := by
  let c (k : Fin 2) : Chart s' := (movingChart hs k).face i (h k)
  let d := (movingChart hs k).faceSheet i (h k) (v k)
  have hd : ((c k).stack.over ((c k).colouring.site (fun _ => 𝟙 ⦋1⦌) (c k).ground)).IsSurface d.1 :=
    d.2
  exact ⟨d.1, Colouring.isSurface_of_subset (Y := (c k).colouring) (Y' := (c 0).colouring)
    ((c k).bordism_eq.trans (c 0).bordism_eq.symm) (fun _ => subset_rfl) (G := (c k).ground)
    (G' := (c 0).ground) subset_rfl hd ⟨hd.lt, hd.mono, hd.left, hd.right⟩⟩

theorem movingLabel_comp_face {w' : (Fill f s').Obj}
    (hw' : objMap (Fill.face f i (h 0)) (w 0) = w') :
    movingLabel hs ht h₀ hf hc hN v hv ≫ labelledWells.face i = simplexPoint w' 1 ≫
      ((sheetCover h₀ hf hc hN s').family ((movingChart hs 0).face i (h 0))).map
        (movingFaceSheet hs v i h) := by
  refine Stack.Motion.label_face h₀ hf hc hN ((movingChart hs 0).face i (h 0)).bordism_eq w'
    (ht.states h₀) (X := movingSite P) rfl innerPlate_subset_pit.1 innerPlate_subset_pit.2.1
    innerPlate_subset_pit.2.2 (movingSheet hs v hv) hv i
    (fun k => (movingChart hs k).faceSheet_val i (h k) (v k))
    (fun r q t ht => eq_iff_of_mem (Stack.Motion.sum_mem (C := P.motion 0) P.height_mem r)
      (P.height_mem 0) (i.succAbove 0) (Ioo_subset_Icc_self ht) q) ?_
  refine (ht.simplexMap_comp _ (ht.face i).1).trans
    (congrArg (constHom · _) ?_)
  exact (congrArg (fun g => objMap g (w 0)) (face_comp_fillingsι i (h 0)).symm).trans
    (congrArg (objMap (fillingsι _)) hw')

/-- **At its fixed ends the path of labels is straight.** -/
theorem movingLabel_app_comp_face {w' : (Fill f s').Obj}
    (hw' : objMap (Fill.face f i (h 0)) (w 0) = w') :
    (movingLabel hs ht h₀ hf hc hN v hv).app (op (zeroIndex 1)) ≫
        (labelledWells.face i).app (op (zeroIndex 1)) =
      ((sheetCover h₀ hf hc hN s').family ((movingChart hs 0).face i (h 0))).pathAt
        (movingFaceSheet hs v i h 0) (movingFaceSheet hs v i h 1) w' := by
  let F := (sheetCover h₀ hf hc hN s').family ((movingChart hs 0).face i (h 0))
  have hF : F.map (movingFaceSheet hs v i h) =
      F.map ![movingFaceSheet hs v i h 0, movingFaceSheet hs v i h 1] :=
    congrArg F.map (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  exact (congrArg (fun g => g.app (op (zeroIndex 1)))
    ((movingLabel_comp_face hs ht h₀ hf hc hN v hv i h hw').trans
      (congrArg (simplexPoint w' 1 ≫ ·) hF))).trans (simplexPoint_comp_map F _ _ w')

end Face

section Value

variable (h : IsAdapted f x)

open SheetOver

include hs ht in
/-- **The value of a state does not change when the surface moves** with the state. -/
theorem levelAt_eq_of_isMovingState {B : Type*} [Category* B]
    (F : hoCat (strictGrids x ⦋1⦌ ⦋1⦌) ⥤ B) {s₀ s₁ : (Discs.Bord 1 0).Obj}
    (h₀ : ∀ k, objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ 0)) (s k) = s₀)
    (h₁ : ∀ k, objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ 1)) (s k) = s₁)
    (e : ∀ k, SheetOver (s k)) (e₀ : SheetOver s₀) (e₁ : SheetOver s₁)
    {t₀ : (Fill f s₀).Obj} {t₁ : (Fill f s₁).Obj}
    (ht₀ : ∀ k, objMap (Fill.face f 0 (h₀ k)) (w k) = t₀)
    (ht₁ : ∀ k, objMap (Fill.face f 1 (h₁ k)) (w k) = t₁) :
    (e 0).levelAt h F (h₀ 0) (h₁ 0) e₀ e₁ (w 0) (ht₀ 0) (ht₁ 0) =
      (e 1).levelAt h F (h₀ 1) (h₁ 1) e₀ e₁ (w 1) (ht₀ 1) (ht₁ 1) := by
  choose v hv using fun k => P.exists_sheet k
  let c (k : Fin 2) : SheetOver (s k) := ⟨movingChart hs k, v k⟩
  rw [(e 0).levelAt_eq h F (h₀ 0) (h₁ 0) (c 0), (e 1).levelAt_eq h F (h₀ 1) (h₁ 1) (c 1)]
  have hN : 1 ≤ 3 := by norm_num
  let γ := (movingLabel hs ht h.target.point h.sheets h.clusters hN v hv).app (op (zeroIndex 1))
  have hγ (k) : intervalVertex k ≫ γ = SSet.const (objMap ((c k).label h) (w k)) :=
    vertex_comp_movingLabel hs ht h.target.point h.sheets h.clusters hN v hv k
  exact levelAt_of_path h F (h₀ 0) (h₁ 0) (h₀ 1) (h₁ 1) (c 0) (c 1) e₀ e₁ (ht₀ 0) (ht₁ 0) (ht₀ 1)
    (ht₁ 1) (hγ 0) (hγ 1) (movingFaceSheet hs v 0 h₀ 1) rfl
    (movingLabel_app_comp_face hs ht h.target.point h.sheets h.clusters hN v hv 0 h₀ (ht₀ 0))
    (movingFaceSheet hs v 1 h₁ 1) rfl
    (movingLabel_app_comp_face hs ht h.target.point h.sheets h.clusters hN v hv 1 h₁ (ht₁ 0))

end Value

end Labels

end AdditionalLemmas.CircleCore

end
