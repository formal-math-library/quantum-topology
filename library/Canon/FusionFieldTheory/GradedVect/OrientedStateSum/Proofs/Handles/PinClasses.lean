/-
Pins which differ by homotopies of their paths, and the classes of moved pins.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.PinnedMoves
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.RowTransport
import Canon.FusionFieldTheory.Proofs.Powers.NerveMaps
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SquareTriangle

/-!
# Pins up to homotopy

Two choices of pins of one simplex with the same marks and homotopic paths are joined by a path of
pinned simplices over the constant path, constant on every face at whose vertices they agree.  A
pin moved along a path of simplices is, up to homotopy, the inverse of the path of the vertex
followed by the pin, so it depends on the classes of the two paths alone.

## Main results

* `HigherCat.exists_square_of_pathArrow_eq`: homotopic paths bound a square.
* `HigherCat.Bridge.exists_pinsPath`: **homotopic pins are joined by a path.**
* `HigherCat.Bridge.pathArrow_path_eq_of_moves`: **moved pins depend on classes alone.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (lift fst snd)
open Canon.PathGroupoid (cls cls_comp cls_surjective nonempty_compStruct)

noncomputable section

namespace HigherCat

variable {K : SSet.{0}} [SSet.KanComplex K]

/-- An end of the parameter as a section of the projection. -/
theorem whiskerLeft_intervalVertex_eq (i : Fin 2) :
    Δ[1] ◁ intervalVertex i = fst (Δ[1] : SSet.{0}) Δ[0] ≫
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
    simp [intervalVertex, SSet.comp_const]

omit [SSet.KanComplex K] in
/-- A path constant in the parameter is constant at an end. -/
theorem incl_fst_comp {x : K _⦋0⦌} (i : Fin 2) (R : Δ[1] ⟶ K)
    (h : intervalVertex i ≫ R = SSet.const x) :
    pathSpace.incl Δ[1] i ≫ fst _ _ ≫ R = SSet.const x := by
  rw [← Category.assoc, show pathSpace.incl (Δ[1] : SSet.{0}) i ≫ fst _ _ =
    SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ intervalVertex i by
      simp [pathSpace.incl, intervalVertex, SSet.comp_const], Category.assoc, h, SSet.comp_const]

/-- Paths with the same ends and one arrow are two opposite sides of a square with the other two
sides constant. -/
theorem exists_square_of_pathArrow_eq {x y : K _⦋0⦌} (P Q : Δ[1] ⟶ K)
    (hP₀ : intervalVertex 0 ≫ P = SSet.const x) (hP₁ : intervalVertex 1 ≫ P = SSet.const y)
    (hQ₀ : intervalVertex 0 ≫ Q = SSet.const x) (hQ₁ : intervalVertex 1 ≫ Q = SSet.const y)
    (h : pathArrow P = pathArrow Q) :
    ∃ F : Δ[1] ⊗ Δ[1] ⟶ K, pathSpace.incl Δ[1] 0 ≫ F = SSet.const x ∧
      pathSpace.incl Δ[1] 1 ≫ F = SSet.const y ∧
      Δ[1] ◁ intervalVertex 0 ≫ F = fst _ _ ≫ P ∧
      Δ[1] ◁ intervalVertex 1 ≫ F = fst _ _ ≫ Q := by
  let hK : IsSegalSpace (constSimplicialSpace K) := isSegalSpace_const _
  have hedge : ∀ {a b : K _⦋0⦌} (R : Δ[1] ⟶ K), intervalVertex 0 ≫ R = SSet.const a →
      intervalVertex 1 ≫ R = SSet.const b →
      ∃ e : SSet.Edge a b, SSet.yonedaEquiv.symm e.edge = R := fun R h₀ h₁ =>
    ⟨(edgeOfEndpoints R h₀ h₁).ofEq (SSet.yonedaEquiv_const _) (SSet.yonedaEquiv_const _),
      Equiv.symm_apply_apply _ _⟩
  obtain ⟨eP, heP⟩ := hedge P hP₀ hP₁
  obtain ⟨eQ, heQ⟩ := hedge Q hQ₀ hQ₁
  obtain ⟨eR, hR⟩ := cls_surjective (inv (cls eQ))
  obtain ⟨eL, hL⟩ := cls_surjective (cls eP ≫ cls eR)
  obtain ⟨tP⟩ := nonempty_compStruct hL.symm
  obtain ⟨tQ⟩ := nonempty_compStruct (a := eQ) (b := eR) (c := SSet.Edge.id x) (by simp [hR])
  -- the cells of the sides of the two triangles
  let cell : ∀ {a b : K _⦋0⦌} (_ : SSet.Edge a b),
      (⟨a⟩ : HoPoint hK) ⟶ ⟨b⟩ := fun {a b} e =>
    HoPoint.pathCell (SSet.yonedaEquiv.symm e.edge)
      (pathEnd_eq_of_comp_eq (intervalVertex_zero_comp_edge e))
      (pathEnd_eq_of_comp_eq (intervalVertex_one_comp_edge e))
  have hcell : ∀ {a b : K _⦋0⦌} (e : SSet.Edge a b),
      HoPoint.arrow (cell e) = pathArrow (SSet.yonedaEquiv.symm e.edge) := fun e => by
    rw [HoPoint.arrow_pathCell,
      show constMap (constSimplicialSpace K) = 𝟙 _ from NatTrans.ext (funext fun _ ↦ rfl),
      HoPoint.map_id_arrow_eq]
  have tri : ∀ {a b c : K _⦋0⦌} {f : SSet.Edge a b} {g : SSet.Edge b c} {l : SSet.Edge a c}
      (_ : SSet.Edge.CompStruct f g l), cell f ≫ cell g = cell l := fun {a b c f g l} t => by
    have side : ∀ {s : K _⦋1⦌} (i : Fin 3), K.δ i t.simplex = s →
        SSet.stdSimplex.δ i ≫ SSet.yonedaEquiv.symm t.simplex = SSet.yonedaEquiv.symm s :=
      fun i hi => by rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, hi]
    refine HoPoint.comp_eq_of_pathTriangle (SSet.yonedaEquiv.symm t.simplex) _ _ _ ?_ ?_ ?_ <;>
      rw [HoPoint.arrow_pathCell]
    exacts [congrArg (fun r => (pathArrow r).map _) (side 2 t.d₂).symm,
      congrArg (fun r => (pathArrow r).map _) (side 0 t.d₀).symm,
      congrArg (fun r => (pathArrow r).map _) (side 1 t.d₁).symm]
  have hPQ : cell eP = cell eQ :=
    HoPoint.arrow_injective ((hcell eP).trans ((by rw [heP, heQ, h] :
      pathArrow (SSet.yonedaEquiv.symm eP.edge) =
        pathArrow (SSet.yonedaEquiv.symm eQ.edge)).trans (hcell eQ).symm))
  have hcls : cls eL = cls (SSet.Edge.id x) := (pathArrow_eq_iff_cls_eq _ _).1 <| by
    rw [← hcell, ← hcell, ← tri tP, ← tri tQ, hPQ]
  -- the triangle with a constant side
  have hc : cls eP = cls eQ := by
    rw [← cancel_mono (cls eR), ← hL, hcls, hR]
    simp
  obtain ⟨t⟩ := nonempty_compStruct (a := eP) (b := SSet.Edge.id y) (c := eQ) (by simp [hc])
  let τ : Δ[2] ⟶ K := SSet.yonedaEquiv.symm t.simplex
  have hτ : ∀ {s : K _⦋1⦌} (i : Fin 3), K.δ i t.simplex = s →
      SSet.stdSimplex.δ i ≫ τ = SSet.yonedaEquiv.symm s := fun i hi => by
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, hi]
  have e₂ : SSet.stdSimplex.δ (2 : Fin 3) ≫ τ = P := (hτ 2 t.d₂).trans heP
  have e₁ : SSet.stdSimplex.δ (1 : Fin 3) ≫ τ = Q := (hτ 1 t.d₁).trans heQ
  have e₀ : SSet.stdSimplex.δ (0 : Fin 3) ≫ τ = SSet.const y :=
    (hτ 0 t.d₀).trans (SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans
      (congrArg (fun a : ⦋1⦌ ⟶ ⦋0⦌ => K.map a.op y) (Subsingleton.elim _ _))))
  refine ⟨SSet.squareToTriangle ≫ τ, ?_, ?_, ?_, ?_⟩ <;> rw [← Category.assoc]
  · have hs : pathSpace.incl (Δ[1] : SSet.{0}) 0 ≫ SSet.squareToTriangle =
        SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) ≫ SSet.stdSimplex.δ (2 : Fin 3) := by
      apply SSet.yonedaEquiv.injective
      apply SSet.stdSimplex.objEquiv.injective
      ext i : 3
      fin_cases i <;> rfl
    rw [hs, Category.assoc, e₂, ← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from Δ[1]) x,
      ← hP₀, ← Category.assoc]
    exact congrArg (· ≫ P) (SSet.comp_const _ _).symm
  · have hs : pathSpace.incl (Δ[1] : SSet.{0}) 1 ≫ SSet.squareToTriangle =
        SSet.stdSimplex.δ (0 : Fin 3) := by
      apply SSet.yonedaEquiv.injective
      apply SSet.stdSimplex.objEquiv.injective
      ext i : 3
      fin_cases i <;> rfl
    rw [hs, e₀]
  · rw [whiskerLeft_intervalVertex_eq, Category.assoc (fst _ _), show lift (𝟙 (Δ[1] : SSet.{0}))
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ SSet.squareToTriangle =
        SSet.stdSimplex.δ (2 : Fin 3) from ?_, Category.assoc, e₂]
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.objEquiv.injective
    ext i : 3
    fin_cases i <;> rfl
  · rw [whiskerLeft_intervalVertex_eq, Category.assoc (fst _ _), show lift (𝟙 (Δ[1] : SSet.{0}))
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ SSet.squareToTriangle =
        SSet.stdSimplex.δ (1 : Fin 3) from ?_, Category.assoc, e₁]
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.objEquiv.injective
    ext i : 3
    fin_cases i <;> rfl

namespace Bridge

variable {Y : SimplicialObject (SimplicialObject SSet.{0})} {N a : SimplexCategoryᵒᵖ}
  {z : ((Y.obj N).obj a) _⦋0⦌}

/-- **Homotopic pins are joined by a path.** Two choices of pins of one simplex with equal marks
and paths of one arrow at every vertex are the ends of a path of pinned simplices over the
constant path, which is constant on every face at whose vertices they agree. -/
theorem exists_pinsPath [SSet.KanComplex ((Y _⦋0⦌).obj a)] (Q Q' : VertexPaths z)
    (hm : Q.mark = Q'.mark) (hp : ∀ v, pathArrow (Q.path v) = pathArrow (Q'.path v)) :
    ∃ g : Δ[1] ⟶ ((pinned Y).obj N).obj a,
      g ≫ ((pinnedι Y).app N).app a = SSet.const z ∧
      intervalVertex 0 ≫ g = SSet.const (pinPoint Q) ∧
      intervalVertex 1 ≫ g = SSet.const (pinPoint Q') ∧
      ∀ {M : SimplexCategoryᵒᵖ} (θ : N ⟶ M),
        (∀ v, Q.path (θ.unop.toOrderHom v) = Q'.path (θ.unop.toOrderHom v)) →
          g ≫ ((pinned Y).map θ).app a =
            SSet.const ((((pinned Y).map θ).app a).app (op ⦋0⦌) (pinPoint Q)) := by
  classical
  have hF : ∀ v, ∃ F : Δ[1] ⊗ Δ[1] ⟶ (Y _⦋0⦌).obj a,
      pathSpace.incl Δ[1] 0 ≫ F = SSet.const (vertexOf z v) ∧
      pathSpace.incl Δ[1] 1 ≫ F = SSet.const (degeneratePoint a (Q.mark v)) ∧
      Δ[1] ◁ intervalVertex 0 ≫ F = fst _ _ ≫ Q.path v ∧
      Δ[1] ◁ intervalVertex 1 ≫ F = fst _ _ ≫ Q'.path v ∧
      (Q.path v = Q'.path v → F = fst _ _ ≫ Q.path v) := fun v => by
    by_cases hv : Q.path v = Q'.path v
    · refine ⟨fst _ _ ≫ Q.path v, ?_, ?_, ?_, ?_, fun _ => rfl⟩
      · exact incl_fst_comp 0 _ (Q.path_start v)
      · exact incl_fst_comp 1 _ (Q.path_end v)
      · rw [← Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst]
      · rw [← Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst, hv]
    · obtain ⟨F, f₀, f₁, f₂, f₃⟩ := exists_square_of_pathArrow_eq (Q.path v) (Q'.path v)
        (Q.path_start v) (Q.path_end v) (Q'.path_start v) (by rw [hm]; exact Q'.path_end v) (hp v)
      exact ⟨F, f₀, f₁, f₂, f₃, fun e => absurd e hv⟩
  choose F f₀ f₁ f₂ f₃ f₄ using hF
  let P : VertexPathFamily (SSet.const z : Δ[1] ⟶ (Y.obj N).obj a) :=
    ⟨Q.mark, F, fun v => (f₀ v).trans (SSet.const_comp _ _).symm, f₁⟩
  refine ⟨pinFamily P, hoPullback.mk_fst _ _ _ _ _, ?_, ?_, fun {M} θ hθ => ?_⟩
  · exact const_comp_pinFamily P _ Q (SSet.comp_const _ _) rfl f₂
  · exact const_comp_pinFamily P _ Q' (SSet.comp_const _ _) hm f₃
  · let R : VertexPathFamily ((SSet.const z : Δ[1] ⟶ _) ≫ (Y.map θ).app a) :=
      { mark := fun v => Q.mark (θ.unop.toOrderHom v)
        path := fun v => F (θ.unop.toOrderHom v)
        path_start := fun v => by
          rw [f₀, SSet.const_comp, SSet.const_comp]
          exact congrArg SSet.const (congrArg (fun t => (t.app a).app (op ⦋0⦌) z) (Y.map_comp θ
            (SimplexCategory.const ⦋0⦌ M.unop v).op))
        path_end := fun v => f₁ _ }
    let R₀ : VertexPaths (((Y.map θ).app a).app (op ⦋0⦌) z) :=
      { mark := R.mark
        path := fun v => Q.path (θ.unop.toOrderHom v)
        path_start := fun v => (Q.path_start _).trans (congrArg SSet.const
          (congrArg (fun t => (t.app a).app (op ⦋0⦌) z) (Y.map_comp θ
            (SimplexCategory.const ⦋0⦌ M.unop v).op)))
        path_end := fun v => Q.path_end _ }
    rw [pinFamily_levelMap θ P R rfl (fun v => rfl) fun v => rfl,
      levelMap_pinPoint θ Q R₀ rfl (fun v => rfl) fun v => rfl]
    exact pinFamily_eq_const R R₀ (SSet.const_comp _ _) rfl fun v => f₄ _ (hθ v)

/-- At an end of a family of pinned points pinned as a given point its paths are the given
ones. -/
theorem whiskerLeft_comp_path_of_pinFamily {K : SSet.{0}} {y : K ⟶ (Y.obj N).obj a}
    (P : VertexPathFamily y) (k : Δ[0] ⟶ K) (Q : VertexPaths z)
    (h : k ≫ pinFamily P = SSet.const (pinPoint Q)) (v : Fin (N.unop.len + 1)) :
    Δ[1] ◁ k ≫ P.path v = fst _ _ ≫ Q.path v := by
  have h' : k ≫ pinFamily P = pinHom Q := h.trans (eq_const_yonedaEquiv _).symm
  have e := congrArg (· ≫ hoPullback.path _ _) h'
  have e' : k ≫ curry (vertexPower.lift N P.path) =
      curry (fst Δ[1] Δ[0] ≫ vertexPower.lift N Q.path) := by
    refine Eq.trans ?_ (e.trans ?_)
    · exact ((Category.assoc _ _ _).trans (congrArg (k ≫ ·)
        (hoPullback.mk_path _ _ _ _ _))).symm
    · exact hoPullback.mk_path _ _ _ _ _
  rw [← curry_natural_left] at e'
  have e'' := congrArg (· ≫ vertexPower.π N _ v) (curry_injective e')
  simpa [vertexPower.lift_π] using e''

section Moves

variable [SSet.KanComplex ((Y _⦋0⦌).obj a)] {γ : Δ[1] ⟶ (Y.obj N).obj a}
  {z' : ((Y.obj N).obj a) _⦋0⦌} {Q : VertexPaths z} {Q' : VertexPaths z'}

/-- **The moved pin.** The path of a vertex followed by the moved pin has the arrow of the
pin. -/
theorem isComposite_pathArrow_path (P : VertexPathFamily γ)
    (h₀ : intervalVertex 0 ≫ pinFamily P = SSet.const (pinPoint Q))
    (h₁ : intervalVertex 1 ≫ pinFamily P = SSet.const (pinPoint Q')) (v : Fin (N.unop.len + 1)) :
    HoArrow.IsComposite (pathArrow (γ ≫ (Y.map (SimplexCategory.const ⦋0⦌ N.unop v).op).app a))
      (pathArrow (Q'.path v)) (pathArrow (Q.path v)) := by
  let hK : IsSegalSpace (constSimplicialSpace ((Y _⦋0⦌).obj a)) := isSegalSpace_const _
  have hw : ∀ i : Fin 2, lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫
      P.path v = lift (𝟙 Δ[1]) (SSet.stdSimplex.isTerminalObj₀.from Δ[1]) ≫
        Δ[1] ◁ intervalVertex i ≫ P.path v := fun i => by
    rw [← Category.assoc]
    refine congrArg (· ≫ P.path v) ?_
    simp [intervalVertex, SSet.comp_const]
  have hb : lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ P.path v =
      Q.path v := by
    rw [hw, whiskerLeft_comp_path_of_pinFamily P _ Q h₀ v,
      CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
  have ht : lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ P.path v =
      Q'.path v := by
    rw [hw, whiskerLeft_comp_path_of_pinFamily P _ Q' h₁ v,
      CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
  let m := degeneratePoint a (P.mark v)
  have hcorner : ∀ i j : Fin 2, intervalVertex j ≫
      lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ P.path v =
        intervalVertex i ≫ pathSpace.incl Δ[1] j ≫ P.path v := fun i j => by
    rw [← Category.assoc, ← Category.assoc (intervalVertex i)]
    refine congrArg (· ≫ P.path v) ?_
    simp [pathSpace.incl, intervalVertex, SSet.comp_const]
  have hend : ∀ i : Fin 2, intervalVertex 1 ≫
      lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ P.path v =
        SSet.const m := fun i => by
    rw [hcorner, P.path_end, SSet.comp_const]
  have hm : pathEnd (Q.path v) 1 = m := pathEnd_eq_of_comp_eq (hb ▸ hend 0)
  have hm' : pathEnd (Q'.path v) 1 = m := pathEnd_eq_of_comp_eq (ht ▸ hend 1)
  have key := HoPoint.pathCell_comp_pathCell_of_square (hZ := hK) (P.path v) hb (P.path_end v)
    (P.path_start v) ht (p := ⟨pathEnd (Q.path v) 0⟩) (q := ⟨m⟩) (p' := ⟨pathEnd (Q'.path v) 0⟩)
    (q' := ⟨m⟩) rfl hm
    (pathEnd_eq_of_comp_eq (SSet.comp_const _ _)) (pathEnd_eq_of_comp_eq (SSet.comp_const _ _))
    ?_ ?_ rfl hm'
  · have hid : constMap (constSimplicialSpace ((Y _⦋0⦌).obj a)) = 𝟙 _ :=
      NatTrans.ext (funext fun _ ↦ rfl)
    have harr : ∀ (R : Δ[1] ⟶ (Y _⦋0⦌).obj a) {p q : HoPoint hK} (r₀ : pathEnd R 0 = p.point)
        (r₁ : pathEnd R 1 = q.point), HoPoint.arrow (HoPoint.pathCell R r₀ r₁) = pathArrow R :=
      fun R _ _ r₀ r₁ => by rw [HoPoint.arrow_pathCell, hid, HoPoint.map_id_arrow_eq]
    rw [← harr _ _ _, ← harr (Q'.path v) _ _, ← harr (Q.path v) _ _,
      HoPoint.isComposite_arrow_iff]
    refine key.symm.trans ?_
    rw [show HoPoint.pathCell (hZ := hK) (SSet.const m) _ _ = 𝟙 _ from
      HoPoint.arrow_injective ((harr _ _ _).trans (pathArrow_const m))]
    exact Category.comp_id _
  · rw [← hb]
    exact congrArg SSet.yonedaEquiv (((hcorner 0 0).trans
      (congrArg (intervalVertex 0 ≫ ·) (P.path_start v))).symm)
  · rw [← ht]
    exact congrArg SSet.yonedaEquiv (((hcorner 1 0).trans
      (congrArg (intervalVertex 1 ≫ ·) (P.path_start v))).symm)

/-- **Moved pins depend on classes alone.** Two moves of one choice of pins along paths with the
same arrow at a vertex have pins of one arrow there. -/
theorem pathArrow_path_eq_of_moves {γ' : Δ[1] ⟶ (Y.obj N).obj a}
    {z'' : ((Y.obj N).obj a) _⦋0⦌} {Q'' : VertexPaths z''} (P : VertexPathFamily γ)
    (h₀ : intervalVertex 0 ≫ pinFamily P = SSet.const (pinPoint Q))
    (h₁ : intervalVertex 1 ≫ pinFamily P = SSet.const (pinPoint Q'))
    (P' : VertexPathFamily γ') (h₀' : intervalVertex 0 ≫ pinFamily P' = SSet.const (pinPoint Q))
    (h₁' : intervalVertex 1 ≫ pinFamily P' = SSet.const (pinPoint Q'')) (v : Fin (N.unop.len + 1))
    (h : pathArrow (γ ≫ (Y.map (SimplexCategory.const ⦋0⦌ N.unop v).op).app a) =
      pathArrow (γ' ≫ (Y.map (SimplexCategory.const ⦋0⦌ N.unop v).op).app a)) :
    pathArrow (Q'.path v) = pathArrow (Q''.path v) := by
  let hK : IsSegalSpace (constSimplicialSpace ((Y _⦋0⦌).obj a)) := isSegalSpace_const _
  have c := isComposite_pathArrow_path P h₀ h₁ v
  have c' := isComposite_pathArrow_path P' h₀' h₁' v
  obtain ⟨e, e₀, e₁⟩ := c.endpoints
  obtain ⟨e', e₀', e₁'⟩ := c'.endpoints
  have harr : ∀ (R : Δ[1] ⟶ (Y _⦋0⦌).obj a) {p q : HoPoint hK} (r₀ : pathEnd R 0 = p.point)
      (r₁ : pathEnd R 1 = q.point), HoPoint.arrow (HoPoint.pathCell R r₀ r₁) = pathArrow R :=
    fun R _ _ r₀ r₁ => by
      rw [HoPoint.arrow_pathCell,
        show constMap (constSimplicialSpace ((Y _⦋0⦌).obj a)) = 𝟙 _ from
          NatTrans.ext (funext fun _ ↦ rfl), HoPoint.map_id_arrow_eq]
  let p : HoPoint hK := ⟨pathEnd (Q.path v) 0⟩
  let q : HoPoint hK := ⟨pathEnd (Q'.path v) 0⟩
  let m : HoPoint hK := ⟨pathEnd (Q.path v) 1⟩
  have hq : pathEnd (Q''.path v) 0 = q.point :=
    e'.symm.trans ((congrArg HoArrow.tgt h).symm.trans e)
  let f := HoPoint.pathCell (γ ≫ (Y.map (SimplexCategory.const ⦋0⦌ N.unop v).op).app a)
    (p := p) (q := q) e₀.symm e
  let f' := HoPoint.pathCell (γ' ≫ (Y.map (SimplexCategory.const ⦋0⦌ N.unop v).op).app a)
    (p := p) (q := q) e₀'.symm (e'.trans hq)
  let g := HoPoint.pathCell (hZ := hK) (Q'.path v) (p := q) (q := m) rfl e₁.symm
  let g' := HoPoint.pathCell (hZ := hK) (Q''.path v) (p := q) (q := m) hq e₁'.symm
  have hf : f = f' :=
    HoPoint.arrow_injective ((harr _ _ _).trans (h.trans (harr _ _ _).symm))
  have hcell : ∀ (R S T : Δ[1] ⟶ (Y _⦋0⦌).obj a) {p q m : HoPoint hK}
      (r₀ : pathEnd R 0 = p.point) (r₁ : pathEnd R 1 = q.point)
      (s₀ : pathEnd S 0 = q.point) (s₁ : pathEnd S 1 = m.point)
      (t₀ : pathEnd T 0 = p.point) (t₁ : pathEnd T 1 = m.point),
      HoArrow.IsComposite (pathArrow R) (pathArrow S) (pathArrow T) →
        HoPoint.pathCell (hZ := hK) R r₀ r₁ ≫ HoPoint.pathCell (hZ := hK) S s₀ s₁ =
          HoPoint.pathCell (hZ := hK) T t₀ t₁ :=
    fun R S T {p q m} r₀ r₁ s₀ s₁ t₀ t₁ hc => by
      rw [← HoPoint.isComposite_arrow_iff, harr, harr, harr]
      exact hc
  have hcomp : f ≫ g = f' ≫ g' :=
    (hcell _ _ (Q.path v) _ _ _ _ (p := p) (m := m) rfl rfl c).trans
      (hcell _ _ (Q.path v) _ _ _ _ (p := p) (m := m) rfl rfl c').symm
  have : IsIso f := (HoPoint.isPath_pathCell _ _ _).isIso
  rw [← hf, cancel_epi] at hcomp
  rw [← harr (Q'.path v) rfl e₁.symm, ← harr (Q''.path v) hq e₁'.symm]
  exact congrArg HoPoint.arrow hcomp

end Moves

end Bridge

end HigherCat
