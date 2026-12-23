import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CapSpace
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.UnitPaths

/-!
# Carrying corners along paths of right edges

An invertible cell between the right edges of two corners over the same left sides is the arrow
of a path of edges.  The first corner is carried along it to one with the boundary of the second,
and the two then have the same cell, so they are in one component over the left sides.

## Main results

* `CobordismLow.DimensionTwo.DualPart.π₀_mk_eq_of_rightCell`: corners compared by an invertible
  cell are in one component over their left sides.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.Bridge HomotopicalAlgebra
open SSet.modelCategoryQuillen
open scoped Bicategory
open Canon (mapSpace)

namespace CobordismLow.DimensionTwo.DualPart

variable {Z : Local.Diagram 2} {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)}

section Carry

variable (o : (mapSpace (Local.part Local.cornerLeft).toDiagram Z) _⦋0⦌)
  {y y' : (mapSpace (Local.part Local.pairCorner).toDiagram Z) _⦋0⦌}
  {L L' : levelPoint (pinned (diagramCells Z)) 2} {P : levelPoint (pinned (diagramCells Z)) 1}
  {k : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌}

/-- Along a path of corners over fixed left sides the values at faces of the left sides are
constant. -/
theorem comp_valueMap_eq_const
    {Yp : (Δ[1] : SSet.{0}) ⟶ mapSpace (Local.part Local.pairCorner).toDiagram Z}
    (hleft : Yp ≫ cornerLeftMap Z = SSet.const o)
    (ho : (cornerLeftMap Z).app (op ⦋0⦌) y = o) {a b : ℕ} {α : ⦋a⦌ ⟶ ⦋3⦌} {β : ⦋b⦌ ⟶ ⦋2⦌}
    (hm : Local.face (d := Local.Index.mk 1 (cellIndex a b)) (pairFace α β) ∈ Local.cornerLeft) :
    Yp ≫ valueMap α β (cornerLeft_le_pairCorner hm) =
      SSet.const (cellValue y α β (cornerLeft_le_pairCorner hm)) := by
  rw [← precomp_valueMap cornerLeft_le_pairCorner _ _ hm, ← Category.assoc]
  refine (congrArg (· ≫ _) hleft).trans ((SSet.const_comp _ _).trans (congrArg SSet.const ?_))
  rw [valueMap_app, ← ho]
  rfl

/-- A face of a pinned family is the family over the face of its image with the same pins. -/
theorem face_eq_of_pins {Y : SimplicialObject (SimplicialObject SSet.{0})} {n c : ℕ}
    {θ : ⦋c⦌ ⟶ ⦋n⦌} {S : SSet.{0}} {G : S ⟶ (pinned Y _⦋n⦌) _⦋0⦌}
    {T : S ⟶ (pinned Y _⦋c⦌) _⦋0⦌} {F : S ⟶ (Y _⦋n⦌) _⦋0⦌}
    {κ : Fin (n + 1) → (S ⟶ (pinned Y _⦋0⦌) _⦋0⦌)}
    (hG : G ≫ ((pinnedι Y).app (op ⦋n⦌)).app (op ⦋0⦌) = F)
    (hGv : ∀ v, G ≫ Bridge.vertexApp (pinned Y) (op ⦋n⦌) (op ⦋0⦌) v = κ v)
    (h : F ≫ (Y.map θ.op).app (op ⦋0⦌) = T ≫ ((pinnedι Y).app (op ⦋c⦌)).app (op ⦋0⦌))
    (hv : ∀ v, T ≫ Bridge.vertexApp (pinned Y) (op ⦋c⦌) (op ⦋0⦌) v = κ (θ.toOrderHom v)) :
    G ≫ ((pinned Y).map θ.op).app (op ⦋0⦌) = T := by
  refine pinned_hom_ext (Y := Y) ?_ fun v => ?_
  · rw [Category.assoc, ← NatTrans.comp_app, (pinnedι Y).naturality, NatTrans.comp_app,
      ← Category.assoc, hG, h]
  · rw [Category.assoc, face_vertexApp, hGv]
    exact (hv v).symm

/-- A path of corners over fixed left sides has a path of pinned triangles on the top, between
given pins with given vertices and left edge, whose right edges are a given path over its right
edges. -/
theorem exists_top_path
    (Yp : (Δ[1] : SSet.{0}) ⟶ mapSpace (Local.part Local.pairCorner).toDiagram Z)
    (hleft : Yp ≫ cornerLeftMap Z = SSet.const o)
    (ho : (cornerLeftMap Z).app (op ⦋0⦌) y = o)
    (hY₀ : intervalVertex 0 ≫ Yp = SSet.const y)
    (hY₁ : intervalVertex 1 ≫ Yp ≫ cornerBoundaryMap Z =
      SSet.const ((cornerBoundaryMap Z).app (op ⦋0⦌) y'))
    (hL : mapPoint (pinnedι (diagramCells Z)) L = cornerTop y)
    (hL' : mapPoint (pinnedι (diagramCells Z)) L' = cornerTop y')
    (hv : ∀ v, Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ v) L' =
      Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ v) L)
    {R : (Δ[1] : SSet.{0}) ⟶ (pinned (diagramCells Z) _⦋1⦌) _⦋0⦌}
    (hR : R ≫ ((pinnedι (diagramCells Z)).app (op ⦋1⦌)).app (op ⦋0⦌) =
      (Yp ≫ cornerBoundaryMap Z) ≫ valueMap _ _ rightEdge_mem_cornerBoundary)
    (hRv : ∀ i : Fin 2, R ≫ Bridge.vertexApp (pinned (diagramCells Z)) (op ⦋1⦌) (op ⦋0⦌) i =
      SSet.const (Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![1, 2] i)) L)) :
    ∃ Γ : (Δ[1] : SSet.{0}) ⟶ (pinned (diagramCells Z) _⦋2⦌) _⦋0⦌,
      Γ ≫ ((pinnedι (diagramCells Z)).app (op ⦋2⦌)).app (op ⦋0⦌) = Yp ≫
        valueMap (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
          (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)
          (pairFace_mem_corner (by decide) (by decide) (Or.inr (by decide))) ∧
      (∀ v : Fin 3, Γ ≫ Bridge.vertexApp (pinned (diagramCells Z)) (op ⦋2⦌) (op ⦋0⦌) v =
        SSet.const (Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ v) L)) ∧
      intervalVertex 0 ≫ Γ = SSet.const L ∧ intervalVertex 1 ≫ Γ = SSet.const L' ∧
      Γ ≫ ((pinned (diagramCells Z)).map (SimplexCategory.δ (2 : Fin 3)).op).app (op ⦋0⦌) =
        SSet.const (edgeOf (pinned (diagramCells Z)) L 0 1) ∧
      Γ ≫ ((pinned (diagramCells Z)).map (SimplexCategory.δ (0 : Fin 3)).op).app (op ⦋0⦌) = R := by
  let Y := diagramCells Z
  let top := valueMap (Z := Z) (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
    (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (s := Local.pairCorner)
    (pairFace_mem_corner (by decide) (by decide) (Or.inr (by decide)))
  have hconst : ∀ {a : ℕ} (θ : ⦋a⦌ ⟶ ⦋2⦌)
      (hm : Local.face (d := Local.Index.mk 1 (cellIndex a 0)) (pairFace
        (θ ≫ SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)) ∈ Local.cornerLeft),
      (Yp ≫ top) ≫ ((diagramCells Z).map θ.op).app (op ⦋0⦌) =
        SSet.const (Bridge.levelMap θ (cornerTop y)) := fun θ hm => by
    rw [Category.assoc]
    refine (congrArg (Yp ≫ ·) (valueMap_fst _ _ _ _ (cornerLeft_le_pairCorner hm))).trans
      ((comp_valueMap_eq_const o hleft ho hm).trans (congrArg SSet.const ?_))
    exact (map_fst_cellValue y _ (h := pairFace_mem_corner (by decide) (by decide)
      (Or.inr (by decide))) (h' := cornerLeft_le_pairCorner hm)).symm
  obtain ⟨Γ, hΓ, hΓv⟩ := exists_pinned_lift (Y := Y) (a := op ⦋2⦌) (b := op ⦋0⦌) (Yp ≫ top)
    (fun v => (SSet.const (Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ v) L) :
      (Δ[1] : SSet.{0}) ⟶ (pinned Y _⦋0⦌) _⦋0⦌))
    fun v => by
      rw [SSet.const_comp]
      refine Eq.trans ?_ (hconst _ (topVertex_mem_cornerLeft v)).symm
      exact congrArg SSet.const ((levelMap_mapPoint (pinnedι Y) _ L).symm.trans
        (congrArg (Bridge.levelMap _) hL))
  have hend : ∀ (i : Fin 2) (M : levelPoint (pinned Y) 2) {z},
      intervalVertex i ≫ Yp = SSet.const z → mapPoint (pinnedι Y) M = cornerTop z →
      (∀ v, Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ v) M =
        Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ v) L) →
      intervalVertex i ≫ Γ = SSet.const M := fun i M z hz h hMv => by
    refine pinned_hom_ext (Y := Y) ?_ fun v => ?_
    · rw [Category.assoc, hΓ, ← Category.assoc, hz, SSet.const_comp, SSet.const_comp]
      exact congrArg SSet.const ((valueMap_app _ _ _ z).trans h.symm)
    · rw [Category.assoc, hΓv, SSet.comp_const, SSet.const_comp]
      exact congrArg SSet.const (hMv v).symm
  refine ⟨Γ, hΓ, hΓv, hend 0 L hY₀ hL fun _ => rfl,
    hend 1 L' (eq_const_yonedaEquiv _) ?_ hv, face_eq_of_pins hΓ hΓv ?_ fun v => ?_,
    face_eq_of_pins hΓ hΓv ?_ fun v => ?_⟩
  · refine hL'.trans ?_
    show boundaryTop ((cornerBoundaryMap Z).app (op ⦋0⦌) y') =
      boundaryTop ((cornerBoundaryMap Z).app (op ⦋0⦌) (SSet.yonedaEquiv (intervalVertex 1 ≫ Yp)))
    refine congrArg boundaryTop (eq_of_const_eq ?_)
    rw [← hY₁, ← Category.assoc, eq_const_yonedaEquiv (intervalVertex 1 ≫ Yp), SSet.const_comp,
      SSet.yonedaEquiv_const]
  · refine (hconst _ firstEdge_mem_cornerLeft).trans ?_
    rw [SSet.const_comp]
    refine congrArg SSet.const (Eq.trans ?_ ((IsPinned.mapPoint_edgeOf (pinnedι Y) L 0 1).trans
      (congrArg (fun t => edgeOf Y t 0 1) hL)).symm)
    exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ => Bridge.levelMap θ (cornerTop y)) (by decide)
  · rw [SSet.const_comp]
    refine congrArg SSet.const ((levelMap_edgeOf_vertex L 0 1 (by decide) v).trans ?_)
    fin_cases v <;> rfl
  · rw [hR, Category.assoc, Category.assoc]
    refine congrArg (Yp ≫ ·) ?_
    refine (valueMap_fst _ _ _ _ (pairFace_mem_corner (by decide) (by decide)
      (Or.inr (by decide)))).trans (Eq.trans ?_ (precomp_valueMap Local.cornerBoundary_le _ _
        rightEdge_mem_cornerBoundary).symm)
    exact valueMap_congr (by decide) rfl
  · refine (hRv v).trans (congrArg SSet.const ?_)
    fin_cases v <;> rfl

/-- A path of corners over fixed left sides has a path of pinned squares with the pins of the
first, with constant bottom and the long sides of given triangles on the top. -/
theorem exists_box_path
    (Yp : (Δ[1] : SSet.{0}) ⟶ mapSpace (Local.part Local.pairCorner).toDiagram Z)
    (hleft : Yp ≫ cornerLeftMap Z = SSet.const o)
    (ho : (cornerLeftMap Z).app (op ⦋0⦌) y = o)
    (hY₀ : intervalVertex 0 ≫ Yp = SSet.const y)
    (hk : (((pinnedι (diagramCells Z)).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k = cornerBox y)
    (hs : edgeSource (pinned (diagramCells Z) _⦋1⦌) k = edgeOf (pinned (diagramCells Z)) P 0 1)
    (ht : edgeTarget (pinned (diagramCells Z) _⦋1⦌) k = edgeOf (pinned (diagramCells Z)) L 0 2)
    {Γ : (Δ[1] : SSet.{0}) ⟶ (pinned (diagramCells Z) _⦋2⦌) _⦋0⦌}
    (hΓ : Γ ≫ ((pinnedι (diagramCells Z)).app (op ⦋2⦌)).app (op ⦋0⦌) = Yp ≫
      valueMap (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)
        (pairFace_mem_corner (by decide) (by decide) (Or.inr (by decide))))
    (hΓv : ∀ v : Fin 3, Γ ≫ Bridge.vertexApp (pinned (diagramCells Z)) (op ⦋2⦌) (op ⦋0⦌) v =
      SSet.const (Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ v) L)) :
    ∃ Q : (Δ[1] : SSet.{0}) ⟶ (pinned (diagramCells Z) _⦋1⦌) _⦋1⦌,
      Q ≫ ((pinnedι (diagramCells Z)).app (op ⦋1⦌)).app (op ⦋1⦌) = Yp ≫
        valueMap (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
          (SimplexCategory.δ (2 : Fin 3))
          (pairFace_mem_corner (by decide) (by decide) (Or.inl (by decide))) ∧
      (∀ i : Fin 2, Q ≫ Bridge.vertexApp (pinned (diagramCells Z)) (op ⦋1⦌) (op ⦋1⦌) i =
        SSet.const ((Bridge.vertexApp (pinned (diagramCells Z)) (op ⦋1⦌) (op ⦋1⦌) i).app
          (op ⦋0⦌) k)) ∧
      intervalVertex 0 ≫ Q = SSet.const k ∧
      Q ≫ (pinned (diagramCells Z) _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op =
        SSet.const (edgeOf (pinned (diagramCells Z)) P 0 1) ∧
      Q ≫ (pinned (diagramCells Z) _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op =
        Γ ≫ ((pinned (diagramCells Z)).map (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋0⦌) := by
  let Y := diagramCells Z
  let box := valueMap (Z := Z) (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
    (SimplexCategory.δ (2 : Fin 3)) (s := Local.pairCorner)
    (pairFace_mem_corner (by decide) (by decide) (Or.inl (by decide)))
  obtain ⟨Q, hQ, hQv⟩ := exists_pinned_lift (Y := Y) (a := op ⦋1⦌) (b := op ⦋1⦌) (Yp ≫ box)
    (fun i => (SSet.const ((Bridge.vertexApp (pinned Y) (op ⦋1⦌) (op ⦋1⦌) i).app (op ⦋0⦌) k) :
      (Δ[1] : SSet.{0}) ⟶ (pinned Y _⦋0⦌) _⦋1⦌))
    fun i => by
      rw [SSet.const_comp, Category.assoc]
      refine Eq.symm ((congrArg (Yp ≫ ·) (valueMap_fst _ _ _ _
        (cornerLeft_le_pairCorner (column_mem_cornerLeft i)))).trans
          ((comp_valueMap_eq_const o hleft ho (column_mem_cornerLeft i)).trans
            (congrArg SSet.const ?_)))
      refine (map_fst_cellValue y _ (h := pairFace_mem_corner (by decide) (by decide)
        (Or.inl (by decide)))
        (h' := cornerLeft_le_pairCorner (column_mem_cornerLeft i))).symm.trans ?_
      exact ((pinnedι_fstMap _ k).trans (congrArg _ hk)).symm
  have hrow : ∀ (j : Fin 2) {T : (Δ[1] : SSet.{0}) ⟶ (pinned Y _⦋1⦌) _⦋0⦌},
      (Yp ≫ box) ≫ (Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op =
        T ≫ ((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌) →
      (∀ v : Fin 2, T ≫ Bridge.vertexApp (pinned Y) (op ⦋1⦌) (op ⦋0⦌) v =
        SSet.const (Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)
          (((pinned Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌) k))) →
      Q ≫ (pinned Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op = T := fun j {T} h hv => by
    refine pinned_hom_ext (Y := Y) ?_ fun v => ?_
    · rw [Category.assoc, ((pinnedι Y).app (op ⦋1⦌)).naturality, ← Category.assoc, hQ, h]
    · rw [Category.assoc, ((pinned Y).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).naturality,
        ← Category.assoc, hQv, SSet.const_comp]
      exact ((hv v).trans (congrArg SSet.const (vertexApp_sndMap _ v k))).symm
  refine ⟨Q, hQ, hQv, pinned_hom_ext (Y := Y) ?_ fun i => ?_, hrow 0 ?_ fun v => ?_,
    hrow 1 ?_ fun v => ?_⟩
  · rw [Category.assoc, hQ, ← Category.assoc, hY₀, SSet.const_comp, SSet.const_comp]
    exact congrArg SSet.const ((valueMap_app _ _ _ y).trans hk.symm)
  · rw [Category.assoc, hQv, SSet.comp_const, SSet.const_comp]
  · rw [Category.assoc, SSet.const_comp]
    refine (congrArg (Yp ≫ ·) (valueMap_snd _ _ _ _
      (cornerLeft_le_pairCorner bottom_mem_cornerLeft))).trans
        ((comp_valueMap_eq_const o hleft ho bottom_mem_cornerLeft).trans
          (congrArg SSet.const ?_))
    refine ((map_snd_cellValue y _ (h := pairFace_mem_corner (by decide) (by decide)
      (Or.inl (by decide)))
      (h' := cornerLeft_le_pairCorner bottom_mem_cornerLeft)).symm.trans ?_)
    rw [← hs]
    exact ((congrArg _ hk).symm.trans (pinnedι_sndMap _ k).symm)
  · rw [SSet.const_comp]
    exact congrArg SSet.const (congrArg (Bridge.levelMap _) hs).symm
  · rw [Category.assoc Γ, ← NatTrans.comp_app, (pinnedι Y).naturality, NatTrans.comp_app,
      ← Category.assoc Γ, hΓ, Category.assoc, Category.assoc]
    refine congrArg (Yp ≫ ·) ?_
    rw [valueMap_snd (h' := pairFace_mem_corner (by decide) (by decide) (Or.inl (by decide))),
      valueMap_fst (h' := pairFace_mem_corner (by decide) (by decide) (Or.inr (by decide)))]
    exact valueMap_congr (by decide) (by decide)
  · rw [Category.assoc, face_vertexApp, hΓv]
    refine congrArg SSet.const (Eq.trans ?_ (congrArg (Bridge.levelMap _) ht).symm)
    refine Eq.trans ?_ (levelMap_edgeOf_vertex L 0 2 (by decide) v).symm
    fin_cases v <;> rfl

/-- The end of a path of pinned squares is a pinned square over the end of the path of corners,
with the pins of the first square, the bottom and the long side of the last triangle. -/
theorem exists_endSquare
    {Yp : (Δ[1] : SSet.{0}) ⟶ mapSpace (Local.part Local.pairCorner).toDiagram Z}
    {y₂ : (mapSpace (Local.part Local.pairCorner).toDiagram Z) _⦋0⦌}
    (hY₁ : intervalVertex 1 ≫ Yp = SSet.const y₂)
    {Γ : (Δ[1] : SSet.{0}) ⟶ (pinned (diagramCells Z) _⦋2⦌) _⦋0⦌}
    (hΓ₁ : intervalVertex 1 ≫ Γ = SSet.const L')
    {Q : (Δ[1] : SSet.{0}) ⟶ (pinned (diagramCells Z) _⦋1⦌) _⦋1⦌}
    (hQ : Q ≫ ((pinnedι (diagramCells Z)).app (op ⦋1⦌)).app (op ⦋1⦌) = Yp ≫
      valueMap (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)) (SimplexCategory.δ (2 : Fin 3))
        (pairFace_mem_corner (by decide) (by decide) (Or.inl (by decide))))
    (hQv : ∀ i : Fin 2, Q ≫ Bridge.vertexApp (pinned (diagramCells Z)) (op ⦋1⦌) (op ⦋1⦌) i =
      SSet.const ((Bridge.vertexApp (pinned (diagramCells Z)) (op ⦋1⦌) (op ⦋1⦌) i).app
        (op ⦋0⦌) k))
    (hQs : Q ≫ (pinned (diagramCells Z) _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op =
      SSet.const (edgeOf (pinned (diagramCells Z)) P 0 1))
    (hQt : Q ≫ (pinned (diagramCells Z) _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op =
      Γ ≫ ((pinned (diagramCells Z)).map (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋0⦌)) :
    ∃ k₂, intervalVertex 1 ≫ Q = SSet.const k₂ ∧
      (((pinnedι (diagramCells Z)).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k₂ = cornerBox y₂ ∧
      (∀ i, (Bridge.vertexApp (pinned (diagramCells Z)) (op ⦋1⦌) (op ⦋1⦌) i).app (op ⦋0⦌) k₂ =
        (Bridge.vertexApp (pinned (diagramCells Z)) (op ⦋1⦌) (op ⦋1⦌) i).app (op ⦋0⦌) k) ∧
      edgeSource (pinned (diagramCells Z) _⦋1⦌) k₂ = edgeOf (pinned (diagramCells Z)) P 0 1 ∧
      edgeTarget (pinned (diagramCells Z) _⦋1⦌) k₂ = edgeOf (pinned (diagramCells Z)) L' 0 2 := by
  let Y := diagramCells Z
  obtain ⟨k₂, hQ₁⟩ : ∃ k₂, intervalVertex 1 ≫ Q = SSet.const k₂ := ⟨_, eq_const_yonedaEquiv _⟩
  have hk₂ : (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k₂ = cornerBox y₂ :=
    eq_of_const_eq (by
      rw [← SSet.const_comp, ← hQ₁, Category.assoc, hQ, ← Category.assoc, hY₁, SSet.const_comp]
      exact congrArg SSet.const (valueMap_app _ _ _ y₂))
  have hk₂v : ∀ i, (Bridge.vertexApp (pinned Y) (op ⦋1⦌) (op ⦋1⦌) i).app (op ⦋0⦌) k₂ =
      (Bridge.vertexApp (pinned Y) (op ⦋1⦌) (op ⦋1⦌) i).app (op ⦋0⦌) k :=
    fun i => eq_of_const_eq (by
      rw [← SSet.const_comp, ← hQ₁, Category.assoc, hQv, SSet.comp_const])
  have hk₂s : edgeSource (pinned Y _⦋1⦌) k₂ = edgeOf (pinned Y) P 0 1 := eq_of_const_eq
    ((SSet.const_comp k₂ ((pinned Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)).symm.trans
      ((congrArg (· ≫ _) hQ₁.symm).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) hQs).trans (SSet.comp_const _ _)))))
  have hk₂t : edgeTarget (pinned Y _⦋1⦌) k₂ = edgeOf (pinned Y) L' 0 2 := eq_of_const_eq (by
    refine ((SSet.const_comp k₂ ((pinned Y _⦋1⦌).map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).symm.trans ((congrArg (· ≫ _) hQ₁.symm).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hQt)))).trans ?_
    rw [← Category.assoc, hΓ₁, SSet.const_comp]
    exact congrArg SSet.const
      (congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ => Bridge.levelMap θ L') (by decide)))
  exact ⟨k₂, hQ₁, hk₂, hk₂v, hk₂s, hk₂t⟩

/-- Along a path of pinned squares and triangles the cell of the first square is carried by the
composite of the cells of the short sides to that of the last. -/
theorem comp_paste_of_path {Γ : (Δ[1] : SSet.{0}) ⟶ (pinned (diagramCells Z) _⦋2⦌) _⦋0⦌}
    (hΓ₀ : intervalVertex 0 ≫ Γ = SSet.const L) (hΓ₁ : intervalVertex 1 ≫ Γ = SSet.const L')
    (hΓ2 : Γ ≫ ((pinned (diagramCells Z)).map (SimplexCategory.δ (2 : Fin 3)).op).app (op ⦋0⦌) =
      SSet.const (edgeOf (pinned (diagramCells Z)) L 0 1))
    (h01 : edgeOf (pinned (diagramCells Z)) L' 0 1 = edgeOf (pinned (diagramCells Z)) L 0 1)
    {θ : (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ))).isPinned.Cell (edgeOf (pinned (diagramCells Z)) L 1 2)
        (edgeOf (pinned (diagramCells Z)) L' 1 2)}
    (hθ : HoPoint.arrow θ = (pathArrow (Γ ≫
      ((pinned (diagramCells Z)).map (SimplexCategory.δ (0 : Fin 3)).op).app (op ⦋0⦌))).map
        (constMap (pinned (diagramCells Z) _⦋1⦌)))
    {Q : (Δ[1] : SSet.{0}) ⟶ (pinned (diagramCells Z) _⦋1⦌) _⦋1⦌}
    {k₁ : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hQ₀ : intervalVertex 0 ≫ Q = SSet.const k) (hQ₁ : intervalVertex 1 ≫ Q = SSet.const k₁)
    (hQs : Q ≫ (pinned (diagramCells Z) _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op =
      SSet.const (edgeOf (pinned (diagramCells Z)) P 0 1))
    (hQt : Q ≫ (pinned (diagramCells Z) _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op =
      Γ ≫ ((pinned (diagramCells Z)).map (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋0⦌))
    {w : (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ))).isPinned.Cell (edgeOf (pinned (diagramCells Z)) P 0 1)
        (edgeOf (pinned (diagramCells Z)) L 0 2)}
    (hw : HoPoint.arrow w = HoArrow.ofEdge k)
    {w₁ : (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ))).isPinned.Cell (edgeOf (pinned (diagramCells Z)) P 0 1)
        (edgeOf (pinned (diagramCells Z)) L' 0 2)}
    (hw₁ : HoPoint.arrow w₁ = HoArrow.ofEdge k₁) :
    w ≫ paste _ (hij := (by decide : (0 : Fin 3) ≤ 1)) (hjk := (by decide : (1 : Fin 3) ≤ 2))
      (hij' := (by decide : (0 : Fin 3) ≤ 1)) (hjk' := (by decide : (1 : Fin 3) ≤ 2))
      (eqToHom (congrArg HoPoint.mk h01.symm)) θ = w₁ := by
  obtain ⟨e, A, B, he, hA, hB, sq⟩ := exists_cells_of_path
    (hrows := isSegalSpace_cells_row hZ (1 : ℕ))
    (hcols := isSegalSpace_cells_column hZ (1 : ℕ)) hQ₀ hQ₁ hΓ₀ hΓ₁ hQt hw hw₁
  obtain rfl : e = 𝟙 _ := HoPoint.arrow_injective (he.trans (by
    rw [hQs, pathArrow_const, HoArrow.map_id_arrow, constMap_app_zero_apply]
    rfl))
  obtain rfl : A = eqToHom (congrArg HoPoint.mk h01.symm) :=
    HoPoint.arrow_injective ((hA.trans (by
      rw [hΓ2, pathArrow_const, HoArrow.map_id_arrow, constMap_app_zero_apply])).trans
        (HoPoint.arrow_eqToHom _).symm)
  obtain rfl : B = θ := HoPoint.arrow_injective (hB.trans hθ.symm)
  exact sq.trans (Category.id_comp _)

end Carry

/-- A point of a fibre of the restriction to the left sides restricts to its base point. -/
theorem cornerLeftMap_fst {o : (mapSpace (Local.part Local.cornerLeft).toDiagram Z) _⦋0⦌}
    (z : (pullback (cornerLeftMap Z) (SSet.const (X := Δ[0]) o) : SSet.{0}) _⦋0⦌) :
    (cornerLeftMap Z).app (op ⦋0⦌) ((pullback.fst (cornerLeftMap Z) _).app _ z) = o :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := cornerLeftMap Z) (g := SSet.const (X := Δ[0]) o)) (op ⦋0⦌)) z).trans (by
      change ((mapSpace (Local.part Local.cornerLeft).toDiagram Z).map
        (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op) o = o
      rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id,
        Functor.map_id_apply])

/-- The boundary of such a point restricts to the base point as well. -/
theorem boundaryLeftMap_fst {o : (mapSpace (Local.part Local.cornerLeft).toDiagram Z) _⦋0⦌}
    (z : (pullback (cornerLeftMap Z) (SSet.const (X := Δ[0]) o) : SSet.{0}) _⦋0⦌) :
    (boundaryLeftMap Z).app (op ⦋0⦌)
      ((cornerBoundaryMap Z).app (op ⦋0⦌) ((pullback.fst (cornerLeftMap Z) _).app _ z)) = o :=
  (boundaryLeftMap_app _).trans (cornerLeftMap_fst z)

/-- Points of a fibre over the left sides joined by a path over them are in one component. -/
theorem π₀_mk_eq_of_path_over {o : (mapSpace (Local.part Local.cornerLeft).toDiagram Z) _⦋0⦌}
    {z₀ z₁ : (pullback (cornerLeftMap Z) (SSet.const (X := Δ[0]) o) : SSet.{0}) _⦋0⦌}
    (Yp : (Δ[1] : SSet.{0}) ⟶ mapSpace (Local.part Local.pairCorner).toDiagram Z)
    (hleft : Yp ≫ cornerLeftMap Z = SSet.const o)
    (hY₀ : intervalVertex 0 ≫ Yp = SSet.const ((pullback.fst (cornerLeftMap Z) _).app _ z₀))
    (hY₁ : intervalVertex 1 ≫ Yp = SSet.const ((pullback.fst (cornerLeftMap Z) _).app _ z₁)) :
    SSet.π₀.mk z₀ = SSet.π₀.mk z₁ := by
  let up : (Δ[1] : SSet.{0}) ⟶ pullback (cornerLeftMap Z) (SSet.const (X := Δ[0]) o) :=
    pullback.lift Yp (SSet.stdSimplex.isTerminalObj₀.from _)
      (hleft.trans (SSet.comp_const _ _).symm)
  have hend : ∀ {i z}, intervalVertex i ≫ Yp =
      SSet.const ((pullback.fst (cornerLeftMap Z) (SSet.const (X := Δ[0]) o)).app _ z) →
      intervalVertex i ≫ up = SSet.const z := fun {i z} h => by
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, pullback.lift_fst, h, SSet.const_comp]
  refine SSet.π₀.sound (SSet.Edge.mk (SSet.yonedaEquiv up) ?_ ?_)
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const]
    exact (congrArg SSet.yonedaEquiv (hend hY₀)).trans (SSet.yonedaEquiv_const _)
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const]
    exact (congrArg SSet.yonedaEquiv (hend hY₁)).trans (SSet.yonedaEquiv_const _)

/-- A path of boundaries starting at that of a corner is the restriction of a path of corners. -/
theorem exists_lift_boundaryPath (hF : Canon.IsInjectivelyFibrant Z)
    (y : (mapSpace (Local.part Local.pairCorner).toDiagram Z) _⦋0⦌)
    (B : (Δ[1] : SSet.{0}) ⟶ mapSpace (Local.part Local.cornerBoundary).toDiagram Z)
    (hB₀ : intervalVertex 0 ≫ B = SSet.const ((cornerBoundaryMap Z).app (op ⦋0⦌) y)) :
    ∃ (Yp : (Δ[1] : SSet.{0}) ⟶ mapSpace (Local.part Local.pairCorner).toDiagram Z)
      (y₂ : (mapSpace (Local.part Local.pairCorner).toDiagram Z) _⦋0⦌),
      Yp ≫ cornerBoundaryMap Z = B ∧ intervalVertex 0 ≫ Yp = SSet.const y ∧
        intervalVertex 1 ≫ Yp = SSet.const y₂ := by
  have := Canon.mapSpace.fibration_precomp
    (Local.Sub.homOfLE (Local.part_mono Local.cornerBoundary_le)) hF
  obtain ⟨ys, hys₁, hys⟩ := Canon.exists_lift_edge (cornerBoundaryMap Z) y 1 (SSet.yonedaEquiv B)
    (by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const]
      exact (congrArg SSet.yonedaEquiv hB₀).trans (SSet.yonedaEquiv_const _))
  refine ⟨SSet.yonedaEquiv.symm ys, _, SSet.yonedaEquiv.injective ?_,
    intervalVertex_zero_comp_edge (SSet.Edge.mk ys hys₁ rfl),
    intervalVertex_one_comp_edge (SSet.Edge.mk ys hys₁ rfl)⟩
  rw [SSet.yonedaEquiv_comp]
  exact (congrArg _ (Equiv.apply_symm_apply _ _)).trans hys

/-- Two corners over one map out of the left sides with one boundary and with one cell at common
pins are in one component over it. -/
theorem π₀_mk_eq_of_boundary (hF : Canon.IsInjectivelyFibrant Z)
    {o : (mapSpace (Local.part Local.cornerLeft).toDiagram Z) _⦋0⦌}
    {u₁ u' : (pullback (cornerLeftMap Z) (SSet.const (X := Δ[0]) o) : SSet.{0}) _⦋0⦌}
    (hB : (cornerBoundaryMap Z).app (op ⦋0⦌) ((pullback.fst (cornerLeftMap Z) _).app _ u₁) =
      (cornerBoundaryMap Z).app (op ⦋0⦌) ((pullback.fst (cornerLeftMap Z) _).app _ u'))
    {L' : levelPoint (pinned (diagramCells Z)) 2} {P : levelPoint (pinned (diagramCells Z)) 1}
    {k₁ k' : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hk₁ : (((pinnedι (diagramCells Z)).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k₁ =
      cornerBox ((pullback.fst (cornerLeftMap Z) _).app _ u₁))
    (hk' : (((pinnedι (diagramCells Z)).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k' =
      cornerBox ((pullback.fst (cornerLeftMap Z) _).app _ u'))
    (hL' : mapPoint (pinnedι (diagramCells Z)) L' =
      cornerTop ((pullback.fst (cornerLeftMap Z) _).app _ u'))
    (hv : ∀ i, (Bridge.vertexApp (pinned (diagramCells Z)) (op ⦋1⦌) (op ⦋1⦌) i).app (op ⦋0⦌) k₁ =
      (Bridge.vertexApp (pinned (diagramCells Z)) (op ⦋1⦌) (op ⦋1⦌) i).app (op ⦋0⦌) k')
    (hs₁ : edgeSource (pinned (diagramCells Z) _⦋1⦌) k₁ = edgeOf (pinned (diagramCells Z)) P 0 1)
    (ht₁ : edgeTarget (pinned (diagramCells Z) _⦋1⦌) k₁ = edgeOf (pinned (diagramCells Z)) L' 0 2)
    {w' : (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ))).isPinned.Cell (edgeOf (pinned (diagramCells Z)) P 0 1)
        (edgeOf (pinned (diagramCells Z)) L' 0 2)}
    (hw₁ : HoPoint.arrow w' = HoArrow.ofEdge k₁) (hw' : HoPoint.arrow w' = HoArrow.ofEdge k') :
    SSet.π₀.mk u₁ = SSet.π₀.mk u' := by
  let Y := diagramCells Z
  let p := cornerLeftMap Z
  let y' := (pullback.fst p (SSet.const (X := Δ[0]) o)).app (op ⦋0⦌) u'
  let β' := (cornerBoundaryMap Z).app (op ⦋0⦌) y'
  have hs' : edgeSource (pinned Y _⦋1⦌) k' = edgeOf (pinned Y) P 0 1 :=
    (congrArg HoArrow.src hw').symm
  have ht' : edgeTarget (pinned Y _⦋1⦌) k' = edgeOf (pinned Y) L' 0 2 :=
    (congrArg HoArrow.tgt hw').symm
  obtain ⟨Φ, hΦ, hΦk⟩ := exists_bijective_cornerFillers hF hZ β' (L := L') (P := P)
    (c := fun i => (Bridge.vertexApp (pinned Y) (op ⦋1⦌) (op ⦋1⦌) i).app (op ⦋0⦌) k') hL'
    (((congrArg (mapPoint _) ((edgeOf_self P).symm.trans hs'.symm)).trans
      (pinnedι_sndMap _ k')).trans ((congrArg _ hk').trans (map_snd_cellValue y' _)))
    (fun i => (pinnedι_fstMap _ k').trans ((congrArg _ hk').trans
      ((map_fst_cellValue y' _ (h' := pairFace_mem_corner (by fin_cases i <;> decide) (by decide)
        (Or.inl (by fin_cases i <;> decide)))).trans
          (cellValue_congr y' (by revert i; decide) rfl))))
    (fun i => (congrArg _ (edgeOf_self P)).symm.trans
      ((congrArg (Bridge.levelMap _) hs').symm.trans (vertexApp_sndMap _ i k')))
    (fun i => (levelMap_edgeOf_vertex L' 0 2 (by decide) i).symm.trans
      ((congrArg (Bridge.levelMap _) ht').symm.trans (vertexApp_sndMap _ i k')))
  let fill (z : (pullback p (SSet.const (X := Δ[0]) o) : SSet.{0}) _⦋0⦌)
      (h : (cornerBoundaryMap Z).app (op ⦋0⦌) ((pullback.fst p _).app _ z) = β') :
      (pullback (cornerBoundaryMap Z) (SSet.const (X := Δ[0]) β') : SSet.{0}) _⦋0⦌ :=
    SSet.yonedaEquiv (pullback.lift (SSet.const ((pullback.fst p _).app _ z)) (𝟙 _)
      (by rw [SSet.const_comp, Category.id_comp, h]))
  have hfill : ∀ z h, (pullback.fst (cornerBoundaryMap Z) (SSet.const (X := Δ[0]) β')).app (op ⦋0⦌)
      (fill z h) = (pullback.fst p _).app _ z := fun z h => by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
  have hzz : SSet.π₀.mk (fill u₁ hB) = SSet.π₀.mk (fill u' rfl) :=
    hΦ.1 (HoPoint.arrow_injective
      (((hΦk _ k₁ (hk₁.trans (congrArg cornerBox (hfill u₁ hB)).symm) hv hs₁ ht₁).trans
        hw₁.symm).trans (hw'.trans (hΦk _ k' (hk'.trans (congrArg cornerBox (hfill u' rfl)).symm)
          (fun _ => rfl) hs' ht').symm)))
  let m : pullback (cornerBoundaryMap Z) (SSet.const (X := Δ[0]) β') ⟶
      pullback p (SSet.const (X := Δ[0]) o) :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _) (by
      rw [show p = _ from cornerLeftMap_eq Z, pullback.condition_assoc, SSet.const_comp]
      exact congrArg (fun t => pullback.snd _ _ ≫ SSet.const t) (boundaryLeftMap_fst u'))
  have hm : ∀ z h, m.app (op ⦋0⦌) (fill z h) = z := fun z h => by
    rw [← SSet.yonedaEquiv_comp]
    refine (congrArg SSet.yonedaEquiv (?_ : _ = SSet.yonedaEquiv.symm z)).trans
      (Equiv.apply_symm_apply _ _)
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
    exact SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const])
  rw [← hm u₁ hB, ← hm u' rfl, ← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk, hzz]

/-- **Carrying a corner along an invertible comparison.**  Two corners over one map out of the
left sides, compared at common pins by an invertible cell of right edges, are in one component
over it. -/
theorem π₀_mk_eq_of_rightCell (hF : Canon.IsInjectivelyFibrant Z)
    (o : (mapSpace (Local.part Local.cornerLeft).toDiagram Z) _⦋0⦌)
    (u u' : (pullback (cornerLeftMap Z) (SSet.const (X := Δ[0]) o) : SSet.{0}) _⦋0⦌)
    {L L' : levelPoint (pinned (diagramCells Z)) 2} {P : levelPoint (pinned (diagramCells Z)) 1}
    {k k' : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hL : mapPoint (pinnedι (diagramCells Z)) L =
      cornerTop ((pullback.fst (cornerLeftMap Z) _).app _ u))
    (hk : (((pinnedι (diagramCells Z)).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k =
      cornerBox ((pullback.fst (cornerLeftMap Z) _).app _ u))
    (hL' : mapPoint (pinnedι (diagramCells Z)) L' =
      cornerTop ((pullback.fst (cornerLeftMap Z) _).app _ u'))
    (hk' : (((pinnedι (diagramCells Z)).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k' =
      cornerBox ((pullback.fst (cornerLeftMap Z) _).app _ u'))
    (hv : ∀ v, Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ v) L' =
      Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ v) L)
    (hc : ∀ i, (Bridge.vertexApp (pinned (diagramCells Z)) (op ⦋1⦌) (op ⦋1⦌) i).app (op ⦋0⦌) k' =
      (Bridge.vertexApp (pinned (diagramCells Z)) (op ⦋1⦌) (op ⦋1⦌) i).app (op ⦋0⦌) k)
    (h01 : edgeOf (pinned (diagramCells Z)) L' 0 1 = edgeOf (pinned (diagramCells Z)) L 0 1)
    {w : (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ))).isPinned.Cell (edgeOf (pinned (diagramCells Z)) P 0 1)
        (edgeOf (pinned (diagramCells Z)) L 0 2)}
    (hw : HoPoint.arrow w = HoArrow.ofEdge k)
    {w' : (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ))).isPinned.Cell (edgeOf (pinned (diagramCells Z)) P 0 1)
        (edgeOf (pinned (diagramCells Z)) L' 0 2)}
    (hw' : HoPoint.arrow w' = HoArrow.ofEdge k')
    {θ : (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ))).isPinned.Cell (edgeOf (pinned (diagramCells Z)) L 1 2)
        (edgeOf (pinned (diagramCells Z)) L' 1 2)} [IsIso θ]
    (hθ : w ≫ paste _ (hij := (by decide : (0 : Fin 3) ≤ 1))
      (hjk := (by decide : (1 : Fin 3) ≤ 2)) (hij' := (by decide : (0 : Fin 3) ≤ 1))
      (hjk' := (by decide : (1 : Fin 3) ≤ 2))
      (eqToHom (congrArg HoPoint.mk h01.symm)) θ = w') :
    SSet.π₀.mk u = SSet.π₀.mk u' := by
  let Y := diagramCells Z
  let p := cornerLeftMap Z
  let y := (pullback.fst p (SSet.const (X := Δ[0]) o)).app (op ⦋0⦌) u
  let y' := (pullback.fst p (SSet.const (X := Δ[0]) o)).app (op ⦋0⦌) u'
  have hfst := cornerLeftMap_fst (Z := Z) (o := o)
  have hs : edgeSource (pinned Y _⦋1⦌) k = edgeOf (pinned Y) P 0 1 :=
    (congrArg HoArrow.src hw).symm
  have ht : edgeTarget (pinned Y _⦋1⦌) k = edgeOf (pinned Y) L 0 2 :=
    (congrArg HoArrow.tgt hw).symm
  -- the path of right edges, of boundaries, and its lift
  obtain ⟨R₀, hR₀, hR₁, hRv, hRθ⟩ := exists_path_of_isIso_cell hF hZ
    (fun v => (levelMap_edgeOf_vertex L 1 2 (by decide) v).trans
      ((hv _).symm.trans (levelMap_edgeOf_vertex L' 1 2 (by decide) v).symm)) θ
  have hend : ∀ (z : (mapSpace (Local.part Local.pairCorner).toDiagram Z) _⦋0⦌)
      (M : levelPoint (pinned Y) 2), mapPoint (pinnedι Y) M = cornerTop z →
      mapPoint (pinnedι Y) (edgeOf (pinned Y) M 1 2) =
        edgeOf Y (boundaryTop ((cornerBoundaryMap Z).app (op ⦋0⦌) z)) 1 2 := fun z M hM =>
    (IsPinned.mapPoint_edgeOf (pinnedι Y) M 1 2).trans (congrArg (fun t => edgeOf Y t 1 2) hM)
  obtain ⟨B, hB₀, hB₁, hBl, R, hR, hRv', hRR⟩ := exists_path_cornerBoundary hF hZ
    (β := (cornerBoundaryMap Z).app (op ⦋0⦌) y) (β' := (cornerBoundaryMap Z).app (op ⦋0⦌) y')
    ((boundaryLeftMap_fst u).trans (boundaryLeftMap_fst u').symm) R₀
    (by rw [← Category.assoc, hR₀, SSet.const_comp]; exact congrArg SSet.const (hend y L hL))
    (by rw [← Category.assoc, hR₁, SSet.const_comp]; exact congrArg SSet.const (hend y' L' hL'))
    (fun i => Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![1, 2] i)) L)
    (fun i => (hRv i).trans (congrArg SSet.const (levelMap_edgeOf_vertex L 1 2 (by decide) i)))
  obtain ⟨Yp, y₂, hYp, hY₀, hY₁⟩ := exists_lift_boundaryPath hF y B hB₀
  have hleft : Yp ≫ p = SSet.const o := by
    rw [show p = _ from cornerLeftMap_eq Z, ← Category.assoc, hYp, hBl]
    exact congrArg SSet.const (boundaryLeftMap_fst u)
  -- the pinned paths over it
  obtain ⟨Γ, hΓ, hΓv, hΓ₀, hΓ₁, hΓ2, hΓ0⟩ := exists_top_path o Yp hleft (hfst u) hY₀
    (by rw [hYp, hB₁]) hL hL' hv (by rw [hYp]; exact hR) hRv'
  obtain ⟨Q, hQ, hQv, hQ₀, hQs, hQt⟩ := exists_box_path o Yp hleft (hfst u) hY₀ hk hs ht hΓ hΓv
  obtain ⟨k₂, hQ₁, hk₂, hk₂v, hk₂s, hk₂t⟩ := exists_endSquare hY₁ hΓ₁ hQ hQv hQs hQt
  obtain ⟨w₂, hw₂⟩ : ∃ w₂ : (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ))).isPinned.Cell (edgeOf (pinned Y) P 0 1)
        (edgeOf (pinned Y) L' 0 2), HoPoint.arrow w₂ = HoArrow.ofEdge k₂ :=
    ⟨HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) k₂ hk₂s hk₂t, HoPoint.arrow_edgeHom _ _ _⟩
  have hww : w₂ = w' := (comp_paste_of_path (hZ := hZ) hΓ₀ hΓ₁ hΓ2 h01
    (by rw [hΓ0, hRR]; exact hRθ) hQ₀ hQ₁ hQs hQt hw hw₂).symm.trans hθ
  -- the end of the path and the second corner
  let u₁ : (pullback p (SSet.const (X := Δ[0]) o) : SSet.{0}) _⦋0⦌ :=
    SSet.yonedaEquiv (intervalVertex 1 ≫ pullback.lift Yp (SSet.stdSimplex.isTerminalObj₀.from _)
      (hleft.trans (SSet.comp_const _ _).symm))
  have hu₁ : (pullback.fst p _).app _ u₁ = y₂ := by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, pullback.lift_fst, hY₁, SSet.yonedaEquiv_const]
  refine (π₀_mk_eq_of_path_over Yp hleft hY₀ (hY₁.trans (congrArg SSet.const hu₁.symm))).trans
    (π₀_mk_eq_of_boundary (hZ := hZ) hF ?_ (hk₂.trans (congrArg cornerBox hu₁).symm) hk' hL'
      (fun i => (hk₂v i).trans (hc i).symm) hk₂s hk₂t ((congrArg HoPoint.arrow hww).symm.trans hw₂)
      hw')
  rw [hu₁]
  exact eq_of_const_eq (by rw [← SSet.const_comp, ← hY₁, Category.assoc, hYp, hB₁])

end CobordismLow.DimensionTwo.DualPart
