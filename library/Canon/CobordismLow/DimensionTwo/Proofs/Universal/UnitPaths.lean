import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CellFillers
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CornerPaths
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CornerUnit

/-!
# Units move along paths

A path of squares onto the long sides of a path of triangles lifts to pins from given ones, and
the arrows of the paths of edges are invertible cells between the pins at the two ends.  So a
square carries a unit when the first of the path does, and a universal cap depends only on the
component of its corner.

## Main results

* `CobordismLow.DimensionTwo.DualPart.exists_cells_of_path`, `IsUnitSquare.of_path`
* `CobordismLow.DimensionTwo.DualPart.IsUnitCorner.of_π₀_eq`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HomotopicalAlgebra
open SSet.modelCategoryQuillen
open scoped Bicategory
open Canon (mapSpace)

namespace CobordismLow.DimensionTwo.DualPart

/-- An arrow which is the arrow of a path of objects is invertible. -/
theorem isIso_of_arrow_pathArrow {W : SimplicialObject SSet.{0}} {hW : IsSegalSpace W}
    {p q : HoPoint hW} (f : p ⟶ q) (Γ : (Δ[1] : SSet.{0}) ⟶ W _⦋0⦌)
    (h : HoPoint.arrow f = (pathArrow Γ).map (constMap W)) : IsIso f :=
  HoPoint.IsPath.isIso ⟨pathArrow Γ,
    ((constMap_app_zero_apply W _).symm.trans (congrArg HoArrow.src h.symm)),
    ((constMap_app_zero_apply W _).symm.trans (congrArg HoArrow.tgt h.symm)), h.symm⟩

section Square

variable {Y : SimplicialObject (SimplicialObject SSet.{0})}
  {hrows : ∀ a, IsSegalSpace (Y.obj a)}
  {hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}
  {U U' : ((Y _⦋1⦌) _⦋1⦌) _⦋0⦌} {z z' : levelPoint Y 2}

/-- A path of squares onto the long sides of a path of triangles lifts from given pins. -/
theorem exists_pinned_paths {L : levelPoint (pinned Y) 2} {k : ((pinned Y _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hrows : ∀ a, IsSegalSpace (Y.obj a))
    (τU : (Δ[1] : SSet.{0}) ⟶ (Y _⦋1⦌) _⦋1⦌) (τz : (Δ[1] : SSet.{0}) ⟶ (Y _⦋2⦌) _⦋0⦌)
    (hτ : τU ≫ (Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op =
      τz ≫ (Y.map (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋0⦌))
    (hk : intervalVertex 0 ≫ τU =
      SSet.const ((((pinnedι Y).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k))
    (hL : intervalVertex 0 ≫ τz = SSet.const (mapPoint (pinnedι Y) L))
    (ht : edgeTarget (pinned Y _⦋1⦌) k = edgeOf (pinned Y) L 0 2) :
    ∃ (Q : (Δ[1] : SSet.{0}) ⟶ (pinned Y _⦋1⦌) _⦋1⦌)
      (Γ : (Δ[1] : SSet.{0}) ⟶ (pinned Y _⦋2⦌) _⦋0⦌),
      Q ≫ ((pinnedι Y).app (op ⦋1⦌)).app (op ⦋1⦌) = τU ∧
      Γ ≫ ((pinnedι Y).app (op ⦋2⦌)).app (op ⦋0⦌) = τz ∧
      intervalVertex 0 ≫ Q = SSet.const k ∧ intervalVertex 0 ≫ Γ = SSet.const L ∧
      Q ≫ (pinned Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op =
        Γ ≫ ((pinned Y).map (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋0⦌) := by
  have := fibration_pinnedι_app (Y := Y) hrows (op ⦋1⦌) (op ⦋1⦌)
  have := fibration_pinnedι_app (Y := Y) hrows (op ⦋0⦌) (op ⦋0⦌)
  obtain ⟨Q, hQ₀, hQ⟩ := exists_path_lift (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋1⦌))
    (SSet.const k) τU (hk.trans (SSet.const_comp _ _).symm)
  let t : (Δ[1] : SSet.{0}) ⟶ (pinned Y _⦋1⦌) _⦋0⦌ :=
    Q ≫ (pinned Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op
  have ht' : t ≫ ((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌) =
      τz ≫ (Y.map (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋0⦌) := by
    simp only [t, Category.assoc]
    rw [((pinnedι Y).app (op ⦋1⦌)).naturality, ← Category.assoc, hQ, hτ]
  obtain ⟨g₁, hg₁, hg₁'⟩ := exists_path_lift (((pinnedι Y).app (op ⦋0⦌)).app (op ⦋0⦌))
    (SSet.const (Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) L))
    (τz ≫ vertexApp Y (op ⦋2⦌) (op ⦋0⦌) (1 : Fin 3)) (by
      rw [← Category.assoc, hL]
      exact (SSet.const_comp _ _).trans ((congrArg SSet.const
        (levelMap_mapPoint (pinnedι Y) _ L)).trans (SSet.const_comp _ _).symm))
  have hend : ∀ i : Fin 2, (t ≫ vertexApp (pinned Y) (op ⦋1⦌) (op ⦋0⦌) i) ≫
      ((pinnedι Y).app (op ⦋0⦌)).app (op ⦋0⦌) =
      τz ≫ vertexApp Y (op ⦋2⦌) (op ⦋0⦌) (![0, 2] i) := fun i => by
    have e : SimplexCategory.const ⦋0⦌ ⦋1⦌ i ≫ SimplexCategory.δ (1 : Fin 3) =
        SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 2] i) := by revert i; decide
    rw [Category.assoc, ← NatTrans.comp_app, (pinnedι Y).naturality, NatTrans.comp_app,
      ← Category.assoc, ht', Category.assoc, ← NatTrans.comp_app, ← Functor.map_comp, ← op_comp, e]
  have hstart : ∀ i : Fin 2, intervalVertex 0 ≫ t ≫ vertexApp (pinned Y) (op ⦋1⦌) (op ⦋0⦌) i =
      SSet.const (Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 2] i)) L) := fun i => by
    simp only [t, Category.assoc]
    rw [← Category.assoc, hQ₀, SSet.const_comp]
    exact congrArg SSet.const ((congrArg (Bridge.levelMap _) ht).trans
      (IsPinned.levelMap_levelMap (by revert i; decide) L))
  obtain ⟨Γ, hΓ, hΓv⟩ := exists_pinned_lift (Y := Y) (a := op ⦋2⦌) (b := op ⦋0⦌) τz
    ![t ≫ vertexApp (pinned Y) (op ⦋1⦌) (op ⦋0⦌) 0, g₁,
      t ≫ vertexApp (pinned Y) (op ⦋1⦌) (op ⦋0⦌) 1] fun v => by
    fin_cases v
    exacts [hend 0, hg₁', hend 1]
  refine ⟨Q, Γ, hQ, hΓ, hQ₀, pinned_hom_ext (Y := Y) ?_ fun v => ?_,
    (pinned_hom_ext (Y := Y) ?_ fun i => ?_ : t = _)⟩
  · rw [Category.assoc, hΓ, hL]
    exact (SSet.const_comp _ _).symm
  · refine ((Category.assoc _ _ _).trans ((congrArg (intervalVertex 0 ≫ ·) (hΓv v)).trans ?_)).trans
      (SSet.const_comp _ _).symm
    fin_cases v
    exacts [hstart 0, hg₁, hstart 1]
  · rw [ht', Category.assoc, ← NatTrans.comp_app, (pinnedι Y).naturality, NatTrans.comp_app,
      ← Category.assoc, hΓ]
  · have e : SimplexCategory.const ⦋0⦌ ⦋1⦌ i ≫ SimplexCategory.δ (1 : Fin 3) =
        SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 2] i) := by revert i; decide
    refine Eq.trans ?_ (Eq.symm ((Category.assoc Γ _ _).trans (congrArg (Γ ≫ ·)
      ((NatTrans.comp_app _ _ _).symm.trans (congrArg (fun m => NatTrans.app m (op ⦋0⦌))
        ((Functor.map_comp _ _ _).symm.trans (congrArg (fun m => (pinned Y).map (Quiver.Hom.op m))
          e)))))))
    fin_cases i
    exacts [(hΓv 0).symm, (hΓv 2).symm]

/-- A path of squares onto the long sides of a path of triangles gives a commuting square of
cells between the pins at the two ends, whose sides are the arrows of the paths of edges. -/
theorem exists_cells_of_path {hrows : ∀ a, IsSegalSpace (Y.obj a)}
    {hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)} {L L' : levelPoint (pinned Y) 2}
    {P P' : levelPoint (pinned Y) 1} {k k' : ((pinned Y _⦋1⦌) _⦋1⦌) _⦋0⦌}
    {Q : (Δ[1] : SSet.{0}) ⟶ (pinned Y _⦋1⦌) _⦋1⦌} {Γ : (Δ[1] : SSet.{0}) ⟶ (pinned Y _⦋2⦌) _⦋0⦌}
    (hQ₀ : intervalVertex 0 ≫ Q = SSet.const k) (hQ₁ : intervalVertex 1 ≫ Q = SSet.const k')
    (hΓ₀ : intervalVertex 0 ≫ Γ = SSet.const L) (hΓ₁ : intervalVertex 1 ≫ Γ = SSet.const L')
    (hQt : Q ≫ (pinned Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op =
      Γ ≫ ((pinned Y).map (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋0⦌))
    {w : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) P 0 1)
      (edgeOf (pinned Y) L 0 2)} (hw : HoPoint.arrow w = HoArrow.ofEdge k)
    {w' : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) P' 0 1)
      (edgeOf (pinned Y) L' 0 2)} (hw' : HoPoint.arrow w' = HoArrow.ofEdge k') :
    ∃ (e : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) P 0 1)
        (edgeOf (pinned Y) P' 0 1))
      (A : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) L 0 1)
        (edgeOf (pinned Y) L' 0 1))
      (B : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) L 1 2)
        (edgeOf (pinned Y) L' 1 2)),
      HoPoint.arrow e = (pathArrow (Q ≫ (pinned Y _⦋1⦌).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)).map (constMap (pinned Y _⦋1⦌)) ∧
      HoPoint.arrow A = (pathArrow (Γ ≫ ((pinned Y).map
        (SimplexCategory.δ (2 : Fin 3)).op).app (op ⦋0⦌))).map (constMap (pinned Y _⦋1⦌)) ∧
      HoPoint.arrow B = (pathArrow (Γ ≫ ((pinned Y).map
        (SimplexCategory.δ (0 : Fin 3)).op).app (op ⦋0⦌))).map (constMap (pinned Y _⦋1⦌)) ∧
      w ≫ paste _ (hij := (by decide : (0 : Fin 3) ≤ 1)) (hjk := (by decide : (1 : Fin 3) ≤ 2))
        (hij' := (by decide : (0 : Fin 3) ≤ 1)) (hjk' := (by decide : (1 : Fin 3) ≤ 2)) A B =
          e ≫ w' := by
  let hW := (isMarked_pinned hrows hcols).isPinned
  have hend : ∀ {i : Fin 2} {c}, intervalVertex i ≫ Q = SSet.const c →
      pathEnd (Q ≫ (pinned Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) i =
        edgeSource (pinned Y _⦋1⦌) c := fun {i c} h => by
    refine (congrArg SSet.yonedaEquiv ?_).trans (SSet.yonedaEquiv_const _)
    rw [← Category.assoc, h, SSet.const_comp]
  obtain ⟨e, he⟩ := HoPoint.exists_arrow_eq (hZ := hW.segal 1)
    ((pathArrow (Q ≫ (pinned Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)).map
      (constMap (pinned Y _⦋1⦌))) (p := ⟨edgeOf (pinned Y) P 0 1⟩)
    (q := ⟨edgeOf (pinned Y) P' 0 1⟩)
    ((constMap_app_zero_apply _ _).trans ((hend hQ₀).trans (congrArg HoArrow.src hw).symm))
    ((constMap_app_zero_apply _ _).trans ((hend hQ₁).trans (congrArg HoArrow.src hw').symm))
  obtain ⟨T, hface⟩ := exists_cell_of_trianglePath hW hΓ₀ hΓ₁
  have hVarr := hface _ (IsPinned.levelMap_δ_one L (by decide : (0 : Fin 3) ≤ 1) (by decide))
    (IsPinned.levelMap_δ_one L' (by decide : (0 : Fin 3) ≤ 1) (by decide))
  rw [← paste_eq_face hW (hij := (by decide : (0 : Fin 3) ≤ 1))
    (hjk := (by decide : (1 : Fin 3) ≤ 2)) (hij' := (by decide : (0 : Fin 3) ≤ 1))
    (hjk' := (by decide : (1 : Fin 3) ≤ 2)) T rfl rfl] at hVarr
  exact ⟨e, _, _, he, hface _ _ _, hface _ _ _,
    HoPoint.comp_eq_comp_of_edgePath Q hQ₀ hQ₁ _ _ rfl hQt.symm w hw w' hw' e he _ hVarr⟩

/-- **Units move along paths.** -/
theorem IsUnitSquare.of_path (hU : IsUnitSquare hrows hcols U z)
    (τU : (Δ[1] : SSet.{0}) ⟶ (Y _⦋1⦌) _⦋1⦌) (τz : (Δ[1] : SSet.{0}) ⟶ (Y _⦋2⦌) _⦋0⦌)
    (hτ : τU ≫ (Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op =
      τz ≫ (Y.map (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋0⦌))
    (hU₀ : intervalVertex 0 ≫ τU = SSet.const U) (hU₁ : intervalVertex 1 ≫ τU = SSet.const U')
    (hz₀ : intervalVertex 0 ≫ τz = SSet.const z) (hz₁ : intervalVertex 1 ≫ τz = SSet.const z') :
    IsUnitSquare hrows hcols U' z' := by
  obtain ⟨L, P, k, w, a, b, f, g, i₀₁, i₁₂, φ, adj, rfl, rfl, hw, _, _, _, hη⟩ := hU
  let hW := (isMarked_pinned hrows hcols).isPinned
  obtain ⟨Q, Γ, hQ, hΓ, hQ₀, hΓ₀, hQt⟩ := exists_pinned_paths hrows τU τz hτ hU₀ hz₀
    (congrArg HoArrow.tgt hw).symm
  obtain ⟨k', hQ₁⟩ : ∃ k', intervalVertex 1 ≫ Q = SSet.const k' := ⟨_, eq_const_yonedaEquiv _⟩
  obtain ⟨L', hΓ₁⟩ : ∃ L', intervalVertex 1 ≫ Γ = SSet.const L' := ⟨_, eq_const_yonedaEquiv _⟩
  let P' : levelPoint (pinned Y) 1 := edgeSource (pinned Y _⦋1⦌) k'
  have hT₁ : edgeTarget (pinned Y _⦋1⦌) k' = edgeOf (pinned Y) L' 0 2 := eq_of_const_eq (by
    refine (SSet.const_comp k' ((pinned Y _⦋1⦌).map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).symm.trans ((congrArg (· ≫ _) hQ₁.symm).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hQt).trans ?_)))
    rw [← Category.assoc, hΓ₁, SSet.const_comp]
    exact congrArg SSet.const
      (congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ => Bridge.levelMap θ L') (by decide)))
  obtain ⟨w', hw'⟩ := HoPoint.exists_arrow_eq (hZ := hW.segal 1) (HoArrow.ofEdge k')
    (p := ⟨edgeOf (pinned Y) P' 0 1⟩) (q := ⟨edgeOf (pinned Y) L' 0 2⟩) (edgeOf_self P').symm hT₁
  obtain ⟨eS, A, B, heS, hA, hB, sq⟩ := exists_cells_of_path (hrows := hrows)
    (hcols := hcols) hQ₀ hQ₁ hΓ₀ hΓ₁ hQt hw hw'
  have := isIso_of_arrow_pathArrow eS _ heS
  have := isIso_of_arrow_pathArrow A _ hA
  have := isIso_of_arrow_pathArrow B _ hB
  refine ⟨L', P', k', w', a, b, f, g, inv A ≫ i₀₁, inv B ≫ i₁₂, inv eS ≫ φ, adj, ?_, ?_, hw',
    inferInstance, inferInstance, inferInstance, ?_⟩
  · exact eq_of_const_eq (by rw [← hz₁, ← hΓ, ← Category.assoc, hΓ₁, SSet.const_comp])
  · exact eq_of_const_eq (by rw [← hU₁, ← hQ, ← Category.assoc, hQ₁, SSet.const_comp])
  · rw [Category.assoc, ← hη]
    refine ((IsIso.eq_inv_comp eS).2 ?_)
    rw [← Category.assoc, ← sq, Category.assoc, paste_bracket, IsIso.hom_inv_id_assoc,
      IsIso.hom_inv_id_assoc]

end Square

variable {Z : Local.Diagram 2} {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)}

/-- The square of a map out of the corner lies onto the long side of its triangle. -/
theorem valueMap_box_target :
    valueMap (Z := Z) (s := Local.pairCorner) (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
        (SimplexCategory.δ (2 : Fin 3))
        (pairFace_mem_corner (by decide) (by decide) (Or.inl (by decide))) ≫
      ((diagramCells Z) _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op =
    valueMap (Z := Z) (s := Local.pairCorner)
        (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)
        (pairFace_mem_corner (by decide) (by decide) (Or.inr (by decide))) ≫
      ((diagramCells Z).map (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋0⦌) := by
  refine (valueMap_snd _ _ _ _
    (pairFace_mem_corner (by decide) (by decide) (Or.inl (by decide)))).trans
    (Eq.trans ?_ (valueMap_fst _ _ _ _
      (pairFace_mem_corner (by decide) (by decide) (Or.inr (by decide)))).symm)
  exact valueMap_congr (by decide) (by decide)

/-- **Universal caps depend only on the component.** -/
theorem IsUnitCorner.of_π₀_eq {y y' : (mapSpace (Local.part Local.pairCorner).toDiagram Z) _⦋0⦌}
    (hy : IsUnitCorner y hZ) (hF : Canon.IsInjectivelyFibrant Z)
    (e : SSet.π₀.mk y = SSet.π₀.mk y') : IsUnitCorner y' hZ := by
  have := Canon.mapSpace.kanComplex hF (X := (Local.part Local.pairCorner).toDiagram)
  obtain ⟨γ⟩ := Canon.nonempty_edge_of_π₀_mk_eq e
  refine IsUnitSquare.of_path hy (SSet.yonedaEquiv.symm γ.edge ≫ valueMap _ _ _)
    (SSet.yonedaEquiv.symm γ.edge ≫ valueMap _ _ _)
    (by rw [Category.assoc, Category.assoc, valueMap_box_target]) ?_ ?_ ?_ ?_
  all_goals rw [← Category.assoc]
  all_goals first
    | rw [intervalVertex_zero_comp_edge γ, SSet.const_comp]
    | rw [intervalVertex_one_comp_edge γ, SSet.const_comp]
  all_goals exact congrArg SSet.const (valueMap_app _ _ _ _)

end CobordismLow.DimensionTwo.DualPart
