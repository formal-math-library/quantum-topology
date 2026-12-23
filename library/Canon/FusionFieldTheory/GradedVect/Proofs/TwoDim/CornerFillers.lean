/-
Pinned squares of corners joined relative to their boundary.
-/
import Canon.CobordismGeneral.Algebras.Proofs.ArrowClasses
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CornerFillers
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CornerUnit
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PairExtension
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PinnedPaths
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.SquareBoundary
import Canon.Lemmas.FusionFieldTheory.FixedPoints.StrictVertex
import Canon.Lemmas.SSet.HomSpaceNerve

/-!
# The cells of the squares of corners

Maps out of the corner of a pair which lie in one component relative to the boundary of the corner
have squares joined through squares with the same four sides. So a pinned square over the one has
a companion over the other with the same pins, and the two give the same cell: every property of
cells holds at both or at neither.

## Main results

* `FusionFieldTheory.TwoDim.ofEdge_eq_of_family`: a family with constant ends gives one arrow.
* `FusionFieldTheory.TwoDim.exists_pinned_cornerFiller`: **the companion square.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HomotopicalAlgebra CobordismLow
open HigherCat hiding pinned
open HigherCat.Bridge (pinned pinnedι)
open CobordismLow.Local (unitIndex part boundary pairCorner)
open CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory.TwoDim

/-- The vertices of the square of the corner in the first direction. -/
theorem cornerVertices_zero : ∀ x, Local.cornerVertices 0 x =
    (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)).toOrderHom x := fun x => match x with
  | (0 : Fin 2) => rfl
  | (1 : Fin 2) => rfl

/-- The vertices of the square of the corner in the second direction. -/
theorem cornerVertices_one : ∀ x, Local.cornerVertices 1 x =
    (SimplexCategory.δ (2 : Fin 3)).toOrderHom x := fun x => match x with
  | (0 : Fin 2) => rfl
  | (1 : Fin 2) => rfl

/-- Two families of pinned squares with the same sides in the second direction have the same side
in the first direction when these sides have the same value. -/
theorem pinned_row_ext {W : SimplicialObject (SimplicialObject SSet.{0})} {S : SSet.{0}}
    {K K' : S ⟶ (pinned W _⦋1⦌) _⦋1⦌} {j : Fin 2}
    (hc : K ≫ squareColumns (pinned W) (op ⦋1⦌) = K' ≫ squareColumns (pinned W) (op ⦋1⦌))
    (h : (K ≫ (pinned W _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op) ≫
        ((pinnedι W).app (op ⦋1⦌)).app (op ⦋0⦌) =
      (K' ≫ (pinned W _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op) ≫
        ((pinnedι W).app (op ⦋1⦌)).app (op ⦋0⦌)) :
    K ≫ (pinned W _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op =
      K' ≫ (pinned W _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op := by
  have hv : ∀ v : Fin 2, (pinned W _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op ≫
        Bridge.vertexApp (pinned W) (op ⦋1⦌) (op ⦋0⦌) v =
      Bridge.vertexApp (pinned W) (op ⦋1⦌) (op ⦋1⦌) v ≫
        (pinned W _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op := fun v ↦
    ((pinned W).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).naturality _
  refine (isPullback_pinned_columns (Y := W) (op ⦋0⦌)).hom_ext h ?_
  have h₀ := congrArg (· ≫ CartesianMonoidalCategory.fst _ _) hc
  have h₁ := congrArg (· ≫ CartesianMonoidalCategory.snd _ _) hc
  simp only [Category.assoc, lift_fst, lift_snd] at h₀ h₁
  ext : 1 <;> simp only [Category.assoc, lift_fst, lift_snd]
  · rw [hv, ← Category.assoc, h₀, Category.assoc]
  · rw [hv, ← Category.assoc, h₁, Category.assoc]

/-- A family of points of level `1` with constant ends over a Kan complex gives one arrow on each
component. -/
theorem ofEdge_eq_of_family {X : SimplicialObject SSet.{0}} {P : SSet.{0}} [SSet.KanComplex P]
    (K : P ⟶ X _⦋1⦌) {e : Fin 2 → (X _⦋0⦌) _⦋0⦌}
    (hK : ∀ i, K ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op = SSet.const (e i))
    {p q : P _⦋0⦌} (h : SSet.π₀.mk p = SSet.π₀.mk q) :
    HoArrow.ofEdge (K.app (op ⦋0⦌) p) = HoArrow.ofEdge (K.app (op ⦋0⦌) q) := by
  obtain ⟨γ⟩ := Canon.nonempty_edge_of_π₀_mk_eq h
  have hend : ∀ i (x : P _⦋0⦌), (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌)
      (K.app (op ⦋0⦌) x) = e i := fun i x ↦
    (ConcreteCategory.congr_hom (NatTrans.congr_app (hK i) (op ⦋0⦌)) x).trans
      (SSet.const_app_vertex _ _)
  have hγ : CobordismGeneral.Algebras.FixesEnds X (γ.map K) := by
    refine ⟨?_, ?_⟩
    · exact ((ConcreteCategory.congr_hom (NatTrans.congr_app (hK 0) (op ⦋1⦌)) γ.edge)).trans
        (congrArg ((X _⦋0⦌).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op) (hend 0 p).symm)
    · exact ((ConcreteCategory.congr_hom (NatTrans.congr_app (hK 1) (op ⦋1⦌)) γ.edge)).trans
        (congrArg ((X _⦋0⦌).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op) (hend 1 p).symm)
  rw [← HoArrow.mk_point_eq_ofEdge (K.app (op ⦋0⦌) p) rfl rfl,
    ← HoArrow.mk_point_eq_ofEdge (K.app (op ⦋0⦌) q) ((hend 0 q).trans (hend 0 p).symm)
      ((hend 1 q).trans (hend 1 p).symm)]
  exact congrArg (fun c ↦ (⟨_, _, c⟩ : HoArrow X))
    (CobordismGeneral.Algebras.π₀_mk_point_eq_of_fixesEnds (γ.map K) hγ rfl rfl _ _)

/-- **The companion square.** If two maps out of the corner lie in one component relative to their
boundary, every pinned square over the square of the one has a companion over the square of the
other with the same sides in the second direction, and the two give the same arrow of the row. -/
theorem exists_pinned_cornerFiller {Z : Local.Diagram 2} (hF : Canon.IsInjectivelyFibrant Z)
    {β : (mapSpace (part Local.cornerBoundary).toDiagram Z) _⦋0⦌}
    {y y' : (mapSpace (part pairCorner).toDiagram Z) _⦋0⦌}
    {hy : (cornerBoundaryMap Z).app (op ⦋0⦌) y = β}
    {hy' : (cornerBoundaryMap Z).app (op ⦋0⦌) y' = β}
    (he : SSet.π₀.mk (strictVertex (cornerBoundaryMap Z) y hy) =
      SSet.π₀.mk (strictVertex (cornerBoundaryMap Z) y' hy'))
    {k : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hk : imageAt (pinnedι (diagramCells Z)) k = cornerBox y) :
    ∃ k' : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌,
      imageAt (pinnedι (diagramCells Z)) k' = cornerBox y' ∧
      (squareColumns (pinned (diagramCells Z)) (op ⦋1⦌)).app (op ⦋0⦌) k' =
        (squareColumns (pinned (diagramCells Z)) (op ⦋1⦌)).app (op ⦋0⦌) k ∧
      HoArrow.ofEdge (X := pinned (diagramCells Z) _⦋1⦌) k' =
        HoArrow.ofEdge (X := pinned (diagramCells Z) _⦋1⦌) k := by
  let W := diagramCells Z
  let P := (pullback (cornerBoundaryMap Z) (SSet.const β : Δ[0] ⟶ _) : SSet.{0})
  have (X : Local.Diagram 2) : SSet.KanComplex (mapSpace X Z) := Canon.mapSpace.kanComplex hF
  have : Fibration (cornerBoundaryMap Z) := Canon.mapSpace.fibration_precomp _ hF
  have := kanComplex_stdSimplex_zero.{0}
  have sq := IsPullback.of_hasPullback (cornerBoundaryMap Z) (SSet.const β : Δ[0] ⟶ _)
  have : Fibration (pullback.snd (cornerBoundaryMap Z) (SSet.const β : Δ[0] ⟶ _)) :=
    fibration_of_isPullback sq
  have : SSet.KanComplex P :=
    isFibrant_of_fibration (pullback.snd (cornerBoundaryMap Z) (SSet.const β : Δ[0] ⟶ _))
  let vtx : ∀ o : (mapSpace (part pairCorner).toDiagram Z) _⦋0⦌,
      (cornerBoundaryMap Z).app (op ⦋0⦌) o = β → P _⦋0⦌ := fun o ho ↦
    SSet.yonedaEquiv (pullback.lift (SSet.const o : Δ[0] ⟶ _) (𝟙 _)
      (by rw [SSet.const_comp, ho, Category.id_comp]))
  have hfst : ∀ o ho, (pullback.fst (cornerBoundaryMap Z) (SSet.const β : Δ[0] ⟶ _)).app
      (op ⦋0⦌) (vtx o ho) = o := fun o ho ↦ by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
  let j := hoPullback.lift (a := pullback.fst (cornerBoundaryMap Z) (SSet.const β : Δ[0] ⟶ _))
    (b := pullback.snd _ _) sq.w
  have hj : ∀ o ho, j.app (op ⦋0⦌) (vtx o ho) = strictVertex (cornerBoundaryMap Z) o ho := by
    intro o ho
    rw [← SSet.yonedaEquiv_comp, hoPullback.comp_lift, strictVertex]
    exact congrArg SSet.yonedaEquiv
      (hoPullback.lift_congr _ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _))
  have hz : SSet.π₀.mk (vtx y hy) = SSet.π₀.mk (vtx y' hy') := by
    refine (isWeakEquivalence_hoPullback_lift_of_fibration_fst sq).bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, hj y hy, hj y' hy', he]
  obtain ⟨w, e, -, hew, spo⟩ := Local.exists_isPushout_pairCorner
  let B : P ⟶ (W _⦋1⦌) _⦋1⦌ :=
    pullback.fst _ _ ≫ mapSpace.precomp e Z ≫ (unitValue Z).hom
  have hbox : ∀ o ho, B.app (op ⦋0⦌) (vtx o ho) = cornerBox o := fun o ho ↦ by
    rw [NatTrans.comp_app_apply, hfst o ho]
    exact unitValue_precomp hew cornerVertices_zero cornerVertices_one le_rfl o _
  have hB : B ≫ squareBoundary Z =
      SSet.const ((mapSpace.precomp w Z).app (op ⦋0⦌) β) := by
    simp only [B, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Canon.mapSpace.precomp_comp, ← spo.w, Canon.mapSpace.precomp_comp, ← Category.assoc,
      pullback.condition, Category.assoc, SSet.const_comp, SSet.comp_const]
  have hconst : ∀ {T : SSet.{0}} (q : (W _⦋1⦌) _⦋1⦌ ⟶ T)
      (q' : mapSpace (part (boundary 1 unitIndex)).toDiagram Z ⟶ T),
      squareBoundary Z ≫ q' = q → B ≫ q = SSet.const (q.app (op ⦋0⦌) (cornerBox y)) := by
    rintro T _ q' rfl
    rw [← Category.assoc, hB, SSet.const_comp, ← hbox y hy]
    exact congrArg (fun z ↦ SSet.const (q'.app (op ⦋0⦌) z))
      ((ConcreteCategory.congr_hom (NatTrans.congr_app hB (op ⦋0⦌)) _).trans
        (SSet.const_app_vertex _ _)).symm
  let c := (squareColumns (pinned W) (op ⦋1⦌)).app (op ⦋0⦌) k
  have sC := isPullback_pinned_columns (Y := W) (op ⦋1⦌)
  have hcols : B ≫ squareColumns W (op ⦋1⦌) = SSet.const c ≫
      (((pinnedι W).app (op ⦋0⦌)).app (op ⦋1⦌) ⊗ₘ ((pinnedι W).app (op ⦋0⦌)).app (op ⦋1⦌)) := by
    rw [hconst _ _ (squareBoundary_columns Z), SSet.const_comp, ← hk]
    exact congrArg SSet.const (ConcreteCategory.congr_hom (NatTrans.congr_app sC.w (op ⦋0⦌)) k)
  let K := sC.lift B (SSet.const c) hcols
  have hKc : K ≫ squareColumns (pinned W) (op ⦋1⦌) = SSet.const c := sC.lift_snd _ _ _
  have hKimg : ∀ o ho, imageAt (pinnedι W) (K.app (op ⦋0⦌) (vtx o ho)) = cornerBox o := fun o ho ↦
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (sC.lift_fst B (SSet.const c) hcols) (op ⦋0⦌)) _).trans (hbox o ho)
  have hKcol : ∀ q, (squareColumns (pinned W) (op ⦋1⦌)).app (op ⦋0⦌) (K.app (op ⦋0⦌) q) = c :=
    fun q ↦ (ConcreteCategory.congr_hom (NatTrans.congr_app hKc (op ⦋0⦌)) q).trans
      (SSet.const_app_vertex _ _)
  have hK₁ : K.app (op ⦋0⦌) (vtx y hy) = k := by
    refine eq_of_const_eq (sC.hom_ext ?_ ?_)
    · rw [SSet.const_comp, SSet.const_comp]
      exact congrArg SSet.const ((hKimg y hy).trans hk.symm)
    · rw [SSet.const_comp, SSet.const_comp, hKcol]
  have hrow : ∀ i : Fin 2, K ≫ (pinned W _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op =
      SSet.const (((pinned W _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌) k) := by
    intro i
    rw [← SSet.const_comp]
    refine pinned_row_ext (hKc.trans (SSet.const_comp _ _).symm) ?_
    rw [Category.assoc, Category.assoc, ((pinnedι W).app (op ⦋1⦌)).naturality,
      ← Category.assoc, ← Category.assoc, sC.lift_fst, SSet.const_comp,
      show (((pinnedι W).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k = cornerBox y from hk,
      SSet.const_comp]
    fin_cases i
    · exact hconst _ (boundaryRows Z ≫ CartesianMonoidalCategory.fst _ _)
        (by rw [← Category.assoc, squareBoundary_rows, lift_fst]; rfl)
    · exact hconst _ (boundaryRows Z ≫ CartesianMonoidalCategory.snd _ _)
        (by rw [← Category.assoc, squareBoundary_rows, lift_snd]; rfl)
  refine ⟨_, hKimg y' hy', hKcol _, ?_⟩
  exact (ofEdge_eq_of_family (X := pinned W _⦋1⦌) K hrow hz.symm).trans (congrArg _ hK₁)

end FusionFieldTheory.TwoDim
