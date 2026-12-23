import Canon.CobordismLow.DimensionTwo.Proofs.Assembly.ExchangeMembership
import Canon.CobordismLow.DimensionTwo.Proofs.Assembly.MiddleScalars
import Canon.CobordismLow.DimensionTwo.Proofs.Assembly.MinimumClasses
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.ExchangeParameters
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.ExchangePaths
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CornerAdjunction
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.ElbowEvaluations
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.EmptyValues
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.ExchangeGood

/-!
# Every map sees universal caps on the births of indices one and two

At each parameter of the births of indices one and two the corner of the configuration and the
upper left box of the births of indices zero and one in a direction are, in components, the two
saddle sides of the saddle passing a cusp with one frame.  So a map out of the bordisms with the
births of indices zero and one carries a unit in that corner as soon as its values at the two
sides, pinned, are exchanged by bendings along elbows which are evaluations.  The middle objects
are over no label, the square over the upper left box is the counit of an adjunction, and the
exchange makes the square over the corner its unit.

## Main results

* `CobordismLow.DimensionTwo.DualPart.exists_adjunction_of_square`: the counit.
* `CobordismLow.Local.exists_exchange_values`: the two boxes at the two saddle sides.
* `CobordismLow.Local.isUnitCorner_of_exchange`: the exchange makes the cap universal.
* `CobordismLow.Local.mk_mem_classesOver_birthOneTwo`: the classes of all maps.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge HigherBord
open Canon.Bordism (StructuredFamily)
open CobordismLow.DimensionTwo
open CobordismLow.DimensionTwo.Generation (vertexApp saddleSub saddleSub_le birthSub
  noCriticalSub_le minimumSub_le)
open CobordismLow.DimensionTwo.Framed
open CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace)
open SSet.modelCategoryQuillen
open scoped Bicategory

noncomputable section

namespace CobordismLow.DimensionTwo.DualPart

variable {Z : Local.Diagram 2} {y : (mapSpace (Local.part Local.pairRegion).toDiagram Z) _⦋0⦌}
  (hF : Canon.IsInjectivelyFibrant Z) {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)}

include hF in
/-- A pinned square between loops, the second an identity, in the component of the upper left box
of a configuration which forces units is the counit of an adjunction. -/
theorem exists_adjunction_of_square
    (hleft : (boxArrow y 0 1 (by decide) (SimplexCategory.δ (2 : Fin 3))
      (pairFace_mem (by decide) (by decide))).IsIso)
    (hright : (boxArrow y 2 3 (by decide) (SimplexCategory.δ (0 : Fin 3))
      (pairFace_mem (by decide) (by decide))).IsIso)
    (hlong : (boxArrow y 0 3 (by decide) (SimplexCategory.δ (1 : Fin 3))
      (pairFace_mem (by decide) (by decide))).IsIso)
    {x₁ : levelPoint (diagramCells Z) 0}
    (hbottom : SSet.π₀.mk (cellValue y (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) (pairFace_mem (by decide) (by decide))) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x₁))
    (hadj : IsAdjointable (diagramCells Z) (cellValue y (SimplexCategory.mkOfLe (n := 3) 1 2
      (by decide)) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (pairFace_mem (by decide) (by decide))))
    (hscalar : HasScalars (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ)) (cellValue y
        (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (pairFace_mem (by decide) (by decide))))
    {Q : MarkedBicat (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ)))}
    (k : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌) {g₀ g₁ : Q ⟶ Q}
    (hs : edgeSource (pinned (diagramCells Z) _⦋1⦌) k = g₀.edge)
    (ht : edgeTarget (pinned (diagramCells Z) _⦋1⦌) k = g₁.edge) (j₁ : g₁ ≅ 𝟙 Q)
    (hk : SSet.π₀.mk ((((pinnedι (diagramCells Z)).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k) =
      SSet.π₀.mk (cellValue y (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide))
        (SimplexCategory.δ (0 : Fin 3)) (pairFace_mem (by decide) (by decide)))) :
    ∃ (a : MarkedBicat (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
        (isSegalSpace_cells_column hZ (1 : ℕ)))) (f : a ⟶ Q) (g : Q ⟶ a)
      (adj : Bicategory.Adjunction f g) (c : g₀ ≅ g ≫ f),
      c.hom ≫ adj.counit =
          (HoPoint.edgeHom (p := g₀.point) (q := g₁.point) k hs ht : g₀ ⟶ g₁) ≫ j₁.hom ∧
      SSet.π₀.mk (HigherCat.Bridge.mapPoint (pinnedι (diagramCells Z)) g.edge) =
        SSet.π₀.mk (edgeOf (diagramCells Z) (oldMiddle (oldPart y)) 0 1) := by
  let hrows := isSegalSpace_cells_row hZ (1 : ℕ)
  let hcols := isSegalSpace_cells_column hZ (1 : ℕ)
  let h := isMarked_pinned hrows hcols
  let p := ((pinnedι (diagramCells Z)).app (op ⦋1⦌)).app (op ⦋1⦌)
  have : HomotopicalAlgebra.Fibration p := fibration_pinnedι_app hrows (op ⦋1⦌) (op ⦋1⦌)
  have := (hrows (op ⦋1⦌)).kanComplex_obj (op ⦋1⦌)
  let hK : IsSegalSpace (constSimplicialSpace ((diagramCells Z _⦋1⦌) _⦋1⦌)) := isSegalSpace_const _
  obtain ⟨γ⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := hK) (p := ⟨p.app _ k⟩)
    (q := ⟨cellValue y (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide))
      (SimplexCategory.δ (0 : Fin 3)) (pairFace_mem (by decide) (by decide))⟩) hk
  obtain ⟨e, -, he, hek⟩ := exists_constSpace_arrow_lift p (HoPoint.arrow γ.hom) k rfl
  have hKU : p.app (op ⦋0⦌) e.tgt = cellValue y (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide))
      (SimplexCategory.δ (0 : Fin 3)) (pairFace_mem (by decide) (by decide)) :=
    congrArg HoArrow.tgt he
  obtain ⟨α, β, hαβ⟩ := HoPoint.exists_iso_comp_edgeHom (hZ := h.isPinned.segal 1) hek
    (p := ⟨edgeSource (pinned (diagramCells Z) _⦋1⦌) e.tgt⟩)
    (q := ⟨edgeTarget (pinned (diagramCells Z) _⦋1⦌) e.tgt⟩) (p' := g₀.point) (q' := g₁.point)
    rfl rfl hs ht
  let ψ : h.isPinned.Cell (edgeTarget (pinned (diagramCells Z) _⦋1⦌) e.tgt) (idArr Q).edge :=
    (β ≪≫ (⟨j₁.hom, j₁.inv, j₁.hom_inv_id, j₁.inv_hom_id⟩ : g₁.point ≅ (idArr Q).point)).hom
  have : IsIso ψ := Iso.isIso_hom _
  obtain ⟨a, f, g, adj, i, hi, hg, -⟩ := exists_adjunction_of_vertex y hF hZ hleft hright hlong
    hbottom hadj hscalar ψ hKU
  refine ⟨a, f, g, adj, isoOfCell (α.symm ≪≫ i), ?_, hg⟩
  show (α.inv ≫ i.hom) ≫ adj.counit = HoPoint.edgeHom k hs ht ≫ j₁.hom
  rw [Category.assoc, hi, Iso.inv_comp_eq]
  show _ ≫ (β.hom ≫ _) = _
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hαβ).trans (Category.assoc _ _ _))

/-- The unit at one label is over no label. -/
theorem exists_mark_unitLabel (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    (z : LabelBicat hZ oneLabel) : ∃ p : (Z.obj (Local.Index.mk 0 (cellIndex 0 0))) _⦋0⦌,
    ((labelMap hZ unitLabel).obj z).mark =
      (Z.map (intoOne (cellIndex 0 0))).app (op ⦋0⦌) p := by
  refine ⟨(Z.map (outOfOne (cellIndex 0 0))).app (op ⦋0⦌) z.mark, ?_⟩
  have h₀ : gammaToZero 1 = SegalGamma.ofFun (m' := 0) ![0] := SegalGamma.hom_ext (by decide)
  show (((Functor.curry.obj Z).map (gammaToZero 1 ≫ SegalGamma.unitHom (1 : ℕ))).app
    (op (cellIndex 0 0))).app (op ⦋0⦌) z.mark = _
  rw [Functor.map_comp, h₀,
    SegalGamma.hom_zero_ext (SegalGamma.unitHom (1 : ℕ)) (SegalGamma.ofFun (m' := 1) ![])]
  rfl

/-- An object at the end of a 1-morphism over an edge of the values is joined by an invertible
1-morphism to any object in the component of the end of that edge. -/
theorem exists_invertible_of_π₀_mk_end (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    {Q a e : LabelBicat hZ oneLabel} (g : Q ⟶ a) {x : levelPoint (diagramCells Z) 1}
    (hg : SSet.π₀.mk (HigherCat.Bridge.mapPoint (pinnedι (diagramCells Z)) g.edge) = SSet.π₀.mk x)
    (he : SSet.π₀.mk (levelMap (SimplexCategory.δ (0 : Fin 2)) x) = SSet.π₀.mk e.mark) :
    ∃ ja : a ⟶ e, IsInvertible ja := by
  refine exists_invertible_of_π₀_eq ?_
  have h := (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
    (isSegalSpace_cells_column hZ (1 : ℕ))).π₀_eq_of_mark_eq (x := endOf g.edge)
      (y := pinPoint a.mark) (g.end_eq.trans (markOf_pinPoint a.mark).symm)
  have h' := π₀_mk_app_eq (((pinnedι (diagramCells Z)).app (op ⦋0⦌)).app (op ⦋0⦌)) h
  refine ((congrArg SSet.π₀.mk (mapPoint_pinnedι_pinPoint a.mark)).symm.trans h'.symm).trans ?_
  exact (congrArg SSet.π₀.mk (levelMap_mapPoint _ _ g.edge).symm).trans
    ((IsMarked.π₀_levelMap_eq _ hg).trans he)

end CobordismLow.DimensionTwo.DualPart

namespace CobordismLow.Local

open CobordismLow.Sites (pairProfile pairProfile_cut_left pairProfile_cut_right birthOneTwoOld
  birthZeroOnePair rotatedFrames signFrames stdReading signSimplices exists_exchange_parameters
  BirthPath.sideMember)
open CobordismLow.Slices (directionSimplices)

variable {Z : Diagram 2}

/-- The square of the corner is in the old data. -/
theorem face_cornerVertices_mem_old :
    face (d := Index.mk 1 unitIndex)
      (faceHom cornerVertices (Function.Embedding.refl (Fin 1))) ∈ pairOld := by
  refine pairCorner_le_old ?_
  rw [← Category.comp_id (faceHom cornerVertices (Function.Embedding.refl (Fin 1))),
    face_faceHom_comp]
  refine pairCorner.lower (embFace_mono _ _ (le_topFace _)) ?_
  have e₀ : (Finset.univ : Finset (Fin 2)).map (cornerVertices 0).toEmbedding =
      ({1, 3} : Finset (Fin 4)) := rfl
  have e₁ : (Finset.univ : Finset (Fin 2)).map (cornerVertices 1).toEmbedding =
      ({0, 1} : Finset (Fin 3)) := rfl
  exact ⟨⟨e₀.subset.trans (by decide : ({1, 3} : Finset (Fin 4)) ⊆ {1, 2, 3}), e₁.subset⟩,
    fun h ↦ (by decide : ¬ ({2} : Finset (Fin 4)) ⊆ {1, 3}) (h.2.1.trans e₀.subset)⟩

/-- The square of the corner is in the configuration. -/
theorem face_cornerVertices_mem :
    face (d := Index.mk 1 unitIndex)
      (faceHom cornerVertices (Function.Embedding.refl (Fin 1))) ∈ pairRegion :=
  (pairOld_le.trans pairCell_le) face_cornerVertices_mem_old

/-- The value of a member at a face through the unit square is the value at the image of the
box. -/
theorem π₀_mk_cellValue_squareFace {Y : Diagram 2} {p : LowerSet (Face 1 pairIndex)} {L : SSet.{0}}
    (w : (part p).toDiagram ⋙ tensorRight L ⟶ Y) (t : L _⦋0⦌) (y : (mapSpace Y Z) _⦋0⦌)
    {α : ⦋1⦌ ⟶ ⦋3⦌} {β : ⦋1⦌ ⟶ ⦋2⦌} {φ : Index.mk 1 pairIndex ⟶ Index.mk 1 unitIndex}
    (h : face (d := Index.mk 1 (DualPart.cellIndex 1 1)) (pairFace α β) ∈ p)
    (h' : face (d := Index.mk 1 unitIndex) φ ∈ p)
    (hφ : pairFace α β = φ ≫ squareFace (𝟙 ⦋1⦌) (𝟙 ⦋1⦌))
    {z : (Y.obj (Index.mk 1 unitIndex)) _⦋0⦌}
    (hz : SSet.π₀.mk ((w.app (Index.mk 1 unitIndex)).app (op ⦋0⦌) (⟨φ, h'⟩, t)) =
      SSet.π₀.mk z) :
    SSet.π₀.mk (cellValue ((mapSpace.precomp (insertParam (part p).toDiagram t ≫ w) Z).app
        (op ⦋0⦌) y) α β h) =
      SSet.π₀.mk ((vertexApp y (Index.mk 1 (DualPart.cellIndex 1 1))).app (op ⦋0⦌)
        ((Y.map (squareFace (𝟙 ⦋1⦌) (𝟙 ⦋1⦌))).app (op ⦋0⦌) z)) := by
  have e := congrArg (SSet.mapπ₀ (Y.map (squareFace (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)))) hz
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e
  refine π₀_mk_cellValue_member w t y ((congrArg SSet.π₀.mk ?_).trans e)
  let q : ((((part p).toDiagram ⋙ tensorRight L).obj (Index.mk 1 unitIndex)) _⦋0⦌) := (⟨φ, h'⟩, t)
  refine Eq.trans ?_ ((ConcreteCategory.congr_hom
    (NatTrans.congr_app (w.naturality (squareFace (𝟙 ⦋1⦌) (𝟙 ⦋1⦌))) (op ⦋0⦌)) q).trans ?_)
  swap
  · rfl
  exact congrArg (fun q ↦ (w.app (Index.mk 1 (DualPart.cellIndex 1 1))).app (op ⦋0⦌) (q, t))
    (Subtype.ext hφ)

/-- **The two boxes of the exchange.** At every parameter of the births of indices one and two
there are a direction and a frame such that a map out of the bordisms with the births of indices
zero and one has in the components of its values at the two saddle sides with that frame its
values at the corner and at the upper left box of the direction. -/
theorem exists_exchange_values (y : (mapSpace birthSub.toDiagram Z) _⦋0⦌)
    (s : signSimplices _⦋0⦌) :
    ∃ (b : directionSimplices _⦋0⦌) (v : Fin 2 → Fin 2 → ℝ) (hv : LinearIndependent ℝ v),
      (∃ hm, SSet.π₀.mk (cornerBox (oldCorner ((mapSpace.precomp
          (insertParam (part pairOld).toDiagram s ≫ birthOneTwoOld) Z).app (op ⦋0⦌) y))) =
        SSet.π₀.mk ((vertexApp y (Index.mk 1 (DualPart.cellIndex 1 1))).app (op ⦋0⦌)
          ((birthSub.toDiagram.map (squareFace (𝟙 ⦋1⦌) (𝟙 ⦋1⦌))).app (op ⦋0⦌)
            ⟨BirthPath.sideMember (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1) hv 1, hm⟩))) ∧
      ∃ hm, SSet.π₀.mk (cellValue ((mapSpace.precomp (insertParam (part pairRegion).toDiagram b ≫
          birthZeroOnePair ≫ Sub.homOfLE saddleSub_le) Z).app (op ⦋0⦌) y)
            (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide)) (SimplexCategory.δ (0 : Fin 3))
            (pairFace_mem (by decide) (by decide))) =
        SSet.π₀.mk ((vertexApp y (Index.mk 1 (DualPart.cellIndex 1 1))).app (op ⦋0⦌)
          ((birthSub.toDiagram.map (squareFace (𝟙 ⦋1⦌) (𝟙 ⦋1⦌))).app (op ⦋0⦌)
            ⟨BirthPath.sideMember (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) hv 1, hm⟩)) := by
  obtain ⟨b, v, hv, h⟩ := exists_exchange_parameters s
  have hQ : IsKernelDetermined fun J ↦ J.IsMinimum ∨ J.IsSaddle ∨ J.IsBirthZeroOne :=
    isKernelDetermined_isMinimum.or
      (isKernelDetermined_isSaddle.or isKernelDetermined_isBirthZeroOne)
  have hc : pairFace (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
      (SimplexCategory.δ (2 : Fin 3)) =
        faceHom cornerVertices (Function.Embedding.refl (Fin 1)) ≫
          squareFace (𝟙 ⦋1⦌) (𝟙 ⦋1⦌) :=
    pairFace_eq_faceHom_comp (fun q ↦ by fin_cases q <;> rfl) (fun q ↦ by fin_cases q <;> rfl)
  have hu : pairFace (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide))
      (SimplexCategory.δ (0 : Fin 3)) =
        faceHom upperLeftVertices (Function.Embedding.refl (Fin 1)) ≫
          squareFace (𝟙 ⦋1⦌) (𝟙 ⦋1⦌) :=
    pairFace_eq_faceHom_comp (fun q ↦ by fin_cases q <;> rfl) (fun q ↦ by fin_cases q <;> rfl)
  obtain ⟨⟨hx, hm, hN⟩, hx', hm', hP⟩ := h hQ (fun J hJ ↦ Or.inr (Or.inl hJ))
    face_cornerVertices_mem
  refine ⟨b, v, hv, ⟨hm, ?_⟩, hm', ?_⟩
  · refine π₀_mk_cellValue_squareFace birthOneTwoOld s y (φ := faceHom cornerVertices
      (Function.Embedding.refl (Fin 1))) _
      face_cornerVertices_mem_old hc ?_
    exact hN
  · refine π₀_mk_cellValue_squareFace (birthZeroOnePair ≫ Sub.homOfLE saddleSub_le) b y
      (φ := faceHom upperLeftVertices (Function.Embedding.refl (Fin 1))) _
      Sites.face_upperLeftVertices_mem hu ?_
    exact hP

open CobordismLow.Sites.Exchange in
/-- Among the births of indices zero and one the saddle side over the unit square is the saddle
alone left of the cut. -/
theorem map_squareFace_sideMember {v : Fin 2 → Fin 2 → ℝ} (hv : LinearIndependent ℝ v) (j : Fin 2)
    {hl : ∀ i, (Fin.castSuccOrderEmb : Fin 2 ↪o Fin 3).toOrderHom i ≤ 1}
    {h : (∀ x, (atStart 0 x : ℝ) = 0) ∨
      (![none, some 0, some 0] : Fin 3 → Option (Fin 1)) 1 = none}
    {hm : BirthPath.sideMember (endSign_eq j) hv 1 ∈
      (birthSub.set (Index.mk 1 unitIndex)).obj (op ⦋0⦌)} :
    (birthSub.toDiagram.map (squareFace (𝟙 ⦋1⦌) (𝟙 ⦋1⦌))).app (op ⦋0⦌)
        ⟨BirthPath.sideMember (endSign_eq j) hv 1, hm⟩ =
      ((Sub.homOfLE saddleSub_le).app (Index.mk 1 (DualPart.cellIndex 1 1))).app (op ⦋0⦌)
        (leftSquare hv j (atStart 0) (Fin.castSuccOrderEmb : Fin 2 ↪o Fin 3).toOrderHom hl
          OrderHom.id ![none, some 0, some 0] h) := by
  apply Subtype.ext
  have e := congrArg (((Opens.fieldBord Framed.labelType).map (squareFace (𝟙 ⦋1⦌) (𝟙 ⦋1⦌))).app
    (op ⦋0⦌)) (map_squareProj_leftSquare hv j (hl := hl) (h := h))
  refine e.symm.trans ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    (((Opens.fieldBord Framed.labelType).map_comp
    (squareProj (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)) (squareFace (𝟙 ⦋1⦌) (𝟙 ⦋1⦌))).symm.trans
      ((congrArg (Opens.fieldBord Framed.labelType).map squareProj_face).trans
        ((Opens.fieldBord Framed.labelType).map_id _))) (op ⦋0⦌)) _)

/-- The value at a face of a member without points is one over no label. -/
theorem π₀_mk_cellValue_of_part_eq_empty (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    {Q : CriticalData → Prop} {p : LowerSet (Face 1 pairIndex)} {L : SSet.{0}}
    (w : (part p).toDiagram ⋙ tensorRight L ⟶ (criticalSub Q).toDiagram) (t : L _⦋0⦌)
    (y : (mapSpace (criticalSub Q).toDiagram Z) _⦋0⦌) {a b : ℕ} {α : ⦋a⦌ ⟶ ⦋3⦌} {β : ⦋b⦌ ⟶ ⦋2⦌}
    (h : face (d := Index.mk 1 (DualPart.cellIndex a b)) (pairFace α β) ∈ p)
    (hpart : ∀ γ, (((w.app (Index.mk 1 (DualPart.cellIndex a b))).app (op ⦋0⦌)
      (⟨pairFace α β, h⟩, t)).1 : StructuredFamily (Canon.Bordism.fieldStructure Framed.labelType)
        _ _ _).family.part γ = ∅)
    (u : (Z.obj (Index.mk 0 (DualPart.cellIndex a b))) _⦋0⦌) :
    SSet.π₀.mk (cellValue ((mapSpace.precomp (insertParam (part p).toDiagram t ≫ w) Z).app
        (op ⦋0⦌) y) α β h) =
      SSet.π₀.mk ((Z.map (intoOne (DualPart.cellIndex a b))).app (op ⦋0⦌) u) :=
  (π₀_mk_cellValue_member w t y rfl).trans (π₀_mk_value_of_part_eq_empty hZ y _ hpart u)

/-- **The middle vertex of the corner has no points**: its value is one over no label. -/
theorem π₀_mk_cornerTop_middle (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    (y : (mapSpace birthSub.toDiagram Z) _⦋0⦌) (s : signSimplices _⦋0⦌)
    (p : (Z.obj (Index.mk 0 (DualPart.cellIndex 0 0))) _⦋0⦌) :
    SSet.π₀.mk (HigherCat.Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (1 : Fin 3))
        (cornerTop (oldCorner ((mapSpace.precomp (insertParam (part pairOld).toDiagram s ≫
          birthOneTwoOld) Z).app (op ⦋0⦌) y)))) =
      SSet.π₀.mk ((Z.map (intoOne (DualPart.cellIndex 0 0))).app (op ⦋0⦌) p) := by
  refine (congrArg SSet.π₀.mk (map_fst_cellValue _ (SimplexCategory.const ⦋0⦌ ⦋2⦌ (1 : Fin 3))
    (h' := pairFace_mem_corner (by decide) (by decide) (Or.inr (by decide))))).trans ?_
  refine π₀_mk_cellValue_of_part_eq_empty hZ birthOneTwoOld s y
    (pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide) (by decide) (by decide))
    (fun β ↦ ?_) p
  refine signFrames.part_pairMap_eq_empty (stdReading _)
    (⟨pairFace (SimplexCategory.const ⦋0⦌ ⦋2⦌ (1 : Fin 3) ≫
        SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
      (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1), pairFace_mem (by decide) (by decide)⟩, s)
    (fun q hq ↦ ?_) β
  have h₀ : q.1 0 ∈ Set.Ioo (-1 / 32 : ℝ) (-1 / 64) := hq 0
  have h₁ : pairProfile 0 (q.1 0) + (-1) * q.1 1 ^ 2 ∈ Set.Ioo (1 / 16 : ℝ) (1 / 8) := hq 1
  have h := (pairProfile_cut_right h₀.1.le h₀.2.le).2
  nlinarith [sq_nonneg (q.1 1), h₁.1]

/-- **The middle vertex of the counit has no points**: its value is one over no label. -/
theorem π₀_mk_oldMiddle_one (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    (y : (mapSpace birthSub.toDiagram Z) _⦋0⦌) (b : directionSimplices _⦋0⦌)
    (p : (Z.obj (Index.mk 0 (DualPart.cellIndex 0 0))) _⦋0⦌) :
    SSet.π₀.mk (HigherCat.Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋3⦌ (1 : Fin 4))
        (oldMiddle (oldPart ((mapSpace.precomp (insertParam (part pairRegion).toDiagram b ≫
          birthZeroOnePair ≫ Sub.homOfLE saddleSub_le) Z).app (op ⦋0⦌) y)))) =
      SSet.π₀.mk ((Z.map (intoOne (DualPart.cellIndex 0 0))).app (op ⦋0⦌) p) := by
  refine (congrArg SSet.π₀.mk (map_fst_cellValue _ (SimplexCategory.const ⦋0⦌ ⦋3⦌ (1 : Fin 4))
    (h' := pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide) (by decide)
      (by decide)))).trans ?_
  refine π₀_mk_cellValue_of_part_eq_empty hZ (birthZeroOnePair ≫ Sub.homOfLE saddleSub_le) b y
    (pairFace_mem (by decide) (by decide)) (fun β ↦ ?_) p
  refine rotatedFrames.part_pairMap_eq_empty (stdReading _)
    (⟨pairFace (SimplexCategory.const ⦋0⦌ ⦋3⦌ (1 : Fin 4) ≫ 𝟙 ⦋3⦌)
      (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1), pairFace_mem (by decide) (by decide)⟩, b)
    (fun q hq ↦ ?_) β
  have h₀ : q.1 0 ∈ Set.Ioo (-5 / 8 : ℝ) (-3 / 8) := hq 0
  have h₁ : pairProfile 0 (q.1 0) + 1 * q.1 1 ^ 2 ∈ Set.Ioo (1 / 16 : ℝ) (1 / 8) := hq 1
  have h := (pairProfile_cut_left h₀.1.le h₀.2.le).1
  nlinarith [sq_nonneg (q.1 1), h₁.2]

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- **An exchange makes the cap universal.** Let a map out of the bordisms with the births of
indices zero and one be given, with scalars in the configuration of a direction.  If pinned
squares at two pairs of three objects, in the components of its values at the corner at a
parameter and at the upper left box of the direction, are exchanged by bendings along elbows
which are evaluations, the corner has a universal cap. -/
theorem isUnitCorner_of_exchange (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C)
    (y : (mapSpace birthSub.toDiagram (model C)) _⦋0⦌) (s : signSimplices _⦋0⦌)
    (b : directionSimplices _⦋0⦌)
    (hscalar : HasScalars
      (isSegalSpace_cells_row (isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ))
      (isSegalSpace_cells_column (isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ))
      (cellValue ((mapSpace.precomp (insertParam (part pairRegion).toDiagram b ≫ birthZeroOnePair ≫
          Sub.homOfLE saddleSub_le) (model C)).app (op ⦋0⦌) y)
        (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (pairFace_mem (by decide) (by decide))))
    {x₀ x₁ x₂ P Q T e o : LabelBicat (isSymmetricMonoidalComplete_curry_model hC) oneLabel}
    {D : ExchangeData x₀ x₁ x₂ P Q T e o}
    (ku ke : ((pinned (diagramCells (model C)) _⦋1⦌) _⦋1⦌) _⦋0⦌)
    {f₀ f₁ : P ⟶ P} {g₀ g₁ : Q ⟶ Q}
    (hf₀ : edgeSource (pinned (diagramCells (model C)) _⦋1⦌) ku = f₀.edge)
    (hf₁ : edgeTarget (pinned (diagramCells (model C)) _⦋1⦌) ku = f₁.edge)
    (hg₀ : edgeSource (pinned (diagramCells (model C)) _⦋1⦌) ke = g₀.edge)
    (hg₁ : edgeTarget (pinned (diagramCells (model C)) _⦋1⦌) ke = g₁.edge)
    (i₀ : f₀ ≅ 𝟙 P) (j₁ : g₁ ≅ 𝟙 Q)
    (hku : SSet.π₀.mk ((((pinnedι (diagramCells (model C))).app (op ⦋1⦌)).app (op ⦋1⦌)).app
        (op ⦋0⦌) ku) =
      SSet.π₀.mk (cornerBox (oldCorner ((mapSpace.precomp
        (insertParam (part pairOld).toDiagram s ≫ birthOneTwoOld) (model C)).app (op ⦋0⦌) y))))
    (hke : SSet.π₀.mk ((((pinnedι (diagramCells (model C))).app (op ⦋1⦌)).app (op ⦋1⦌)).app
        (op ⦋0⦌) ke) =
      SSet.π₀.mk (cellValue ((mapSpace.precomp (insertParam (part pairRegion).toDiagram b ≫
          birthZeroOnePair ≫ Sub.homOfLE saddleSub_le) (model C)).app (op ⦋0⦌) y)
        (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide)) (SimplexCategory.δ (0 : Fin 3))
        (pairFace_mem (by decide) (by decide))))
    {p : ((model C).obj (Index.mk 0 (DualPart.cellIndex 0 0))) _⦋0⦌}
    (he : SSet.π₀.mk e.mark =
      SSet.π₀.mk (((model C).map (intoOne (DualPart.cellIndex 0 0))).app (op ⦋0⦌) p))
    (i : D.bendLeftPair.obj f₀ ≅ D.bendRightPair.obj g₀)
    (j : D.bendLeftPair.obj f₁ ≅ D.bendRightPair.obj g₁)
    (hmap : D.bendLeftPair.map (HoPoint.edgeHom (p := f₀.point) (q := f₁.point) ku hf₀ hf₁) =
      i.hom ≫ D.bendRightPair.map (HoPoint.edgeHom (p := g₀.point) (q := g₁.point) ke hg₀ hg₁) ≫
        j.inv)
    (hfirst : IsInvertible D.firstStrand)
    (endIso : TensorObj.tensorAt D.endUnit D.endUnit (𝟭 (o ⟶ o))
      ((Functor.const _).obj (𝟙 e)) ≅ 𝟭 _)
    (hp : IsEvaluation D.left.swap D.leftElbow) (hq : IsEvaluation D.right D.rightElbow)
    (hqs : IsEvaluation D.right.swap D.rightElbow) :
    IsUnitCorner (oldCorner ((mapSpace.precomp
        (insertParam (part pairOld).toDiagram s ≫ birthOneTwoOld) (model C)).app (op ⦋0⦌) y))
      (isSymmetricMonoidalComplete_curry_model hC) := by
  have hT := isTarget_of_isSymmetricMonoidalComplete hC
  have hZ := isSymmetricMonoidalComplete_curry_model hC
  have hes := (π₀_mk_cornerTop_middle hZ y s p).trans he.symm
  have heb := (π₀_mk_oldMiddle_one hZ y b p).trans he.symm
  let w := birthZeroOnePair ≫ Sub.homOfLE saddleSub_le
  let g₂ := Sub.homOfLE (noCriticalSub_le.trans (minimumSub_le.trans saddleSub_le))
  obtain ⟨⟨gl, hl⟩, gr, hr⟩ := exists_pairFace_regularBoxes
  obtain ⟨z, hz⟩ := exists_π₀_mk_birthZeroOnePair_long b
  obtain ⟨x₁, hx₁⟩ := exists_π₀_mk_birthZeroOnePair_bottom y b
  -- the counit over the upper left box
  obtain ⟨a, f, g, adj, c, hc, hga⟩ := exists_adjunction_of_square
    (isInjectivelyFibrant_model hT) (hZ := hZ)
    (isIso_ofEdge_cellValue_member w b y hZ g₂
      (z := ⟨_, rotatedFrames.pairMap_mem_noCriticalSub_lowerLeft (stdReading _) gl _ hl⟩) rfl)
    (isIso_ofEdge_cellValue_member w b y hZ g₂
      (z := ⟨_, rotatedFrames.pairMap_mem_noCriticalSub_upperRight (stdReading _) gr _ hr⟩) rfl)
    (isIso_ofEdge_cellValue_member_of_π₀_eq w b y hZ g₂ hz) hx₁
    (isAdjointable_model hC hd _) hscalar ke hg₀ hg₁ j₁ hke
  -- the 2-morphism over the corner
  obtain ⟨f', g', u, i', j', hu, -, -, hunit⟩ := exists_pinned_corner
    (isSegalSpace_cells_row hZ (1 : ℕ)) (isSegalSpace_cells_column hZ (1 : ℕ))
    (edgeTarget_cornerBox _) (markOf_pinPoint e.mark)
    (hes.trans (congrArg SSet.π₀.mk (mapPoint_pinnedι_pinPoint e.mark)).symm) ku hf₀ hf₁
    (⟨i₀.hom, i₀.inv, i₀.hom_inv_id, i₀.inv_hom_id⟩ : f₀.point ≅ (idArr P).point) hku
  obtain ⟨g'', ⟨adj'⟩⟩ := exists_rightAdjoint (isSegalSpace_cells_row hZ (1 : ℕ))
    (isSegalSpace_cells_column hZ (1 : ℕ))
    (isCompleteSegalSpace_cells_row hZ (1 : ℕ) (op ⦋2⦌)) f' (isAdjointable_model hC hd _)
  -- the middle object of the counit is the unit up to an invertible 1-morphism
  obtain ⟨ja, hja⟩ := exists_invertible_of_π₀_mk_end hZ g hga
    ((congrArg SSet.π₀.mk (IsPinned.levelMap_levelMap (by decide) _)).trans heb)
  -- the exchange
  obtain ⟨adj'', hadj''⟩ := ExchangeData.exists_unit_eq adj adj'
    (ExchangeData.isGood_of_bent_iso hfirst endIso hp hq hqs hja
      (D.bendLeftPair.mapIso (isoOfCell i') ≪≫ i ≪≫ D.bendRightPair.mapIso c)
      (D.bendLeftPair.mapIso (isoOfCell j').symm ≪≫ j ≪≫ D.bendRightPair.mapIso j₁))
    (u := u)
    (D.bendLeftPair.mapIso (isoOfCell i') ≪≫ i ≪≫ D.bendRightPair.mapIso c)
    (D.bendLeftPair.mapIso (isoOfCell j').symm ≪≫ j ≪≫ D.bendRightPair.mapIso j₁) (by
      have hu' : u = (isoOfCell i').hom ≫ (HoPoint.edgeHom (p := f₀.point) (q := f₁.point) ku
          hf₀ hf₁ : f₀ ⟶ f₁) ≫ (isoOfCell j').hom := hu
      have hε : adj.counit = c.inv ≫ (HoPoint.edgeHom (p := g₀.point) (q := g₁.point) ke hg₀ hg₁ :
          g₀ ⟶ g₁) ≫ j₁.hom := (Iso.eq_inv_comp c).2 hc
      rw [hu', hε]
      simp only [Functor.map_comp, hmap, Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom,
        Functor.mapIso_inv, Iso.symm_inv, Category.assoc, Iso.map_hom_inv_id_assoc])
  exact hunit adj'' hadj''

/-- **Every map sees universal caps on the births of indices one and two.** -/
theorem mk_mem_classesOver_birthOneTwo (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C)
    (y : (mapSpace birthSub.toDiagram (model C)) _⦋0⦌) :
    SSet.π₀.mk y ∈
      classesOver birthOneTwoOld (pointClasses (adjunctionClasses hC) signSimplices) := by
  have hZ := isSymmetricMonoidalComplete_curry_model hC
  refine mk_mem_classesOver_birthOneTwoOld hC y fun s ↦ ?_
  obtain ⟨b, v, hv, ⟨_, hN⟩, _, hP⟩ := exists_exchange_values y s
  obtain ⟨X⟩ := nonempty_saddleExchange hZ
    ((mapSpace.precomp (Sub.homOfLE saddleSub_le) (model C)).app (op ⦋0⦌) y) hv
    (isInjectivelyFibrant_model (isTarget_of_isSymmetricMonoidalComplete hC))
  obtain ⟨i₀⟩ := X.idle_unitSource
  obtain ⟨j₁⟩ := X.idle_counitTarget
  obtain ⟨p, he⟩ := exists_mark_unitLabel hZ X.o
  obtain ⟨⟨-, hp⟩, hq, hqs⟩ := SaddleExchange.isEvaluation_elbows hZ
    (isInjectivelyFibrant_model (isTarget_of_isSymmetricMonoidalComplete hC)) _ hv X
  have hside : ∀ j, SSet.π₀.mk (saddleValue
      ((mapSpace.precomp (Sub.homOfLE saddleSub_le) (model C)).app (op ⦋0⦌) y)
      (saddleMember hv j)) =
      SSet.π₀.mk ((vertexApp y (Index.mk 1 (DualPart.cellIndex 1 1))).app (op ⦋0⦌)
        (((Sub.homOfLE saddleSub_le).app _).app (op ⦋0⦌) (saddleMember hv j))) := fun _ ↦ rfl
  exact isUnitCorner_of_exchange hC hd y s b (hasScalars_cellValue_middle hC y b) (p := p)
    (D := X.data) X.unitSquare X.counitSquare X.edgeSource_unitSquare X.edgeTarget_unitSquare
    X.edgeSource_counitSquare X.edgeTarget_counitSquare i₀ j₁
    (X.unitSquare_eq.trans ((hside 1).trans (Eq.trans (congrArg (fun z ↦ SSet.π₀.mk
      ((vertexApp y (Index.mk 1 (DualPart.cellIndex 1 1))).app (op ⦋0⦌) z))
        (map_squareFace_sideMember hv 1).symm) hN.symm)))
    (X.counitSquare_eq.trans ((hside 0).trans (Eq.trans (congrArg (fun z ↦ SSet.π₀.mk
      ((vertexApp y (Index.mk 1 (DualPart.cellIndex 1 1))).app (op ⦋0⦌) z))
        (map_squareFace_sideMember hv 0).symm) hP.symm)))
    (congrArg SSet.π₀.mk ((congrArg MarkedBicat.mark X.unit_eq).trans he))
    X.sourceIso X.targetIso X.map_eq X.isInvertible_firstStrand X.endIso hp hq hqs

end CobordismLow.Local

end
