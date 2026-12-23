/-
The values on the short arcs at a constant pin of the head.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.LoweredLifts
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Selected.Point
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.LoopValues

/-!
# The values on two short rows at another pin of the head

Two rows which close up carry, at one pin of the head, values which are an invertible edge
followed by cells of the rows through one comparison. At another pin of the head they carry values
of the same form with the same cells, beside an edge which is again invertible.

## Main results

* `FusionFieldTheory.Extension.exists_repinnedHalves`: **the halves at another pin.**
* `FusionFieldTheory.SelectedPointData.exists_shortArcs_headPin`: the values on the short arcs of
  the selected point at the pin of the head with constant path.
-/

open CategoryTheory Simplicial Opposite
open HigherCat hiding cellIndex pinned decalage pairIndex
open HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex)
open SimplexCategory (σ δ const)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

variable {F : Local.Diagram 1} {M : Local.Diagram 2} {φ : forgetLast ⋙ F ⟶ M}
  {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M} {m : ℕ}
  {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ M.obj (Local.Index.mk m (cellIndex 0 0))}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)} {e e' a b : LabelBicat hM m}
  {u u' : levelPoint (pinned (labelCells M m)) 0}

/-- **The halves at another pin of the head.** -/
theorem exists_repinnedHalves (hW : IsStrictBoundary φ W m h₀)
    (hu : imageAt (pinnedι _) u = headValue h₀ 0) (hu' : imageAt (pinnedι _) u' = headValue h₀ 0)
    (hue : markOf (pinnedMark _) u = e.mark) (hue' : markOf (pinnedMark _) u' = e'.mark)
    {κ : (F.obj (lineIndex m ⦋2⦌)) _⦋0⦌}
    (hκ : cutsAt (const ⦋0⦌ ⦋2⦌ 0) κ = cutsAt (const ⦋0⦌ ⦋2⦌ 2) κ) {f : a ⟶ b} {g : b ⟶ a}
    (hf : mapPoint (pinnedι _) f.edge = (curveCells φ m 1 0).app (op ⦋0⦌) (cutsAt (δ (2 : Fin 3)) κ))
    (hg : mapPoint (pinnedι _) g.edge = (curveCells φ m 1 0).app (op ⦋0⦌) (cutsAt (δ (0 : Fin 3)) κ))
    (hfg : endOf f.edge = startOf g.edge) (hgf : endOf g.edge = startOf f.edge)
    {Fa : e ⟶ a} (hFa : IsInvertible Fa) {R : a ⟶ b} {F₁ : e ⟶ b} (w : Fa ≫ R ≅ F₁)
    (cf : f ⟶ R) (cg : R ≫ g ⟶ 𝟙 a)
    (hVf : IsRowValue W u (cutsAt (δ (2 : Fin 3)) κ) (Fa ◁ cf ≫ w.hom))
    (hVg : IsRowValue W u (cutsAt (δ (0 : Fin 3)) κ)
      (w.inv ▷ g ≫ (α_ _ _ _).hom ≫ Fa ◁ cg ≫ (ρ_ Fa).hom)) :
    ∃ (Fa' : e' ⟶ a) (F₁' : e' ⟶ b) (w' : Fa' ≫ R ≅ F₁'), IsInvertible Fa' ∧
      IsRowValue W u' (cutsAt (δ (2 : Fin 3)) κ) (Fa' ◁ cf ≫ w'.hom) ∧
      IsRowValue W u' (cutsAt (δ (0 : Fin 3)) κ)
        (w'.inv ▷ g ≫ (α_ _ _ _).hom ≫ Fa' ◁ cg ≫ (ρ_ Fa').hom) := by
  have cut : ∀ (i : Fin 3) (v : Fin 2) (j : Fin 3), const ⦋0⦌ ⦋1⦌ v ≫ δ i = const ⦋0⦌ ⦋2⦌ j →
      cutsAt (const ⦋0⦌ ⦋1⦌ v) (cutsAt (δ i) κ) = cutsAt (const ⦋0⦌ ⦋2⦌ j) κ :=
    fun i v j h ↦ (cutsAt_cutsAt _ _ κ).trans (congrArg (cutsAt · κ) h)
  have hs : ∀ {r : levelPoint (pinned (labelCells M m)) 1},
      levelMap (const ⦋0⦌ ⦋1⦌ 0) r = startOf r ∧ levelMap (const ⦋0⦌ ⦋1⦌ 1) r = endOf r :=
    ⟨congrArg (levelMap · _) (by decide), congrArg (levelMap · _) (by decide)⟩
  have hfa : markOf (pinnedMark _) (startOf f.edge) = a.mark := f.start_eq
  have hfb : markOf (pinnedMark _) (endOf f.edge) = b.mark := f.end_eq
  obtain ⟨Fa', hFa'⟩ := exists_isBoundary (a := a) hW hu' hue'
    ((congrArg (imageAt _) hs.1.symm).trans (imageAt_vertex_of_row hf 0)) hfa
  obtain ⟨F₁'', hF₁'⟩ := exists_isBoundary (a := b) hW hu' hue'
    ((congrArg (imageAt _) hs.2.symm).trans (imageAt_vertex_of_row hf 1)) hfb
  have c₀ := cut 2 0 0 (by decide)
  have c₁ := cut 2 1 1 (by decide)
  have d₁ := cut 0 0 1 (by decide)
  have d₂ := cut 0 1 2 (by decide)
  obtain ⟨Vf', hVf'⟩ := exists_isRowValue hW hu' hf hFa' hF₁'
  obtain ⟨Vg', hVg'⟩ := exists_isRowValue (Fa := F₁'') (Fb := Fa') hW hu' hg
    (by rw [d₁, ← hfg, ← c₁]; exact hF₁') (by rw [d₂, ← hκ, hgf, ← c₀]; exact hFa')
  obtain ⟨H, H', ⟨η⟩, ⟨η'⟩, hH, -⟩ :=
    exists_equivalence_of_pins (hrows := isSegalSpace_cells_row hM m)
      (hcols := isSegalSpace_cells_column hM m) (y := u') (y' := u) (hu'.trans hu.symm)
      (a := e') (a' := e) hue' hue
  obtain ⟨s, hs'⟩ := exists_headChange (W := W) hH
  have hmid : ∀ {c : LabelBicat hM m} {κ₀ κ₁ : (F.obj (lineIndex m ⦋0⦌)) _⦋0⦌}
      {x₀ x₁ : levelPoint (pinned (labelCells M m)) 0} {P : e ⟶ c} {Q : e' ⟶ c} (_ : κ₀ = κ₁)
      (_ : x₀ = x₁) (h : IsBoundary W u κ₀ x₀ P.edge) (h' : IsBoundary W u' κ₀ x₀ Q.edge)
      (k : IsBoundary W u κ₁ x₁ P.edge) (k' : IsBoundary W u' κ₁ x₁ Q.edge),
      s h h' = s k k' := by
    intro c κ₀ κ₁ x₀ x₁ P Q hκ' hx h h' k k'
    subst hκ' hx
    rfl
  let s₀ := s hVf.isBoundary.1 hVf'.isBoundary.1
  let s₁ := s hVf.isBoundary.2 hVf'.isBoundary.2
  have e₁ : s hVg.isBoundary.1 hVg'.isBoundary.1 = s₁ :=
    hmid (d₁.trans c₁.symm) hfg.symm _ _ _ _
  have e₀ : s hVg.isBoundary.2 hVg'.isBoundary.2 = s₀ :=
    hmid ((d₂.trans hκ.symm).trans c₀.symm) hgf _ _ _ _
  let w' : Fa' ≫ R ≅ F₁'' :=
    Bicategory.whiskerRightIso s₀.symm R ≪≫ α_ H Fa R ≪≫ Bicategory.whiskerLeftIso H w ≪≫ s₁
  have kf : Vf' = Fa' ◁ cf ≫ w'.hom := by
    have h := hs' hVf hVf'
    change H ◁ _ ≫ s₁.hom = _ ≫ s₀.hom ▷ f ≫ Vf' at h
    rw [← cancel_epi (s₀.hom ▷ f), ← cancel_epi (α_ H Fa f).inv, ← h]
    simp [w', Bicategory.whiskerLeft_comp, ← Bicategory.whisker_exchange_assoc]
  have kg : Vg' = w'.inv ▷ g ≫ (α_ _ _ _).hom ≫ Fa' ◁ cg ≫ (ρ_ Fa').hom := by
    have h := hs' hVg hVg'
    rw [e₁, e₀] at h
    rw [← cancel_epi (s₁.hom ▷ g), ← cancel_epi (α_ H F₁ g).inv, ← h]
    simp only [w', Bicategory.whiskerLeft_comp, Iso.trans_inv, Bicategory.whiskerRightIso_inv,
      Iso.symm_inv, Bicategory.whiskerLeftIso_inv, Bicategory.comp_whiskerRight, Category.assoc,
      Bicategory.hom_inv_whiskerRight_assoc, Bicategory.whisker_assoc, Iso.inv_hom_id_assoc]
    rw [Bicategory.associator_naturality_left_assoc, ← Bicategory.whisker_exchange_assoc,
      Bicategory.rightUnitor_naturality]
    simp
  exact ⟨Fa', F₁'', w', (IsInvertible.comp ⟨H', ⟨η⟩, ⟨η'⟩⟩ hFa).of_iso s₀,
    kf ▸ hVf', kg ▸ hVg'⟩

end FusionFieldTheory.Extension

namespace FusionFieldTheory

open CategoryTheory Simplicial Opposite
open HigherCat hiding cellIndex pinned mapSpace decalage pairIndex
open HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation)
open HigherBord Canon.Bordism CobordismLow TensorCat
open CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model Index)
open CobordismLow.Slices (forgetLast)
open CobordismLow.Opens (fieldBord)
open Canon (mapSpace)
open CobordismGeneral.Values (planeVertex planeCap planeCapBoundary)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels lifts proj readCell pairIndex lineIndex)
open FusionFieldTheory.CircleValue (powerAt unitVertices headCell exactPoint cellMap curves)
open FusionFieldTheory.RotationSphere FusionFieldTheory.TwoDim FusionFieldTheory.Powers
open FusionFieldTheory.Extension
open SimplexCategory (σ δ const)
open scoped Bicategory


variable {k : Type} [Field k] [CharZero k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {P : TCPresentation k A} {hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1)}
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1)} {hD₃ : IsSymmetricMonoidalComplete D}
  {ι : D ⟶ A}
  {u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
    (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌}
  {g : planeRegular.toDiagram ⟶ model (D ⋙ truncation 2 1)}
  {π : pointDiagram ⟶ model (D ⋙ truncation 2 1)} {G : Type} [Group G] [Finite G]
  {ω : groupCohomology.mulCocycles₃ G kˣ} {E : FinTensorCat.{0, 0, 1} k}
  {T : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E}
  {pp : (((D ⋙ truncation 2 1).obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌}
  {L : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 2}
  {a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
  {f₁ : a ⟶ b} {f₂ : b ⟶ a}
  {h₁ : f₁.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 1}
  {h₂ : f₂.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 1 2}
  {c : FinBimodCat k (FinTensorCat.vect k) E}
  (S : SelectedPointData P hA₂ (hN := hN) hC hD₃ (ι := ι) u g π ω T pp L h₁ h₂ c)


set_option maxHeartbeats 800000 in
-- The clauses are long types.
set_option backward.isDefEq.respectTransparency false in
/-- **The short arcs at the constant pin of the head.** -/
theorem SelectedPointData.exists_shortArcs_headPin
    (hcut : planeInclusion ≫ g =
      Functor.whiskerLeft forgetLast planeSlice ≫ forgetColour ≫ strictHom u)
    (hL : mapPoint (pinnedι _) L = boundaryTop ((mapSpace.precomp (planeCapBoundary planeVertex)
      (model (D ⋙ truncation 2 1))).app (op ⦋0⦌) (mapSpace.ofHom g)))
    (hLp : ∀ i : Fin 2, Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 2] i)) L =
      pinPoint (pointCell π 0 0)) :
    let q := pinPoint (headValue
      ((unitVertices (D ⋙ truncation 2 1) pp).app (Index.mk 1 (cellIndex 0 0)) ≫
        (model (D ⋙ truncation 2 1)).map (headCell 1 0 0)) 0)
    let W := S.lifting.collapsed ≫ Functor.whiskerLeft (onLevels shiftLevels)
      (powerAt S.lifting.base (model (D ⋙ truncation 2 1)))
    ∃ (e : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel) (Fa : e ⟶ a)
      (F₁ : e ⟶ b) (R₁ : a ⟶ b) (w : Fa ≫ R₁ ≅ F₁) (cf : f₁ ⟶ R₁) (cg : R₁ ≫ f₂ ⟶ 𝟙 a)
      (m : (partLabels hN hC ι).map R₁ ≅
        (S.e₀.hom ≫ S.cap.reading.one (vectRegular E)) ≫ S.e₁.inv),
    markOf (pinnedMark _) q = e.mark ∧ DimensionTwo.DualPart.IsInvertible Fa ∧
    IsRowValue W q (cutsAt (δ (2 : Fin 3)) (topCurve CircleValue.collapse planeVertex))
      (Fa ◁ cf ≫ w.hom) ∧
    IsRowValue W q (cutsAt (δ (0 : Fin 3)) (topCurve CircleValue.collapse planeVertex))
      (w.inv ▷ f₂ ≫ (α_ _ _ _).hom ≫ Fa ◁ cg ≫ (Bicategory.rightUnitor Fa).hom) ∧
    (partLabels hN hC ι).map₂ cf ≫ m.hom =
      S.j₁.hom ≫ (S.e₀.hom ◁ S.cap.reading.two S.halves.left) ▷ S.e₁.inv ∧
    (partLabels hN hC ι).map₂ cg ≫ ((partLabels hN hC ι).mapId a).hom ≫ S.e₀.unit.hom ≫
        S.e₀.hom ◁ (λ_ S.e₀.inv).inv =
      (conjugateMapCompIso (partLabels hN hC ι) S.e₀ S.e₁ m S.j₂).hom ≫ S.e₀.hom ◁
        ((S.cap.reading.two S.halves.right ▷ S.cap.reading.one T.evaluation ≫
          S.halves.adj'.counit) ▷ S.e₀.inv) := by
  intro q W
  obtain ⟨q₀, Fa, F₁, R₁, w, cf, cg, m, hq₀, hq₀a, hFa, hVf, hVg, hcf, hcg⟩ := S.shortArcs
  let κ := topCurve CircleValue.collapse planeVertex
  let φ := S.lifting.collapsedTheory ≫ powerAt S.lifting.base (model (D ⋙ truncation 2 1))
  have hLκ : mapPoint (pinnedι _) L = (curveCells φ 1 2 0).app (op ⦋0⦌) κ :=
    hL.trans (curveCells_topCurve CircleValue.collapse hcut
      (S.lifting.collapse_collapsedTheory S.lifting.base) planeVertex).symm
  have row : ∀ (i : Fin 3) {r : levelPoint (pinned (labelCells (model (D ⋙ truncation 2 1)) 1)) 1}
      {v v' : Fin 3}, r = edgeOf _ L v v' →
      SimplexCategory.mkOfLe (n := 2) v (v ⊔ v') le_sup_left = δ i →
      mapPoint (pinnedι _) r = (curveCells φ 1 1 0).app (op ⦋0⦌) (cutsAt (δ i) κ) :=
    fun i r v v' hr h ↦ (congrArg (mapPoint _) hr).trans
      ((IsPinned.mapPoint_edgeOf _ L v v').trans ((congrArg (edgeOf _ · v v') hLκ).trans
        ((congrArg (levelMap · _) h).trans
          (congrArg (fun t ↦ t.app (op ⦋0⦌) κ) (curveCells_map φ (δ i) (𝟙 ⦋0⦌))))))
  have hend : ∀ i : Fin 2, cutsAt (F := CircleValue.collapsedCurves) (const ⦋0⦌ ⦋1⦌ i)
      ((CircleValue.arcCurve CircleValue.collapse).app (op ⦋0⦌)
        (topCut.app (op ⦋0⦌) (cornerSquare planeVertex))) =
      (CircleValue.collapsedCurves.map (CircleValue.emptyLine ⦋0⦌)).app (op ⦋0⦌)
        (((Limits.pushout.inr (Rotation.emptyPart (frameType 1 1)).ι
          (CircleValue.toPointLines CircleValue.emptyLines)).app
          (lineIndex 0 ⦋0⦌)).app (op ⦋0⦌) HigherCat.pointVertex) := fun i ↦
    (congrArg (fun t ↦ t.app (op ⦋0⦌) (topCut.app (op ⦋0⦌) (cornerSquare planeVertex)))
      (CircleValue.arcCurve_end CircleValue.collapse _ (fun {T} k ↦
        CircleValue.emptyLine_of_constant CircleValue.collapse (Limits.pushout.inr _ _)
          Limits.pushout.condition k) i)).trans (SSet.const_app_vertex _ _)
  have cut : ∀ (i : Fin 2) (j : Fin 3), const ⦋0⦌ ⦋1⦌ i ≫ δ (1 : Fin 3) = const ⦋0⦌ ⦋2⦌ j →
      cutsAt (const ⦋0⦌ ⦋2⦌ j) κ = cutsAt (F := CircleValue.collapsedCurves) (const ⦋0⦌ ⦋1⦌ i)
        ((CircleValue.arcCurve CircleValue.collapse).app (op ⦋0⦌)
          (topCut.app (op ⦋0⦌) (cornerSquare planeVertex))) := fun i j h ↦
    ((congrArg (cutsAt · κ) h).symm.trans (cutsAt_cutsAt _ _ κ).symm).trans
      (congrArg (cutsAt _) (arcCurve_topCut CircleValue.collapse planeVertex).symm)
  have hκ : cutsAt (const ⦋0⦌ ⦋2⦌ 0) κ = cutsAt (const ⦋0⦌ ⦋2⦌ 2) κ :=
    ((cut 0 0 (by decide)).trans (hend 0)).trans ((cut 1 2 (by decide)).trans (hend 1)).symm
  obtain ⟨a₀, a₁⟩ := IsPinned.levelMap_edge_vertex L (by decide : (0 : Fin 3) ≤ 1)
  obtain ⟨b₁, b₂⟩ := IsPinned.levelMap_edge_vertex L (by decide : (1 : Fin 3) ≤ 2)
  obtain ⟨Fa', F₁', w', hFa', hVf', hVg'⟩ := exists_repinnedHalves
    (e' := ⟨headValue ((unitVertices (D ⋙ truncation 2 1) pp).app (Index.mk 1 (cellIndex 0 0)) ≫
      (model (D ⋙ truncation 2 1)).map (headCell 1 0 0)) 0⟩) (u' := q)
    (S.lifting.isStrictBoundary_memberCells S.lifting.base) hq₀
    (mapPoint_pinnedι_pinPoint _) hq₀a (markOf_pinPoint _)
    hκ (row 2 h₁ (by decide)) (row 0 h₂ (by decide))
    (by rw [h₁, h₂]; exact a₁.trans b₁.symm)
    (by rw [h₁, h₂]; exact (b₂.trans (hLp 1)).trans (a₀.trans (hLp 0)).symm)
    hFa w cf cg hVf hVg
  exact ⟨_, Fa', F₁', R₁, w', cf, cg, m, markOf_pinPoint _, hFa', hVf', hVg', hcf, hcg⟩

end FusionFieldTheory

end
