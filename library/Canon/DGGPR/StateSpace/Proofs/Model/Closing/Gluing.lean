/-
A filling and a cofilling of a surface with a row glued to the sphere.
-/
import Canon.DGGPR.StateSpace.Proofs.Model.Closing.Figures
import Canon.DGGPR.StateSpace.Proofs.Model.Closing.Sphere
import Canon.Lemmas.DGGPR.LawsHold.GluingCongr
import Canon.Lemmas.DGGPR.Operations.Gluing

/-!
# The gluing of a filling with a cofilling

The handlebody and its outside glue to the sphere.  There a filling, the points of the marks and a
cofilling with a clear linking part are the drawing of a closing in the frame of the closing.  So
every gluing of the two is the sphere with this drawing.

## Main definitions

* `FieldTheoryResults.DGGPR.closingSphereGraph`: a closed drawing in the frame of a closing in the sphere.

## Main results

* `FieldTheoryResults.DGGPR.map_rowPart_cofilling`: the cofilling in space.
* `FieldTheoryResults.DGGPR.exists_sphereEquiv_closing`: **the gluing is the closing in the sphere.**
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory Set Filter RibbonGraphB DGGPR DGGPR.Spanning
  DGGPR.StateSpace
open DGGPR.StateSpace.SphereGluing (near far)
open LatticeConjectures.Skein LatticeConjectures.Skein.LabelledLanes
open DefectTQFT.HandlebodyModel (HoleFoot footColour holeRow cubePlace segFigure endPlace
  mdifferentiableAt_near mdifferentiableAt_near_toSpace closeMap closeMap_cubePlace)

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

variable {g : ℕ} {s : Shrink} {C : Type u} [Category.{v} C]

/-! ### The points of the marks -/

theorem closingBend_climbLevel (s : Shrink) (n : ℕ) (i : Fin n) :
    closingBend g s (1 / 2, cubePlace g (Handlebody.rowPlace n i), climbLevel g) =
      ((rowSpot s n i).1, (rowSpot s n i).2, collarHeightAt g 0) := by
  set q := Handlebody.rowPlace n i
  have hq : q ≤ 1 := by linarith [(Handlebody.rowPlace_mem n i).2]
  have hc : (closeMap g (1 / 2, cubePlace g q, 0)).1 = q := closeMap_cubePlace g _ q 0
  have h := cofillingFrame_of_low g s (p := (1 / 2, cubePlace g q, 0))
    ⟨le_rfl, by norm_num⟩ (by norm_num) (hc.trans_le hq)
  have e : cofillingFrame g s (1 / 2, cubePlace g q, 0) =
      closingBend g s (1 / 2, cubePlace g q, climbLevel g) := by
    have hb : rowBand g (1 / 2, cubePlace g q, -1) = 1 :=
      rowBand_eq_one g ((closeMap_cubePlace g _ q _).trans_le hq) (by simp [closeMap])
    have e0 : footShare (-1) = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    simp only [cofillingFrame, footSqueeze, doubleHeight, footStretch, Function.comp_apply]
    norm_num [hb, e0, footLift, closeMap, climbLevel,
      stretchLevel_of_le (show (-1 : ℝ) ≤ 27 / 100 by norm_num)]
  rw [← e, h, hc]
  simp [rowSpot, s.extend_of_abs_le (abs_rowPlace_lt n i).le, q]

theorem fst_image_bentRow_climbLevel (R : FreeMonoidalCategory (C × Bool)) :
    Prod.fst '' (bentRow g s R {climbLevel g}).1 =
      range fun i : Fin (RibbonDiagramB.ends R).length =>
        ((rowSpot s _ i).1, (rowSpot s _ i).2, collarHeightAt g 0) := by
  ext p
  simp only [bentRow, Prod.fst_iSup, iSup_eq_iUnion, mem_image, mem_iUnion, mem_range]
  constructor
  · rintro ⟨_, ⟨i, t, ht, a, -, b, -, c, rfl⟩, rfl⟩
    obtain rfl : t = climbLevel g := ht
    exact ⟨i, (closingBend_climbLevel s _ i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨i, climbLevel g, rfl, 1, one_pos, 1, one_pos, 0, rfl⟩,
      closingBend_climbLevel s _ i⟩

variable [MonoidalCategory C] [RightRigidCategory C]

/-- Points of a drawing without ends above, not on the bottom face, are inside the cube. -/
theorem mem_openCube_of_support {A B : Boundary C} (D : Diagram A B) (hB : B.pts = ∅)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ D.support) (h0 : p.2.2 ≠ 0) : p ∈ openCube := by
  rcases hp with hp | hp
  · obtain ⟨_, ⟨ρ, rfl⟩, t, ht, rfl⟩ := hp
    refine D.strand_mem_openCube ρ t ht fun e he hte => ?_
    obtain ⟨top, a, ha, -, -, hv, -⟩ := D.free_end (ρ, e) he
    cases top
    · subst hte
      exact h0 (by rw [hv]; rfl)
    · rw [if_pos rfl, hB] at ha
      exact notMem_empty a ha
  · obtain ⟨_, ⟨c, rfl⟩, q, hq, rfl⟩ := hp
    exact D.plaque_mem_openCube c q hq

/-! ### The two sides in space -/

/-- The drawing of a filling seen in the sphere. -/
theorem map_figure_rowFilling (row : List (C × Bool)) (X : Fin (g + 1) → C)
    (φ : 𝟙_ C ⟶ rowObj (fillingRow g row X)) :
    BordismFigure.map (X := (rowFilling g s row X φ).toBordismB.carrier)
        (near ∘ Handlebody.toSpace g) (rowFilling g s row X φ).graph.figure =
      Figure.image (𝓡∂ (2 + 1)) near ((rowCubeFigure g row X φ).map (rowMap g s)) := by
  obtain ⟨hm, hm'⟩ := mem_rowNhd_of_mem_rowCubeFigure s (φ := φ)
  rw [figureImage_map (fun z _ => mdifferentiableAt_near _)
    ((contDiff_rowMap g s).differentiable (by simp)), figure_rowFilling]
  refine (map_figureImage _ _ _
    (fun z hz => ((contMDiffOn_rowChart g s).contMDiffAt ((isOpen_rowNhd g s).mem_nhds
      (hm z hz))).mdifferentiableAt (by simp))
    fun z _ => mdifferentiableAt_near_toSpace g _).trans ?_
  refine figureImage_congr (fun z hz => ?_)
    fun w hw q => congrArg near (toSpace_rowChart g s (hm' w hw q))
  filter_upwards [(isOpen_rowNhd g s).mem_nhds (hm z hz)] with p hp
  exact congrArg near (toSpace_rowChart g s hp)

/-- **A cofilling with a clear part above the lines of the row, in space.** -/
theorem map_rowPart_cofilling (R : FreeMonoidalCategory (C × Bool)) {B : Boundary C}
    (Γ : Diagram B (Boundary.empty : Boundary C)) {P : Figure C}
    (hΓ : Γ.figure = rowLines g R 0 (1 / 2) ⊔ P.map (squeeze true)) (hP : IsClear g s P) :
    Figure.map (cofillingFrame g s) ({z ∈ Γ.figure.1 | z.1 ∈ openCube}, Γ.figure.2) =
      bentRow g s R (Ioc (climbLevel g) (9 / 4)) ⊔ P.map (stretchedBend g s) := by
  have hτ : ∀ p, IsClearAt g s p → 7 / 16 < (squeeze true p).2.2 := fun p hp => by
    simp [squeeze, level]
    linarith [hp.1]
  have hsplit : (({z ∈ Γ.figure.1 | z.1 ∈ openCube}, Γ.figure.2) : Figure C) =
      (({z ∈ (rowLines g R 0 (1 / 2)).1 | z.1 ∈ openCube}, ∅) : Figure C) ⊔
        P.map (squeeze true) := by
    refine Prod.ext ?_ ?_
    · rw [hΓ]
      ext z
      simp only [Prod.fst_sup, sup_eq_union, mem_union, mem_ofPred_eq]
      refine ⟨fun ⟨h, hc⟩ => h.imp (fun h => ⟨h, hc⟩) id, ?_⟩
      rintro (⟨h, hc⟩ | h)
      · exact ⟨Or.inl h, hc⟩
      · refine ⟨Or.inr h, ?_⟩
        obtain ⟨w, hw, rfl⟩ := h
        refine mem_openCube_of_support Γ rfl ?_ (by linarith [hτ _ (hP.1 w hw)])
        rw [Diagram.support_eq_figure, hΓ]
        exact Or.inl ⟨_, Or.inr ⟨w, hw, rfl⟩, rfl⟩
    · rw [hΓ]
      simp [rowLines, Prod.snd_iSup, segFigure]
  have hsq : Differentiable ℝ (squeeze true) := fun p =>
    (hasFDerivAt_squeeze true p).differentiableAt
  rw [hsplit, Figure.map_sup, map_rowLines_cofilling,
    Figure.map_map hsq ((contDiff_cofillingFrame g s).differentiable (by simp))]
  refine congrArg (bentRow g s R (Ioc (climbLevel g) (9 / 4)) ⊔ ·) ?_
  have e : closingFrame g s ∘ squeeze true = stretchedBend g s := by
    funext p
    simp only [closingFrame, stretchedBend, Function.comp_apply]
    congr 2
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only [doubleHeight, squeeze, level]
    norm_num
    ring
  refine Figure.map_congr (fun z hz => ?_) fun w hw q => ?_
  · have hc : ContinuousAt (squeeze true) z.1 := hsq.continuous.continuousAt
    filter_upwards [hc.eventually (cofillingFrame_eventuallyEq g s (hτ _ (hP.1 z hz)))] with p hp
    rw [← e]
    exact hp
  · rw [← e]
    exact (cofillingFrame_eventuallyEq g s (hτ _ (hP.2 w hw q))).eq_of_nhds

/-! ### The closing in the sphere -/

variable (g s) in
/-- A closed drawing in the frame of a closing, as a graph in the sphere. -/
def closingSphereGraph (G : Diagram (Boundary.empty : Boundary C) Boundary.empty) :
    CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
      (S' := (DecoratedSurface.empty : DecoratedSurface C)) (BordismB.sphere 2) where
  bottom := Boundary.empty
  top := Boundary.empty
  diagram := G
  nhd := openCube
  chart _ := near ∘ closingFrame g s
  isOpen_nhd := TailExists.isOpen_openCube'
  support_subset_nhd := inter_subset_right
  contMDiffOn_chart _ := (SphereGluing.isLocalDiffeomorph_near.contMDiff.comp
    (contMDiff_iff_contDiff.2 (contDiff_closingFrame g s))).contMDiffOn
  injOn_chart _ := (SphereGluing.injective_near.comp (injective_closingFrame g s)).injOn
  preservesAt_chart _ p _ := (SphereGluing.preservesAt_near _).comp
    (preservesAt_space_of_det3_pos (det_closingFrame_pos g s p)) (mdifferentiableAt_near _)
    ((contDiff_closingFrame g s).differentiable (by simp) p).mdifferentiableAt
  bottom_end _ ha := False.elim ha
  marks_bottom _ hp := False.elim hp
  top_end _ ha := False.elim ha
  marks_top _ hp := False.elim hp

theorem figure_closingSphereGraph (G : Diagram (Boundary.empty : Boundary C) Boundary.empty) :
    (closingSphereGraph g s G).figure =
      Figure.image (𝓡∂ (2 + 1)) near (G.figure.map (closingFrame g s)) := by
  rw [figureImage_map (fun z _ => mdifferentiableAt_near _)
    ((contDiff_closingFrame g s).differentiable (by simp))]
  exact DefectTQFT.HandlebodyModel.figure_eq_image (closingSphereGraph g s G) rfl rfl fun _ => rfl

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The marks are carried by the outgoing end of the handlebody to the top sheet. -/
theorem toSpace_outEnd_rowMark (row : List (C × Bool)) (i : Fin row.length) :
    Handlebody.toSpace g ((Handlebody.bordism g).outEnd (rowMark g s row i).pt) =
      ((rowSpot s row.length i).1, (rowSpot s row.length i).2, collarHeightAt g 0) :=
  (toSpace_outCollar_topPoint g (rowSpot_mem s _ i) (Manifold.halfLineMk 0)).trans (by
    rw [show (Manifold.halfLineMk 0).1 0 = 0 from Manifold.halfLineCoord_mk_of_nonneg le_rfl])

/-- **The gluing is the closing in the sphere.** -/
theorem exists_sphereEquiv_closing (R : FreeMonoidalCategory (C × Bool)) (X Y : ℕ → C)
    (φ : 𝟙_ C ⟶ rowObj (fillingRow g (RibbonDiagramB.ends R) fun j => X j))
    {B : Boundary C} (hB : B.pts = rowPoints g (RibbonDiagramB.ends R))
    (Γ : Diagram B (Boundary.empty : Boundary C)) {P : Figure C}
    (hΓ : Γ.figure = rowLines g R 0 (1 / 2) ⊔ P.map (squeeze true)) (hP : IsClear g s P)
    (G : Diagram (Boundary.empty : Boundary C) Boundary.empty)
    (hG : G.figure = ((rowLines g R (3 / 4) 1 ⊔ ⨆ x ∈ labels (holeRow (g + 1)),
        segFigure (footColour X Y) x (endPlace g x) (3 / 4) 1) ⊔
      (∅, {(unitSquare.domRestrict (flatPlaque (1 / 2, cubePlace g (-(6 / 5)), 1 / 4)
        ((3 * (g : ℝ) + 567 / 100) / (2 * (3 * g + 6))) (1 / 2)), Arrow.mk φ)})).map
        (squeeze false) ⊔ (P ⊔ holePart g X Y).map (squeeze true))
    {M : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty}
    (hM : (rowFilling g s (RibbonDiagramB.ends R) (fun j => X j) φ).IsGluing
      (rowCofilling g s (RibbonDiagramB.ends R) hB Γ
        (notMem_solid_of_linkDiagram g s R Γ hΓ hP)) M) :
    ∃ ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ (BordismB.sphere 2).carrier,
      M.toBordismB.orientation.Preserves (BordismB.sphere 2).orientation ψ ∧
        M.graph.figure.map ψ =
          Figure.image (𝓡∂ (2 + 1)) (near ∘ closingFrame g s) G.figure := by
  set M₁ := rowFilling g s (RibbonDiagramB.ends R) (fun j => X j) φ
  set M₂ := rowCofilling g s (RibbonDiagramB.ends R) hB Γ
    (notMem_solid_of_linkDiagram g s R Γ hΓ hP)
  obtain ⟨j₁, j₂, hg, hsupp, hfig₁, hfig₂, -⟩ := hM
  set k₁ : M₁.toBordismB.carrier → (BordismB.sphere 2).carrier := near ∘ Handlebody.toSpace g
  set k₂ : M₂.toBordismB.carrier → (BordismB.sphere 2).carrier := far ∘ Complement.toSpace g
  have hk : BordismB.IsGluing M₁.toBordismB M₂.toBordismB
      (BordismB.sphere 2 : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface
        (DecoratedSurface.empty : DecoratedSurface C).surface) k₁ k₂ :=
    Complement.isGluing_sphere g
  obtain ⟨ψ, hψ, hψ₁, hψ₂⟩ := hg.exists_isBordismEquiv hk
  obtain ⟨hs', hf₁', hf₂'⟩ :=
    DecoratedCobordism.joined_graph_map hg M.graph hsupp hfig₁ hfig₂ ψ hψ hψ₁ hψ₂
  set T := closingSphereGraph g s G
  set A := M₁.graph.figure.map k₁ with hA
  set A' := M₂.graph.figure.map k₂ with hA'
  set S : BordismFigure C (BordismB.sphere 2).carrier :=
    Figure.image (𝓡∂ (2 + 1)) near (bentRow g s R {climbLevel g})
  have hT : T.figure = A ⊔ S ⊔ A' := by
    rw [hA, hA', figure_closingSphereGraph, closingFigure_eq R X Y φ hG, Figure.image_sup,
      Figure.image_sup, ← map_figure_rowFilling, ← map_rowPart_cofilling R Γ hΓ hP,
      figureImage_map (fun z _ => mdifferentiableAt_near _)
        ((contDiff_cofillingFrame g s).differentiable (by simp)),
      ← map_figure_rowCofilling g s (RibbonDiagramB.ends R) hB Γ
        (notMem_solid_of_linkDiagram g s R Γ hΓ hP)]
  -- the points of the marks
  have hseam : Sigma.fst '' S.1 = k₁ '' (M₁.toBordismB.outEnd ''
      (MarkedPoint.pt '' (rowSurface g s (RibbonDiagramB.ends R)).marks)) := by
    have e : Sigma.fst '' S.1 = near '' (Prod.fst '' (bentRow g s R {climbLevel g}).1) := by
      show Sigma.fst '' (pushPoint near '' _) = _
      rw [image_image, image_image]
      rfl
    rw [e, fst_image_bentRow_climbLevel, ← range_comp, ← range_comp, ← range_comp, ← range_comp]
    exact congrArg range (funext fun i => (congrArg near (toSpace_outEnd_rowMark _ i)).symm)
  have hS2 : S.2 = ∅ := by simp [S, Figure.image, snd_bentRow]
  have hin : ∀ y, M₂.toBordismB.inEnd y ∈ M₂.toBordismB.inCollar '' {p | p.1.1 0 = 0} :=
    fun y => ⟨(Manifold.halfLineMk 0, y), Manifold.halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
  have hout : ∀ y, M₁.toBordismB.outEnd y ∈ M₁.toBordismB.outCollar '' {p | p.1.1 0 = 0} :=
    fun y => ⟨(Manifold.halfLineMk 0, y), Manifold.halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
  have hoff : ∀ z ∈ A.1 ∪ A'.1, z.1 ∉ range (k₁ ∘ M₁.toBordismB.outEnd) := by
    rintro z (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩) ⟨y, hy⟩
    · exact (M₁.graph.fst_mem_of_mem_figure hw).2.2 (hk.injective_left hy ▸ hout y)
    · obtain ⟨y', -, e⟩ := (hk.eq_iff _ _).1 hy
      exact (M₂.graph.fst_mem_of_mem_figure hw).2.1 (e ▸ hin y')
  have hon : ∀ z ∈ S.1, z.1 ∈ range (k₁ ∘ M₁.toBordismB.outEnd) := fun z hz => by
    obtain ⟨_, ⟨y, -, rfl⟩, e⟩ := hseam.le ⟨z, hz, rfl⟩
    exact ⟨y, e⟩
  have hsep : {z ∈ T.figure.1 | z.1 ∉ range (k₁ ∘ M₁.toBordismB.outEnd)} = A.1 ∪ A'.1 := by
    ext z
    simp only [hT, Prod.fst_sup, sup_eq_union, mem_union, mem_ofPred_eq]
    refine ⟨fun ⟨h, hn⟩ => ?_, fun h => ⟨h.imp Or.inl id, hoff z h⟩⟩
    rcases h with (h | h) | h
    · exact Or.inl h
    · exact absurd (hon z h) hn
    · exact Or.inr h
  have hT2 : T.figure.2 = A.2 ∪ A'.2 := by
    simp [hT, hS2]
  have hmap : ∀ {W W' : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (2 + 1)) W]
      [TopologicalSpace W'] [ChartedSpace (EuclideanHalfSpace (2 + 1)) W'] (j : W → W')
      (F : BordismFigure C W), Sigma.fst '' (F.map j).1 ∪ (⋃ w ∈ (F.map j).2, range w.1) =
        j '' (Sigma.fst '' F.1 ∪ ⋃ w ∈ F.2, range w.1) := fun j F => by
    rw [image_union, image_iUnion₂]
    refine congrArg₂ (· ∪ ·) ?_ ?_
    · show Sigma.fst '' ((fun z => _) '' F.1) = _
      rw [image_image, image_image]
    · show (⋃ w ∈ (fun w => (j ∘ w.1, w.2)) '' F.2, range w.1) = _
      rw [biUnion_image]
      simp only [range_comp]
  have hTs : T.support = k₁ '' M₁.graph.support ∪ k₂ '' M₂.graph.support := by
    have hk12 : ∀ y, k₁ (M₁.toBordismB.outEnd y) = k₂ (M₂.toBordismB.inEnd y) := fun y =>
      (hk.eq_iff _ _).2 ⟨y, rfl, rfl⟩
    have hm1 : (DecoratedSurface.empty : DecoratedSurface C).marks = ∅ := rfl
    simp only [CobordismGraph.support, CobordismGraph.iUnion_chart_image_support_eq, hm1,
      image_empty, union_empty, image_union]
    have hm2 : k₂ '' (M₂.toBordismB.inEnd ''
          (MarkedPoint.pt '' (rowSurface g s (RibbonDiagramB.ends R)).marks)) =
        k₁ '' (M₁.toBordismB.outEnd ''
          (MarkedPoint.pt '' (rowSurface g s (RibbonDiagramB.ends R)).marks)) := by
      simp only [image_image]
      exact image_congr fun y _ => (hk12 _).symm
    rw [T.iUnion_chart_image_support_eq, ← image_union, ← hmap, ← hA, ← image_union, ← hmap,
      ← hA', hm2, ← hseam, hT]
    simp only [Prod.fst_sup, Prod.snd_sup, sup_eq_union, image_union, hS2, union_empty,
      biUnion_union]
    ext z; simp only [mem_union]; tauto
  refine ⟨ψ, hψ.1, ?_⟩
  rw [← M.graph.figure_map ψ hψ, ← figureImage_map (fun z _ => mdifferentiableAt_near _)
    ((contDiff_closingFrame g s).differentiable (by simp)), ← figure_closingSphereGraph]
  exact Prod.ext (DecoratedCobordism.figure_fst_eq_of_seam hk _ T hs' hTs
    (hf₁'.trans hsep.symm)) (hf₂'.trans hT2.symm)

/-- The weight of a gluing of a filling with a cofilling does not depend on the row and the
drawings. -/
theorem exists_weight_closing (g : ℕ) (s : Shrink) :
    ∃ m : ℤ, ∀ (row : List (C × Bool)) (X : Fin (g + 1) → C)
      (φ : 𝟙_ C ⟶ rowObj (fillingRow g row X)) {B : Boundary C}
      (hB : B.pts = rowPoints g row) (Γ : Diagram B (Boundary.empty : Boundary C))
      (hΓ : ∀ p ∈ Γ.support ∩ openCube, cofillingFrame g s p ∉ Handlebody.solid g)
      {M : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty},
      (rowFilling g s row X φ).IsGluing (rowCofilling g s row hB Γ hΓ) M → M.weight = m := by
  obtain ⟨β₀, hβ₀, -⟩ := (Handlebody.extendedSurface g).isLagrangian
  refine ⟨0 + 0 - β₀.maslovIndexB
    ((Handlebody.bordism g).pushLagrangian (DecoratedSurface.empty : DecoratedSurface C).lagrangian)
    (Handlebody.extendedSurface g).lagrangian
    ((Complement.bordism g).pullLagrangian
      (DecoratedSurface.empty : DecoratedSurface C).lagrangian), ?_⟩
  intro row X φ B hB Γ hΓ M hM
  obtain ⟨-, -, -, -, -, -, β, hβ, hw⟩ := hM
  obtain rfl : β = β₀ := ClosedOrientedManifold.IsCupPairing.eq (k := 1) hβ hβ₀
  exact hw

end FieldTheoryResults.DGGPR

end
