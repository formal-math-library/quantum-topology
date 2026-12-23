/-
The cofillings of a surface with a row under the twist about a rim.
-/
import Canon.DGGPR.StateSpace.Proofs.Model.Closing.Gluing
import Canon.DGGPR.StateSpace.Proofs.Twists.MovedFilling
import Canon.DGGPR.StateSpace.Proofs.Twists.Precomposition
import Canon.DGGPR.StateSpace.Proofs.Twists.RimSpace

/-!
# Cofillings under the twist about a rim

The diffeomorphism of the outside of the handlebody which extends the twist about a rim carries
the cofilling of the drawing with the turned slide to that of the drawing with the slide, and it
respects the collar over the row.  So gluing a mapping cylinder of the twist before the latter
gives the former, up to the weight.

## Main results

* `FieldTheoryResults.DGGPR.map_figure_rowCofilling_of_turn`: the figures correspond.
* `FieldTheoryResults.DGGPR.isDiffeomorphic_precomposed_rowCofilling`: **the turned cofilling**.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory Set Filter Function RibbonGraphB DGGPR
open DGGPR.StateSpace DGGPR.Spanning
open DGGPR.StateSpace.SphereGluing (turnInv turnInv_turnInv turnInv_ne_zero)
open LatticeConjectures.Skein.LabelledLanes
open DefectTQFT.HandlebodyModel (cubePlace footColour linkRow outsideMap rimTurn rimAngle
  surfacePlace surfacePlace_mem contMDiffAt_turnInv toSpace_inEnd differentiableAt_rimTurn
  contDiff_rimAngle neg_rimAngle_int)

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

variable {g : ℕ} {j : Fin (g + 1)} {s : Shrink} {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- An extension of the twist read at a point of the chart. -/
theorem turn_cofillingChart {Ψ : (Complement.bordism g).carrier → (Complement.bordism g).carrier}
    {Φ : (Complement.bordism g).carrier → (Complement.bordism g).carrier}
    (hinv : LeftInverse Ψ Φ) (hΦ : ∀ w, Complement.toSpace g (Φ w) =
      outsideMap (rimTurn g j (-rimAngle)) (Complement.toSpace g w))
    {p : ℝ × ℝ × ℝ} (hp : p ∈ cofillingNhd g s) :
    Ψ (Complement.ofSpace g (turnInv (rimTurn g j (-rimAngle) (cofillingFrame g s p)))) =
      cofillingChart g s p := by
  have e := hΦ (cofillingChart g s p)
  rw [toSpace_cofillingChart g s hp, outsideMap,
    if_neg (turnInv_ne_zero (cofillingFrame_ne_zero hp)), turnInv_turnInv] at e
  rw [← e, Complement.ofSpace_toSpace, hinv]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A chart after a map shows the figure moved by the map, which need only be differentiable at
its points. -/
theorem figureImage_map_of_differentiableAt {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] [IsManifold (𝓡∂ (2 + 1)) ∞ M]
    {φ : ℝ × ℝ × ℝ → M} {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {F : Figure C}
    (h : ∀ z ∈ F.1, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (f z.1) ∧
      DifferentiableAt ℝ f z.1) :
    Figure.image (𝓡∂ (2 + 1)) φ (F.map f) = Figure.image (𝓡∂ (2 + 1)) (φ ∘ f) F := by
  refine Prod.ext ?_ ?_
  · show pushPoint φ '' (_ '' F.1) = pushPoint (φ ∘ f) '' F.1
    rw [image_image]
    exact image_congr fun z hz => (pushPoint_comp z (h z hz).1 (h z hz).2).symm
  · ext w
    simp only [Figure.image, Figure.map, mem_ofPred_eq, exists_mem_image]
    rfl

variable (R : FreeMonoidalCategory (C × Bool)) (X Y : ℕ → C)
  (φ : RibbonDiagramB.obj R ⟶ labelObj (footColour X Y) (linkRow (g + 1)))
  {B₀ B₁ : Boundary C} (hB₀ : B₀.pts = rowPoints g (RibbonDiagramB.ends R))
  (hB₁ : B₁.pts = rowPoints g (RibbonDiagramB.ends R))
  {Γ₀ : Diagram B₀ (Boundary.empty : Boundary C)} {Γ₁ : Diagram B₁ (Boundary.empty : Boundary C)}
  (hΓ₀ : Γ₀.figure = rowLines g R 0 (1 / 2) ⊔ (linkPart g R X Y φ).map (squeeze true))
  (hΓ₁ : Γ₁.figure = rowLines g R 0 (1 / 2) ⊔
    (linkPartWith g R X Y φ (turnedSlide g X Y j)).map (squeeze true))
  (hsol₀ : ∀ p ∈ Γ₀.support ∩ openCube, cofillingFrame g s p ∉ Handlebody.solid g)
  (hsol₁ : ∀ p ∈ Γ₁.support ∩ openCube, cofillingFrame g s p ∉ Handlebody.solid g)
  (Ψ : (Complement.bordism g).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
    (Complement.bordism g).carrier)
  (hΨT : ∀ w, Complement.toSpace g (Ψ.symm w) =
    outsideMap (rimTurn g j (-rimAngle)) (Complement.toSpace g w))

include hB₀ hB₁ hΓ₀ hΓ₁ hsol₀ hsol₁ hΨT in
/-- **The extension of the twist carries the turned drawing to the drawing.** -/
theorem map_figure_rowCofilling_of_turn :
    BordismFigure.map
        (X := (rowCofilling g s (RibbonDiagramB.ends R) hB₁ Γ₁ hsol₁).toBordismB.carrier)
        (Y := (rowCofilling g s (RibbonDiagramB.ends R) hB₀ Γ₀ hsol₀).toBordismB.carrier) Ψ
        (rowCofilling g s (RibbonDiagramB.ends R) hB₁ Γ₁ hsol₁).graph.figure =
      (rowCofilling g s (RibbonDiagramB.ends R) hB₀ Γ₀ hsol₀).graph.figure := by
  set F₀ : Figure C := ({z ∈ Γ₀.figure.1 | z.1 ∈ openCube}, Γ₀.figure.2) with hF₀
  set F₁ : Figure C := ({z ∈ Γ₁.figure.1 | z.1 ∈ openCube}, Γ₁.figure.2) with hF₁
  obtain ⟨m₀, n₀⟩ := mem_cofillingNhd_of_mem_figure g s Γ₀ hsol₀
  obtain ⟨m₁, -⟩ := mem_cofillingNhd_of_mem_figure g s Γ₁ hsol₁
  have hcF := (contDiff_cofillingFrame g s).differentiable (by simp)
  have hχ : ∀ p ∈ cofillingNhd g s, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1))
      (Complement.ofSpace g ∘ turnInv) (cofillingFrame g s p) := fun p hp => by
    have h1 := (contMDiffAt_turnInv (cofillingFrame_ne_zero hp)).mdifferentiableAt
      (n := ∞) (by simp)
    exact (((Complement.contMDiffOn_ofSpace g).contMDiffAt
      ((Complement.isOpen_openSolid g).mem_nhds
        (Complement.turnInv_mem_openSolid g hp.2))).mdifferentiableAt (by simp)).comp _ h1
  have hd : ∀ p ∈ cofillingNhd g s,
      DifferentiableAt ℝ (rimTurn g j (-rimAngle) ∘ cofillingFrame g s) p := fun p hp =>
    (differentiableAt_rimTurn j contDiff_rimAngle.neg (fun _ => neg_rimAngle_int) hp.2).comp p
      (hcF p)
  have hspace := map_rimTurn_linkDrawing j s X Y R φ hΓ₀ hΓ₁
  rw [← hF₀, ← hF₁] at hspace
  have hχ' : ∀ z ∈ F₀.1, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1))
      (Complement.ofSpace g ∘ turnInv)
      ((rimTurn g j (-rimAngle) ∘ cofillingFrame g s) z.1) := fun z hz => by
    obtain ⟨z₁, hz₁, e⟩ := (congrArg Prod.fst hspace).subset ⟨z, hz, rfl⟩
    have e' := congrArg Prod.fst e
    simp only at e'
    rw [← e']
    exact hχ _ (m₁ z₁ hz₁.1 hz₁.2)
  have key : Figure.image (𝓡∂ (2 + 1)) (cofillingChart g s) F₁ = Figure.image (𝓡∂ (2 + 1))
      ((Complement.ofSpace g ∘ turnInv) ∘ rimTurn g j (-rimAngle) ∘ cofillingFrame g s) F₀ := by
    rw [← figureImage_map_of_differentiableAt fun z hz =>
      ⟨hχ' z hz, hd _ (m₀ z hz.1 hz.2)⟩, hspace,
      figureImage_map_of_differentiableAt (fun z (hz : z ∈ F₁.1) =>
        ⟨hχ _ (m₁ z hz.1 hz.2), hcF _⟩)]
    rfl
  refine (congrArg (BordismFigure.map Ψ) ((figure_rowCofilling g s _ hB₁ Γ₁ hsol₁).trans
    key)).trans ?_
  refine (map_figureImage _ _ _ (fun z hz => (hχ' z hz).comp z.1
      (hd _ (m₀ z hz.1 hz.2)).mdifferentiableAt)
    fun z _ => (Ψ.mdifferentiable (by simp)) _).trans ?_
  refine Eq.trans ?_ (figure_rowCofilling g s _ hB₀ Γ₀ hsol₀).symm
  refine figureImage_congr (fun z hz => ?_) fun w hw q =>
    turn_cofillingChart Ψ.apply_symm_apply hΨT (n₀ w hw q)
  filter_upwards [(isOpen_cofillingNhd g s).mem_nhds (m₀ z hz.1 hz.2)] with p hp
  exact turn_cofillingChart Ψ.apply_symm_apply hΨT hp

include hΓ₀ in
/-- Away from the bottom only the straight lines over the row are low. -/
theorem exists_line_of_mem_figure {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ Γ₀.figure.1) (hlow : z.1.2.2 < 7 / 16) :
    ∃ i, z.1 = (1 / 2,
      cubePlace g (Handlebody.rowPlace (RibbonDiagramB.ends R).length i), z.1.2.2) := by
  rcases (congrArg Prod.fst hΓ₀).subset hz with hz | ⟨z', hz', rfl⟩
  · simp only [rowLines, Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion] at hz
    obtain ⟨i, t, -, a, -, b, -, c, rfl⟩ := hz
    exact ⟨i, rfl⟩
  · have h := ((isClear_linkPart (s := Shrink.id) R X Y φ).1 z' hz').1
    simp [squeeze, level] at hlow
    linarith

include hΓ₀ in
/-- The coupons of the drawing are high. -/
theorem lt_of_mem_figure_snd {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C} (hw : w ∈ Γ₀.figure.2)
    (q : unitSquare) : 7 / 16 < (w.1 q).2.2 := by
  rcases (congrArg Prod.snd hΓ₀).subset hw with hw | ⟨w', hw', rfl⟩
  · simp [rowLines, Prod.snd_iSup, DefectTQFT.HandlebodyModel.segFigure] at hw
  · have h := ((isClear_linkPart (s := Shrink.id) R X Y φ).2 w' hw' q).1
    simp [squeeze, level]
    linarith

include hB₀ hB₁ hΓ₀ hΓ₁ hsol₀ hsol₁ hΨT in
/-- **Gluing a mapping cylinder of the twist before a cofilling turns its slide.** -/
theorem isDiffeomorphic_precomposed_rowCofilling
    {f : (Handlebody.surface g).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (Handlebody.surface g).carrier}
    (hf : (Handlebody.surface g).orientation.Preserves (Handlebody.surface g).orientation f)
    (hΨ : (Complement.bordism g).orientation.Preserves (Complement.bordism g).orientation Ψ)
    (hbd : ∀ y, Ψ ((Complement.bordism g).inEnd y) = (Complement.bordism g).inEnd (f y))
    (hleft : ∀ y ∈ leftPart g, f y = y)
    (hcol : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × (Handlebody.surface g).carrier,
      f p.2 ∈ leftPart g → Manifold.halfLineCoord p.1 < ε →
      Ψ ((Complement.bordism g).inCollar p) = (Complement.bordism g).inCollar (p.1, f p.2))
    {A : DecoratedCobordism (rowSurface g s (RibbonDiagramB.ends R))
      (rowSurface g s (RibbonDiagramB.ends R))} (hA : A.IsMappingCylinder f)
    {W : DecoratedCobordism (rowSurface g s (RibbonDiagramB.ends R)) DecoratedSurface.empty}
    (hW : A.IsGluing (rowCofilling g s (RibbonDiagramB.ends R) hB₀ Γ₀ hsol₀) W) :
    ({ W with weight := 0 } : DecoratedCobordism (rowSurface g s (RibbonDiagramB.ends R))
      DecoratedSurface.empty).IsDiffeomorphic
        (rowCofilling g s (RibbonDiagramB.ends R) hB₁ Γ₁ hsol₁) := by
  obtain ⟨ε, hε, hB⟩ := hcol
  have hfig := map_figure_rowCofilling_of_turn R X Y φ hB₀ hB₁ hΓ₀ hΓ₁ hsol₀ hsol₁ Ψ hΨT
  have hc : Continuous (cofillingTime g) := continuous_const.mul
    (((continuous_collarHeightAt g).comp continuous_neg).sub continuous_const)
  have h0 : cofillingTime g 0 = 0 := by simp [cofillingTime]
  obtain ⟨u₁, hu₁, hball⟩ := Metric.eventually_nhds_iff.1
    ((hc.tendsto 0).eventually (gt_mem_nhds (show cofillingTime g 0 < 1 / 8 by simp [h0])))
  have hsmall : cofillingTime g (u₁ / 2) < 1 / 8 := hball (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hu₁)]
    exact half_lt_self hu₁)
  have hpos : 0 < cofillingTime g (u₁ / 2) := mul_pos (by norm_num)
    (sub_pos.2 (strictAnti_collarHeightAt g (neg_lt_zero.2 (half_pos hu₁))))
  set δ := cofillingTime g (u₁ / 2)
  set D : Set (ℝ × ℝ × ℝ) := Γ₀.support ∩ {p | δ ≤ p.2.2}
  have hDc : IsCompact D :=
    Γ₀.isCompact_support.inter_right (isClosed_le continuous_const (by fun_prop))
  have hDn : D ⊆ cofillingNhd g s := fun p ⟨hp, (hδ : δ ≤ p.2.2)⟩ => by
    have h := mem_openCube_of_support Γ₀ rfl hp (by linarith)
    exact ⟨h, hsol₀ p ⟨hp, h⟩⟩
  obtain ⟨m₀, n₀⟩ := mem_cofillingNhd_of_mem_figure g s Γ₀ hsol₀
  refine isDiffeomorphic_precomposed_of_boundary
    (S := rowSurface g s (RibbonDiagramB.ends R)) (T := rowSurface g s (RibbonDiagramB.ends R))
    (M := rowCofilling g s _ hB₁ Γ₁ hsol₁) hf (map_rowSurface_marks hleft) hA hW Ψ hΨ hbd hε hB
    (K := cofillingChart g s '' D)
    (hDc.image_of_continuousOn
      ((contMDiffOn_cofillingChart g s).continuousOn.mono hDn)).isClosed
    (Set.disjoint_left.2 ?_) (fun z hz => ?_) (fun w hw q => ?_) hfig
  · rintro _ ⟨p, hp, rfl⟩ ⟨y, hy⟩
    replace hy : (Complement.bordism g).inEnd y = cofillingChart g s p := hy
    have e := congrArg (turnInv ∘ Complement.toSpace g) hy
    simp only [comp_apply] at e
    rw [toSpace_inEnd, toSpace_cofillingChart g s (hDn hp), turnInv_turnInv,
      turnInv_turnInv] at e
    exact (hDn hp).2 (e ▸ surfacePlace_mem y)
  · obtain ⟨z₀, hz₀, e⟩ : ∃ z₀ ∈ ({z ∈ Γ₀.figure.1 | z.1 ∈ openCube} : Set _),
        cofillingChart g s z₀.1 = Ψ z.1 := by
      have h := (congrArg Prod.fst (hfig.trans (figure_rowCofilling g s _ hB₀ Γ₀ hsol₀))).subset
        ⟨z, hz, rfl⟩
      obtain ⟨z₀, hz₀, e⟩ := h
      exact ⟨z₀, hz₀, congrArg Sigma.fst e⟩
    refine (congrArg (· ∈ _) e).mp ?_
    rcases lt_or_ge z₀.1.2.2 δ with hlow | hhigh
    · obtain ⟨i, hi⟩ := exists_line_of_mem_figure R X Y φ hΓ₀ hz₀.1 (by linarith)
      obtain ⟨u, hu, hut⟩ : z₀.1.2.2 ∈ cofillingTime g '' Ioo 0 (u₁ / 2) :=
        intermediate_value_Ioo (half_pos hu₁).le hc.continuousOn
          ⟨by simpa only [h0] using hz₀.2.2.1, hlow⟩
      have hq := rowPlace_mem_cofillingBottomFace g s (RibbonDiagramB.ends R).length i
      have hk := (cofillingChart_cofillingTime g s hq hu.1 (by
        rw [hut]
        linarith)).2
      rw [hut, ← hi] at hk
      refine Or.inr ⟨(Manifold.halfLineMk u, topPoint g (cofillingFoot g s _)),
        ⟨mem_univ _, ?_⟩, hk.symm⟩
      rw [isOpen_leftPart.interior_eq, cofillingFoot_rowPlace]
      exact topPoint_mem_leftPart (rowSpot_mem s _ i) (rowSpot_fst_lt_one _ i)
    · exact Or.inl ⟨_, ⟨(Γ₀.support_eq_figure).symm ▸ Or.inl ⟨z₀, hz₀.1, rfl⟩, hhigh⟩, rfl⟩
  · obtain ⟨w₀, hw₀, -, ρ, hρ, -⟩ :=
      (congrArg Prod.snd (hfig.trans (figure_rowCofilling g s _ hB₀ Γ₀ hsol₀))).subset
        ⟨w, hw, rfl⟩
    have h : Ψ (w.1 q) = cofillingChart g s (w₀.1 (ρ q)) := hρ q
    refine (congrArg (· ∈ _) h).mpr ⟨_,
      ⟨(Γ₀.support_eq_figure).symm ▸ Or.inr (mem_iUnion₂.2 ⟨w₀, hw₀, mem_range_self _⟩),
      show δ ≤ _ by linarith [lt_of_mem_figure_snd R X Y φ hΓ₀ hw₀ (ρ q)]⟩, rfl⟩

end FieldTheoryResults.DGGPR

end
