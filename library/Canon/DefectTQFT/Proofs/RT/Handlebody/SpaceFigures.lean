/-
The figures of the fillings by the handlebody, read in space.
-/
import Canon.DefectTQFT.Proofs.FRS.DrawingSubstitution
import Canon.DefectTQFT.Proofs.RT.Handlebody.Turned
import Canon.Lemmas.CGP.VoidGluing
import Canon.Lemmas.Skein.RibbonSkein.Local

/-!
# The figures of the fillings in space

The figure of the filling with loops, and of a turned filling, is the image in the handlebody of
a figure of space.  Where such figures differ only by drawings in one column of space, a relation
between the values of the drawings is one between the vectors of the fillings.

## Main definitions

* `DefectTQFT.HandlebodyModel.graphFigure`: the graph of the filling in space.

## Main results

* `DefectTQFT.HandlebodyModel.figure_handleFilling_space`,
  `DefectTQFT.HandlebodyModel.figure_turnedFilling_space`: the figures.
* `DefectTQFT.HandlebodyModel.sum_smul_fillingVector_spaceColumn`: substitution in a column of
  space.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter DGGPR DGGPR.Spanning
open DGGPR.StateSpace (Handlebody.openSolid Handlebody.solid Handlebody.toSpace Handlebody.ofSpace)
open LatticeConjectures.Skein (IsSpaceChart)

noncomputable section

universe w v u

namespace DefectTQFT.HandlebodyModel

variable {g : ℕ} {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The image of the image of a figure is the image under the composite, for maps that are
differentiable at its points. -/
theorem figureImage_map {β : ℝ × ℝ × ℝ → (StateSpace.Handlebody.bordism g).carrier}
    {σ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {F : Figure C}
    (h : ∀ z ∈ F.1, DifferentiableAt ℝ σ z.1 ∧
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) β (σ z.1)) :
    Figure.image (𝓡∂ (2 + 1)) β (F.map σ) = Figure.image (𝓡∂ (2 + 1)) (β ∘ σ) F := by
  refine Prod.ext ?_ ?_
  · show _ '' (_ '' F.1) = _ '' F.1
    rw [image_image]
    refine image_congr fun z hz => ?_
    rw [mfderiv_comp z.1 (h z hz).2 (h z hz).1.mdifferentiableAt, mfderiv_eq_fderiv]
    rfl
  · ext w
    constructor
    · rintro ⟨_, ⟨w₀, hw₀, rfl⟩, e⟩
      exact ⟨w₀, hw₀, e⟩
    · rintro ⟨w₀, hw₀, e⟩
      exact ⟨_, ⟨w₀, hw₀, rfl⟩, e⟩

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Two maps that agree near the points of a figure give one image. -/
theorem figureImage_congr {β β' : ℝ × ℝ × ℝ → (StateSpace.Handlebody.bordism g).carrier}
    {F : Figure C} (h₁ : ∀ z ∈ F.1, β =ᶠ[𝓝 z.1] β') (h₂ : ∀ w ∈ F.2, β ∘ w.1 = β' ∘ w.1) :
    Figure.image (𝓡∂ (2 + 1)) β F = Figure.image (𝓡∂ (2 + 1)) β' F := by
  refine Prod.ext ?_ ?_
  · refine image_congr fun z hz => ?_
    simp only [(h₁ z hz).mfderiv_eq]
    exact Sigma.ext (h₁ z hz).eq_of_nhds HEq.rfl
  · ext w
    constructor <;> rintro ⟨w₀, hw₀, e, hs⟩ <;> refine ⟨w₀, hw₀, e, ?_⟩
    · rwa [← h₂ w₀ hw₀]
    · rwa [h₂ w₀ hw₀]

variable (g) in
/-- The figure of the loops and the coupon in the cube. -/
def cubeFigure (X : Fin (g + 1) → C) (φ : 𝟙_ C ⟶ rowObj (footRow g X)) : Figure C :=
  ({z ∈ (StateSpace.Handlebody.handleDiagram g [] (loopColours g X) φ).figure.1 | z.1 ∈ openCube},
    (StateSpace.Handlebody.handleDiagram g [] (loopColours g X) φ).figure.2)

variable (g) in
/-- The figure of the loops and the coupon in space. -/
def graphFigure (X : Fin (g + 1) → C) (φ : 𝟙_ C ⟶ rowObj (footRow g X)) : Figure C :=
  (cubeFigure g X φ).map (cubeToSpace g)

variable {X : Fin (g + 1) → C} {φ : 𝟙_ C ⟶ rowObj (footRow g X)}

theorem cubeFigure_mem (p : ℝ × ℝ × ℝ)
    (hp : p ∈ (StateSpace.Handlebody.handleDiagram g [] (loopColours g X) φ).support) :
    cubeToSpace g p ∈ graphPoints g ∧ p ∈ cubeNhd g := by
  refine ⟨⟨p, ?_, rfl⟩, handleDiagram_support_subset_cubeNhd hp⟩
  rcases hp with hp | hp
  · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hp
    induction r using Fin.addCases with
    | left i => exact i.elim0
    | right j =>
      refine Or.inl (mem_iUnion.2 ⟨j, s, hs, ?_⟩)
      simp only [StateSpace.Handlebody.handleDiagram, StateSpace.Handlebody.handleStrand,
        Fin.addCases_right]
  · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
    exact Or.inr ⟨q, hq, rfl⟩

theorem cubeFigure_coupon_mem {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C}
    (hw : w ∈ (cubeFigure g X φ).2) (q : unitSquare) :
    cubeToSpace g (w.1 q) ∈ graphPoints g ∧ w.1 q ∈ cubeNhd g := by
  obtain ⟨c, rfl⟩ := hw
  exact cubeFigure_mem _ (Or.inr (mem_iUnion.2 ⟨c, q, q.2, rfl⟩))

theorem cubeFigure_ribbon_mem {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ (cubeFigure g X φ).1) :
    cubeToSpace g z.1 ∈ graphPoints g ∧ z.1 ∈ cubeNhd g :=
  cubeFigure_mem _ ((StateSpace.Handlebody.handleDiagram g [] (loopColours g X)
    φ).fst_mem_support_of_mem_figure hz.1)

/-- The points of the graph lie inside the handlebody. -/
theorem graphFigure_mem :
    (∀ z ∈ (graphFigure g X φ).1, z.1 ∈ graphPoints g ∧ z.1 ∈ Handlebody.openSolid g) ∧
      ∀ w ∈ (graphFigure g X φ).2, ∀ q, w.1 q ∈ graphPoints g ∧
        w.1 q ∈ Handlebody.openSolid g := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨(cubeFigure_ribbon_mem hz).1, (cubeFigure_ribbon_mem hz).2.2⟩
  · rintro _ ⟨w, hw, rfl⟩ q
    exact ⟨(cubeFigure_coupon_mem hw q).1, (cubeFigure_coupon_mem hw q).2.2⟩

theorem graphPoints_subset_openSolid (X : Fin (g + 1) → C)
    (φ : 𝟙_ C ⟶ rowObj (footRow g X)) : graphPoints g ⊆ Handlebody.openSolid g := by
  rintro _ ⟨p, hp | hp, rfl⟩
  · obtain ⟨j, s, hs, rfl⟩ := mem_iUnion.1 hp
    refine (cubeFigure_mem (X := X) (φ := φ) _
      (Or.inl (mem_iUnion.2 ⟨Fin.natAdd _ j, s, hs, ?_⟩))).2.2
    simp only [StateSpace.Handlebody.handleDiagram, StateSpace.Handlebody.handleStrand,
      Fin.addCases_right]
  · obtain ⟨q, hq, rfl⟩ := hp
    exact (cubeFigure_mem (X := X) (φ := φ) _
      (Or.inr (mem_iUnion.2 ⟨(0 : Fin 1), q, hq, rfl⟩))).2.2

theorem mdifferentiableAt_ofSpace {p : ℝ × ℝ × ℝ} (hp : p ∈ Handlebody.openSolid g) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Handlebody.ofSpace g) p :=
  ((StateSpace.Handlebody.contMDiffOn_ofSpace g).contMDiffAt
    ((StateSpace.Handlebody.isOpen_openSolid g).mem_nhds hp)).mdifferentiableAt (by simp)

theorem cubeNhd_nonempty (X : Fin (g + 1) → C) (φ : 𝟙_ C ⟶ rowObj (footRow g X)) :
    (cubeNhd g).Nonempty :=
  ⟨_, (cubeFigure_mem (X := X) (φ := φ) _
    (Or.inr (mem_iUnion.2 ⟨(0 : Fin 1), (0, 0), ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩,
      rfl⟩))).2⟩

/-- **The figure of the filling with loops**, in space. -/
theorem figure_handleFilling_space (X : Fin (g + 1) → C) (φ : 𝟙_ C ⟶ rowObj (footRow g X)) :
    (handleFilling g X φ).graph.figure =
      Figure.image (𝓡∂ (2 + 1)) (Handlebody.ofSpace g) (graphFigure g X φ) := by
  show (⨆ _ : (cubeNhd g).Nonempty,
    Figure.image (𝓡∂ (2 + 1)) (cubeChart g) (cubeFigure g X φ)) = _
  rw [ciSup_pos (cubeNhd_nonempty X φ), graphFigure, figureImage_map]
  · rfl
  · exact fun z hz => ⟨(contDiff_cubeToSpace g).differentiable (by simp) _,
      mdifferentiableAt_ofSpace (cubeFigure_ribbon_mem hz).2.2⟩

/-- A map that is a diffeomorphism of the handlebody near the graph is differentiable there. -/
theorem differentiableAt_of_isTurnNearGraph {T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {Φ : HandlebodyDiffeo g}
    (h : IsTurnNearGraph g T Φ) {q : ℝ × ℝ × ℝ} (hq : q ∈ graphPoints g)
    (hs : q ∈ Handlebody.openSolid g) : DifferentiableAt ℝ T q := by
  obtain ⟨V, hV, hsub, hT⟩ := h
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun p => Handlebody.toSpace g (Φ (Handlebody.ofSpace g p))) q :=
    (((StateSpace.Handlebody.contMDiff_toSpace g).mdifferentiable (by simp) _).comp _
      (Φ.mdifferentiable (by simp) _)).comp q (mdifferentiableAt_ofSpace hs)
  refine (mdifferentiableAt_iff_differentiableAt.1 h1).congr_of_eventuallyEq ?_
  filter_upwards [hV.mem_nhds (hsub hq),
    (StateSpace.Handlebody.isOpen_openSolid g).mem_nhds hs] with p hp hp'
  have e := StateSpace.Handlebody.toSpace_ofSpace g
    (StateSpace.Handlebody.openSolid_subset_solid g hp')
  exact ((hT _ (by rwa [e])).trans (by rw [e])).symm

/-- **The figure of a turned filling**, in space. -/
theorem figure_turnedFilling_space {T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (Φ : HandlebodyDiffeo g)
    (hΦ : (StateSpace.Handlebody.bordism g).orientation.Preserves
      (StateSpace.Handlebody.bordism g).orientation Φ)
    (h : IsTurnNearGraph g T Φ) (hT : MapsTo T (graphPoints g) (Handlebody.openSolid g))
    (X : Fin (g + 1) → C) (φ : 𝟙_ C ⟶ rowObj (footRow g X)) :
    (turnedFilling Φ hΦ X φ).graph.figure =
      Figure.image (𝓡∂ (2 + 1)) (Handlebody.ofSpace g) ((graphFigure g X φ).map T) := by
  have hTd : ∀ z ∈ (graphFigure g X φ).1, DifferentiableAt ℝ T z.1 ∧
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Handlebody.ofSpace g) (T z.1) := fun z hz =>
    ⟨differentiableAt_of_isTurnNearGraph h (graphFigure_mem.1 z hz).1 (graphFigure_mem.1 z hz).2,
      mdifferentiableAt_ofSpace (hT (graphFigure_mem.1 z hz).1)⟩
  rw [figureImage_map hTd, graphFigure, figureImage_map]
  swap
  · exact fun z hz => ⟨(contDiff_cubeToSpace g).differentiable (by simp) _,
      (hTd _ (mem_image_of_mem _ hz)).2.comp _ (hTd _ (mem_image_of_mem _ hz)).1.mdifferentiableAt⟩
  obtain ⟨V, hV, hsub, hTV⟩ := h
  have key : ∀ p, p ∈ cubeNhd g → cubeToSpace g p ∈ V →
      Φ (cubeChart g p) = Handlebody.ofSpace g (T (cubeToSpace g p)) := fun p hp hp' => by
    have e := toSpace_cubeChart g hp
    conv_lhs => rw [← StateSpace.Handlebody.ofSpace_toSpace g (Φ (cubeChart g p))]
    rw [hTV _ (by rwa [e]), e]
  show (⨆ _ : (cubeNhd g).Nonempty,
    Figure.image (𝓡∂ (2 + 1)) (Φ ∘ cubeChart g) (cubeFigure g X φ)) = _
  rw [ciSup_pos (cubeNhd_nonempty X φ)]
  refine figureImage_congr (fun z hz => ?_) fun w hw => funext fun q => ?_
  · filter_upwards [(isOpen_cubeNhd g).mem_nhds (cubeFigure_ribbon_mem hz).2,
      (hV.preimage (contDiff_cubeToSpace g).continuous).mem_nhds
        (hsub (cubeFigure_ribbon_mem hz).1)] with p hp hp'
    exact key p hp hp'
  · exact key _ (cubeFigure_coupon_mem hw q).2 (hsub (cubeFigure_coupon_mem hw q).1)

/-- **The ribbons of the filling, read in space**: the loops, running down from their left feet,
framed along the third axis. -/
theorem mem_graphFigure {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    z ∈ (graphFigure g X φ).1 ↔ ∃ i, ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
      z = (cubeToSpace g (StateSpace.Handlebody.loopStrand g i s),
        (-a) • deriv (cubeToSpace g ∘ StateSpace.Handlebody.loopStrand g i) s,
        b • ((0, 0, layer) : ℝ × ℝ × ℝ) +
          c • deriv (cubeToSpace g ∘ StateSpace.Handlebody.loopStrand g i) s, X i) := by
  have hd : ∀ p, fderiv ℝ (cubeToSpace g) p (0, -1, 0) = (0, 0, layer) := fun p => by
    rw [(hasFDerivAt_cubeToSpace g p).fderiv]
    simp
  have hl : ∀ i s, deriv (cubeToSpace g ∘ StateSpace.Handlebody.loopStrand g i) s =
      fderiv ℝ (cubeToSpace g) (StateSpace.Handlebody.loopStrand g i s)
        (deriv (StateSpace.Handlebody.loopStrand g i) s) := fun i s =>
    fderiv_comp_deriv s ((contDiff_cubeToSpace g).differentiable (by simp) _)
      ((StateSpace.Handlebody.contDiff_loopStrand g i).differentiable (by simp) _)
  constructor
  · rintro ⟨_, ⟨⟨r, s, hs, a, ha, b, hb, c, rfl⟩, -⟩, rfl⟩
    induction r using Fin.addCases with
    | left i => exact i.elim0
    | right i =>
      refine ⟨i, s, hs, a, ha, b, hb, c, ?_⟩
      simp only [StateSpace.Handlebody.handleDiagram, StateSpace.Handlebody.handleStrand,
        StateSpace.Handlebody.handleColouring, StateSpace.Handlebody.handleColour,
        StateSpace.Handlebody.handleGraph, Fin.addCases_right, loopColours, outward,
        Bool.false_eq_true, if_false, mul_neg, mul_one, map_add, map_smul, hd, hl]
  · rintro ⟨i, s, hs, a, ha, b, hb, c, rfl⟩
    refine ⟨(StateSpace.Handlebody.loopStrand g i s,
      (-a) • deriv (StateSpace.Handlebody.loopStrand g i) s,
      b • ((0, -1, 0) : ℝ × ℝ × ℝ) + c • deriv (StateSpace.Handlebody.loopStrand g i) s, X i),
      ⟨⟨Fin.natAdd _ i, s, hs, a, ha, b, hb, c, ?_⟩, ?_⟩, ?_⟩
    · simp only [StateSpace.Handlebody.handleDiagram, StateSpace.Handlebody.handleStrand,
        StateSpace.Handlebody.handleColouring, StateSpace.Handlebody.handleColour,
        StateSpace.Handlebody.handleGraph, Fin.addCases_right, loopColours, outward,
        Bool.false_eq_true, if_false, mul_neg, mul_one]
    · refine (handleDiagram_support_subset_cubeNhd (X := X) (φ := φ)
        (Or.inl (mem_iUnion.2 ⟨Fin.natAdd _ i, s, hs, ?_⟩))).1
      simp only [StateSpace.Handlebody.handleDiagram, StateSpace.Handlebody.handleStrand,
        Fin.addCases_right]
    · simp only [map_add, map_smul, hd, hl]

/-- A coupon of the filling is below the holes. -/
theorem graphFigure_coupon_ordinate {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C}
    (hw : w ∈ (graphFigure g X φ).2) (q : unitSquare) : (w.1 q).2.1 < -(1 / 2) := by
  obtain ⟨_, ⟨c, rfl⟩, rfl⟩ := hw
  show 6 * (3 / 20 + (q : ℝ × ℝ).2 / 60) - 3 < -(1 / 2)
  linarith [q.2.2.2]

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- **Substitution in a column of space.** -/
theorem sum_smul_fillingVector_spaceColumn (Z : RTTheory k θ D) (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) {ι : Type w} [Fintype ι] {A A' : Boundary C}
    (hA : A.IsCentred) (hA' : A'.IsCentred) (d : ι → Diagram A A')
    (hd : ∀ a c, ∀ q ∈ unitSquare, ((d a).plaque c q).1 = 1 / 2 ∧
      ∃ s : ℝ, 0 < s ∧ fderiv ℝ ((d a).plaque c) q (0, 1) = (0, 0, s))
    (c : ι → k) (hsum : ∑ a, c a • (d a).presentedVal hθ.1.2 hA hA' = 0)
    {σ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U) (hcU : column ⊆ U)
    (hσ : ContDiffOn ℝ ∞ σ U) (hinj : InjOn σ U)
    (hdet : ∀ p ∈ U, spaceManifoldOrientation.PreservesAt spaceManifoldOrientation σ p)
    (hUs : MapsTo σ U (Handlebody.openSolid g)) {R : Figure C}
    (hR₁ : ∀ z ∈ R.1, z.1 ∈ Handlebody.openSolid g ∧ z.1 ∉ σ '' columnSlab)
    (hR₂ : ∀ w ∈ R.2, ∀ q, w.1 q ∈ Handlebody.openSolid g ∧ w.1 q ∉ σ '' column)
    (W : ι → DecoratedCobordism DecoratedSurface.empty (handleSurface (C := C) g))
    (hW : ∀ a, ∃ G : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
        (S' := handleSurface g) (StateSpace.Handlebody.bordism g),
      W a = ⟨StateSpace.Handlebody.bordism g, G, 0⟩ ∧
        G.figure = Figure.image (𝓡∂ (2 + 1)) (Handlebody.ofSpace g)
          (R ⊔ (RT.drawingColumn A A' (d a).figure).map σ)) :
    ∑ a, c a • fillingVector Z.map Z.unit (W a) = 0 := by
  have hUd : ∀ p ∈ U, DifferentiableAt ℝ σ p ∧ σ p ∈ Handlebody.openSolid g := fun p hp =>
    ⟨(hσ.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp), hUs hp⟩
  have hinS : ∀ p, p ∈ Handlebody.openSolid g →
      Handlebody.toSpace g (Handlebody.ofSpace g p) = p := fun p hp =>
    StateSpace.Handlebody.toSpace_ofSpace g (StateSpace.Handlebody.openSolid_subset_solid g hp)
  have hχ : IsSpaceChart (StateSpace.Handlebody.bordism g).orientation
      (Handlebody.ofSpace g ∘ σ) U :=
    { isOpen := hU
      contMDiffOn := (StateSpace.Handlebody.contMDiffOn_ofSpace g).comp hσ.contMDiffOn hUs
      injOn := fun p hp q hq e => hinj hp hq (by
        rw [← hinS _ (hUs hp), ← hinS _ (hUs hq)]; exact congrArg _ e)
      preservesAt := fun p hp => (StateSpace.Handlebody.preservesAt_ofSpace g (hUs hp)).comp
        (hdet p hp) (mdifferentiableAt_ofSpace (hUs hp)) (hUd p hp).1.mdifferentiableAt }
  have hcol : ∀ a, Figure.image (𝓡∂ (2 + 1)) (Handlebody.ofSpace g)
      ((RT.drawingColumn A A' (d a).figure).map σ) =
      Figure.image (𝓡∂ (2 + 1)) (Handlebody.ofSpace g ∘ σ)
        (RT.drawingColumn A A' (d a).figure) := fun a =>
    figureImage_map fun z hz => ⟨(hUd _ (hcU (columnSlab_subset_column hz.2))).1,
      mdifferentiableAt_ofSpace (hUd _ (hcU (columnSlab_subset_column hz.2))).2⟩
  refine Z.sum_smul_vector_drawings_eq_zero hA hA' hθ hD d hd c hsum
    (B := StateSpace.Handlebody.bordism g) (n := 0)
    (rest := Figure.image (𝓡∂ (2 + 1)) (Handlebody.ofSpace g) R) hχ hcU ?_ ?_ fun a => ?_
  · rintro _ ⟨z, hz, rfl⟩ ⟨p, hp, e⟩
    have e' := congrArg (Handlebody.toSpace g) e
    simp only [Function.comp_apply, hinS _ (hUs (hcU (columnSlab_subset_column hp))),
      hinS _ (hR₁ z hz).1] at e'
    exact (hR₁ z hz).2 ⟨p, hp, e'⟩
  · rintro w ⟨w₀, hw₀, -, ρ, hρ, -⟩ q ⟨p, hp, e⟩
    rw [hρ q] at e
    have e' := congrArg (Handlebody.toSpace g) e
    simp only [Function.comp_apply, hinS _ (hUs (hcU hp)), hinS _ (hR₂ w₀ hw₀ _).1] at e'
    exact (hR₂ w₀ hw₀ _).2 ⟨p, hp, e'⟩
  · obtain ⟨G, hG, hfig⟩ := hW a
    rw [hG]
    refine ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _, rfl, ?_⟩
    rw [Diffeomorph.coe_refl, BordismFigure.map_id_eq]
    exact hfig.trans ((Figure.image_sup _ _ _).trans (congrArg _ (hcol a)))

end DefectTQFT.HandlebodyModel

end
