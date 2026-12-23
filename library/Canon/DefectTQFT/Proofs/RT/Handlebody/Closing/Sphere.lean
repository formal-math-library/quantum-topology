/-
The filling and the cofilling of the closing glued to the sphere, and the number of the gluing.
-/
import Canon.DefectTQFT.Proofs.FRS.DrawingSubstitution
import Canon.DefectTQFT.Proofs.RT.Handlebody.Closing.Cofilling
import Canon.DefectTQFT.Proofs.RT.Handlebody.FigureImage
import Canon.DefectTQFT.Proofs.RT.Handlebody.Model
import Canon.DefectTQFT.Proofs.RT.Uniqueness.Theory
import Canon.DGGPR.Proofs.LawsHold.GluingCongr
import Canon.DGGPR.Proofs.Local.ColumnMaps
import Canon.Lemmas.Skein.RibbonSkein.Local

/-!
# The closed gluing

The filling by the handlebody and the cofilling by the linking loops glue to the sphere with the
tower in one cube. So the number of the gluing is the scalar of the tower times that of the sphere
without ribbons, which is not zero.

## Main definitions

* `DefectTQFT.HandlebodyModel.cofilling`: a drawing off the handlebody as a cofilling.

## Main results

* `DefectTQFT.HandlebodyModel.closedValue_plain_sphere_ne_zero`: the sphere without ribbons.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory Set RibbonGraphB TensorCat DGGPR DGGPR.Spanning
open DGGPR.StateSpace (Handlebody.solid Handlebody.openSolid)
open DGGPR.StateSpace.SphereGluing (near far turnInv far_eq_near turnInv_ne_zero turnInv_turnInv)
open DGGPR.StateSpace.Handlebody (handleDiagram handleSquare)
open LatticeConjectures.Skein LatticeConjectures.Skein.LabelledLanes

noncomputable section

universe v u

namespace DefectTQFT.HandlebodyModel

section Chart

variable (g : ℕ)

theorem closeMap_ne_zero {p : ℝ × ℝ × ℝ} (hp : closeMap g p ∉ Handlebody.solid g) :
    closeMap g p ≠ 0 := fun e =>
  hp (e ▸ StateSpace.Handlebody.openSolid_subset_solid g
    (StateSpace.SphereGluing.zero_mem_openSolid g))

theorem isClosed_solid : IsClosed (Handlebody.solid g) :=
  isClosed_le continuous_const
    ((Canon.HandlebodyProfile.contDiff_rounded (g + 1)).continuous.comp
      Skein.ofCoords3.continuous)

theorem contMDiffAt_turnInv {p : ℝ × ℝ × ℝ} (hp : p ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ turnInv p := by
  have h := (StateSpace.SphereGluing.sq_sum_pos hp).ne'
  refine contMDiffAt_iff_contDiffAt.2 ?_
  unfold turnInv
  fun_prop (disch := exact h)

theorem mdifferentiableAt_near (p : ℝ × ℝ × ℝ) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) near p :=
  (StateSpace.SphereGluing.isLocalDiffeomorph_near p).mdifferentiableAt (by simp)

theorem mdifferentiableAt_far (p : ℝ × ℝ × ℝ) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) far p :=
  (StateSpace.SphereGluing.isLocalDiffeomorph_far p).mdifferentiableAt (by simp)

theorem mdifferentiableAt_far_toSpace (w : (StateSpace.Complement.bordism g).carrier) :
    MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (far ∘ StateSpace.Complement.toSpace g) w :=
  (mdifferentiableAt_far _).comp w
    ((StateSpace.Complement.contMDiff_toSpace g).mdifferentiableAt (by simp))

theorem mdifferentiableAt_near_toSpace (w : (StateSpace.Handlebody.bordism g).carrier) :
    MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (near ∘ StateSpace.Handlebody.toSpace g) w :=
  (mdifferentiableAt_near _).comp w
    ((StateSpace.Handlebody.contMDiff_toSpace g).mdifferentiableAt (by simp))

/-- The inversion keeps the orientation of space away from the origin. -/
theorem preservesAt_turnInv {p : ℝ × ℝ × ℝ} (hp : p ≠ 0) :
    spaceManifoldOrientation.PreservesAt spaceManifoldOrientation turnInv p := by
  refine Manifold.Orientation.PreservesAt.of_comp_left
    (StateSpace.SphereGluing.preservesAt_near _) ?_ (mdifferentiableAt_near _)
    ((contMDiffAt_turnInv hp).mdifferentiableAt (by simp))
  refine (StateSpace.SphereGluing.preservesAt_far p).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hp] with q hq
  exact far_eq_near hq

/-- The cube of the closing in the sphere. -/
theorem isSpaceChart_closeMap :
    IsSpaceChart (BordismB.sphere 2).orientation (near ∘ closeMap g) univ where
  isOpen := isOpen_univ
  contMDiffOn := (StateSpace.SphereGluing.isLocalDiffeomorph_near.contMDiff.comp
    (contMDiff_iff_contDiff.2 (contDiff_closeMap g))).contMDiffOn
  injOn := (StateSpace.SphereGluing.injective_near.comp (injective_closeMap g)).injOn
  preservesAt p _ := (StateSpace.SphereGluing.preservesAt_near _).comp (preservesAt_closeMap g p)
    (mdifferentiableAt_near _)
    ((contDiff_closeMap g).differentiable (by simp) p).mdifferentiableAt

/-- The outside of the handlebody in the cube of the closing. -/
def outNhd : Set (ℝ × ℝ × ℝ) :=
  openCube ∩ closeMap g ⁻¹' (Handlebody.solid g)ᶜ

theorem isOpen_outNhd : IsOpen (outNhd g) :=
  TailExists.isOpen_openCube'.inter
    ((isClosed_solid g).isOpen_compl.preimage (contDiff_closeMap g).continuous)

/-- A point of the cube of the closing in the outside. -/
def outChart (p : ℝ × ℝ × ℝ) : (StateSpace.Complement.bordism g).carrier :=
  StateSpace.Complement.ofSpace g (turnInv (closeMap g p))

theorem contMDiffOn_outChart :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (outChart g) (outNhd g) :=
  (StateSpace.Complement.contMDiffOn_ofSpace g).comp
    (fun p hp => ((contMDiffAt_turnInv (closeMap_ne_zero g hp.2)).comp p
      (contMDiff_iff_contDiff.2 (contDiff_closeMap g)).contMDiffAt).contMDiffWithinAt)
    fun _ hp => StateSpace.Complement.turnInv_mem_openSolid g hp.2

theorem toSpace_outChart {p : ℝ × ℝ × ℝ} (hp : p ∈ outNhd g) :
    StateSpace.Complement.toSpace g (outChart g p) = turnInv (closeMap g p) :=
  StateSpace.Complement.toSpace_ofSpace g (StateSpace.Complement.openSolid_subset_solid g
    (StateSpace.Complement.turnInv_mem_openSolid g hp.2))

theorem injOn_outChart : InjOn (outChart g) (outNhd g) := fun p hp q hq h => by
  have e := congrArg (StateSpace.Complement.toSpace g) h
  rw [toSpace_outChart g hp, toSpace_outChart g hq] at e
  exact injective_closeMap g (by simpa [turnInv_turnInv] using congrArg turnInv e)

theorem preservesAt_outChart {p : ℝ × ℝ × ℝ} (hp : p ∈ outNhd g) :
    spaceManifoldOrientation.PreservesAt (StateSpace.Complement.bordism g).orientation
      (outChart g) p := by
  have h1 := contMDiffAt_turnInv (closeMap_ne_zero g hp.2)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (closeMap g) p :=
    ((contDiff_closeMap g).differentiable (by simp) p).mdifferentiableAt
  have h3 : spaceManifoldOrientation.PreservesAt spaceManifoldOrientation
      (turnInv ∘ closeMap g) p :=
    (preservesAt_turnInv (closeMap_ne_zero g hp.2)).comp (preservesAt_closeMap g p)
      (h1.mdifferentiableAt (by simp)) h2
  show spaceManifoldOrientation.PreservesAt _
    (StateSpace.Complement.ofSpace g ∘ (turnInv ∘ closeMap g)) p
  exact (StateSpace.Complement.preservesAt_ofSpace g
      (StateSpace.Complement.turnInv_mem_openSolid g hp.2)).comp (f := turnInv ∘ closeMap g) h3
    (((StateSpace.Complement.contMDiffOn_ofSpace g).contMDiffAt
      ((StateSpace.Complement.isOpen_openSolid g).mem_nhds
        (StateSpace.Complement.turnInv_mem_openSolid g hp.2))).mdifferentiableAt (by simp))
    ((h1.mdifferentiableAt (by simp)).comp p h2)

/-- Seen in the sphere, the chart of the outside is the cube of the closing. -/
theorem far_outChart {p : ℝ × ℝ × ℝ} (hp : p ∈ outNhd g) :
    far (StateSpace.Complement.toSpace g (outChart g p)) = near (closeMap g p) := by
  rw [toSpace_outChart g hp, far_eq_near (turnInv_ne_zero (closeMap_ne_zero g hp.2)),
    turnInv_turnInv]

/-- Seen in the sphere, the chart of the handlebody is the cube inside that of the closing. -/
theorem near_cubeChart {p : ℝ × ℝ × ℝ} (hp : p ∈ cubeNhd g) :
    near (StateSpace.Handlebody.toSpace g (cubeChart g p)) =
      near (closeMap g (closingPlace g p)) := by
  rw [toSpace_cubeChart g hp, closeMap_closingPlace]

end Chart

section Figures

variable {C : Type u} [Category.{v} C]

variable [MonoidalCategory C] [RightRigidCategory C]

/-- A drawing carried by a chart into a piece and by a map of the piece on to another manifold. -/
theorem map_image_eq {M N : BordismB.ClosedOrientedManifold 2} {W : BordismB M N}
    {M' N' : BordismB.ClosedOrientedManifold 2} {W' : BordismB M' N'}
    {χ : ℝ × ℝ × ℝ → W.carrier} {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    (hχ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ U) {j : W.carrier → W'.carrier}
    (hj : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j) {f : ℝ × ℝ × ℝ → W'.carrier}
    (he : ∀ p ∈ U, j (χ p) = f p) {A B : Boundary C} (D : Diagram A B) (hD : D.support ⊆ U) :
    BordismFigure.map j (Figure.image (𝓡∂ (2 + 1)) χ D.figure) =
      Figure.image (𝓡∂ (2 + 1)) f D.figure := by
  have h1 : ∀ z ∈ D.figure.1, z.1 ∈ U := fun z hz =>
    hD (D.support_eq_figure.symm ▸ Or.inl ⟨z, hz, rfl⟩)
  rw [map_figureImage _ _ _
    (fun z hz => (hχ.contMDiffAt (hU.mem_nhds (h1 z hz))).mdifferentiableAt (by simp))
    fun z _ => hj _]
  refine DGGPR.Spanning.figureImage_congr (fun z hz => ?_) fun w hw q =>
    he _ (hD (D.support_eq_figure.symm ▸ Or.inr (mem_biUnion hw ⟨q, rfl⟩)))
  filter_upwards [hU.mem_nhds (h1 z hz)] with p hp
  exact he p hp

/-- **A drawing off the handlebody as a cofilling.** -/
def cofilling (g : ℕ) {E : Boundary C} (hE : E.pts = ∅)
    (Γ : Diagram E (Boundary.empty : Boundary C))
    (hΓ : ∀ p ∈ Γ.support, closeMap g p ∉ Handlebody.solid g) :
    DecoratedCobordism (handleSurface (C := C) g) DecoratedSurface.empty where
  toBordismB := StateSpace.Complement.bordism g
  graph :=
    { bottom := E
      top := Boundary.empty
      diagram := Γ
      nhd := outNhd g
      chart := fun _ => outChart g
      isOpen_nhd := isOpen_outNhd g
      support_subset_nhd := fun p hp => ⟨hp.2, hΓ p hp.1⟩
      contMDiffOn_chart := fun _ => contMDiffOn_outChart g
      injOn_chart := fun _ => injOn_outChart g
      preservesAt_chart := fun _ _ hp => preservesAt_outChart g hp
      bottom_end := fun a ha => ((Set.eq_empty_iff_forall_notMem.1 hE) a ha).elim
      marks_bottom := fun _ hp => False.elim hp
      top_end := fun _ ha => False.elim ha
      marks_top := fun _ hp => False.elim hp }
  weight := 0

/-- The drawing of the cofilling seen in the sphere. -/
theorem map_figure_cofilling (g : ℕ) {E : Boundary C} (hE : E.pts = ∅)
    (Γ : Diagram E (Boundary.empty : Boundary C))
    (hΓ : ∀ p ∈ Γ.support, closeMap g p ∉ Handlebody.solid g) :
    BordismFigure.map (X := (cofilling g hE Γ hΓ).toBordismB.carrier)
        (far ∘ StateSpace.Complement.toSpace g) (cofilling g hE Γ hΓ).graph.figure =
      Figure.image (𝓡∂ (2 + 1)) (near ∘ closeMap g) Γ.figure := by
  have hsub : Γ.support ⊆ outNhd g := fun p hp =>
    ⟨support_subset_openCube_of_pts_eq_empty Γ hE rfl hp, hΓ p hp⟩
  have e := figure_eq_image (cofilling g hE Γ hΓ).graph hE rfl (φ := outChart g) fun _ => rfl
  exact (congrArg (BordismFigure.map _) e).trans (map_image_eq (W' := BordismB.sphere 2)
    (isOpen_outNhd g) (contMDiffOn_outChart g) (mdifferentiableAt_far_toSpace g)
    (fun _ hp => far_outChart g hp) Γ hsub)

/-- The drawing of the filling seen in the sphere. -/
theorem map_figure_handleFilling (g : ℕ) (X : Fin (g + 1) → C)
    (φ : 𝟙_ C ⟶ rowObj (footRow g X)) :
    BordismFigure.map (X := (handleFilling g X φ).toBordismB.carrier)
        (near ∘ StateSpace.Handlebody.toSpace g) (handleFilling g X φ).graph.figure =
      Figure.image (𝓡∂ (2 + 1)) (near ∘ closeMap g)
        ((handleDiagram g [] (loopColours g X) φ).figure.map (closingPlace g)) := by
  set D := handleDiagram g [] (loopColours g X) φ
  have hpts : (StateSpace.Handlebody.rowBoundary g ([] : List (C × Bool))).pts = ∅ :=
    eq_empty_of_forall_notMem fun a ha => (mem_range.1 ha).choose.elim0
  have hsub : D.support ⊆ cubeNhd g := fun p hp => handleDiagram_support_subset
    ⟨hp, support_subset_openCube_of_pts_eq_empty D rfl hpts hp⟩
  have e := figure_eq_image (handleFilling g X φ).graph rfl hpts (φ := cubeChart g) fun _ => rfl
  rw [Figure.image_map (fun p => (isSpaceChart_closeMap g).mdifferentiableAt (mem_univ p))
    (differentiable_closingPlace g)]
  exact (congrArg (BordismFigure.map _) e).trans (map_image_eq (W' := BordismB.sphere 2)
    (isOpen_cubeNhd g) (contMDiffOn_cubeChart g) (mdifferentiableAt_near_toSpace g)
    (fun _ hp => near_cubeChart g hp) D hsub)

/-- **The gluing with a graph in the outside, seen in the sphere.** -/
theorem exists_sphereEquiv_of_graph (g : ℕ) (X : Fin (g + 1) → C)
    (φ : 𝟙_ C ⟶ rowObj (footRow g X))
    (T : CobordismGraph (S := handleSurface (C := C) g) (S' := DecoratedSurface.empty)
      (StateSpace.Complement.bordism g)) (n : ℤ)
    {G : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty}
    (hG : (handleFilling g X φ).IsGluing ⟨StateSpace.Complement.bordism g, T, n⟩ G) :
    ∃ ψ : G.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ (BordismB.sphere 2).carrier,
      CGP.IsBordismEquiv G.toBordismB (BordismB.sphere 2) ψ ∧
        G.graph.figure.map ψ = BordismFigure.map (far ∘ StateSpace.Complement.toSpace g) T.figure ⊔
          Figure.image (𝓡∂ (2 + 1)) (near ∘ closeMap g)
            ((handleDiagram g [] (loopColours g X) φ).figure.map (closingPlace g)) := by
  obtain ⟨j₁, j₂, hg, hsupp, hfig₁, hfig₂, -⟩ := hG
  have hsph : BordismB.IsGluing (handleFilling g X φ).toBordismB
      (StateSpace.Complement.bordism g)
      (BordismB.sphere 2 : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface
        (DecoratedSurface.empty : DecoratedSurface C).surface)
      (near ∘ StateSpace.Handlebody.toSpace g) (far ∘ StateSpace.Complement.toSpace g) :=
    StateSpace.Complement.isGluing_sphere g
  obtain ⟨ψ, hψ, hψ₁, hψ₂⟩ := hg.exists_isBordismEquiv hsph
  obtain ⟨hs', hf₁', hf₂'⟩ :=
    DecoratedCobordism.joined_graph_map hg G.graph hsupp hfig₁ hfig₂ ψ hψ hψ₁ hψ₂
  have hsame : {z ∈ (G.graph.map ψ hψ).figure.1 | z.1 ∉ range
      ((near ∘ StateSpace.Handlebody.toSpace g) ∘ (handleFilling g X φ).toBordismB.outEnd)} =
      (G.graph.map ψ hψ).figure.1 := sep_eq_self_iff_mem_true.2 fun z hz hs => by
    obtain ⟨_, ⟨p, hp, -⟩, -⟩ :=
      DecoratedCobordism.fst_mem_of_mem_range_seam hsph (G.graph.map ψ hψ) hs' hz hs
    exact hp
  refine ⟨ψ, hψ, ?_⟩
  rw [← G.graph.figure_map ψ hψ, ← map_figure_handleFilling g X φ, sup_comm]
  exact Prod.ext (hsame.symm.trans hf₁') hf₂'

/-- **The gluing is the tower in the sphere.** -/
theorem exists_sphereEquiv (g : ℕ) {E : Boundary C} (hE : E.pts = ∅)
    (Γ : Diagram E (Boundary.empty : Boundary C))
    (hΓ : ∀ p ∈ Γ.support, closeMap g p ∉ Handlebody.solid g)
    (X : Fin (g + 1) → C) (φ : 𝟙_ C ⟶ rowObj (footRow g X))
    {G : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty}
    (hG : (handleFilling g X φ).IsGluing (cofilling g hE Γ hΓ) G) :
    ∃ ψ : G.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ (BordismB.sphere 2).carrier,
      CGP.IsBordismEquiv G.toBordismB (BordismB.sphere 2) ψ ∧
        G.graph.figure.map ψ = Figure.image (𝓡∂ (2 + 1)) (near ∘ closeMap g)
          (Γ.figure ⊔ (handleDiagram g [] (loopColours g X) φ).figure.map (closingPlace g)) := by
  obtain ⟨ψ, hψ, hfig⟩ := exists_sphereEquiv_of_graph g X φ (cofilling g hE Γ hΓ).graph 0 hG
  refine ⟨ψ, hψ, ?_⟩
  rw [Figure.image_sup, ← map_figure_cofilling g hE Γ hΓ]
  exact hfig

/-- The coupons of the tower stand upright in the plane of the centres. -/
theorem exists_flatPlaque_of_mem {g : ℕ} {X Y : ℕ → C}
    {f : 𝟙_ C ⟶ labelObj (footColour X Y) (linkRow (g + 1))}
    {φ₀ : 𝟙_ C ⟶ rowObj (footRow g fun j => X j)} {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C}
    (hw : w ∈ (linkingFigure X Y g f ⊔
      (handleDiagram g [] (loopColours g fun j => X j) φ₀).figure.map (closingPlace g)).2) :
    ∃ a t ww hh : ℝ, 0 < hh ∧
      w.1 = unitSquare.domRestrict (flatPlaque (1 / 2, a, t) ww hh) := by
  have halone : (linkArchesAlone X Y g).diagram.figure.2 = ∅ := by
    refine (congrArg Prod.snd (figure_capData X Y g (k := .back) (L := labels (linkRow (g + 1)))
      (l := []) _ _ _ _ _ _ _)).trans ?_
    simp [Prod.snd_iSup, curveFigure]
  rcases hw with hw | hw
  · rw [linkingFigure, linkCoupon, figure_windowCoupon (footColour X Y) _
      (pointList_of_pts rfl (fun _ => Iff.rfl)
        ((pairwise_linkRow (g := g) le_rfl).imp fun h => by linarith))] at hw
    simp only [restLanes, slideLanes, figure_stepLanes, Figure.map, halone, Prod.snd_sup,
      Prod.snd_iSup, segFigure, curveFigure, curveFigureOn_snd, iSup_eq_iUnion, iUnion_empty,
      image_empty, sup_eq_union, union_empty, empty_union, image_singleton,
      mem_singleton_iff] at hw
    subst hw
    refine ⟨1 / 2 * (1 / (2 * (3 * (g : ℝ) + 6))), 1 / 4 * (1 / 3),
      1 / 2 * (3 / (2 * (3 * g + 6))), 1 / 4 * (1 / 3), by norm_num, funext fun q => ?_⟩
    simp [layerMap, Block.tube, Block.lHalf, Block.app_rect, flatPlaque, Set.domRestrict]
    constructor <;> ring
  · rw [figure_handleDiagram_map] at hw
    simp only [Prod.snd_sup, Prod.snd_iSup, Figure.map, curveFigure, curveFigureOn_snd,
      iSup_eq_iUnion, iUnion_empty, image_empty, sup_eq_union, empty_union,
      mem_singleton_iff] at hw
    subst hw
    refine ⟨(1 + DGGPR.StateSpace.Handlebody.xinv g (-(6 / 5))) / 2, 3 / 20 + 3 / 40,
      (3 * (g : ℝ) + 567 / 100) / (3 * g + 6) / 2, 1 / 60, by norm_num, funext fun q => ?_⟩
    simp [closingPlace, handleSquare, flatPlaque, Set.domRestrict,
      DGGPR.StateSpace.Handlebody.xinv]
    constructor <;> ring

/-- Plaques that agree on the square with flat upright ones stand upright. -/
theorem upright_of_eq {κ : ℝ × ℝ → ℝ × ℝ × ℝ} (hκ : Differentiable ℝ κ) {a t w h : ℝ}
    (hh : 0 < h)
    (he : unitSquare.domRestrict κ = unitSquare.domRestrict (flatPlaque (1 / 2, a, t) w h))
    {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    (κ q).1 = 1 / 2 ∧ ∃ s : ℝ, 0 < s ∧ fderiv ℝ κ q (0, 1) = (0, 0, s) := by
  have e : EqOn κ (flatPlaque (1 / 2, a, t) w h) unitSquare := fun p hp => congrFun he ⟨p, hp⟩
  refine ⟨(congrArg Prod.fst (e hq)).trans rfl, h, hh, ?_⟩
  have hu : UniqueDiffWithinAt ℝ unitSquare q :=
    ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) q hq
  rw [← (hκ q).fderivWithin hu, fderivWithin_congr e (e hq),
    ((contDiff_flatPlaque _ _ _).differentiable (by simp) q).fderivWithin hu, fderiv_flatPlaque]
  simp

/-- A drawing without points and without a figure has the value one. -/
theorem presentedVal_of_empty [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C]
    {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) {A B : Boundary C} (hA : A.pts = ∅) (hB : B.pts = ∅)
    (hA' : A.IsCentred) (hB' : B.IsCentred) (D : Diagram A B) (hD : D.figure = (∅, ∅))
    (e : A.evalObj = B.evalObj) : D.presentedVal hθ hA' hB' = eqToHom e := by
  obtain rfl : A = B := by
    cases A; cases B; cases hA; cases hB; rfl
  rw [presentedVal_rest (g := 0) (l := []) (W := FreeMonoidalCategory.unit) hθ
    (fun _ => ((𝟙_ C), false)) (fun x hx => absurd hx List.not_mem_nil) List.nodup_nil hA'
    (by simp [hA]) (List.Perm.refl _) List.Pairwise.nil
    (hD.trans (Prod.ext ?_ ?_)), eqToHom_refl]
  all_goals
    rw [restLanes, figure_stepLanes]
    simp

end Figures

section Value

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}
  (hθ : IsModular k θ) (hD : D ^ 2 = premodularDim k θ) (Z : RTTheory k θ D)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
include hθ hD in
/-- **The sphere without ribbons counts `D⁻¹`**, times the factor of its weight. -/
theorem closedValue_plain_sphere (n : ℤ) :
    closedValue Z.map Z.unit (DecoratedCobordism.plain (S := (DecoratedSurface.empty :
      DecoratedSurface C)) (S' := DecoratedSurface.empty) rfl rfl (BordismB.sphere 2) n) =
      ReshetikhinTuraev.anomalyFactor k θ D n * D⁻¹ := by
  let P : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty := DecoratedCobordism.plain rfl rfl (BordismB.sphere 2) n
  have hP : ConnectedSpace P.toBordismB.carrier :=
    have : SimplyConnectedSpace P.toBordismB.carrier :=
      EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
    inferInstance
  obtain ⟨T, hT, hval⟩ := Z.exists_closedValue_eq P hP
  have hTe : T = CGP.halfSpaceSphereGraph (Diagram.void rfl rfl :
      Diagram (Boundary.empty : Boundary C) Boundary.empty) :=
    InManifold.ext_figure ((Eq.trans hT (CobordismGraph.figure_withoutRibbons rfl rfl _)).trans
      RT.figure_halfSpaceSphereGraph_void.symm)
  show closedValue Z.map Z.unit P = _
  rw [hval D⁻¹ (hTe ▸ RT.isGraphInvariant_sphere hθ hD)]
  rfl

include hθ hD in
/-- **The sphere without ribbons has a number other than zero.** -/
theorem closedValue_plain_sphere_ne_zero (n : ℤ) :
    closedValue Z.map Z.unit (DecoratedCobordism.plain (S := (DecoratedSurface.empty :
      DecoratedSurface C)) (S' := DecoratedSurface.empty) rfl rfl (BordismB.sphere 2) n) ≠ 0 := by
  rw [closedValue_plain_sphere hθ hD]
  obtain ⟨d⟩ := RT.nonempty_surgeryData k hθ
  exact mul_ne_zero
    (zpow_ne_zero _ (div_ne_zero (d.ne_zero hD) (right_ne_zero_of_mul (d.hd ▸ d.hd0))))
    (inv_ne_zero (d.ne_zero hD))

include hθ hD in
/-- **The numbers of the cofillings by linking loops**, up to one scalar for all colours. -/
theorem exists_cofillingValue (g : ℕ) :
    ∃ c : k, c ≠ 0 ∧ ∀ {X₀ Y : ℕ → C}
      (f₀ : 𝟙_ C ⟶ labelObj (footColour X₀ Y) (linkRow (g + 1))) {E : Boundary C}
      (hE : E.pts = ∅) (Γ : Diagram E (Boundary.empty : Boundary C))
      (hΓ' : ∀ p ∈ Γ.support, closeMap g p ∉ Handlebody.solid g),
      Γ.figure = linkingFigure X₀ Y g f₀ →
      ∀ (X : ℕ → C) (f : 𝟙_ C ⟶ labelObj (footColour X Y) (linkRow (g + 1)))
        (φ : 𝟙_ C ⟶ labelObj (footColour X Y) (holeRow (g + 1)))
        (φ₀ : 𝟙_ C ⟶ rowObj (footRow g fun j => X j)),
        linkingFigure X Y g f = linkingFigure X₀ Y g f₀ →
        (∀ e : (holeBoundary g (footColour X Y)).pointList.map Boundary.ptObj =
            RibbonDiagramB.endObjs (labelRow (footColour X Y) (holeRow (g + 1))),
          Arrow.mk (eqToHom Boundary.evalObj_empty ≫ φ ≫
            (rowComparison (holeBoundary g (footColour X Y)) _ e).inv) = Arrow.mk φ₀) →
        Z.unit.inv.hom ((Z.map (cofilling g hE Γ hΓ')).hom
          (fillingVector Z.map Z.unit (handleFilling g (fun j => X j) φ₀))) • 𝟙 (𝟙_ C) =
          c • ((λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ φ) ≫ linkLanesValue X Y (g + 1) ≫
            capHoleValue X Y (g + 1) ≫ capArchValue X Y (g + 1)) := by
  have := hθ.1.1
  have hu : Function.Bijective (algebraMap k (End (𝟙_ C))) := TensorCat.IsTensor.unit_end
  obtain ⟨β₀, hβ₀, -⟩ := (handleSurface (C := C) g).isLagrangian
  set m : ℤ := 0 + 0 - β₀.maslovIndexB
    ((StateSpace.Handlebody.bordism g).pushLagrangian
      (DecoratedSurface.empty : DecoratedSurface C).lagrangian)
    (handleSurface (C := C) g).lagrangian
    ((StateSpace.Complement.bordism g).pullLagrangian
      (DecoratedSurface.empty : DecoratedSurface C).lagrangian)
  refine ⟨_, closedValue_plain_sphere_ne_zero hθ hD Z m,
    fun {X₀ Y} f₀ {E} hE Γ hΓ' hΓ X f φ φ₀ hf hφ => ?_⟩
  set N := cofilling g hE Γ hΓ'
  obtain ⟨H, hHfig, hHval⟩ := exists_closingTower (g := g) X Y hθ.1.2 f φ
  set v := (λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ φ) ≫ linkLanesValue X Y (g + 1) ≫
    capHoleValue X Y (g + 1) ≫ capArchValue X Y (g + 1)
  set P := DecoratedCobordism.plain (S := (DecoratedSurface.empty : DecoratedSurface C))
    (S' := DecoratedSurface.empty) rfl rfl (BordismB.sphere 2) m
  obtain ⟨G, hG⟩ := DecoratedCobordism.exists_isGluing (handleFilling g (fun j => X j) φ₀) N
  obtain ⟨ψ, hψ, hfig⟩ := exists_sphereEquiv g hE Γ hΓ' _ φ₀ hG
  obtain ⟨j₁, j₂, -, -, -, -, β, hβ, hw⟩ := id hG
  obtain rfl : β = β₀ := ClosedOrientedManifold.IsCupPairing.eq (k := 1) hβ hβ₀
  have hH : H.figure = linkingFigure X₀ Y g f₀ ⊔ (handleDiagram g []
      (loopColours g fun j => X j) φ₀).figure.map (closingPlace g) := by
    rw [hHfig, ← hf]
    exact tower_figure_eq X Y g f φ φ₀ hφ
  have hA : (Boundary.empty.tensor Boundary.empty : Boundary C).pts = ∅ := by
    simp [Boundary.tensor, Boundary.empty]
  set V₁ : Diagram (Boundary.empty.tensor Boundary.empty : Boundary C) Boundary.empty :=
    Diagram.void hA rfl
  have hcol : ∀ d : Diagram (Boundary.empty.tensor Boundary.empty : Boundary C) Boundary.empty,
      RT.drawingColumn (Boundary.empty.tensor Boundary.empty) Boundary.empty d.figure =
        d.figure := fun d => by
    refine Prod.ext (Set.ext fun z => ⟨?_, fun hz => ⟨Or.inl (Or.inr hz), ?_⟩⟩) rfl
    · rintro ⟨(⟨w, hw, -⟩ | hz) | ⟨w, hw, -⟩, -⟩
      · obtain ⟨a, ha, -⟩ := hw
        exact absurd ha (by simp [hA])
      · exact hz
      · obtain ⟨a, ha, -⟩ := hw
        exact absurd ha (by simp [Boundary.empty])
    · have h : z.1 ∈ openCube := support_subset_openCube_of_pts_eq_empty d hA rfl
        (by rw [d.support_eq_figure]; exact Or.inl ⟨z, hz, rfl⟩)
      simp only [openCube, openSquare, mem_prod, mem_Ioo, mem_ofPred_eq] at h
      exact ⟨⟨⟨h.1.1.1.le, h.1.1.2.le⟩, h.1.2.1.le, h.1.2.2.le⟩,
        by linarith [h.2.1], by linarith [h.2.2]⟩
  have hd : ∀ a c, ∀ q ∈ unitSquare, ((![H, V₁] a).plaque c q).1 = 1 / 2 ∧
      ∃ s : ℝ, 0 < s ∧ fderiv ℝ ((![H, V₁] a).plaque c) q (0, 1) = (0, 0, s) := by
    refine Fin.forall_fin_two.2 ⟨fun c q hq => ?_, fun c => c.elim0⟩
    have hm : (unitSquare.domRestrict (H.plaque c), Arrow.mk (H.colouring.coupon c)) ∈
        H.figure.2 := ⟨c, rfl⟩
    rw [hH, ← hf] at hm
    obtain ⟨a, t, ww, hh, hpos, he⟩ := exists_flatPlaque_of_mem hm
    exact upright_of_eq ((H.plaque_contDiff c).differentiable (by simp)) hpos he hq
  set s := endScalar k v
  have hv : s • 𝟙 (𝟙_ C) = v := endScalar_smul_id_eq hu v
  have key := Z.sum_mul_closedValue_drawings_eq_zero
    (Boundary.isCentred_empty.tensor Boundary.isCentred_empty) Boundary.isCentred_empty hθ hD
    ![H, V₁] hd ![1, -s]
    (by
      have e1 : V₁.presentedVal hθ.1.2
          (Boundary.isCentred_empty.tensor Boundary.isCentred_empty) Boundary.isCentred_empty =
          eqToHom (Boundary.evalObj_empty_tensor _) :=
        presentedVal_of_empty hθ.1.2 hA rfl _ _ V₁ (Diagram.void_figure hA rfl) _
      simp [Fin.sum_univ_two, hHval, e1, ← hv])
    (V := ![G, P]) (B := BordismB.sphere 2) (rest := (∅, ∅)) (n := m)
    (isSpaceChart_closeMap g) (subset_univ _) (fun z hz => hz.elim) (fun w hw => hw.elim)
    (by
      refine Fin.forall_fin_two.2 ⟨⟨ψ, hψ, hw, ?_⟩,
        ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _, rfl, ?_⟩⟩
      · simp only [Matrix.cons_val_zero]
        rw [hcol, hH, ← hΓ]
        exact hfig.trans (bot_sup_eq _).symm
      · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [hcol]
        refine (congrArg _ (CobordismGraph.figure_withoutRibbons rfl rfl _)).trans ?_
        refine Eq.trans ?_ (bot_sup_eq _).symm
        refine Eq.trans ?_ (congrArg _ (Diagram.void_figure _ _)).symm
        simp [BordismFigure.map, Figure.image]
        exact image_empty _)
  have hG' : closedValue Z.map Z.unit G = s * closedValue Z.map Z.unit P := by
    have h := key
    simp [Fin.sum_univ_two] at h
    linear_combination h
  have e : Z.unit.inv.hom ((Z.map N).hom
      (fillingVector Z.map Z.unit (handleFilling g (fun j => X j) φ₀))) =
      closedValue Z.map Z.unit G := by
    rw [closedValue, Z.vector_of_isGluing hG]
  rw [e, hG', ← hv, smul_smul, mul_comm]

end Value

end DefectTQFT.HandlebodyModel

end
