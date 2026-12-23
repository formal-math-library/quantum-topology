/-
The vector of a ball with a drawing determines the value of the drawing.
-/
import Canon.Lemmas.FurtherTheory.FRSCorrelator.SphereDrawing
import Canon.Lemmas.FurtherNotions.WallStates.Proofs.SphereStates
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Theory.BallPairing
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Theory.SlabStraighten

/-!
# The vectors of balls with drawings

In a Reshetikhin–Turaev theory a ball with a drawing, closed by a ball with another drawing, is a
3-sphere, whose number is `D⁻¹` times the value of the composite.  The category is semisimple, so
two drawings with the same vector have the same value.

## Main results

* `DefectTQFT.RTDefect.closedValue_slab`: the number of a diagram drawn in a slab of a 3-sphere.
* `DefectTQFT.RTDefect.map_drawnCap_fillingVector`: **the pairing of balls.**
* `DefectTQFT.RTDefect.eval_eq_of_fillingVector_eq`: **the vector determines the value.**
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB DGGPR DGGPR.Spanning Set Filter
open BordismPresentation.ModularFunctor ReshetikhinTuraev
open FurtherTheory.FRSCorrelator (isGraphInvariant_of_emptyTube)

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

section Value

variable [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : k} (Z : RTTheory k θ r)

/-- **A closed diagram drawn in a slab of a 3-sphere** has, in every theory, the number `D⁻¹` times
the value of the diagram, times the factor of the weight. -/
theorem closedValue_slab
    (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty)
    (e : X.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (he : X.toBordismB.orientation.Preserves (Manifold.sphereOrientation 3) e)
    {χ : ℝ × ℝ × ℝ → X.toBordismB.carrier}
    (hχ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ coneSlab) (hinj : InjOn χ coneSlab)
    (hpos : ∀ p ∈ coneSlab, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ)
      spaceOrientation).PreservesAt X.toBordismB.orientation χ p)
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (hΛ : X.graph.figure = Figure.image (𝓡∂ (2 + 1)) χ Λ.figure)
    {G : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hG : Λ.IsPresentedBy G) {a : k} (ha : RibbonDiagramB.eval θ G = a • 𝟙 (𝟙_ C)) :
    closedValue Z.map Z.unit X = anomalyFactor k θ r X.weight * (r⁻¹ * a) := by
  have hsupp : Λ.support ⊆ coneSlab := fun p hp =>
    (support_subset_openCube_of_pts_eq_empty Λ rfl rfl hp).2
  obtain ⟨g, hgo, hg⟩ := exists_diffeomorph_eq_stereo (χ := e ∘ χ)
    (e.contMDiff.comp_contMDiffOn hχ) (e.injective.comp_injOn hinj)
    (fun p hp => (he _).comp (hpos p hp) ((e.contMDiff _).mdifferentiableAt (by simp))
      ((hχ.contMDiffAt (isOpen_coneSlab.mem_nhds hp)).mdifferentiableAt (by simp)))
    Λ.isCompact_support hsupp
  set F := e.trans g
  have hF : X.toBordismB.orientation.Preserves (Manifold.sphereOrientation 3) F :=
    Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun x =>
      (hgo (e x)).comp (he x) (g.contMDiff.mdifferentiable (by simp) _)
        (e.contMDiff.mdifferentiable (by simp) _)
  have hFs : (Manifold.sphereOrientation 3).Preserves X.toBordismB.orientation F.symm :=
    Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun y =>
      (hF (F.symm y)).of_comp_left
        (((Manifold.sphereOrientation 3).preservesAt_id y).congr_of_eventuallyEq
          (Eventually.of_forall fun x => (F.apply_symm_apply x).symm))
        (F.contMDiff.mdifferentiable (by simp) _)
        (F.symm.contMDiff.mdifferentiable (by simp) _)
  have hc : ConnectedSpace X.toBordismB.carrier := by
    have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      isConnected_iff_connectedSpace.1 (isConnected_sphere (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
    exact e.symm.surjective.connectedSpace e.symm.continuous
  obtain ⟨T₀, hT₀, ⟨_, hz, hD, -⟩, hall⟩ := Z.isGraphTQFT.2.2 X hc
  obtain rfl : T₀ = (sphereGraph Λ).mapDiffeomorph F.symm hFs := by
    have key : ∀ p ∈ Λ.support, F.symm ∘ CGP.sphereChart =ᶠ[𝓝 p] χ := fun p hp => by
      filter_upwards [hg p hp] with q hq
      exact (congrArg F.symm hq.symm).trans (F.symm_apply_apply (χ q))
    refine InManifold.ext_figure ((hT₀.trans hΛ).trans ?_)
    refine (FurtherTheory.FRSCorrelator.image_congr_of_eventuallyEq (fun z hz => ?_)
      fun w hw q => ?_).trans (InManifold.mapDiffeomorph_figure_eq_image (f := CGP.sphereChart)
        (F := Λ.figure) rfl F.symm hFs).symm
    · exact (key _ (Λ.fst_mem_support_of_mem_figure hz)).symm
    · exact (key _ (Λ.apply_mem_support_of_mem_figure hw q)).symm.eq_of_nhds
  have h := hall _ (isGraphInvariant_of_emptyTube hz hD
    ((CGP.isSurgeryPresentation_sphereGraph Λ fun i => i.elim0).comp_diffeomorph F.symm hFs)
      hG ha X.weight)
  exact (congrArg (fun f => f.hom (1 : k)) h).trans (mul_one _)

variable (M : CGP.UnitBall.Model) {R : FreeMonoidalCategory (C × Bool)}
  {Da : Diagram (Boundary.empty : Boundary C) (RibbonDiagramB.boundary R)}
  {Db : Diagram (RibbonDiagramB.boundary R) (Boundary.empty : Boundary C)}

/-- **The pairing of balls.**  A ball with a drawing of `a`, closed by the ball read backwards with
a drawing of `b`, has the number `D⁻¹` times the value of `a` followed by `b`. -/
theorem map_drawnCap_fillingVector {a : RibbonDiagramB C FreeMonoidalCategory.unit R}
    {b : RibbonDiagramB C R FreeMonoidalCategory.unit} (ha : Da.figure = a.figure)
    (hb : Db.figure = b.figure) {c : k}
    (hc : RibbonDiagramB.eval θ a ≫ RibbonDiagramB.eval θ b = c • 𝟙 (𝟙_ C)) :
    Z.unit.inv.hom ((Z.map (drawnCap M Db)).hom (fillingVector Z.map Z.unit (drawnBall M Da))) =
      r⁻¹ * c := by
  obtain ⟨X, j₁, j₂, hg⟩ := BordismB.exists_isGluing M.W M.W.reverse
  obtain ⟨G, h1, h2⟩ := Da.exists_isStack Db
  have hG : G.figure = Da.figure.map (squeeze false) ⊔ Db.figure.map (squeeze true) :=
    Prod.ext h1 h2
  obtain ⟨T', hfig, hgl⟩ := exists_isGluing_seamGraph M hg Da Db G hG
  obtain ⟨e, he⟩ := exists_diffeomorph_twoBalls M hg
  have key := closedValue_slab Z ⟨X, T', 0⟩ e he (contMDiffOn_seamChart M hg)
    (injOn_seamChart M hg) (fun p hp => (seamChart_spec M hg hp).2) hfig (G := a.comp b)
    ⟨G, by rw [hG, ha, hb]; rfl, .refl _⟩ hc
  have h0 : anomalyFactor k θ r 0 * (r⁻¹ * c) = r⁻¹ * c := by simp [anomalyFactor]
  exact (congrArg (fun f => Z.unit.inv.hom (f.hom (Z.unit.hom.hom (1 : k))))
    (Z.isGraphTQFT.1.map_comp _ _ _ hgl)).symm.trans (key.trans h0)

end Value

variable [IsAlgClosed k] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : k} (Z : RTTheory k θ r)
  (M : CGP.UnitBall.Model) {R : FreeMonoidalCategory (C × Bool)}

/-- **The vector of a ball with a drawing determines the value of the drawing.** -/
theorem eval_eq_of_fillingVector_eq {a b : RibbonDiagramB C FreeMonoidalCategory.unit R}
    {Da Db : Diagram (Boundary.empty : Boundary C) (RibbonDiagramB.boundary R)}
    (ha : Da.figure = a.figure) (hb : Db.figure = b.figure)
    (h : fillingVector Z.map Z.unit (drawnBall M Da) =
      fillingVector Z.map Z.unit (drawnBall M Db)) :
    RibbonDiagramB.eval θ a = RibbonDiagramB.eval θ b := by
  have hF : TensorCat.IsFusion k C := Z.isModular.1.1
  refine sub_eq_zero.1 (by_contra fun hne => ?_)
  obtain ⟨f, hf⟩ := FurtherNotions.WallStates.exists_comp_eq_id hF hne
  obtain ⟨Dc, hc⟩ := RibbonDiagramB.isDrawn (RibbonDiagramB.coupon R .unit f)
  have hs : ∀ g : 𝟙_ C ⟶ 𝟙_ C, ∃ c : k, g = c • 𝟙 (𝟙_ C) := fun g => by
    obtain ⟨c, hc⟩ := hF.unit_end.2 g
    exact ⟨c, ((TensorCat.algebraMap_end_apply _ c).symm.trans hc).symm⟩
  obtain ⟨c₁, h₁⟩ := hs (RibbonDiagramB.eval θ a ≫ f)
  obtain ⟨c₂, h₂⟩ := hs (RibbonDiagramB.eval θ b ≫ f)
  have hr : r⁻¹ ≠ 0 := inv_ne_zero fun h0 => Z.isModular.premodularDim_ne_zero (k := k)
    (Z.sq_eq_premodularDim.symm.trans (by rw [h0, zero_pow two_ne_zero]))
  have hc₁₂ : c₁ = c₂ := mul_left_cancel₀ hr
    ((map_drawnCap_fillingVector Z M ha hc h₁).symm.trans
      ((congrArg (fun v => Z.unit.inv.hom ((Z.map (drawnCap M Dc)).hom v)) h).trans
        (map_drawnCap_fillingVector Z M hb hc h₂)))
  have h1 : Simple (𝟙_ C) := TensorCat.IsFusion.simple_unit k C
  refine id_nonzero (𝟙_ C) (hf.symm.trans ?_)
  exact (Preadditive.sub_comp _ _ _).trans (by rw [h₁, h₂, hc₁₂, sub_self])

end DefectTQFT.RTDefect

end
