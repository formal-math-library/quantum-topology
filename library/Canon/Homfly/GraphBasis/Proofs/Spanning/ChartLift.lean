/-
One chart of a graph read in the chart of another.
-/
import Canon.DGGPR.Proofs.Local.RowMove
import Canon.DGGPR.Proofs.Operations.Basic
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph

/-!
# One chart in another

Where the chart of a graph takes values in an open part of the image of the chart of another
graph, it is the composite of that chart with a smooth map of space that keeps the orientation.
Also the frames of a product of a map of the plane and a map of the line are computed.

## Main results

* `SkeinStructure.GraphBasis.exists_chartLift`: the map of space.
* `SkeinStructure.GraphBasis.fderiv_planeLine`: the derivative of a product map.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory DGGPR RibbonGraphB Set Filter Function
open CGP.GluingExists (area)

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}

/-- **The lift of a chart.** -/
theorem exists_chartLift (G T : CobordismGraph (S := S) (S' := S') W) (hG : G.nhd.Nonempty)
    (h : T.nhd.Nonempty) {V : Set (ℝ × ℝ × ℝ)} (hV : IsOpen V) (hVG : V ⊆ G.nhd) :
    IsOpen (T.nhd ∩ openCube ∩ T.chart h ⁻¹' (G.chart hG '' V)) ∧
    ∃ L : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
      ContDiffOn ℝ ∞ L (T.nhd ∩ openCube ∩ T.chart h ⁻¹' (G.chart hG '' V)) ∧
      ∀ p ∈ T.nhd ∩ openCube ∩ T.chart h ⁻¹' (G.chart hG '' V),
        L p ∈ V ∧ G.chart hG (L p) = T.chart h p ∧
          0 < det3 (fderiv ℝ L p (1, 0, 0)) (fderiv ℝ L p (0, 1, 0))
            (fderiv ℝ L p (0, 0, 1)) := by
  set χ := G.chart hG
  set φ := T.chart h
  set O := T.nhd ∩ openCube ∩ φ ⁻¹' (χ '' V)
  have hloc : ∀ v ∈ V, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ v := fun v hv =>
    (G.preservesAt_chart hG v (hVG hv)).isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint
      (eventually_of_mem (G.isOpen_nhd.mem_nhds (hVG hv)) fun y hy =>
        (G.contMDiffOn_chart hG).contMDiffAt (G.isOpen_nhd.mem_nhds hy))
  have hO : IsOpen O := ((T.contMDiffOn_chart h).continuousOn.mono
    inter_subset_left).isOpen_inter_preimage (T.isOpen_nhd.inter isOpen_openCube)
    (Manifold.isOpen_image_of_isLocalDiffeomorphAt hV hloc)
  have hinj : InjOn χ V := (G.injOn_chart hG).mono hVG
  set I := invFunOn χ V
  refine ⟨hO, I ∘ φ, ?_, ?_⟩
  · intro p hp
    obtain ⟨v, hv, e⟩ := hp.2
    have hI : IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ I (φ p) :=
      e ▸ Manifold.isLocalDiffeomorphAt_invFunOn hV hinj hv (hloc v hv)
    exact (hI.contMDiffAt.comp p ((T.contMDiffOn_chart h).contMDiffAt
      (T.isOpen_nhd.mem_nhds hp.1.1))).contDiffAt.contDiffWithinAt
  · intro p hp
    obtain ⟨v, hv, e⟩ := hp.2
    have hIv : I (χ v) = v := hinj.leftInvOn_invFunOn hv
    have hLp : (I ∘ φ) p = v := by rw [comp_apply, ← e, hIv]
    have hI : IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ I (χ v) :=
      Manifold.isLocalDiffeomorphAt_invFunOn hV hinj hv (hloc v hv)
    refine ⟨hLp.symm ▸ hv, by rw [hLp, e], DGGPR.Spanning.det3_pos_of_preservesAt ?_⟩
    refine Manifold.Orientation.PreservesAt.comp (g := I) ?_ (T.preservesAt_chart h p hp.1.1)
      (e ▸ hI.mdifferentiableAt (by simp)) (T.mdifferentiableAt_chart h hp.1.1)
    rw [← e]
    exact Manifold.Orientation.PreservesAt.of_comp_right (j := χ) (ψ := I) (w := v)
      (G.preservesAt_chart hG v (hVG hv))
      ((Manifold.Orientation.preservesAt_id _ v).congr_of_eventuallyEq
        (eventually_of_mem (hV.mem_nhds hv) fun y hy => (hinj.leftInvOn_invFunOn hy).symm))
      (hI.mdifferentiableAt (by simp)) (G.mdifferentiableAt_chart hG (hVG hv))

/-- The derivative of the product of a map of the plane and a map of the line. -/
theorem fderiv_planeLine {f : ℝ × ℝ → ℝ × ℝ} {k : ℝ → ℝ} {x : ℝ × ℝ × ℝ}
    (hf : DifferentiableAt ℝ f (x.1, x.2.1)) (hk : DifferentiableAt ℝ k x.2.2)
    {F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hF : F =ᶠ[𝓝 x] fun y => ((f (y.1, y.2.1)).1, (f (y.1, y.2.1)).2, k y.2.2)) :
    (∀ w : ℝ × ℝ, fderiv ℝ F x (w.1, w.2, 0) =
      ((fderiv ℝ f (x.1, x.2.1) w).1, (fderiv ℝ f (x.1, x.2.1) w).2, 0)) ∧
      fderiv ℝ F x (0, 0, 1) = (0, 0, deriv k x.2.2) ∧
      det3 (fderiv ℝ F x (1, 0, 0)) (fderiv ℝ F x (0, 1, 0)) (fderiv ℝ F x (0, 0, 1)) =
        area (fderiv ℝ f (x.1, x.2.1) (1, 0)) (fderiv ℝ f (x.1, x.2.1) (0, 1)) *
          deriv k x.2.2 := by
  have hp : HasFDerivAt (fun y : ℝ × ℝ × ℝ => f (y.1, y.2.1)) _ x :=
    hf.hasFDerivAt.comp x (hasFDerivAt_fst.prodMk (hasFDerivAt_fst.comp x hasFDerivAt_snd))
  have hq : HasFDerivAt (fun y : ℝ × ℝ × ℝ => k y.2.2) _ x :=
    hk.hasDerivAt.hasFDerivAt.comp x (hasFDerivAt_snd.comp x hasFDerivAt_snd)
  have hd := (hp.fst.prodMk (hp.snd.prodMk hq)).congr_of_eventuallyEq hF
  have h1 : ∀ w : ℝ × ℝ, fderiv ℝ F x (w.1, w.2, 0) =
      ((fderiv ℝ f (x.1, x.2.1) w).1, (fderiv ℝ f (x.1, x.2.1) w).2, 0) := fun w => by
    simp [hd.fderiv]
  have h2 : fderiv ℝ F x (0, 0, 1) = (0, 0, deriv k x.2.2) := by
    have h0 : fderiv ℝ f (x.1, x.2.1) (0, 0) = 0 := map_zero (fderiv ℝ f (x.1, x.2.1))
    simp [hd.fderiv, h0]
  refine ⟨h1, h2, ?_⟩
  rw [h1 (1, 0), h1 (0, 1), h2]
  simp only [det3, area]
  ring

end SkeinStructure.GraphBasis

end
