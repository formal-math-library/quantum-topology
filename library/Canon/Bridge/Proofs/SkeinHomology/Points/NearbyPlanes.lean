/-
Isotopies between nearby embedded planes, on bounded discs.
-/
import Canon.Bridge.Proofs.SkeinHomology.Points.PlaneFrames
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.PlaneShrink

/-!
# Nearby embedded planes

Near a tame family of planes, the transition maps from the planes of the nearby families to those
of the family are, on a bounded disc, as close to the identity as one wishes in the first
derivative. Hence their interpolations give isotopies between the nearby planes on that disc.

## Main definitions

* `RibbonGraphB.planeTransition`: the transition map of two planes.
* `RibbonGraphB.nearbyPlane`: interpolated planes.

## Main statements

* `RibbonGraphB.exists_nhds_isNearPlanes`: nearby planes are near on each disc.
* `RibbonGraphB.IsNearPlanes.isEmbeddingIsotopy_nearbyPlane`: the isotopy.
-/

open CategoryTheory Set Filter Topology Function Bundle TopologicalSpace
open FactorizationHomology FactorizationHomology.Bridge
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB

universe u v

variable {S : Surface.{u} false} {r : ℕ}

/-- The transition map from the plane of `f` to that of `χ`. -/
def planeTransition (χ f : Surface.plane.{u} false ⟶ S) (q : ℝ × ℝ) : ℝ × ℝ :=
  planeCoord.symm (planeRead χ f (planeCoord q))

theorem hasFDerivAt_planeCoord_symm (z : ℂ) :
    HasFDerivAt planeCoord.symm (planeCoordVec.symm : ℂ →L[ℝ] ℝ × ℝ) z := by
  have h : (planeCoord.symm : ℂ → ℝ × ℝ) = fun z => planeCoordVec.symm (z - planeCoord 0) := by
    funext z
    refine (planeCoord.symm_apply_eq).2 ?_
    rw [planeCoord_eq_add, ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
  rw [h]
  exact (planeCoordVec.symm : ℂ →L[ℝ] ℝ × ℝ).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const _)

theorem fderiv_planeTransition {χ f : Surface.plane.{u} false ⟶ S} {q : ℝ × ℝ}
    (hq : embeddedPlane f (planeCoord q) ∈ range (embeddedPlane χ)) :
    fderiv ℝ (planeTransition χ f) q = (planeCoordVec.symm : ℂ →L[ℝ] ℝ × ℝ).comp
      ((fderiv ℝ (planeRead χ f) (planeCoord q)).comp (planeCoordVec : ℝ × ℝ →L[ℝ] ℂ)) :=
  ((hasFDerivAt_planeCoord_symm _).comp q ((mdifferentiableAt_iff_differentiableAt.1
    (mdifferentiableAt_planeRead hq)).hasFDerivAt.comp q (hasFDerivAt_planeCoord q))).fderiv

/-- A point with a vector is read through the transition map and its differential. -/
theorem readFrame_eq {χ f : Surface.plane.{u} false ⟶ S} {q v : ℝ × ℝ}
    (hq : embeddedPlane f (planeCoord q) ∈ range (embeddedPlane χ)) :
    readFrame χ f (q, v) = (planeTransition χ f q, fderiv ℝ (planeTransition χ f) q v) := by
  rw [fderiv_planeTransition hq]
  rfl

theorem planeTransition_self (χ : Surface.plane.{u} false ⟶ S) : planeTransition χ χ = id :=
  funext fun q => congrArg Prod.fst (readFrame_self χ (q, (0 : ℝ × ℝ)))

theorem contDiffOn_planeTransition (χ f : Surface.plane.{u} false ⟶ S) :
    ContDiffOn ℝ ∞ (planeTransition χ f)
      {q | embeddedPlane f (planeCoord q) ∈ range (embeddedPlane χ)} :=
  contDiff_planeCoord_symm.comp_contDiffOn ((contMDiffOn_iff_contDiffOn.1
    ((contMDiffOn_embeddedPlaneChart χ).comp (contMDiff_embeddedPlane f).contMDiffOn subset_rfl)
    ).comp contDiff_planeCoord.contDiffOn fun _ h => h)

/-- The planes of `g` are near those of `a` on the disc of radius `R` about the centre. -/
def IsNearPlanes (a g : TamePlanes S r) (R δ : ℝ) : Prop :=
  ∀ i, ∀ q ∈ Metric.closedBall ((1 / 2, 1 / 2) : ℝ × ℝ) R,
    embeddedPlane (g.planes.1 i) (planeCoord q) ∈ range (embeddedPlane (a.planes.1 i)) ∧
      ‖fderiv ℝ (planeTransition (a.planes.1 i) (g.planes.1 i)) q -
        ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ < δ

/-- **Nearby families are near on each disc.** -/
theorem exists_nhds_isNearPlanes (a : TamePlanes S r) (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ W ∈ 𝓝 a, ∀ g ∈ W, IsNearPlanes a g R δ := by
  refine ⟨{g | IsNearPlanes a g R δ}, eventually_all.2 fun i => ?_, fun g hg => hg⟩
  refine (isCompact_closedBall _ R).eventually_forall_of_forall_eventually fun q _ => ?_
  set O : Set (TamePlanes S r × ℂ) :=
    {z | embeddedPlane (z.1.planes.1 i) z.2 ∈ range (embeddedPlane (a.planes.1 i))}
  have hO : IsOpen O := (isOpenEmbedding_embeddedPlane (a.planes.1 i)).isOpen_range.preimage
    (TamePlanes.continuous_embeddedPlane (TamePlanes.continuous_planes (M := S) (r := r)) i)
  have hc : Continuous fun z : TamePlanes S r × (ℝ × ℝ) => (z.1, planeCoord z.2) := by fun_prop
  have hmem : (a, q) ∈ (fun z : TamePlanes S r × (ℝ × ℝ) => (z.1, planeCoord z.2)) ⁻¹' O :=
    mem_range_self _
  have hD : ContinuousOn (fun z : TamePlanes S r × (ℝ × ℝ) =>
      ‖fderiv ℝ (planeTransition (a.planes.1 i) (z.1.planes.1 i)) z.2 -
        ContinuousLinearMap.id ℝ (ℝ × ℝ)‖)
      ((fun z : TamePlanes S r × (ℝ × ℝ) => (z.1, planeCoord z.2)) ⁻¹' O) := by
    refine (ContinuousOn.congr ?_ fun z hz => fderiv_planeTransition (hz :)).sub
      continuousOn_const |>.norm
    exact continuousOn_const.clm_comp
      (((TamePlanes.continuousOn_fderiv_planeRead continuous_id (a.planes.1 i) i).comp
        hc.continuousOn fun _ hz => hz).clm_comp continuousOn_const)
  have h0 : ‖fderiv ℝ (planeTransition (a.planes.1 i) (a.planes.1 i)) q -
      ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ < δ := by
    rw [planeTransition_self, fderiv_id, sub_self, norm_zero]
    exact hδ
  exact Filter.Eventually.and (Filter.eventually_of_mem ((hO.preimage hc).mem_nhds hmem)
    fun z hz => hz) ((hD.continuousAt ((hO.preimage hc).mem_nhds hmem)).eventually
      (gt_mem_nhds h0))

variable {M : Type v} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]

/-- The interpolated plane, read in the plane of `χ` and shrunk into a disc, at the time of the
traced tangles. -/
def nearbyPlane (χ f f' : Surface.plane.{max u v} false ⟶ orientedSurface.{u} M) (c t : ℝ)
    (p : ℝ × ℝ) : M :=
  planeMap χ ((1 - SkeinCat.traced.time t) • planeTransition χ f (centreShrink c p) +
    SkeinCat.traced.time t • planeTransition χ f' (centreShrink c p))

theorem planeMap_planeTransition {χ f : Surface.plane.{max u v} false ⟶ orientedSurface.{u} M}
    {q : ℝ × ℝ} (hq : embeddedPlane f (planeCoord q) ∈ range (embeddedPlane χ)) :
    planeMap χ (planeTransition χ f q) = planeMap f q :=
  congrArg surfacePoint ((congrArg (embeddedPlane χ) (planeCoord.apply_symm_apply _)).trans
    (embeddedPlane_planeRead hq))

variable {a g h : TamePlanes (orientedSurface.{u} M) r} {R δ c : ℝ}

/-- **The isotopy between nearby planes.** -/
theorem IsNearPlanes.isEmbeddingIsotopy_nearbyPlane
    (hδ : ∀ {K : Set (ℝ × ℝ)}, Convex ℝ K → ∀ {f f' : ℝ × ℝ → ℝ × ℝ},
      (∀ q ∈ K, DifferentiableAt ℝ f q) → (∀ q ∈ K, DifferentiableAt ℝ f' q) →
      (∀ q ∈ K, ‖fderiv ℝ f q - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ < δ) →
      (∀ q ∈ K, ‖fderiv ℝ f' q - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ < δ) →
      ∀ t ∈ Icc (0 : ℝ) 1, InjOn (fun q => (1 - t) • f q + t • f' q) K ∧
        ∀ q ∈ K, 0 < ((1 - t) • fderiv ℝ f q + t • fderiv ℝ f' q).det)
    (hg : IsNearPlanes a g R δ) (hh : IsNearPlanes a h R δ) (hR : 0 < R) (hc : R⁻¹ ≤ c)
    (i : Fin r) :
    IsEmbeddingIsotopy (nearbyPlane (a.planes.1 i) (g.planes.1 i) (h.planes.1 i) c)
      (⊤ : Opens (ℝ × ℝ)) (planeEmbedding (a.planes.1 i)).range := by
  set χ := a.planes.1 i
  set f := g.planes.1 i
  set f' := h.planes.1 i
  set K := Metric.ball ((1 / 2, 1 / 2) : ℝ × ℝ) R
  have hK : ∀ p, centreShrink c p ∈ K := fun p =>
    Metric.mem_ball.2 (dist_centreShrink_lt hR hc p)
  have hKo : IsOpen K := Metric.isOpen_ball
  have hτ : ∀ {k : TamePlanes (orientedSurface.{u} M) r}, IsNearPlanes a k R δ →
      ContDiffOn ℝ ∞ (planeTransition χ (k.planes.1 i)) K := fun hk =>
    (contDiffOn_planeTransition _ _).mono fun q hq =>
      (hk i q (Metric.ball_subset_closedBall hq)).1
  have hd : ∀ {k : TamePlanes (orientedSurface.{u} M) r}, IsNearPlanes a k R δ →
      ∀ q ∈ K, DifferentiableAt ℝ (planeTransition χ (k.planes.1 i)) q := fun hk q hq =>
    ((hτ hk).contDiffAt (hKo.mem_nhds hq)).differentiableAt (by simp)
  have hkey := hδ (convex_ball _ _) (hd hg) (hd hh)
    (fun q hq => (hg i q (Metric.ball_subset_closedBall hq)).2)
    (fun q hq => (hh i q (Metric.ball_subset_closedBall hq)).2)
  have hs : ContDiff ℝ ∞ (centreShrink c) :=
    contDiff_uncurry_centreShrink.comp (contDiff_const.prodMk contDiff_id)
  have hu : ContDiff ℝ ∞ fun z : ℝ × (ℝ × ℝ) =>
      (1 - SkeinCat.traced.time z.1) • planeTransition χ f (centreShrink c z.2) +
        SkeinCat.traced.time z.1 • planeTransition χ f' (centreShrink c z.2) :=
    ((contDiff_const.sub (SkeinCat.traced.contDiff_time.comp contDiff_fst)).smul
        (((hτ hg).comp_contDiff hs hK).comp contDiff_snd)).add
      ((SkeinCat.traced.contDiff_time.comp contDiff_fst).smul
        (((hτ hh).comp_contDiff hs hK).comp contDiff_snd))
  refine ⟨(contMDiff_planeMap χ).comp (hu.contMDiff.comp
      ((contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, ℝ × ℝ))).prodMk_space contMDiff_snd)),
    fun t _ p _ => (planeEmbedding χ).mem_range _,
    fun t _ p _ q _ e => injective_centreShrink c
      ((hkey _ (SkeinCat.traced.time_mem_Icc t)).1 (hK p) (hK q) (injective_planeMap χ e)),
    fun t' _ p _ => ?_⟩
  set t := SkeinCat.traced.time t'
  have hder : HasFDerivAt (fun p => (1 - t) • planeTransition χ f (centreShrink c p) +
      t • planeTransition χ f' (centreShrink c p))
      (((1 - t) • fderiv ℝ (planeTransition χ f) (centreShrink c p) +
        t • fderiv ℝ (planeTransition χ f') (centreShrink c p)).comp
          (fderiv ℝ (centreShrink c) p)) p :=
    HasFDerivAt.comp (g := fun q => (1 - t) • planeTransition χ f q + t • planeTransition χ f' q) p
      (((hd hg _ (hK p)).hasFDerivAt.const_smul (1 - t)).add
        ((hd hh _ (hK p)).hasFDerivAt.const_smul t))
      ((hs.differentiable (by simp) p).hasFDerivAt)
  show 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (planeMap χ ∘ fun p =>
    (1 - t) • planeTransition χ f (centreShrink c p) +
      t • planeTransition χ f' (centreShrink c p)) p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det
  rw [det_mfderiv_comp ((contMDiff_planeMap χ).mdifferentiableAt (by simp))
    hder.hasMFDerivAt.mdifferentiableAt]
  refine mul_pos (det_mfderiv_planeMap_pos χ _) ?_
  refine lt_of_lt_of_eq ?_ (congrArg ContinuousLinearMap.det hder.hasMFDerivAt.mfderiv.symm)
  refine lt_of_lt_of_eq (mul_pos ((hkey t (SkeinCat.traced.time_mem_Icc t')).2 _ (hK p)) ?_)
    (LinearMap.det_comp _ _).symm
  exact lt_of_lt_of_eq (det_mfderiv_centreShrink_pos c p)
    (congrArg ContinuousLinearMap.det mfderiv_eq_fderiv)

end RibbonGraphB

end
