/-
Surfaces in the normal discs of a holomorphic curve are smooth.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.GraphCriterion

/-!
# Surfaces in normal discs

Over a part of a holomorphic curve with uniform bounds the points of the normal discs depend
smoothly on the point of the curve and the coordinate in the disc.  So smooth functions on the curve
give smooth surfaces.

## Main results

* `EmbeddedContact.IsNormalBox.contMDiffAt_constantMove`: the points of the discs.
* `EmbeddedContact.contMDiffOn_moved`, `EmbeddedContact.curveDeriv_moved_mul`: the surfaces and
  their derivatives.
-/

universe u

open Complex FarFloer.Taubes Manifold Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {v : Parametrisation M}
  {e : v.Domain → ℝ × Space} {E : TangentBundle (𝓡 3) M → M} {Y : v.Domain → ℂ} {r : ℝ} {x₀ : M}
  {κ : ℂ → v.Domain} {Ω : Set ℂ}

/-- The height in a normal disc is linear, and given by the derivative along the disc. -/
theorem fst_map_constantMove (z : v.Domain) (w w' : ℂ) :
    ((constantMove α J E v e w).map z).1 =
      (v.map z).1 + (normalDeriv α J E v e Y z w' (0, w)).1 := by
  set L := complexLine α J (v.map z).2 (e z)
  have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun w => (v.map z).1 + (L w).1) w'
      ((ContinuousLinearMap.fst ℝ ℝ Space).comp L) :=
    (((ContinuousLinearMap.fst ℝ ℝ Space).comp L).hasFDerivAt.const_add _).hasMFDerivAt
  have h2 : (normalDeriv α J E v e Y z w' (0, w)).1 = (L w).1 := by
    rw [normalDeriv, ContinuousLinearMap.coprod_apply, map_zero, zero_add]
    exact DFunLike.congr_fun h1.mfderiv w
  rw [h2]
  rfl

/-- **The points of the normal discs** over a part of the curve depend smoothly on the point of the
curve and the coordinate in the disc. -/
theorem IsNormalBox.contMDiffAt_constantMove (h : IsNormalBox α J E v e Y r x₀ κ Ω)
    (hv : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ v.map v.interior) {ζ w : ℂ} (hζ : ζ ∈ Ω)
    (hw : ‖w‖ < r) : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (fun q : v.Domain × ℂ => (constantMove α J E v e q.2).map q.1) (κ ζ, w) := by
  obtain ⟨b, hκ, -⟩ := h.exists_isCoordinate
  obtain ⟨Φ, h1, h2, h3⟩ := hκ.exists_inverse hζ
  set G : ℂ × ℂ → Space × (ℂ × ℂ →L[ℝ] ℝ × Space) := fun x =>
    normalDerivInChart α J E v e Y x₀ (κ x.1) x.2
  have hΩ : IsOpen (Ω ×ˢ ball (0 : ℂ) r) := hκ.isOpen.prod isOpen_ball
  have hG : ContDiffOn ℝ ∞ G (Ω ×ˢ ball 0 r) := h.isBoundedMap.contDiffOn
  have hx : (ζ, w) ∈ Ω ×ˢ ball (0 : ℂ) r := ⟨hζ, mem_ball_zero_iff.2 hw⟩
  have hx0 : (ζ, (0 : ℂ)) ∈ Ω ×ˢ ball (0 : ℂ) r := ⟨hζ, mem_ball_self ((norm_nonneg w).trans_lt hw)⟩
  have h4 : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (fun x : ℂ × ℂ => (constantMove α J E v e x.2).map (κ x.1)) (ζ, w) := by
    refine ContMDiffAt.prodMk ?_ ?_
    · have k0 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun ζ => (v.map (κ ζ)).1) ζ :=
        ((hv.comp hκ.contMDiffOn fun _ h => hκ.mem_interior h).contMDiffAt
          (hκ.isOpen.mem_nhds hζ)).fst
      have k1 : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ (fun x : ℂ × ℂ => (v.map (κ x.1)).1) (ζ, w) :=
        ContMDiffAt.comp (ζ, w) (g := fun ζ => (v.map (κ ζ)).1) k0 contDiffAt_fst.contMDiffAt
      have k2 : ContDiffAt ℝ ∞ (fun x : ℂ × ℂ => ((G (x.1, 0)).2 (0, x.2)).1) (ζ, w) :=
        ((((hG.contDiffAt (hΩ.mem_nhds hx0)).comp (ζ, w)
          (contDiffAt_fst.prodMk contDiffAt_const)).snd).clm_apply
            (contDiffAt_const.prodMk contDiffAt_snd)).fst
      refine (k1.add k2.contMDiffAt).congr_of_eventuallyEq (.of_forall fun x => ?_)
      exact fst_map_constantMove _ _ 0
    · have k1 : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡 3) ∞ (fun x => (extChartAt (𝓡 3) x₀).symm (G x).1)
          (ζ, w) := by
        refine ContMDiffAt.comp (ζ, w) (g := (extChartAt (𝓡 3) x₀).symm)
          ((contMDiffOn_extChartAt_symm x₀).contMDiffAt ?_)
          (hG.contDiffAt (hΩ.mem_nhds hx)).fst.contMDiffAt
        exact (isOpen_extChartAt_target_of_boundaryless x₀).mem_nhds (h.isBoundedMap.mapsTo hx).1
      refine k1.congr_of_eventuallyEq ?_
      filter_upwards [hΩ.mem_nhds hx] with x hx
      exact ((extChartAt (𝓡 3) x₀).left_inv (h.mem_source hx.1 (mem_ball_zero_iff.1 hx.2))).symm
  have h5 : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun q : v.Domain × ℂ => (Φ q.1, q.2)) (κ ζ, w) :=
    (h2.comp (κ ζ, w) contMDiffAt_fst).prodMk_space contMDiffAt_snd
  rw [← h1] at h4
  refine (h4.comp (κ ζ, w) h5).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually h3] with q hq
  simp [hq]

section Surfaces

variable [T1Space v.Domain] {ι : Type*} {x₀ : ι → M} {κ : ι → ℂ → v.Domain} {Ω : ι → Set ℂ}
  (hbox : ∀ j, IsNormalBox α J E v e Y r (x₀ j) (κ j) (Ω j))
  (hcover : v.interior ⊆ ⋃ j, κ j '' Ω j)
  (hv : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ v.map v.interior) {f : v.Domain → ℂ}
  (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior) (hfr : ∀ z ∈ v.interior, ‖f z‖ < r)
include hbox hcover hv hf hfr

/-- **Smooth functions on the curve give smooth surfaces** in the normal discs. -/
theorem contMDiffOn_moved : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
    (moved E v (frameSection α J v e f ())).map v.interior := fun z hz => by
  obtain ⟨j, ζ, hζ, rfl⟩ := mem_iUnion.1 (hcover hz)
  exact (((hbox j).contMDiffAt_constantMove hv hζ (hfr _ hz)).comp (f := fun z => (z, f z)) _
    (contMDiffAt_id.prodMk (hf.contMDiffAt (isOpen_punctured.mem_nhds hz)))).contMDiffWithinAt

/-- The derivative of the surface along the vector field. -/
theorem curveDeriv_moved_mul {z : v.Domain} (hz : z ∈ v.interior) (c : ℂ) :
    curveDeriv (moved E v (frameSection α J v e f ())) z (Y z * c) =
      normalDeriv α J E v e Y z (f z)
        (c, (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) (Y z * c)) := by
  obtain ⟨j, ζ, hζ, rfl⟩ := mem_iUnion.1 (hcover hz)
  exact curveDeriv_moved (((hbox j).contMDiffAt_constantMove hv hζ (hfr _ hz)).mdifferentiableAt
    (by simp)) ((hf.contMDiffAt (isOpen_punctured.mem_nhds hz)).mdifferentiableAt (by simp)) c

end Surfaces

end EmbeddedContact
