/-
The linearised equation for families of holomorphic curves.
-/
import Canon.Lemmas.BareCurves.Linear.LinearisedEquation

/-!
# The linearised equation for families

The linearised equations of a smooth family of holomorphic curves, along a smooth family of fields,
form a smooth family.

## Main result

* `BareCurves.contMDiff_linearisedEquation_family`: the family is smooth.
-/

open Set SkeinCount
open scoped Manifold ContDiff Topology

noncomputable section

namespace BareCurves

variable {G' H' P : Type*} [NormedAddCommGroup G'] [NormedSpace ℝ G'] [TopologicalSpace H']
  {K' : ModelWithCorners ℝ G' H'} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold K' ∞ P]

/-- The differentials of a smooth family of functions. -/
theorem contMDiffAt_mfderiv_family {G H N F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace H] {K : ModelWithCorners ℝ G H} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold K ∞ N] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : P → N → F}
    {v : P × TangentBundle K N}
    (hf : ContMDiffAt (K'.prod K) 𝓘(ℝ, F) ∞ (fun q : P × N => f q.1 q.2) (v.1, v.2.1)) :
    ContMDiffAt (K'.prod K.tangent) 𝓘(ℝ, F) ∞
      (fun w : P × TangentBundle K N => (mfderiv K 𝓘(ℝ, F) (f w.1) w.2.1 w.2.2 : F)) v := by
  let Φ (w : P × TangentBundle K N) : TangentBundle (K'.prod K) (P × N) :=
    (equivTangentBundleProd K' P K N).symm (⟨w.1, 0⟩, w.2)
  have hΦ : ContMDiff (K'.prod K.tangent) (K'.prod K).tangent ∞ Φ :=
    contMDiff_equivTangentBundleProd_symm.comp
      (((Bundle.contMDiff_zeroSection ℝ (TangentSpace K' (M := P))).comp contMDiff_fst).prodMk
        contMDiff_snd)
  refine ((contMDiffAt_mfderiv (v := Φ v) hf).comp v hΦ.contMDiffAt).congr_of_eventuallyEq ?_
  have h1 : ContinuousAt (fun w : P × TangentBundle K N => (w.1, w.2.1)) v :=
    (continuous_fst.prodMk ((FiberBundle.continuous_proj G (TangentSpace K (M := N))).comp
      continuous_snd)).continuousAt
  filter_upwards [h1.eventually ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1
    (hf.of_le (by simp)))] with w hw
  have h2 := mfderiv_prod_eq_add_apply (v := ((0, w.2.2) : G' × G)) (hw.mdifferentiableAt (by simp))
  exact (h2.trans ((congrArg (· + _) (map_zero _)).trans (zero_add _))).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {S : Type*}
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S]
  {u : P → S → X} {w : P → S → E}

/-- **The linearised equations of a smooth family of curves** along a smooth family of fields form
a smooth family. -/
theorem contMDiff_linearisedEquation_family (hJ : IsAlmostComplexStructure J)
    (hw : ContMDiff (K'.prod (𝓡∂ 2)) 𝓘(ℝ, E).tangent ∞
      fun q : P × S => (⟨u q.1 q.2, w q.1 q.2⟩ : TangentBundle 𝓘(ℝ, E) X))
    (hu : ∀ t p v, curveDeriv (u t) p (turn v) = structureAt J (u t p) (curveDeriv (u t) p v)) :
    ContMDiff (K'.prod (𝓡∂ 2).tangent) 𝓘(ℝ, E).tangent ∞ fun q : P × TangentBundle (𝓡∂ 2) S =>
      (⟨u q.1 q.2.1, linearisedEquation J (u q.1) (w q.1) q.2.1 q.2.2⟩ :
        TangentBundle 𝓘(ℝ, E) X) := by
  refine contMDiff_field_iff.2 fun q => ?_
  have hx := mem_extChartAt_source (I := 𝓘(ℝ, E)) (u q.1 q.2.1)
  obtain ⟨h1, h2⟩ := contMDiff_field_iff.1 hw (q.1, q.2.1)
  have h3 : ContMDiff (K'.prod (𝓡∂ 2).tangent) (K'.prod (𝓡∂ 2)) ∞
      fun q : P × TangentBundle (𝓡∂ 2) S => (q.1, q.2.1) :=
    contMDiff_fst.prodMk ((Bundle.contMDiff_proj _).comp contMDiff_snd)
  have ht : ContMDiff (K'.prod (𝓡∂ 2).tangent) (K'.prod (𝓡∂ 2).tangent) ∞
      fun q : P × TangentBundle (𝓡∂ 2) S => (q.1, (⟨q.2.1, turn q.2.2⟩ : TangentBundle (𝓡∂ 2) S)) :=
    contMDiff_fst.prodMk (contMDiff_turn.comp contMDiff_snd)
  let s (t : P) (p : S) : E :=
    tangentCoordChange 𝓘(ℝ, E) (u t p) (u q.1 q.2.1) (u t p) (w t p)
  let c (t : P) (p : S) : E := extChartAt 𝓘(ℝ, E) (u q.1 q.2.1) (u t p)
  have hc : ContMDiffAt (K'.prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun r : P × S => c r.1 r.2) (q.1, q.2.1) :=
    (contMDiffAt_extChartAt (n := ∞)).comp (q.1, q.2.1) h1
  have hN := contDiffAt_structureInChart hJ hx
  refine ⟨h1.comp q h3.contMDiffAt, ?_⟩
  have h4 {f : P → S → E}
      (hf : ContMDiffAt (K'.prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun r : P × S => f r.1 r.2) (q.1, q.2.1)) :=
    (contMDiffAt_mfderiv_family (v := (q.1, ⟨q.2.1, turn q.2.2⟩)) hf).comp q ht.contMDiffAt
  have h7 := (hN.contMDiffAt.comp (q.1, q.2.1) hc).comp q h3.contMDiffAt
  have h8 := ((hN.fderiv_right (m := ∞) (by simp)).contMDiffAt.comp (q.1, q.2.1) hc).comp q
    h3.contMDiffAt
  refine (((contMDiffAt_mfderiv_family (v := q) (f := s) h2).add
    (h7.clm_apply (h4 (f := s) h2))).add ((h8.clm_apply (h2.comp q h3.contMDiffAt)).clm_apply
      (h4 (f := c) hc))).congr_of_eventuallyEq ?_
  filter_upwards [(h1.comp q h3.contMDiffAt).continuousAt.preimage_mem_nhds
    (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (u q.1 q.2.1))] with r hr
  exact tangentCoordChange_linearisedEquation hJ
    (hw.comp (contMDiff_const.prodMk contMDiff_id)) (hu r.1 r.2.1) hr r.2.2

end BareCurves

end
