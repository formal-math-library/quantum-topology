/-
The critical points of the time on a surface in the cylinder over the 3-sphere.
-/
import Canon.AlgebraicTopology.InstantonFloer.Cube.TimeCritical
import Canon.InstantonFloer.CubeFamily
import Canon.Lemmas.InstantonFloer.CubeExample.Sphere

/-!
# Critical points of the time over the 3-sphere

* `ComplementaryLemmas.isTimeCritical_image_toQuaternion_iff`: over the 3-sphere of unit quaternions the
  critical points of the time are those of `SingularInstanton.IsTimeCritical`.
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace ComplementaryLemmas

open InstantonFloer.CubeExample SingularInstanton

/-- A curve in the 3-sphere that is differentiable as a curve in `ℝ⁴` is differentiable. -/
theorem mdifferentiableAt_threeSphere_of_coe {f : ℝ → S₃} {y : ℝ}
    (hf : DifferentiableAt ℝ (fun z => (f z : E₄)) y) : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) f y := by
  have : Fact (Module.finrank ℝ E₄ = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  rw [mdifferentiableAt_iff_target]
  refine ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.2 hf.continuousAt, ?_⟩
  let U : (ℝ ∙ ((-f y : S₃) : E₄))ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton 3 (ne_zero_of_mem_unit_sphere (-f y))).repr
  have hs : DifferentiableAt ℝ (stereoToFun ((-f y : S₃) : E₄)) (f y : E₄) := by
    refine ((contDiffOn_stereoToFun (n := 1)).contDiffAt (IsOpen.mem_nhds ?_ ?_)).differentiableAt
      one_ne_zero
    · exact isOpen_ne_fun (innerSL ℝ _).continuous continuous_const
    · show (inner ℝ (-(f y : E₄)) (f y : E₄) : ℝ) ≠ 1
      rw [inner_neg_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
      norm_num
  exact (U.differentiable.differentiableAt.comp y (DifferentiableAt.comp y hs hf)).mdifferentiableAt

/-- **Over the 3-sphere the two notions of a critical point of the time agree**: the one of a
surface in `ℝ × M` and the one of a surface in `ℝ × ℍ`. -/
theorem isTimeCritical_image_toQuaternion_iff {S : Set (ℝ × S₃)} {p : ℝ × S₃} :
    IsTimeCritical (Prod.map id (fun y : S₃ => toQuaternion y) '' S) (p.1, toQuaternion p.2) ↔
      IsTimeCriticalPoint (M := threeSphere) S p := by
  have hinj : Function.Injective (Prod.map (id : ℝ → ℝ) fun y : S₃ => toQuaternion y) :=
    Function.injective_id.prodMap fun y z h =>
      Subtype.ext (Quaternion.linearIsometryEquivTuple.symm.injective h)
  have : Fact (Module.finrank ℝ E₄ = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine and_congr ⟨fun ⟨x, hx, e⟩ => hinj e ▸ hx, mem_image_of_mem _⟩
    ⟨fun h γ h0 hγ hS => ?_, fun h γ w h0 hS hγ => ?_⟩
  · classical
    have hp : p ∈ S := h0 ▸ hS.self_of_nhds
    have h1 : DifferentiableAt ℝ (fun r => (γ r).1) 0 := hγ.fst.differentiableAt
    have h2 : DifferentiableAt ℝ (fun r => toQuaternion ((γ r).2 : S₃)) 0 :=
      (Quaternion.linearIsometryEquivTuple.symm.differentiable _).comp 0
        (((contMDiff_coe_sphere (E := E₄) (n := 3) (m := ∞)).mdifferentiableAt (by simp) :
          MDifferentiableAt (𝓡 3) 𝓘(ℝ, E₄) ((↑) : S₃ → E₄) (γ 0).2).comp 0
            hγ.snd).differentiableAt
    refine h (fun r => if γ r ∈ S then ((γ r).1, toQuaternion ((γ r).2 : S₃)) else
      (p.1, toQuaternion p.2)) _ ?_ (fun s => ?_)
      ((h1.hasDerivAt.prodMk h2.hasDerivAt).congr_of_eventuallyEq (hS.mono fun r hr => if_pos hr))
    · simp [h0, hp]
    · dsimp only
      split_ifs with hs
      exacts [⟨γ s, hs, rfl⟩, ⟨p, hp, rfl⟩]
  · choose δ hδS hδ using hS
    have hδ0 : δ 0 = p := hinj ((hδ 0).trans h0)
    have h1 : HasDerivAt (fun r => (γ r).1) w.1 0 :=
      (ContinuousLinearMap.fst ℝ ℝ ℍ[ℝ]).hasFDerivAt.comp_hasDerivAt 0 hγ
    have e1 : (fun r => (δ r).1) = fun r => (γ r).1 := funext fun r => congrArg Prod.fst (hδ r)
    have e2 : (fun r => ((δ r).2 : E₄)) = fun r =>
        Quaternion.linearIsometryEquivTuple (γ r).2 := funext fun r =>
      (Quaternion.linearIsometryEquivTuple.apply_symm_apply _).symm.trans
        (congrArg Quaternion.linearIsometryEquivTuple (congrArg Prod.snd (hδ r)))
    have h2 : DifferentiableAt ℝ (fun r => ((δ r).2 : E₄)) 0 := by
      rw [e2]
      exact (Quaternion.linearIsometryEquivTuple.differentiable _).comp 0
        hγ.differentiableAt.snd
    have h3 : DifferentiableAt ℝ (fun r => (δ r).1) 0 := by
      rw [e1]
      exact h1.differentiableAt
    have := h δ hδ0 (h3.mdifferentiableAt.prodMk (mdifferentiableAt_threeSphere_of_coe h2))
      (Eventually.of_forall hδS)
    rw [e1, h1.deriv] at this
    exact this

end ComplementaryLemmas
