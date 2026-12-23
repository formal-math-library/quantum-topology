/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.LoopGroup.ConnesFusion.Rotation
import Mathlib.Topology.ContinuousMap.Compact

/-!
# The trivial circle extension of a loop group

The product of the loop group of a Lie group with the circle, with the topology of uniform
convergence of the loops, is a circle extension to which the rotation of loops lifts. It acts on the
complex line by the phase: this is the vacuum at level zero.

## Main definitions

* `ComplementaryLemmas.PhasedLoop`: loops with a phase.
* `ComplementaryLemmas.PhasedLoop.extension`: the trivial extension.
* `ComplementaryLemmas.PhasedLoop.loopRotation`: the rotation of loops that keeps the phase.
* `ComplementaryLemmas.PhasedLoop.phaseAction`: the action on the complex line by the phase.
-/

open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] {HG : Type*}
  [TopologicalSpace HG] (I : ModelWithCorners ℝ EG HG) (G : Type*) [TopologicalSpace G]
  [ChartedSpace HG G]

/-- A smooth loop in `G` with a phase. -/
@[ext]
structure PhasedLoop where
  /-- The loop. -/
  loop : LoopGroup I G
  /-- The phase. -/
  phase : Circle

namespace PhasedLoop

variable {I G}

/-- The loop as a continuous map, with its phase. -/
def toPair (x : PhasedLoop I G) : C(Circle, G) × Circle :=
  (⟨x.loop, x.loop.contMDiff.continuous⟩, x.phase)

instance : TopologicalSpace (PhasedLoop I G) :=
  .induced toPair inferInstance

theorem continuous_toPair : Continuous (toPair : PhasedLoop I G → _) :=
  continuous_induced_dom

theorem continuous_phase : Continuous (phase : PhasedLoop I G → _) :=
  continuous_snd.comp continuous_toPair

/-- The values of the loops are continuous. -/
theorem continuous_loop_apply : Continuous fun p : PhasedLoop I G × Circle => p.1.loop p.2 :=
  ContinuousEval.continuous_eval.comp
    ((continuous_fst.comp (continuous_toPair.comp continuous_fst)).prodMk continuous_snd)

/-- Maps to loops with a phase are continuous if the values of the loops and the phases are. -/
theorem continuous_of_continuous_apply {Y : Type*} [TopologicalSpace Y] {f : Y → PhasedLoop I G}
    (h : Continuous fun p : Y × Circle => (f p.1).loop p.2) (h' : Continuous fun y => (f y).phase) :
    Continuous f :=
  continuous_induced_rng.2 ((ContinuousMap.continuous_of_continuous_uncurry _ h).prodMk h')

variable [Group G] [LieGroup I ∞ G]

instance : Group (PhasedLoop I G) where
  mul x y := ⟨x.loop * y.loop, x.phase * y.phase⟩
  one := ⟨1, 1⟩
  inv x := ⟨x.loop⁻¹, x.phase⁻¹⟩
  mul_assoc _ _ _ := PhasedLoop.ext (mul_assoc ..) (mul_assoc ..)
  one_mul _ := PhasedLoop.ext (one_mul _) (one_mul _)
  mul_one _ := PhasedLoop.ext (mul_one _) (mul_one _)
  inv_mul_cancel _ := PhasedLoop.ext (inv_mul_cancel _) (inv_mul_cancel _)

instance : IsTopologicalGroup (PhasedLoop I G) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  refine { continuous_mul := ?_, continuous_inv := ?_ }
  · refine continuous_of_continuous_apply ?_ ?_
    · exact (continuous_loop_apply.comp ((continuous_fst.comp continuous_fst).prodMk
        continuous_snd)).mul (continuous_loop_apply.comp ((continuous_snd.comp continuous_fst).prodMk
          continuous_snd))
    · exact (continuous_phase.comp continuous_fst).mul (continuous_phase.comp continuous_snd)
  · exact continuous_of_continuous_apply continuous_loop_apply.inv continuous_phase.inv

variable (I G) in
/-- The trivial extension of the loop group by the circle. -/
def extension : GroupExtension Circle (PhasedLoop I G) (LoopGroup I G) where
  inl :=
    { toFun := fun z => ⟨1, z⟩
      map_one' := rfl
      map_mul' := fun _ _ => PhasedLoop.ext (mul_one _).symm rfl }
  rightHom :=
    { toFun := loop
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  inl_injective _ _ h := congrArg phase h
  range_inl_eq_ker_rightHom := Subgroup.ext fun x =>
    ⟨fun ⟨_, h⟩ => h ▸ rfl, fun h => ⟨x.phase, PhasedLoop.ext (Eq.symm h) rfl⟩⟩
  rightHom_surjective γ := ⟨⟨γ, 1⟩, rfl⟩

theorem continuous_inl : Continuous (extension I G).inl :=
  continuous_of_continuous_apply continuous_const continuous_id

/-- The rotation `γ ↦ γ (w⁻¹ ·)` of a loop. -/
def rotate (w : Circle) (γ : LoopGroup I G) : LoopGroup I G :=
  ⟨fun z => γ (w⁻¹ * z), γ.contMDiff.comp contMDiff_mul_left⟩

variable (I G) in
/-- The rotation of loops that keeps the phase. -/
def loopRotation : LoopRotation (extension I G) where
  rotation :=
    { toFun := fun w =>
        { toFun := fun x => ⟨rotate w x.loop, x.phase⟩
          invFun := fun x => ⟨rotate w⁻¹ x.loop, x.phase⟩
          left_inv := fun x => PhasedLoop.ext (ContMDiffMap.ext fun z =>
            congrArg x.loop (by simp)) rfl
          right_inv := fun x => PhasedLoop.ext (ContMDiffMap.ext fun z =>
            congrArg x.loop (by simp)) rfl
          map_mul' := fun _ _ => rfl }
      map_one' := MulEquiv.ext fun x => PhasedLoop.ext (ContMDiffMap.ext fun z =>
        congrArg x.loop (by simp)) rfl
      map_mul' := fun v w => MulEquiv.ext fun x => PhasedLoop.ext (ContMDiffMap.ext fun z =>
        congrArg x.loop (by rw [mul_inv_rev, mul_assoc])) rfl }
  continuous_rotation := continuous_of_continuous_apply
    (continuous_loop_apply.comp ((continuous_snd.comp continuous_fst).prodMk
      ((continuous_fst.comp continuous_fst).inv.mul continuous_snd)))
    (continuous_phase.comp continuous_snd : Continuous fun p : Circle × PhasedLoop I G => p.2.phase)
  rightHom_rotation _ _ _ := rfl
  rotation_inl _ _ := rfl

/-- The action on the complex line by the phase. -/
def phaseAction : PhasedLoop I G →* (ℂ ≃ₗᵢ[ℂ] ℂ) where
  toFun x :=
    { toFun := fun v => (x.phase : ℂ) * v
      invFun := fun v => ((x.phase⁻¹ : Circle) : ℂ) * v
      map_add' := fun v w => mul_add _ v w
      map_smul' := fun c v => mul_left_comm _ c v
      left_inv := fun v => by simp
      right_inv := fun v => by simp
      norm_map' := fun v => show ‖(x.phase : ℂ) * v‖ = ‖v‖ by rw [norm_mul, Circle.norm_coe, one_mul] }
  map_one' := LinearIsometryEquiv.ext fun v => one_mul v
  map_mul' x y := LinearIsometryEquiv.ext fun v => mul_assoc (x.phase : ℂ) y.phase v

theorem phaseAction_apply (x : PhasedLoop I G) (v : ℂ) : phaseAction x v = (x.phase : ℂ) * v :=
  rfl

end PhasedLoop

end ComplementaryLemmas

end
