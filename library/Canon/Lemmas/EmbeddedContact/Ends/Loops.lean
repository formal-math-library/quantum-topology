/-
Smooth loops in the plane and the operators of closed orbits.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Loops in the plane

The smooth maps of period one from the line to the plane form an inner product space, with the
integral over a period.  For a loop `S` of symmetric endomorphisms of the plane the operator
`-i d/dt - S` on it is symmetric.  The linearised flow along a closed orbit gives such a loop, and
the orbit is nondegenerate when the operator is injective.

## Main definitions

* `EmbeddedContact.Ends.loops`: the space of loops.
* `EmbeddedContact.Ends.IsSymmetricLoop S`: `S` is a smooth loop of symmetric endomorphisms.
* `EmbeddedContact.Ends.loopOperator`: the operator.
-/

open Complex MeasureTheory Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace EmbeddedContact.Ends

/-- The smooth maps of period one from the line to the plane. -/
def loops : Submodule ℝ (ℝ → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ Function.Periodic f 1}
  zero_mem' := ⟨contDiff_const, fun _ => rfl⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' c _ hf := ⟨contDiff_const.smul hf.1, fun t => congrArg (c • ·) (hf.2 t)⟩

theorem contDiff_loop (f : loops) : ContDiff ℝ ∞ (f : ℝ → ℂ) := f.2.1

theorem periodic_loop (f : loops) : Function.Periodic (f : ℝ → ℂ) 1 := f.2.2

theorem intervalIntegrable_inner (f g : loops) (a b : ℝ) :
    IntervalIntegrable (fun t => ⟪(f : ℝ → ℂ) t, (g : ℝ → ℂ) t⟫) volume a b :=
  ((contDiff_loop f).continuous.inner (contDiff_loop g).continuous).intervalIntegrable a b

/-- The inner product of two loops is the integral of the inner product over a period. -/
@[instance_reducible]
def loopCore : InnerProductSpace.Core ℝ loops where
  inner f g := ∫ t in (0 : ℝ)..1, ⟪(f : ℝ → ℂ) t, (g : ℝ → ℂ) t⟫
  conj_inner_symm f g := by
    simp only [conj_trivial]
    exact intervalIntegral.integral_congr fun t _ => real_inner_comm _ _
  re_inner_nonneg f :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ => real_inner_self_nonneg
  add_left f g h := by
    rw [← intervalIntegral.integral_add (intervalIntegrable_inner f h 0 1)
      (intervalIntegrable_inner g h 0 1)]
    exact intervalIntegral.integral_congr fun t _ => inner_add_left _ _ _
  smul_left f g r := by
    simp only [conj_trivial]
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => real_inner_smul_left _ _ _
  definite f hf := by
    have hc : Continuous fun t => ⟪(f : ℝ → ℂ) t, (f : ℝ → ℂ) t⟫ :=
      (contDiff_loop f).continuous.inner (contDiff_loop f).continuous
    have h := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one
      (ae_of_all _ fun t => real_inner_self_nonneg) (hc.intervalIntegrable 0 1)).mp hf
    rw [restrict_Ioc_eq_restrict_Icc] at h
    have h' := Measure.eqOn_Icc_of_ae_eq volume zero_ne_one h hc.continuousOn continuousOn_const
    refine Subtype.ext (funext fun t => ?_)
    obtain ⟨s, hs, hst⟩ := (periodic_loop f).exists_mem_Ico₀ one_pos t
    rw [hst]
    exact inner_self_eq_zero.mp (h' (Ico_subset_Icc_self hs))

instance : NormedAddCommGroup loops := loopCore.toNormedAddCommGroup

instance : InnerProductSpace ℝ loops := InnerProductSpace.ofCore loopCore.toCore

/-- The uniform structure is that of the norm, not that of pointwise convergence. -/
instance : UniformSpace loops := PseudoMetricSpace.toUniformSpace

/-- The topology is that of the norm, not that of pointwise convergence. -/
instance : TopologicalSpace loops := UniformSpace.toTopologicalSpace

instance : Bornology loops := PseudoMetricSpace.toBornology

/-- A smooth loop of symmetric endomorphisms of the plane. -/
structure IsSymmetricLoop (S : ℝ → ℂ →L[ℝ] ℂ) : Prop where
  contDiff : ContDiff ℝ ∞ S
  periodic : Function.Periodic S 1
  inner_apply (t : ℝ) (v w : ℂ) : ⟪S t v, w⟫ = ⟪v, S t w⟫

theorem differentiable_loop (f : loops) : Differentiable ℝ (f : ℝ → ℂ) :=
  (contDiff_loop f).differentiable (by simp)

theorem deriv_mem_loops (f : loops) : deriv (f : ℝ → ℂ) ∈ loops :=
  ⟨(contDiff_infty_iff_deriv.mp (contDiff_loop f)).2, fun t => by
    rw [← deriv_comp_add_const, funext (periodic_loop f)]⟩

/-- The operator `-i d/dt - S` on loops. -/
def loopOperator {S : ℝ → ℂ →L[ℝ] ℂ} (hS : IsSymmetricLoop S) : Module.End ℝ loops where
  toFun f := ⟨fun t => -I * deriv (f : ℝ → ℂ) t - S t ((f : ℝ → ℂ) t),
    (contDiff_const.mul (deriv_mem_loops f).1).sub (hS.contDiff.clm_apply (contDiff_loop f)),
    fun t => by
      dsimp only
      rw [(deriv_mem_loops f).2 t, hS.periodic t, periodic_loop f t]⟩
  map_add' f g := Subtype.ext <| funext fun t => by
    have h : deriv ((f : ℝ → ℂ) + (g : ℝ → ℂ)) t = deriv (f : ℝ → ℂ) t + deriv (g : ℝ → ℂ) t :=
      deriv_add (differentiable_loop f t) (differentiable_loop g t)
    simp only [Submodule.coe_add, h, Pi.add_apply, map_add]
    ring
  map_smul' c f := Subtype.ext <| funext fun t => by
    have h : deriv (c • (f : ℝ → ℂ)) t = c • deriv (f : ℝ → ℂ) t :=
      deriv_const_smul c (differentiable_loop f t)
    simp only [Submodule.coe_smul, h, Pi.smul_apply, map_smul, RingHom.id_apply, smul_sub,
      mul_smul_comm]

theorem loopOperator_apply {S : ℝ → ℂ →L[ℝ] ℂ} (hS : IsSymmetricLoop S) (f : loops) (t : ℝ) :
    (loopOperator hS f : ℝ → ℂ) t = -I * deriv (f : ℝ → ℂ) t - S t ((f : ℝ → ℂ) t) := rfl

end EmbeddedContact.Ends
