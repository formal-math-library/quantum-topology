/-
Products of spheres, times a vector space, as submanifolds.
-/
import Canon.Lemmas.Bordism.Higher.TangentSpace
import Canon.Lemmas.Bordism.Higher.Submanifold
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Products of spheres

For a finite family `a` of numbers the product of the spheres of dimensions `a i` is the set of
`x : Π i, Fin (a i + 1) → ℝ` with `∑ j, (x i j) ^ 2 = 1` for every `i`.  Times any
finite-dimensional vector space `W` it is a submanifold of dimension `∑ i, a i + dim W`, and its
tangent vectors are the ones orthogonal to the point in every factor.

## Main results

* `HigherBord.Torus.isCompact_sphereProd`.
* `HigherBord.Torus.isSubmanifold_sphereProd`.
* `HigherBord.Torus.mem_tangentSpace_sphereProd`.
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace HigherBord.Torus

variable {ι : Type} [Fintype ι]

/-- The product of the spheres of dimensions `a i`. -/
def sphereProd (a : ι → ℕ) : Set ((i : ι) → Fin (a i + 1) → ℝ) :=
  {x | ∀ i, ∑ j, x i j ^ 2 = 1}

/-- The product of the spheres is compact. -/
theorem isCompact_sphereProd (a : ι → ℕ) : IsCompact (sphereProd a) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have h : sphereProd a = ⋂ i, (fun x => ∑ j, x i j ^ 2) ⁻¹' {(1 : ℝ)} := by
      ext x
      simp [sphereProd]
    rw [h]
    exact isClosed_iInter fun i => IsClosed.preimage
      (continuous_finsetSum _ fun j _ => ((continuous_apply j).comp (continuous_apply i)).pow 2)
      isClosed_singleton
  · refine (Metric.isBounded_closedBall (x := 0) (r := 1)).subset fun x hx => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    rw [Real.norm_eq_abs, abs_le_one_iff_mul_self_le_one, ← sq, ← hx i]
    exact Finset.single_le_sum (f := fun j => x i j ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ j)

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {a : ι → ℕ}

/-- The equations of the product of the spheres times a vector space. -/
def sphereEquation (z : ((i : ι) → Fin (a i + 1) → ℝ) × W) (q : Fin (Fintype.card ι)) : ℝ :=
  ∑ j, z.1 ((Fintype.equivFin ι).symm q) j ^ 2 - 1

/-- The derivative of the equations. -/
theorem hasFDerivAt_sphereEquation (z : ((i : ι) → Fin (a i + 1) → ℝ) × W) :
    HasFDerivAt sphereEquation
      (ContinuousLinearMap.pi fun q : Fin (Fintype.card ι) =>
        ∑ j, (2 * z.1 ((Fintype.equivFin ι).symm q) j) •
          ((ContinuousLinearMap.proj (φ := fun _ : Fin (a _ + 1) => ℝ) j).comp
            ((ContinuousLinearMap.proj (φ := fun i : ι => Fin (a i + 1) → ℝ)
              ((Fintype.equivFin ι).symm q)).comp
                (ContinuousLinearMap.fst ℝ ((i : ι) → Fin (a i + 1) → ℝ) W)))) z := by
  refine hasFDerivAt_pi.2 fun q => (HasFDerivAt.fun_sum fun j _ => ?_).sub_const 1
  have h := ((ContinuousLinearMap.proj
      (φ := fun _ : Fin (a ((Fintype.equivFin ι).symm q) + 1) => ℝ) j).comp
    ((ContinuousLinearMap.proj (φ := fun i : ι => Fin (a i + 1) → ℝ)
      ((Fintype.equivFin ι).symm q)).comp
      (ContinuousLinearMap.fst ℝ ((i : ι) → Fin (a i + 1) → ℝ) W))).hasFDerivAt (x := z)
  simpa using h.pow 2

/-- The derivative of the equations on a vector. -/
theorem fderiv_sphereEquation_apply (z u : ((i : ι) → Fin (a i + 1) → ℝ) × W)
    (q : Fin (Fintype.card ι)) :
    fderiv ℝ sphereEquation z u q = 2 * ∑ j, z.1 ((Fintype.equivFin ι).symm q) j *
      u.1 ((Fintype.equivFin ι).symm q) j := by
  rw [(hasFDerivAt_sphereEquation z).fderiv]
  simp [Finset.mul_sum, mul_assoc]

/-- The equations are smooth. -/
theorem contDiff_sphereEquation :
    ContDiff ℝ ∞ (sphereEquation (a := a) (W := W)) :=
  contDiff_pi.2 fun q => (ContDiff.sum fun j _ =>
    (((ContinuousLinearMap.proj (φ := fun _ : Fin (a _ + 1) => ℝ) j).comp
      ((ContinuousLinearMap.proj (φ := fun i : ι => Fin (a i + 1) → ℝ)
        ((Fintype.equivFin ι).symm q)).comp
          (ContinuousLinearMap.fst ℝ ((i : ι) → Fin (a i + 1) → ℝ) W))).contDiff.pow 2)).sub
            contDiff_const

/-- The product of the spheres times a vector space is cut out by the equations. -/
theorem isLocalEquation_sphereEquation {z : ((i : ι) → Fin (a i + 1) → ℝ) × W}
    (hz : z.1 ∈ sphereProd a) :
    IsLocalEquation (sphereProd a ×ˢ (univ : Set W)) z sphereEquation := by
  refine ⟨contDiff_sphereEquation, fun y =>
    ⟨(fun i => (y (Fintype.equivFin ι i) / 2) • z.1 i, 0), funext fun q => ?_⟩,
    univ, isOpen_univ, mem_univ _, ?_⟩
  · rw [fderiv_sphereEquation_apply]
    simp only [Pi.smul_apply, smul_eq_mul, Equiv.apply_symm_apply, mul_left_comm _ (y q / 2),
      ← Finset.mul_sum, ← sq, hz ((Fintype.equivFin ι).symm q)]
    ring
  · ext x
    simp only [mem_inter_iff, mem_prod, mem_univ, and_true, mem_preimage, mem_singleton_iff]
    refine ⟨fun h => funext fun q => sub_eq_zero.2 (h _), fun h i => ?_⟩
    obtain ⟨q, rfl⟩ := (Fintype.equivFin ι).symm.surjective i
    exact sub_eq_zero.1 (congrFun h q)

/-- **The product of the spheres times a vector space is a submanifold.** -/
theorem isSubmanifold_sphereProd [FiniteDimensional ℝ W] (a : ι → ℕ) :
    IsSubmanifold (∑ i, a i + Module.finrank ℝ W) (sphereProd a ×ˢ (univ : Set W)) := by
  refine fun z hz => ⟨Fintype.card ι, sphereEquation, ?_, isLocalEquation_sphereEquation hz.1⟩
  simp only [Module.finrank_prod, Module.finrank_pi_fintype, Fintype.card_fin,
    Module.finrank_self, mul_one, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    Finset.card_univ]
  ring

/-- The tangent vectors are the ones orthogonal to the point in every factor. -/
theorem mem_tangentSpace_sphereProd [FiniteDimensional ℝ W]
    {z u : ((i : ι) → Fin (a i + 1) → ℝ) × W} (hz : z.1 ∈ sphereProd a) :
    u ∈ tangentSpace (sphereProd a ×ˢ (univ : Set W)) z ↔ ∀ i, ∑ j, z.1 i j * u.1 i j = 0 := by
  have : CompleteSpace (((i : ι) → Fin (a i + 1) → ℝ) × W) := FiniteDimensional.complete ℝ _
  rw [tangentSpace_eq_ker (isLocalEquation_sphereEquation hz) ⟨hz, mem_univ _⟩,
    LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  refine ⟨fun h i => ?_, fun h => funext fun q => by rw [fderiv_sphereEquation_apply, h]; simp⟩
  obtain ⟨q, rfl⟩ := (Fintype.equivFin ι).symm.surjective i
  have := congrFun h q
  rwa [fderiv_sphereEquation_apply, Pi.zero_apply, mul_eq_zero, or_iff_right two_ne_zero] at this

end HigherBord.Torus
