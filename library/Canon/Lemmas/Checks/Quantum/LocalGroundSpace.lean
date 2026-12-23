import Canon.Lemmas.LatticeDynamics.OperatorNet
import Canon.Quantum.CommutingProjectors
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Local ground spaces of commuting positive terms

The terms of a frustration-free commuting Hamiltonian are commuting positive operators that need not
be projections. Their local ground spaces are those of the projections off their kernels, which are
commuting local projectors; the projector onto the local ground space of a set of sites is the
product of the projectors onto the zero subspaces of the terms inside, and it acts only on the set.

## Main results

* `Checks.LocalGround.isCommutingLocalProjectors`, `localGroundSpace_projectors`: the passage from
  terms to projectors.
* `Checks.LocalGround.starProjection_localGroundSpace`, `support_starProjection_subset`: the
  projector onto a local ground space.
* `Checks.LocalGround.ker_sum`: the ground space of the Hamiltonian.
-/

namespace Checks.LocalGround

open Quantum LatticeDynamics
open scoped ComplexOrder

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- The projection onto the kernel of a self-adjoint operator commutes with every operator that
commutes with it. -/
theorem commute_starProjection_ker {G A : E →L[ℂ] E} (hG : IsSelfAdjoint G) (h : Commute A G) :
    Commute A (LinearMap.ker G.toLinearMap).starProjection := by
  have hker : ∀ {B : E →L[ℂ] E}, Commute B G → ∀ {w : E}, G w = 0 → G (B w) = 0 := by
    intro B hB w hw
    have := congrArg (fun T : E →L[ℂ] E => T w) hB.eq
    change B (G w) = G (B w) at this
    rw [← this, hw, map_zero]
  have hstar : Commute (star A) G := by simpa [hG.star_eq] using h.star_star
  refine ContinuousLinearMap.ext fun v => ?_
  change A ((LinearMap.ker G.toLinearMap).starProjection v) =
    (LinearMap.ker G.toLinearMap).starProjection (A v)
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw => ?_).symm
  · exact hker h (LinearMap.mem_ker.mp (Submodule.starProjection_apply_mem _ v))
  · rw [← map_sub, ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
    exact Submodule.starProjection_inner_eq_zero v _ (hker hstar hw)

/-- The projection onto the intersection of two subspaces with commuting projections. -/
theorem starProjection_inf {U V : Submodule ℂ E}
    (h : Commute U.starProjection V.starProjection) :
    (U ⊓ V).starProjection = U.starProjection * V.starProjection := by
  refine ContinuousLinearMap.ext fun v => ?_
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ⟨?_, ?_⟩ fun w hw => ?_
  · exact Submodule.starProjection_apply_mem _ _
  · rw [h.eq]
    exact Submodule.starProjection_apply_mem _ _
  · have h1 := Submodule.starProjection_inner_eq_zero v w hw.2
    have h2 := Submodule.starProjection_inner_eq_zero (V.starProjection v) w hw.1
    have h3 := congrArg₂ (· + ·) h1 h2
    simpa [← inner_add_left] using h3

/-- A positive operator annihilates every vector on which its quadratic form vanishes. -/
theorem apply_eq_zero_of_inner {T : E →L[ℂ] E} (hT : T.IsPositive) {v : E}
    (hv : inner ℂ (T v) v = 0) : T v = 0 := by
  have := FiniteDimensional.complete ℂ E
  obtain ⟨S, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    ((ContinuousLinearMap.nonneg_iff_isPositive T).mpr hT)
  have h1 : S v = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_left]
    exact hv
  change star S (S v) = 0
  rw [h1, map_zero]

end Hilbert

variable {X : Type*} [Fintype X] [DecidableEq X] {L : X → Type*} [∀ x, Fintype (L x)] {ι : Type*}
  {R : ι → Finset X} {G : ι → EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)}

/-- The projections onto the kernels of commuting self-adjoint terms commute. -/
theorem pairwise_commute (hG : ∀ i, IsSelfAdjoint (G i)) (hc : ∀ i j, Commute (G i) (G j))
    (s : Set ι) : s.Pairwise
      (Function.onFun Commute fun i => (LinearMap.ker (G i).toLinearMap).starProjection) :=
  fun i _ j _ _ => commute_starProjection_ker (hG j)
    (commute_starProjection_ker (hG i) (hc j i)).symm

/-- The projector onto the local ground space of a set is the product of the projectors onto the
zero subspaces of the terms inside. -/
theorem starProjection_localGroundSpace [Fintype ι] (hG : ∀ i, IsSelfAdjoint (G i))
    (hc : ∀ i j, Commute (G i) (G j)) (S : Finset X) :
    (localGroundSpace R G S).starProjection =
      (Finset.univ.filter fun i => R i ⊆ S).noncommProd
        (fun i => (LinearMap.ker (G i).toLinearMap).starProjection)
        (pairwise_commute hG hc _) := by
  classical
  have key : ∀ s : Finset ι, (⨅ i ∈ s, LinearMap.ker (G i).toLinearMap).starProjection =
      s.noncommProd (fun i => (LinearMap.ker (G i).toLinearMap).starProjection)
        (pairwise_commute hG hc _) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.noncommProd_empty]
      simp only [Finset.notMem_empty, iInf_false, iInf_top]
      exact Submodule.starProjection_top'
    | insert a s ha ih =>
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, ← ih, ← starProjection_inf]
      · simp only [Finset.iInf_insert]
      · rw [ih]
        exact Finset.noncommProd_commute _ _ _ _ fun i _ =>
          commute_starProjection_ker (hG i) (commute_starProjection_ker (hG a) (hc i a)).symm
  rw [← key]
  simp only [localGroundSpace, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The ground space of a sum of positive terms with a common zero vector is the local ground space
of the whole system. -/
theorem ker_sum [Fintype ι] (hG : ∀ i, (G i).IsPositive) :
    LinearMap.ker (∑ i, G i).toLinearMap = localGroundSpace R G Finset.univ := by
  ext v
  simp only [localGroundSpace, Submodule.mem_iInf, Set.mem_ofPred_eq, Finset.subset_univ,
    forall_const, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  refine ⟨fun hv i => apply_eq_zero_of_inner (hG i) ?_, fun hv => by simp [hv]⟩
  have h : ∑ j, inner ℂ (G j v) v = 0 := by
    rw [← sum_inner, ← sum_apply, hv, inner_zero_left]
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => (hG j).inner_nonneg_left v).mp h i
    (Finset.mem_univ i)

/-- Their local ground spaces are those of the terms. -/
theorem localGroundSpace_projectors (R : ι → Finset X)
    (G : ι → EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)) (S : Finset X) :
    localGroundSpace R (fun i => 1 - (LinearMap.ker (G i).toLinearMap).starProjection) S =
      localGroundSpace R G S := by
  refine iInf_congr fun i => iInf_congr fun _ => ?_
  ext v
  rw [LinearMap.mem_ker]
  change v - (LinearMap.ker (G i).toLinearMap).starProjection v = 0 ↔ _
  rw [sub_eq_zero, eq_comm, Submodule.starProjection_eq_self_iff]

variable [∀ x, DecidableEq (L x)]

/-- The projections off the kernels of commuting self-adjoint local terms are commuting local
projectors. -/
theorem isCommutingLocalProjectors (hG : ∀ i, IsSelfAdjoint (G i))
    (hs : ∀ i, support (G i) ⊆ (R i : Set X)) (hc : ∀ i j, Commute (G i) (G j)) :
    IsCommutingLocalProjectors R
      fun i => 1 - (LinearMap.ker (G i).toLinearMap).starProjection where
  isStarProjection i := isStarProjection_starProjection.one_sub
  support_subset i := by
    refine mem_operatorNet_iff_support_subset.mp (sub_mem (one_mem _)
      (mem_operatorNet_iff_commute.mpr fun x hx b hb => ?_))
    exact (commute_starProjection_ker (hG i) (mem_operatorNet_iff_commute.mp
      (mem_operatorNet_iff_support_subset.mpr (hs i)) x hx b hb).symm).symm
  commute i j := by
    refine (Commute.one_left _).sub_left ((Commute.one_right _).sub_right ?_)
    exact commute_starProjection_ker (hG j)
      (commute_starProjection_ker (hG i) (hc j i)).symm

/-- That projector acts only on the set. -/
theorem support_starProjection_subset [Fintype ι] (hG : ∀ i, IsSelfAdjoint (G i))
    (hs : ∀ i, support (G i) ⊆ (R i : Set X)) (hc : ∀ i j, Commute (G i) (G j)) (S : Finset X) :
    support (localGroundSpace R G S).starProjection ⊆ (S : Set X) := by
  rw [starProjection_localGroundSpace hG hc, ← mem_operatorNet_iff_support_subset]
  refine Submonoid.noncommProd_mem (operatorNet X L S).toSubmonoid _ _ _ fun i hi => ?_
  have h := sub_mem (one_mem (operatorNet X L S)) (monotone_operatorNet X L
    (Finset.mem_filter.mp hi).2 (mem_operatorNet_iff_support_subset.mpr
      ((isCommutingLocalProjectors hG hs hc).support_subset i)))
  rwa [sub_sub_cancel] at h

end Checks.LocalGround
