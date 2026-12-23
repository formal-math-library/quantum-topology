/-
The cycle space and the locally constant functions of a finite graph.
-/
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The incidence map of a finite graph

A finite graph is given by the two ends of its edges.  The divergence of a function on the edges
and the coboundary of a function on the vertices are transposes of each other, so the dimensions
of their kernels differ by the difference of the numbers of edges and vertices.

## Main results

* `BorderedKnot.Regions.finrank_ker_divergence`: the dimensions of the kernels.
* `BorderedKnot.Regions.finrank_ker_divergence_of_cycle`: the flows of one closed walk.
-/

namespace BorderedKnot.Regions

open Matrix Module

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]

/-- The incidence matrix of the graph with the edges from `tail e` to `head e`. -/
def incidence (tail head : E → V) : Matrix V E ℚ :=
  Matrix.of fun v e => (if tail e = v then 1 else 0) - if head e = v then 1 else 0

/-- The divergence of a function on the edges. -/
def divergence (tail head : E → V) : (E → ℚ) →ₗ[ℚ] V → ℚ := (incidence tail head).mulVecLin

/-- The coboundary of a function on the vertices. -/
def coboundary (tail head : E → V) : (V → ℚ) →ₗ[ℚ] E → ℚ := (incidence tail head)ᵀ.mulVecLin

variable {tail head : E → V}

omit [Fintype V] in
/-- The divergence at a vertex. -/
theorem divergence_apply (y : E → ℚ) (v : V) :
    divergence tail head y v =
      (∑ e, if tail e = v then y e else 0) - ∑ e, if head e = v then y e else 0 := by
  simp [divergence, incidence, mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]

omit [Fintype E] in
/-- The coboundary at an edge. -/
theorem coboundary_apply (g : V → ℚ) (e : E) :
    coboundary tail head g e = g (tail e) - g (head e) := by
  simp [coboundary, incidence, vecMul, dotProduct, mul_sub, Finset.sum_sub_distrib]

/-- **The kernels of the divergence and of the coboundary.** -/
theorem finrank_ker_divergence (tail head : E → V) :
    finrank ℚ (LinearMap.ker (divergence tail head)) + Fintype.card V =
      finrank ℚ (LinearMap.ker (coboundary tail head)) + Fintype.card E := by
  have h₁ := LinearMap.finrank_range_add_finrank_ker (divergence tail head)
  have h₂ := LinearMap.finrank_range_add_finrank_ker (coboundary tail head)
  have h₃ : finrank ℚ (LinearMap.range (divergence tail head)) =
      finrank ℚ (LinearMap.range (coboundary tail head)) :=
    (rank_transpose (incidence tail head)).symm
  rw [finrank_fintype_fun_eq_card] at h₁ h₂
  omega

/-- A space of functions in which the one that vanishes at a point is zero is a line at most. -/
theorem finrank_le_one_of_forall_eq_zero {X : Type*} {P : Submodule ℚ (X → ℚ)} (x : X)
    (h : ∀ g ∈ P, g x = 0 → g = 0) : finrank ℚ P ≤ 1 := by
  refine (LinearMap.finrank_le_finrank_of_injective
    (f := (LinearMap.proj x).comp P.subtype) ?_).trans (finrank_self ℚ).le
  rw [injective_iff_map_eq_zero]
  intro g hg
  exact Subtype.ext (h g g.2 hg)

/-- **The flows of one closed walk.**  If a permutation `f` of the edges is one cycle and `π`
sends every edge to the vertex at which it ends, the next edge starting there, then the flows on
this graph have dimension at most the number of edges minus that of vertices plus one. -/
theorem finrank_ker_divergence_of_cycle (f : Equiv.Perm E) (π : E → V)
    (hπ : Function.Surjective π) (e₀ : E) (hf : ∀ e, f.SameCycle e₀ e) :
    finrank ℚ (LinearMap.ker (divergence (fun e => π (f.symm e)) π)) + Fintype.card V ≤
      Fintype.card E + 1 := by
  rw [finrank_ker_divergence, Nat.add_comm _ 1, add_le_add_iff_right]
  refine finrank_le_one_of_forall_eq_zero (π e₀) fun g hg h₀ => ?_
  have hstep : ∀ e, g (π (f e)) = g (π e) := fun e => by
    have h₁ := congrFun (LinearMap.mem_ker.1 hg) (f e)
    simp only [coboundary_apply, Equiv.symm_apply_apply, Pi.zero_apply, sub_eq_zero] at h₁
    exact h₁.symm
  funext v
  obtain ⟨e, rfl⟩ := hπ v
  obtain ⟨n, hn⟩ := (hf e).exists_nat_pow_eq
  rw [← hn, Pi.zero_apply, ← h₀, Equiv.Perm.coe_pow]
  clear hn
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', hstep, ih]

end BorderedKnot.Regions
