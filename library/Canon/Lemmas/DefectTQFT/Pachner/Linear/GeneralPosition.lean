/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.GDelta.Basic

/-!
# Finite sets of points in general position

* `DefectTQFT.Linear.affineIndependent_union`.
* `DefectTQFT.Linear.eventually_notMem_residual`.
-/

open Finset Module Filter Topology

namespace DefectTQFT.Linear

section

variable {E N : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup N] [Module ℝ N] {s t : Finset E}

/-- Affine independence of a finite set by weights. -/
theorem affineIndependent_iff_weights : AffineIndependent ℝ ((↑) : s → E) ↔
    ∀ c : E → ℝ, ∑ x ∈ s, c x = 0 → ∑ x ∈ s, c x • x = 0 → ∀ x ∈ s, c x = 0 := by
  classical
  rw [affineIndependent_iff]
  constructor
  · intro h c h₁ h₂ x hx
    refine h univ (fun x => c x) ?_ ?_ ⟨x, hx⟩ (mem_univ _)
    · rwa [sum_coe_sort s c]
    · rwa [sum_coe_sort s fun x => c x • x]
  · intro h u w h₁ h₂ e he
    have := h (fun x => ∑ y ∈ u, if (y : E) = x then w y else 0) ?_ ?_ e e.2
    · simpa [Subtype.coe_inj, he] using this
    · rw [sum_comm]
      exact (sum_congr rfl fun y _ => by rw [sum_ite_eq, if_pos y.2]).trans h₁
    · simp only [sum_smul, ite_smul, zero_smul]
      rw [sum_comm]
      exact (sum_congr rfl fun y _ => by rw [sum_ite_eq, if_pos y.2]).trans h₂

/-- An affine function at a point given by weights. -/
theorem map_sum_smul_of_sum_eq_one (φ : E →ᵃ[ℝ] ℝ) {a : E → ℝ} (ha : ∑ v ∈ s, a v = 1) :
    φ (∑ v ∈ s, a v • v) = ∑ v ∈ s, a v * φ v := by
  have h : ∀ v, φ v = φ.linear v + φ 0 := fun v => congrFun φ.decomp v
  have h' : ∑ v ∈ s, a v * φ v = ∑ v ∈ s, (φ.linear (a v • v) + a v * φ 0) :=
    sum_congr rfl fun v _ => by rw [h v, mul_add, map_smul, smul_eq_mul]
  rw [h', sum_add_distrib, ← sum_mul, ha, one_mul, h, map_sum]

omit [AddCommGroup E] [Module ℝ E] in
/-- Linear independence of the images of a finite set by weights. -/
theorem linearIndependent_iff_weights {r : E → N} : LinearIndependent ℝ (fun v : s => r v) ↔
    ∀ c : E → ℝ, ∑ x ∈ s, c x • r x = 0 → ∀ x ∈ s, c x = 0 := by
  classical
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h c hc x hx
    exact h (fun x => c x) (by rwa [sum_coe_sort s fun x => c x • r x]) ⟨x, hx⟩
  · intro h g hg x
    have := h (fun x => if hx : x ∈ s then g ⟨x, hx⟩ else 0) (by
      rw [← sum_coe_sort s, ← hg]
      exact sum_congr rfl fun x _ => by simp) x x.2
    simpa using this

omit [AddCommGroup E] [Module ℝ E] in
/-- A linear functional with given values on independent vectors. -/
theorem exists_dual_eq {r : E → N} (h : LinearIndependent ℝ fun v : s => r v) (c : E → ℝ) :
    ∃ ψ : Dual ℝ N, ∀ x ∈ s, ψ (r x) = c x := by
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend ((Basis.span h).constr ℝ fun x : s => c x)
  refine ⟨ψ, fun x hx => ?_⟩
  have := congrArg (fun f => f (Basis.span h ⟨x, hx⟩)) hψ
  simp only [Basis.constr_basis] at this
  simpa [Basis.span_apply] using this

/-- A set in the zeros of `r` and one with independent images are independent together. -/
theorem affineIndependent_union [DecidableEq E] {r : E →ᵃ[ℝ] N} (hs : ∀ x ∈ s, r x = 0)
    (hs' : AffineIndependent ℝ ((↑) : s → E)) (ht : LinearIndependent ℝ fun v : t => r v) :
    AffineIndependent ℝ ((↑) : (s ∪ t : Finset E) → E) := by
  have hd : Disjoint s t := disjoint_left.2 fun x hx hxt => ht.ne_zero ⟨x, hxt⟩ (hs x hx)
  rw [affineIndependent_iff_weights] at hs' ⊢
  rw [linearIndependent_iff_weights] at ht
  intro c h₁ h₂
  have hr : ∑ x ∈ s ∪ t, c x • r x = 0 := by
    have : ∀ x, r x = r.linear x + r 0 := fun x => by
      have := r.map_vadd 0 x
      rwa [vadd_eq_add, vadd_eq_add, add_zero] at this
    rw [sum_congr rfl fun x _ => by rw [this, smul_add], sum_add_distrib, ← sum_smul, h₁,
      zero_smul, add_zero, ← map_zero r.linear, ← h₂, map_sum]
    exact sum_congr rfl fun x _ => (map_smul _ _ _).symm
  rw [sum_union hd, sum_eq_zero fun x hx => by rw [hs x hx, smul_zero], zero_add] at hr
  have ht' := ht c hr
  rw [sum_union hd] at h₁ h₂
  rw [sum_eq_zero fun x hx => ht' x hx, add_zero] at h₁
  rw [sum_eq_zero (s := t) fun x hx => by rw [ht' x hx, zero_smul], add_zero] at h₂
  exact fun x hx => (mem_union.1 hx).elim (hs' c h₁ h₂ x) (ht' x)

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

instance neBot_nhds_inf_residual (w₀ : E) : (𝓝 w₀ ⊓ residual E).NeBot := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine inf_neBot_iff.2 fun s hs t ht => ?_
  obtain ⟨x, hx, hx'⟩ := (dense_of_mem_residual ht).inter_nhds_nonempty hs
  exact ⟨x, hx', hx⟩

/-- A point in general position avoids a proper affine subspace. -/
theorem eventually_notMem_residual {A : AffineSubspace ℝ E} (hA : A ≠ ⊤) :
    ∀ᶠ w in residual E, w ∉ A := by
  have hc : IsClosed (A : Set E) := A.closed_of_finiteDimensional
  refine residual_of_dense_open hc.isOpen_compl (interior_eq_empty_iff_dense_compl.1 ?_)
  by_contra h
  have := isOpen_interior.affineSpan_eq_top (Set.nonempty_iff_ne_empty.2 h)
  exact hA (top_le_iff.1 (this ▸ affineSpan_le.2 interior_subset))

end DefectTQFT.Linear
