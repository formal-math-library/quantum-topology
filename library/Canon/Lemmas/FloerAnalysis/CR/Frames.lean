/-
Frames of totally real subspaces as matrices.
-/
import Canon.FloerAnalysis.TotallyReal
import Canon.Lemmas.FloerAnalysis.CR.ArgLift
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Analysis.Complex.Basic

/-!
# Frames of totally real subspaces

A real basis of a totally real subspace of `ℂ^d` is read as the matrix with these columns.  It is
invertible, two of them differ by a real matrix, and a vector lies in the subspace exactly when
its coordinates in the basis are real.

## Main results

* `FloerAnalysis.CR.det_of_span_ne_zero`, `FloerAnalysis.CR.exists_real_mul_of_span_le`,
  `FloerAnalysis.CR.span_col_mul_real`, `FloerAnalysis.CR.mulVec_mem_span_col_iff`.
-/

open Complex Matrix Module Set

namespace FloerAnalysis.CR

variable {d : ℕ}

/-- The matrix whose columns span a totally real subspace of dimension `d` is invertible. -/
theorem det_of_span_ne_zero {F : Submodule ℝ (Fin d → ℂ)} (hF : IsTotallyReal F)
    {g : Matrix (Fin d) (Fin d) ℂ} (hg : Submodule.span ℝ (range g.col) = F) : g.det ≠ 0 := by
  intro h
  obtain ⟨c, hc, hgc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  have hli : LinearIndependent ℝ g.col := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hg, hF.1, Fintype.card_fin]
  have hmem : ∀ r : Fin d → ℝ, ∑ k, r k • g.col k ∈ F := fun r =>
    hg ▸ Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self k))
  have hsum : ∑ k, (c k).re • g.col k + I • ∑ k, (c k).im • g.col k = 0 := by
    rw [← hgc, Finset.smul_sum, ← Finset.sum_add_distrib]
    ext i
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Matrix.col_apply, Matrix.mulVec,
      dotProduct, smul_eq_mul, Complex.real_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    linear_combination g i k * Complex.re_add_im (c k)
  have him : ∑ k, (c k).im • g.col k = 0 := by
    refine hF.2 _ (hmem _) ?_
    rw [eq_neg_of_add_eq_zero_right hsum]
    exact F.neg_mem (hmem _)
  rw [him, smul_zero, add_zero] at hsum
  exact hc (funext fun k => Complex.ext
    (Fintype.linearIndependent_iff.1 hli _ hsum k) (Fintype.linearIndependent_iff.1 hli _ him k))

/-- Vectors in the real span of the columns of `g` are the columns of `g` times a real matrix. -/
theorem exists_real_mul_of_span_le {g h : Matrix (Fin d) (Fin d) ℂ}
    (hle : Submodule.span ℝ (range h.col) ≤ Submodule.span ℝ (range g.col)) :
    ∃ r : Matrix (Fin d) (Fin d) ℝ, h = g * Complex.ofRealHom.mapMatrix r := by
  have hk : ∀ k, ∃ c : Fin d → ℝ, ∑ j, c j • g.col j = h.col k := fun k =>
    Submodule.mem_span_range_iff_exists_fun ℝ |>.1 (hle (Submodule.subset_span (mem_range_self k)))
  choose c hc using hk
  refine ⟨Matrix.of fun j k => c k j, ?_⟩
  ext i k
  have := congrFun (hc k) i
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, Complex.real_smul] at this
  rw [← this, Matrix.mul_apply]
  simp [mul_comm]

/-- A real invertible change of basis does not change the real span of the columns. -/
theorem span_col_mul_real (g : Matrix (Fin d) (Fin d) ℂ) {r : Matrix (Fin d) (Fin d) ℝ}
    (hr : r.det ≠ 0) :
    Submodule.span ℝ (range (g * Complex.ofRealHom.mapMatrix r).col) =
      Submodule.span ℝ (range g.col) := by
  have key : ∀ (g : Matrix (Fin d) (Fin d) ℂ) (r : Matrix (Fin d) (Fin d) ℝ),
      Submodule.span ℝ (range (g * Complex.ofRealHom.mapMatrix r).col) ≤
        Submodule.span ℝ (range g.col) := by
    intro g r
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    refine (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨fun j => r j k, ?_⟩
    ext i
    simp [Matrix.mul_apply, mul_comm]
  refine le_antisymm (key g r) ?_
  have h := key (g * Complex.ofRealHom.mapMatrix r) r⁻¹
  rwa [mul_assoc, ← map_mul, Matrix.mul_nonsing_inv _ hr.isUnit, map_one, mul_one] at h

/-- A vector lies in the real span of the columns of an invertible matrix exactly when its
coordinates in this basis are real. -/
theorem mulVec_mem_span_col_iff {g : Matrix (Fin d) (Fin d) ℂ} (hg : g.det ≠ 0) (v : Fin d → ℂ) :
    g *ᵥ v ∈ Submodule.span ℝ (range g.col) ↔ ∀ k, (v k).im = 0 := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  have hsum : ∀ c : Fin d → ℝ, ∑ k, c k • g.col k = g *ᵥ fun k => (c k : ℂ) := fun c => by
    ext i
    simp [Matrix.mulVec, dotProduct, mul_comm]
  constructor
  · rintro ⟨c, hc⟩ k
    rw [hsum] at hc
    rw [← congrFun (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det g).2
      hg.isUnit) hc) k]
    simp
  · intro h
    refine ⟨fun k => (v k).re, ?_⟩
    rw [hsum]
    exact congrArg _ (funext fun k => Complex.ext rfl (h k).symm)

/-- An argument modulo `π` is constant on a preconnected set on which it only changes by real
factors. -/
theorem argument_eq_of_real_mul_on {s : Set ℝ} (hs : IsPreconnected s) {α : ℝ → ℝ}
    (hα : Continuous α) {x : ℝ} (hx : x ∈ s)
    (h : ∀ y ∈ s, ∃ c : ℝ, exp (α y * I) = c * exp (α x * I)) {y : ℝ} (hy : y ∈ s) :
    α y = α x := by
  have := Subtype.preconnectedSpace hs
  have := sub_eq_sub_of_real_mul (X := s) (α := fun z : s => α z) (β := fun _ => α x)
    (hα.comp continuous_subtype_val) continuous_const (fun z => h z z.2) ⟨y, hy⟩ ⟨x, hx⟩
  linarith

end FloerAnalysis.CR
