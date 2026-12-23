import Canon.Knot.SeifertMatrix
import Canon.Lemmas.Knot.SeifertForm
import Canon.Lemmas.Surface.TypeCompact
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Seifert matrices of one oriented surface are congruent

Two bases of the first homology of a connected Seifert surface differ by mutually inverse integer
matrices, and the Seifert form is bilinear, so its two matrices are congruent.
-/

open scoped Manifold ContDiff Topology Matrix

noncomputable section

namespace Export

open Knot

/-- Two matrices of the Seifert form of one oriented surface with the link as boundary, pushed off
along the same normal, are congruent by mutually inverse integer matrices, and have one size. -/
theorem exists_congr_of_onSurface {n r r' : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsSeifertMatrix.IsOrientedSurface L F ν) {S : Matrix (Fin r) (Fin r) ℤ}
    {S' : Matrix (Fin r') (Fin r') ℤ} (hS : IsSeifertMatrix.OnSurface F ν S)
    (hS' : IsSeifertMatrix.OnSurface F ν S') :
    r = r' ∧ ∃ (P : Matrix (Fin r) (Fin r') ℤ) (Q : Matrix (Fin r') (Fin r) ℤ),
      P * Q = 1 ∧ Q * P = 1 ∧ S' = Pᵀ * S * P := by
  obtain ⟨⟨g, hType⟩, hint, hedge, hν, hunit, ho⟩ := h
  obtain ⟨x, a, b, hsm, hrep, hA⟩ := hS
  obtain ⟨x', a', b', hsm', hrep', hA'⟩ := hS'
  have : ConnectedSpace F := hType.connectedSpace
  obtain ⟨P, Q, hPQ, hQP, hev⟩ := exists_matrix_eventually_curveLinkingNumber_eq_sum
    (isCompact_iff_compactSpace.2 hType.compactSpace) hint hedge hν hunit
    (fun γ w h1 h2 => (ho γ w h1 h2).1) a b hsm hrep a' b' hsm' hrep'
  refine ⟨?_, P, Q, hPQ, hQP, ?_⟩
  · let e : (Fin r' → ℤ) ≃ₗ[ℤ] (Fin r → ℤ) := Matrix.toLin'OfInv hQP hPQ
    simpa using e.finrank_eq.symm
  obtain ⟨ε, hε, hεA, hεA'⟩ := (hev.and (Filter.Eventually.and hA hA')).exists
  ext i k
  rw [hεA' i k]
  refine (hε i k).trans ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hεA j l]
  rfl

end Export
