/-
Two boundaries of singular simplices: a constant 4-simplex, and a 3-simplex whose first
barycentric coordinate can be read off its points.
-/
import Canon.Lemmas.AlgebraicTopology.Prism

/-!
# Boundaries of two singular simplices

* `AlgebraicTopology.singularChainBoundary_single_const`: the boundary of the constant singular
  4-simplex at a point is the constant 3-simplex at that point.  So a constant 3-simplex is a
  boundary.
* `AlgebraicTopology.singularChainBoundary_single_ne_zero_of_apply_eq`: a singular 3-simplex `f`
  of a space `X` is not a cycle if some real function `g` on `X` has `g (f t) = 1 + t₀` for all
  barycentric coordinates `t`: the face opposite to the vertex `0` begins at a point where
  `g = 1`, the three other faces at a point where `g = 2`.
-/

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

universe u

variable {X : Type u} [TopologicalSpace X]

/-- The constant singular 4-simplex at a point has the constant 3-simplex as its boundary: its
five faces are equal and their signs alternate. -/
theorem singularChainBoundary_single_const (x : X) :
    singularChainBoundary X 4
        (Finsupp.single (SingularSimplex.ofMap (ContinuousMap.const (stdSimplex ℝ (Fin 5)) x)) 1) =
      Finsupp.single (SingularSimplex.ofMap (ContinuousMap.const (stdSimplex ℝ (Fin 4)) x)) 1 := by
  have hδ : ∀ i : Fin 5, (TopCat.toSSet.obj (TopCat.of X)).δ i
      (SingularSimplex.ofMap (ContinuousMap.const (stdSimplex ℝ (Fin 5)) x)) =
      SingularSimplex.ofMap (ContinuousMap.const (stdSimplex ℝ (Fin 4)) x) := fun i => rfl
  rw [singularChainBoundary_single_succ, Fin.sum_univ_five]
  simp only [hδ]
  simp

/-- A singular 3-simplex `f` is not a cycle if a real function `g` on the space takes the value
`1 + t₀` at the point `f t`, for all barycentric coordinates `t`: among the first vertices of
the four faces of `f`, only that of the face opposite to the vertex `0` has `g = 1`. -/
theorem singularChainBoundary_single_ne_zero_of_apply_eq (f : C(stdSimplex ℝ (Fin 4), X))
    (g : X → ℝ) (hg : ∀ t : stdSimplex ℝ (Fin 4), g (f t) = 1 + t 0) :
    singularChainBoundary X 3 (Finsupp.single (SingularSimplex.ofMap f) 1) ≠ 0 := by
  classical
  intro h
  have hφ : ∀ i : Fin 4, g (SingularSimplex.toMap
      ((TopCat.toSSet.obj (TopCat.of X)).δ i (SingularSimplex.ofMap f))
        (stdSimplex.vertex 0)) = if i = 0 then 1 else 2 := by
    intro i
    have h1 : SingularSimplex.toMap
        ((TopCat.toSSet.obj (TopCat.of X)).δ i (SingularSimplex.ofMap f))
          (stdSimplex.vertex 0) = f (stdSimplex.vertex (i.succAbove 0)) := by
      rw [SingularSimplex.δ_ofMap, SingularSimplex.toMap_ofMap]
      change f (stdSimplex.map i.succAbove (stdSimplex.vertex 0)) = _
      rw [stdSimplex.map_vertex]
    rw [h1, hg]
    fin_cases i <;> simp [Fin.succAbove] <;> norm_num
  have h2 := congrArg (Finsupp.linearCombination ℤ
    (fun τ : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌ =>
      if g (SingularSimplex.toMap τ (stdSimplex.vertex 0)) = 1 then (1 : ℤ) else 0)) h
  rw [singularChainBoundary_single_succ, map_sum, Fin.sum_univ_four] at h2
  simp [hφ] at h2

end AlgebraicTopology
