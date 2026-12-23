import Canon.AlgebraicGeometry.Toric.Polytope
import Canon.Lemmas.ComplementaryLemmas.Toric.ProjectiveLines

/-!
# The toric variety of the square, the octahedron and their analogues

## Main results

* `exists_isLimit_toricVarietyOfPolytope`: the toric variety of the cross-polytope of dimension `d`,
  the convex hull of the unit vectors and their negatives, is a product of `d` projective lines.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComplementaryLemmas.Toric

/-- **The toric variety of the cross-polytope** of dimension `d` is a product of `d` projective
lines over `k`. -/
theorem exists_isLimit_toricVarietyOfPolytope (k : Type u) [Field k] (d : ℕ) :
    ∃ (s : Set.toricVarietyOfPolytope k (convexHull ℝ (Set.range (fun i => Pi.single i (1 : ℝ)) ∪
        Set.range fun i => -Pi.single i (1 : ℝ) : Set (Fin d → ℝ))) ⟶ Spec (.of k))
      (π : Fin d → (Over.mk s ⟶ projectiveLine k)), Nonempty (IsLimit (Fan.mk _ π)) :=
  ⟨_, exists_isLimit_projectiveLines k fun s => forall_mem_crossPolytope_iff s.1 s.2⟩

end ComplementaryLemmas.Toric
