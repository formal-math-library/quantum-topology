/-
Levels of the corners of a triangle that avoids the points.
-/
import Canon.FloerAnalysis.TriangleLevels

/-!
# Levels along a triangle that avoids the points

For compatible levels the level of the third corner of a `w`-free triangle with multiplicity zero
at all the points is the sum of those of the other two.  For a product of small triangles this is
the relation between the levels of the three top generators of a slide.

## Main results

* `FloerAnalysis.HS.level_eq_of_avoids`: the relation.
-/

noncomputable section

open HeegaardFloer Set

namespace FloerAnalysis.HS

variable {n : ℕ} {Q : MultiDiagram n} {u : Finset Q.Surface}

/-- **Additivity of levels.**  The levels are additive along a triangle that avoids the points. -/
theorem level_eq_of_avoids {i j l : Fin n} (hij : i < j) (hjl : j < l)
    {x : Q.Generator i j} {y : Q.Generator j l} {v : Q.Generator i l}
    (ψ : TriangleClass (torus (range ∘ Q.curve i)) (torus (range ∘ Q.curve j))
      (torus (range ∘ Q.curve l)) x.1 y.1 v.1)
    (hw : IsWFreeTriangle Q.w ψ) (h0 : ∀ p ∈ u, IsTriangleMultiplicity p ψ 0)
    {z : Finset Q.Surface} (hz : z ⊆ u) {A : ∀ i j, Q.Generator i j → ℚ}
    (hA : Q.IsLevelSystem z A) : A i l v = A i j x + A j l y := by
  have h := hA.2 i j l hij hjl x y v ψ hw (fun _ => 0) fun p hp => h0 p (hz hp)
  simp only [Int.cast_zero, Finset.sum_const_zero] at h
  linarith

end FloerAnalysis.HS
