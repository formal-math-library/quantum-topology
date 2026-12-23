/-
Statement of the Goussarov–Habiro theorem on Vassiliev equivalence of knots.
-/
import Canon.Clasper.Vassiliev
import Canon.Clasper.CMove
import Canon.Braid.Closure
import Canon.Braid.Pure
import Canon.Knot.Sphere
import Canon.Knot.SmoothAmbient
import Canon.Manifold.Orientation.Sphere
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Data.List.TFAE

open scoped Manifold ContDiff

namespace Clasper

namespace Link

/-- **Goussarov–Habiro theorem** (Habiro, Theorem 1.1). For two knots `γ` and `γ'` in the
3-sphere, that is two links with one circle component and no arcs (their pattern `P` has no end
points), and `k ≥ 0` the following are equivalent:

1. `γ` and `γ'` are `V_k`-equivalent;
2. `γ` and `γ'` are joined by a finite sequence of knots in which any two consecutive ones are
   ambient isotopic to the closures of braids `β` and `β c`, for some `n ≥ 1`, some braid `β` on
   `n` strands and some `c` in the `(k + 1)`-st term of the lower central series of the pure
   braid group on `n` strands, the first term being the pure braid group itself;
3. `γ'` is obtained from `γ` by a finite sequence of ambient isotopies and simple
   `C_{k+1}`-moves.

Catalogue: qt-thm-goussarov-habiro-clasper-surgery-characterization-of-vassili
Convention: the moves in the last condition have index `k + 1`, as in Theorem 6.18 of the source; its introduction prints `C_k`.
First proved or stated (we believe): Stanford (1996), Braid commutators and Vassiliev invariants [(2)⇒(1)]; Stanford (1998), Vassiliev invariants and knots modulo pure braid subgroups [(1)⇒(2)]; Habiro (2000), Claspers and finite type invariants of links [(1)⇔(3), similar result independently by Goussarov]. -/
theorem vEquivalent_tfae (k : ℕ)
    {P : Fin 0 × Bool → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (γ γ' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) P 1) :
    List.TFAE [
      γ.VEquivalent (Manifold.sphereOrientation 3) k γ',
      Relation.ReflTransGen
        (fun K K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) P 1 =>
          ∃ (n : ℕ) (β c : Braid.BraidGroup n)
            (L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
            1 ≤ n ∧ c ∈ (Braid.PureBraidGroup n).lowerCentralSeries k ∧
              Braid.IsClosure β L ∧ Braid.IsClosure (β * c) L' ∧
              Knot.SmoothAmbientIsotopic (𝓡 3) (L.toSphere 0) (K.toFun 0) ∧
              Knot.SmoothAmbientIsotopic (𝓡 3) (L'.toSphere 0) (K'.toFun 0)) γ γ',
      Relation.ReflTransGen
        (fun γ₁ γ₂ : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) P 1 =>
          γ₁.IsSimpleCMove (Manifold.sphereOrientation 3) (k + 1) γ₂ ∨ γ₁.Equivalent γ₂)
        γ γ'] := sorry

end Link

end Clasper
