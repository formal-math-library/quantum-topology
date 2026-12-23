/-
Knot Floer homology detects fibred knots: statement.
-/
import Canon.Grid.Link
import Canon.Grid.SignAssignment
import Canon.Knot.Fibred
import Canon.KnotFloer.HatHomology
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Knot Floer homology detects fibred knots

For a knot `K` in the 3-sphere, the hat knot Floer group in Alexander grading `i` is the direct
sum over the Maslov gradings `d` of the groups `KnotFloer.hatHomology G S u d i` of a grid
diagram `G` of the knot.  Its top non-zero grading is the genus, and the knot is fibred exactly
when the group in that grading is infinite cyclic.

## Main statements

* `KnotFloer.isFibred_iff_top_addEquiv_int`: a knot is fibred if and only if the hat knot Floer
  group in the Alexander grading equal to its genus, the top one, is infinite cyclic.
-/

open scoped Manifold DirectSum

namespace KnotFloer

/-- Let `K` be an oriented knot in the 3-sphere.  Then `K` is presented by some grid diagram,
and every grid diagram `G` presenting `K` has a sign assignment.  For every such diagram, every
sign assignment `S` and every choice `u` of a column of `G`, write `HFK(i)` for the direct sum
over all Maslov gradings `d` of the groups `HFK-hat_d(K, i)` with integer coefficients.  The
genus `g` of `K` is the greatest `i` for which `HFK(i)` is not zero, and `K` is fibred if and
only if the abelian group `HFK(g)` is isomorphic to `ℤ`.

Catalogue: qt-thm-w-knot-floer-homology-detects-fibred-knots-in-the

Convention: `HFK-hat_d(K, i)` is `KnotFloer.hatHomology` of a grid diagram of `K`, for every diagram, sign assignment and column; fibred is `Knot.IsFibred`, by locally trivial bundles whose fibres close up to smooth Seifert surfaces.
First proved or stated (we believe): Ghiggini (2008), Knot Floer homology detects genus-one fibred knots [genus one]; Ni (2007), Knot Floer homology detects fibred knots [general case; with 2008 corrigendum]; Ozsváth, Szabó (2002), Heegaard Floer homology and contact structures [fibred implies infinite cyclic]. -/
theorem isFibred_iff_top_addEquiv_int
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∃ (n : ℕ) (G : Grid.Diagram n), G.Presents K) ∧
      ∀ (n : ℕ) (G : Grid.Diagram n), G.Presents K →
        Nonempty (Grid.SignAssignment n) ∧
          ∀ (S : Grid.SignAssignment n)
            (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c}),
            IsGreatest {i : ℤ | Nontrivial (⨁ d : ℤ, hatHomology G S u (d : ℚ) i)}
                (Knot.genus K : ℤ) ∧
              (Knot.IsFibred K ↔
                Nonempty ((⨁ d : ℤ, hatHomology G S u (d : ℚ) (Knot.genus K : ℤ)) ≃+ ℤ)) :=
  sorry

end KnotFloer
