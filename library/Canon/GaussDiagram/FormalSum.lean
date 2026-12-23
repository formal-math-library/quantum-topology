import Canon.GaussDiagram.Based
import Mathlib.Algebra.Group.Finsupp

/-!
# Formal sums of based Gauss diagrams

The based Gauss diagrams are the basis of a free abelian group, written `ℤGD` in the literature:
its elements are the finite formal sums of based Gauss diagrams with integer coefficients.

## Main definitions

* `BasedGaussDiagram.ZGD`: the group of formal sums of based Gauss diagrams.
-/

namespace BasedGaussDiagram

/-- The group `ℤGD` of formal sums `n₁ D₁ + ⋯ + n_k D_k` of based Gauss diagrams: a sum has
finitely many terms, its coefficients are integers, and two sums are added coefficient by
coefficient.  It is the free abelian group with basis the set of all based Gauss diagrams.

See more: cdm-vassiliev-book p.383
See more: cdm-vassiliev-book p.383
Convention: the diagram `D`, as a formal sum with one term, is `Finsupp.single D 1`; based Gauss diagrams are taken up to the orientation-preserving homeomorphisms of the circle that fix the basepoint, as `BasedGaussDiagram` records them. -/
abbrev ZGD : Type := BasedGaussDiagram →₀ ℤ

end BasedGaussDiagram
