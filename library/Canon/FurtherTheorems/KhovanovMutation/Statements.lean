/-
Component-preserving mutation of links and the Khovanov theories over the field with two elements:
statements.
-/
import Canon.BarNatan.LinkCode
import Canon.Diagram.Presents
import Canon.Khovanov.Homology
import Canon.Khovanov.Mutation
import Canon.Khovanov.Mutation.ComponentPreserving
import Canon.Khovanov.RankTwoComplex
import Mathlib.Algebra.Field.ZMod

/-!
# Component-preserving mutation and homology over `𝔽₂`

Khovanov homology, Lee homology and the formal Khovanov bracket, all over the field with two
elements, do not change when a link in the 3-sphere is replaced by a component-preserving Conway
mutant (Wehrli).  Each is computed from any diagram of the link.

* `FurtherTheorems.KhovanovMutation.nonempty_homology_linearEquiv`: Khovanov homology.
* `FurtherTheorems.KhovanovMutation.nonempty_leeHomology_iso`: Lee homology.
* `FurtherTheorems.KhovanovMutation.nonempty_formalBracket_homotopyEquiv`: the formal bracket.
-/

open scoped Manifold

namespace FurtherTheorems.KhovanovMutation

open KhovanovB

/-- **Mod 2 Khovanov homology of mutant links.**  If the oriented link `L'` in the 3-sphere is a
component-preserving Conway mutant of the oriented link `L`, then the Khovanov homologies of `L`
and `L'` over `𝔽₂` are isomorphic in every bidegree `(i, j)`.

Catalogue: qt-thm-w-part-khovanov-mutation-invariance-1

See more: wehrli-mutation-invariance-khovanov p.1
Convention: links with any number of components; the homology of a link is that of any of its oriented diagrams, with Khovanov's bidegrees. -/
theorem nonempty_homology_linearEquiv {n : ℕ}
    (L L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (h : Wehrli.IsComponentPreservingMutant L L')
    (D D' : Diagram.PD) (o : D.Orientation) (o' : D'.Orientation)
    (hD : D.IsDiagramOfSphere o L) (hD' : D'.IsDiagramOfSphere o' L') (i j : ℤ) :
    Nonempty (homology (ZMod 2) D o i j ≃ₗ[ZMod 2] homology (ZMod 2) D' o' i j) :=
  sorry

/-- **Mod 2 Lee homology of mutant links.**  If the oriented link `L'` in the 3-sphere is a
component-preserving Conway mutant of the oriented link `L`, then the Lee homologies of `L` and
`L'` over `𝔽₂`, which are the homologies of the cube of smoothings for the Frobenius algebra
`𝔽₂[X]/(X² - 1)`, are isomorphic in every degree `i`.  In the source two dots on a cobordism are
removed for a factor `t`, so that `X² = t`; Khovanov homology is the homology at `t = 0` and Lee
homology that at `t = 1`.

Catalogue: qt-thm-w-part-khovanov-mutation-invariance-2

See more: wehrli-mutation-invariance-khovanov p.1
See more: wehrli-mutation-invariance-khovanov p.5
See more: wehrli-mutation-invariance-khovanov p.7
Convention: the Lee homology over `𝔽₂` of p.7, the value `t = 1` of the theory with `X² = t` (relation (DD) of p.5); links with any number of components; the homology of a link is that of any of its oriented diagrams, for any sign assignment of the cube, which is immaterial over `𝔽₂`. -/
theorem nonempty_leeHomology_iso {n : ℕ}
    (L L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (h : Wehrli.IsComponentPreservingMutant L L')
    (D D' : Diagram.PD) (o : D.Orientation) (o' : D'.Orientation)
    (hD : D.IsDiagramOfSphere o L) (hD' : D'.IsDiagramOfSphere o' L')
    (σ : (Fin D.numCrossings → Bool) → Fin D.numCrossings → ℤ) (hσ : IsSignAssignment D σ)
    (σ' : (Fin D'.numCrossings → Bool) → Fin D'.numCrossings → ℤ) (hσ' : IsSignAssignment D' σ')
    (i : ℤ) :
    Nonempty ((rankTwoComplex (0 : ZMod 2) 1 D o σ hσ).homology i ≅
      (rankTwoComplex (0 : ZMod 2) 1 D' o' σ' hσ').homology i) :=
  sorry

/-- **The formal Khovanov bracket of mutant links.**  If the oriented link `L'` in the 3-sphere is
a component-preserving Conway mutant of the oriented link `L`, then the formal Khovanov brackets of
`L` and `L'`, complexes over the dotted cobordisms modulo the sphere, dot and neck-cutting relations
over `𝔽₂`, are homotopy equivalent by maps of quantum degree zero.

Catalogue: qt-thm-w-part-khovanov-mutation-invariance-3

See more: wehrli-mutation-invariance-khovanov p.1
Convention: links with any number of components; the bracket of a link is that of any of its oriented diagrams, given as tangle diagrams without ends. -/
theorem nonempty_formalBracket_homotopyEquiv {n : ℕ}
    (L L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (h : Wehrli.IsComponentPreservingMutant L L')
    (T T' : BarNatan.OrientedTangleDiagram [])
    (hT : T.toCode.1.IsDiagramOfSphere T.toCode.2 L)
    (hT' : T'.toCode.1.IsDiagramOfSphere T'.toCode.2 L') :
    Nonempty (HomotopyEquiv (Wehrli.formalBracket T) (Wehrli.formalBracket T')) :=
  sorry

end FurtherTheorems.KhovanovMutation
