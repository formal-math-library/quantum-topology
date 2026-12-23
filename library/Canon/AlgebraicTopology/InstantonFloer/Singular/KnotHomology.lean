import Canon.AlgebraicTopology.InstantonFloer.Singular.Moduli
import Canon.AlgebraicTopology.InstantonFloer.Singular.Reduced
import Canon.Topology.Knot.Khovanov.Basic

open Set

namespace Khovanov

namespace PlaneDiagram

variable {D : PlaneDiagram}

/-- Khovanov's `c = 0` cohomology `ℋ^{i,j}(D)` of an oriented diagram `D` with Khovanov cube `Q`
over `ℤ`: the `i`-th cohomology of the degree-`j` summand of `𝒞(D) = 𝒞̄(D)[n₋]{2n₋ - n₊}`, the
cycles of `𝒞^i(D)` of quantum degree `j` modulo `d(𝒞^{i-1}_j(D))`. `𝒞(D)` is
`Q.cubeComplex.orientedComplex D.crossingUnit` (`A = ℤ[X]/(X²)`, `Δ(1) = 1 ⊗ X + X ⊗ 1`,
`𝒞^i = ⊕_{|J| - n₋ = i}`) and the quantum degree is `Khovanov.qGrading` (`q = p + i + n₊ - n₋`,
`p(1) = 1`, `p(X) = -1`).
See more: Khovanov, A categorification of the Jones polynomial, §7.1, unnumbered (152).
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §1.2, unnumbered (Remark).
Catalogue: qt-not-kh-k-kh-i-j-k-notation-for-khovanov-cohomology. -/
abbrev KhovanovCube.bigradedCohomology (Q : D.KhovanovCube ℤ) (i j : ℤ) : Type :=
  ↥(LinearMap.ker ((Q.cubeComplex.orientedComplex D.crossingUnit).d i (i + 1)).hom ⊓
      qGrading ℤ Q.cube.res D.crossingUnit i j) ⧸
    ((qGrading ℤ Q.cube.res D.crossingUnit (i - 1) j).map
      ((Q.cubeComplex.orientedComplex D.crossingUnit).d (i - 1) i).hom).comap
      (LinearMap.ker ((Q.cubeComplex.orientedComplex D.crossingUnit).d i (i + 1)).hom ⊓
        qGrading ℤ Q.cube.res D.crossingUnit i j).subtype

end PlaneDiagram

end Khovanov
