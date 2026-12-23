import Canon.ClassicalLanglands.DModule.IntermediateExtension
import Canon.LanglandsStatement.Satake.WeightFunctor

/-!
# Intersection cohomology modules of Schubert varieties

When `t^μ` has level `N` the orbit `Gr^μ` lies in the lattice ambient of level `N`, and `IC_μ` is
the intermediate extension of its structure sheaf there.

## Main definitions

* `MatrixRealisation.schubertCell`: the orbit as a subset of the ambient variety.
* `MatrixRealisation.IsIntersectionCohomology`: being `IC_μ` on the ambient variety of level `N`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands

namespace LanglandsStatement.MatrixRealisation

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X)

/-- The orbit `Gr^l` as a subset of the ambient variety of level `N`: its closure without the
closure of the other `k`-points of the closure of the orbit. -/
def schubertCell (N : ℕ) (l : X →+ ℤ) : Set (ρ.latticeAmbient N k).left :=
  letI := zariskiTopologyPoints (F := loopQuotient k H)
  ρ.schubertVariety P N l \ closure (ρ.levelPoints N (closure (P.arcOrbit l) \ P.arcOrbit l))

variable [CharZero k]

/-- `M` is the intersection cohomology module `IC_l` on the ambient variety of level `N`: `t^l`
has level `N` and `M` is the intermediate extension of the structure sheaf of the orbit `Gr^l`.

See more: zhu-intro-affine-grassmannians p.58
Convention: a left D-module in degree zero on a smooth ambient variety of the part of level `N` of the affine Grassmannian, in place of a perverse sheaf. -/
def IsIntersectionCohomology (N : ℕ) (l : X →+ ℤ) :
    ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))) :=
  fun M => ρ.IsBounded N (P.loopPoint l) ∧
    IsIntermediateExtensionOfStructure (ρ.latticeAmbient N k) (ρ.schubertCell P N l) M

end LanglandsStatement.MatrixRealisation

end
