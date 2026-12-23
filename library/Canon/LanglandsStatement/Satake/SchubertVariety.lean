/-
Schubert cells and varieties in the lattice ambient varieties.
-/
import Canon.ClassicalLanglands.GrassmannianOrbit
import Canon.LanglandsStatement.Satake.LoopPoint

/-!
# Schubert varieties in the lattice ambient varieties

For a Borel subgroup with a maximal torus of `G` and a cocharacter `l` of the torus, the orbit
`Gr^l = L⁺G t^l` lies in level `N` when `t^l` does, and gives a set of closed points of the
ambient variety of level `N`; its closure is `Gr^{≤l}`.

## Main definitions

* `MatrixRealisation.schubertPoints`, `MatrixRealisation.schubertVariety`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace LanglandsStatement.MatrixRealisation

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X)

/-- The closed point of the ambient of level `N` given by a loop of level `N`. -/
def loopClosedPoint (N : ℕ) (g : LoopGroup k H k) : (ρ.latticeAmbient N k).left :=
  (ρ.loopPoint N g).left.base (IsLocalRing.closedPoint k)

/-- The `k`-points of the Schubert cell `Gr^l = L⁺G t^l` in the piece `Gr^(N)` of the affine
Grassmannian, which is closed in the ambient variety of level `N`: the points of the loops of level
`N` whose class in the affine Grassmannian lies in the orbit. For a connected reductive group and a
level `N` of `t^l` they correspond one to one to the classes in the orbit.

See more: zhu-intro-affine-grassmannians p.24
Convention: `Gr` is the union of pieces `Gr^(N)`, closed in the lattice model, and this is the part `Gr^l ∩ Gr^(N)` of `Gr^l`: all of it at a level `N` of `t^l`, empty below (a default). `l` is dominant in the source; for any other `l` this is, as a default, the orbit of `t^l`, that of its dominant conjugate. -/
def schubertPoints (N : ℕ) (l : X →+ ℤ) : Set (ρ.latticeAmbient N k).left :=
  ρ.loopClosedPoint N ''
    {g : LoopGroup k H k | ρ.IsBounded N g ∧
      loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.arcOrbit l}

/-- The **Schubert variety** `Gr^{≤l}`, the closure of the orbit `Gr^l`, as a closed subset of
the ambient variety of level `N`. For a connected reductive group, dominant `l` and a level of
`t^l` its closed points are the classes of relative position at most `l`.

See more: zhu-intro-affine-grassmannians p.24, zhu-intro-affine-grassmannians p.25
Convention: the underlying set of `Gr^{≤l}`, the closure of the cell, in the lattice model: `Gr^(N)` is closed in the ambient of level `N` and contains `Gr^{≤l}` if `N` is a level of `t^l`, else the value is empty (a default); for `l` not dominant, outside the source's domain, that of its dominant conjugate. -/
def schubertVariety (N : ℕ) (l : X →+ ℤ) : Set (ρ.latticeAmbient N k).left :=
  closure (ρ.schubertPoints P N l)

end LanglandsStatement.MatrixRealisation

end
