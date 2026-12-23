import Canon.AlgebraicGeometry.Perverse.ConstructibleComplex

universe w

open CategoryTheory TopologicalSpace

noncomputable section

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{0}} {s : X ⟶ Spec (.of ℂ)} {k : Type} [Field k]
  [HasDerivedCategory.{w} ((TopCat.of (ComplexPoints X s)).Sheaf (ModuleCat.{0} k))]
  [HasDerivedCategory.{w} ((TopCat.of PUnit.{1}).Sheaf (ModuleCat.{0} k))]

/-- The dualizing complex `ω_X = a^! k` of the space of complex points of `X`, where `a` is its map
to the point. It is defined for a given functor `a^!`, a right adjoint of the derived direct image
`a_!` with proper supports. Any two such functors are isomorphic; whether one exists for every `X`
is left open here.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §5.3, unnumbered (prose). -/
def dualizingComplex (a : TopCat.Sheaf.ExceptionalInverseImage k
    (TopCat.isTerminalPUnit.from (TopCat.of (ComplexPoints X s)))) :
    DerivedCategory ((TopCat.of (ComplexPoints X s)).Sheaf (ModuleCat.{0} k)) :=
  a.functor.obj ((DerivedCategory.singleFunctor _ 0).obj
    ((constantSheaf (Opens.grothendieckTopology _) _).obj (ModuleCat.of k k)))

end AlgebraicGeometry.Scheme
