/-
Algebras over the nerve of the n-fold simplex category.
-/
import Canon.InfinityCat.DeltaMonoidal
import Canon.InfinityCat.SymmetricMonoidal
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Algebras in `Δⁿ`-monoidal infinity-categories

For maps `π : O ⟶ N((Δⁿ)ᵒᵖ)` and `p : C ⟶ N((Δⁿ)ᵒᵖ)` we define the simplicial set of
`O`-algebras in `C`.  For `O` the base itself these are the algebras with `n` compatible
multiplications, and for `O` the nerve of the opposite of the category of objects of `Δⁿ` over
`I` they are the iterated bimodules of shape `I`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {n : ℕ}

namespace NDelta

/-- An edge of `N((Δⁿ)ᵒᵖ)` is *inert* if the morphism of `Δⁿ` that it is given by is inert. -/
def IsInertEdge (e : (NDelta.{u} n) _⦋1⦌) : Prop :=
  DeltaN.IsInert (ComposableArrows.hom e).unop

/-- An edge of `N((Δⁿ)ᵒᵖ)` is *active* if the morphism of `Δⁿ` that it is given by is
active. -/
def IsActiveEdge (e : (NDelta.{u} n) _⦋1⦌) : Prop :=
  DeltaN.IsActive (ComposableArrows.hom e).unop

/-- The nerve of the opposite of the category `Δⁿ_{/I}` of objects of `Δⁿ` over `I`. -/
abbrev over (I : Fin n → SimplexCategory) : SSet.{u} :=
  nerve (Over (DeltaN.of.{u} I))ᵒᵖ

/-- The projection from the nerve of the opposite of `Δⁿ_{/I}` to the nerve of the opposite of
`Δⁿ`, which forgets the map to `I`. -/
def overProj (I : Fin n → SimplexCategory) : over.{u} I ⟶ NDelta.{u} n :=
  nerveMap (Over.forget (DeltaN.of.{u} I)).op

end NDelta

variable {O C : SSet.{u}}

/-- A map `A : O ⟶ C` is an *`O`-algebra in `C`*, for maps `π : O ⟶ N((Δⁿ)ᵒᵖ)` and
`p : C ⟶ N((Δⁿ)ᵒᵖ)`, if it is compatible with the two maps to the base and sends every
`π`-coCartesian edge of `O` lying over an inert edge to a `p`-coCartesian edge.

Convention: stated for arbitrary maps to the base, where the source takes generalised operads over it; for the identity of the base these are the algebras with n compatible multiplications, which the source identifies with the algebras for the little n-cubes operad.

See more: haugseng-higher-morita p.60 ; haugseng-higher-morita p.31 -/
def IsDeltaAlg (π : O ⟶ NDelta.{u} n) (p : C ⟶ NDelta.{u} n) (A : O ⟶ C) : Prop :=
  A ≫ p = π ∧ ∀ e : O _⦋1⦌, IsCoCartesianEdge π e → NDelta.IsInertEdge (π.app _ e) →
    IsCoCartesianEdge p (A.app _ e)

/-- The simplicial set of *`O`-algebras in `C`*, for maps `π : O ⟶ N((Δⁿ)ᵒᵖ)` and
`p : C ⟶ N((Δⁿ)ᵒᵖ)`: inside the simplicial set of maps from `O` to `C`, the simplices that lie
in the fibre over the vertex `π` of the map to the simplicial set of maps from `O` to
`N((Δⁿ)ᵒᵖ)` given by composition with `p`, and all of whose vertices are `O`-algebras in `C`. -/
noncomputable def DeltaAlg (π : O ⟶ NDelta.{u} n) (p : C ⟶ NDelta.{u} n) :
    ((ihom O).obj C).Subcomplex :=
  fibre ((ihom O).map p) (homVertexEquiv O (NDelta.{u} n) π) ⊓
    fullSubcomplex ((ihom O).obj C) {x | IsDeltaAlg π p ((homVertexEquiv O C).symm x)}

end InfinityCat
