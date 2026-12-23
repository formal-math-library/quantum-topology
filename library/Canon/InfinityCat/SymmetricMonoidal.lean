import Canon.InfinityCat.CoCartesian
import Canon.InfinityCat.Equivalence
import Canon.InfinityCat.FinPointed
import Canon.InfinityCat.FullSubcomplex
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Symmetric monoidal infinity-categories

A symmetric monoidal infinity-category is a coCartesian fibration over the nerve of the
category of pointed finite sets that satisfies the Segal condition.  We also define symmetric
monoidal functors between two of them and the simplicial set of symmetric monoidal functors.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Limits

namespace InfinityCat

variable {C D : SSet.{u}}

/-- The pointed map `ρ^i` from `{*, 1, …, n}` to `{*, 1}` that sends the point `i` to `1` and
all other points to the base point. -/
def FinPtd.rho (n : ℕ) (i : Fin n) : FinPtd.of.{u} n ⟶ FinPtd.of 1 :=
  fun j => if j = i then some (0 : Fin 1) else none

/-- The pointed map from `{*, 1, …, n}` to `{*, 1}` that sends every point other than the base
point to `1`. -/
def FinPtd.fold (n : ℕ) : FinPtd.of.{u} n ⟶ FinPtd.of 1 :=
  fun _ => some (0 : Fin 1)

/-- The edge of the nerve given by the map `ρ^i` from `{*, 1, …, n}` to `{*, 1}`. -/
def NFin.rho (n : ℕ) (i : Fin n) : SSet.Edge (NFin.pt.{u} n) (NFin.pt 1) :=
  nerve.edgeMk (FinPtd.rho.{u} n i)

/-- The edge of the nerve given by the map from `{*, 1, …, n}` to `{*, 1}` that sends every
point other than the base point to `1`. -/
def NFin.fold (n : ℕ) : SSet.Edge (NFin.pt.{u} n) (NFin.pt 1) :=
  nerve.edgeMk (FinPtd.fold.{u} n)

/-- A map `p : C ⟶ N(Fin_*)` of simplicial sets is a *symmetric monoidal infinity-category* if
it is a coCartesian fibration and, for every natural number `n`, the `n` edges `ρ^i` from
`{*, 1, …, n}` to `{*, 1}` have associated functors, from the fibre of `p` over `{*, 1, …, n}`
to the fibre over `{*, 1}`, whose product is an equivalence from the fibre over
`{*, 1, …, n}` to the `n`-fold product of the fibre over `{*, 1}`.

See more: lurie-ha p.169 -/
class IsSymmetricMonoidal (p : C ⟶ NFin.{u}) : Prop where
  /-- The map is a coCartesian fibration. -/
  isCoCartesianFibration : IsCoCartesianFibration p
  /-- The Segal condition: the functors associated to the edges `ρ^i` exhibit the fibre over
  `{*, 1, …, n}` as equivalent to the `n`-fold product of the fibre over `{*, 1}`. -/
  segal : ∀ n : ℕ, ∃ F : Fin n → ((fibre p (NFin.pt n) : SSet.{u}) ⟶ fibre p (NFin.pt 1)),
    (∀ i, IsAssociatedFunctor p (NFin.rho n i) (F i)) ∧ IsEquivalence (Pi.lift F)

/-- The underlying infinity-category of a symmetric monoidal infinity-category
`p : C ⟶ N(Fin_*)`: the fibre of `p` over the pointed set `{*, 1}`.

See more: lurie-ha p.183 -/
abbrev underlying (p : C ⟶ NFin.{u}) : C.Subcomplex :=
  fibre p (NFin.pt 1)

/-- A map `F : C ⟶ D` is a *symmetric monoidal functor* from `p : C ⟶ N(Fin_*)` to
`q : D ⟶ N(Fin_*)` if it is compatible with the two maps to `N(Fin_*)` and sends
`p`-coCartesian edges to `q`-coCartesian edges.

See more: lurie-ha p.185 -/
def IsSymMonFunctor (p : C ⟶ NFin.{u}) (q : D ⟶ NFin.{u}) (F : C ⟶ D) : Prop :=
  F ≫ q = p ∧ ∀ e : C _⦋1⦌, IsCoCartesianEdge p e → IsCoCartesianEdge q (F.app _ e)

/-- The bijection between the maps `C ⟶ D` of simplicial sets and the vertices of the
simplicial set of maps from `C` to `D`. -/
noncomputable def homVertexEquiv (C D : SSet.{u}) : (C ⟶ D) ≃ ((ihom C).obj D) _⦋0⦌ :=
  SimplicialCategory.homEquiv' C D

/-- The simplicial set of symmetric monoidal functors from `p : C ⟶ N(Fin_*)` to
`q : D ⟶ N(Fin_*)`: inside the simplicial set of maps from `C` to `D`, the simplices that lie
in the fibre over the vertex `p` of the map to the simplicial set of maps from `C` to
`N(Fin_*)` given by composition with `q`, and all of whose vertices are symmetric monoidal
functors.

See more: lurie-ha p.185 -/
noncomputable def FunTensor (p : C ⟶ NFin.{u}) (q : D ⟶ NFin.{u}) :
    ((ihom C).obj D).Subcomplex :=
  fibre ((ihom C).map q) (homVertexEquiv C NFin.{u} p) ⊓
    fullSubcomplex ((ihom C).obj D) {x | IsSymMonFunctor p q ((homVertexEquiv C D).symm x)}

end InfinityCat
