/-
Monoidal infinity-categories over the nerve of the n-fold simplex category.
-/
import Canon.InfinityCat.CoCartesian
import Canon.InfinityCat.Equivalence
import Canon.InfinityCat.NDelta
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# `Δⁿ`-monoidal infinity-categories

The infinity-categories with `n` compatible tensor products, given as coCartesian fibrations
over the nerve `NDelta n` of the opposite of the `n`-fold product `Δⁿ` of the simplex category
that satisfy the Segal condition, with the inert, active and cellular morphisms and the cells
of `Δⁿ`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits

namespace InfinityCat

/-- A morphism of the simplex category is *inert* if it is the inclusion of a sub-interval: it
sends `i` to `f 0 + i`. -/
def IsInertMap {a b : SimplexCategory} (f : a ⟶ b) : Prop :=
  ∀ i : Fin (a.len + 1), (f.toOrderHom i : ℕ) = (f.toOrderHom 0 : ℕ) + i

/-- A morphism of the simplex category is *active* if it preserves the least and the greatest
element. -/
def IsActiveMap {a b : SimplexCategory} (f : a ⟶ b) : Prop :=
  f.toOrderHom 0 = 0 ∧ f.toOrderHom (Fin.last _) = Fin.last _

/-- A morphism of the simplex category is *cellular* if consecutive elements are sent to equal
or consecutive elements. -/
def IsCellularMap {a b : SimplexCategory} (f : a ⟶ b) : Prop :=
  ∀ i : Fin a.len, (f.toOrderHom i.succ : ℕ) ≤ (f.toOrderHom i.castSucc : ℕ) + 1

namespace DeltaN

variable {n : ℕ}

/-- The functor from the `n`-fold product of the simplex category to `Δⁿ` that lifts the
objects; it is an equivalence of categories, and the identity on morphisms. -/
def lift (n : ℕ) : (Fin n → SimplexCategory) ⥤ DeltaN.{u} n where
  obj := of
  map f := f

/-- A morphism of `Δⁿ` is *inert* if each of its components is the inclusion of a
sub-interval. -/
def IsInert {X Y : DeltaN.{u} n} (f : X ⟶ Y) : Prop := ∀ k, IsInertMap (f k)

/-- A morphism of `Δⁿ` is *active* if each of its components preserves the least and the
greatest element. -/
def IsActive {X Y : DeltaN.{u} n} (f : X ⟶ Y) : Prop := ∀ k, IsActiveMap (f k)

/-- A morphism of `Δⁿ` is *cellular* if each of its components sends consecutive elements to
equal or consecutive elements. -/
def IsCellular {X Y : DeltaN.{u} n} (f : X ⟶ Y) : Prop := ∀ k, IsCellularMap (f k)

/-- The corolla `Cₙ = ([1], …, [1])` of `Δⁿ`. -/
def corolla (n : ℕ) : DeltaN.{u} n := of fun _ => ⦋1⦌

/-- A cell of the object `I = ([i₁], …, [iₙ])`: in each coordinate `k` one of the `iₖ`
elementary intervals `{j, j + 1}` of `[iₖ]`. -/
abbrev Cell (I : Fin n → SimplexCategory) : Type := ∀ k, Fin (I k).len

/-- The inert morphism from the corolla to `I` that picks out a cell of `I`. -/
def cellHom (I : Fin n → SimplexCategory) (c : Cell I) : corolla.{u} n ⟶ of I :=
  fun k => SimplexCategory.mkOfSucc (c k)

end DeltaN

namespace NDelta

variable {n : ℕ}

/-- The vertex of `NDelta n` given by a family of objects of the simplex category. -/
def pt (I : Fin n → SimplexCategory) : (NDelta.{u} n) _⦋0⦌ :=
  nerveEquiv.symm (op (DeltaN.of I))

/-- The vertex of `NDelta n` given by the corolla `([1], …, [1])`. -/
def corolla (n : ℕ) : (NDelta.{u} n) _⦋0⦌ := nerveEquiv.symm (op (DeltaN.corolla n))

/-- The edge of `NDelta n` from `I` to the corolla given by a cell of `I`. -/
def cellEdge (I : Fin n → SimplexCategory) (c : DeltaN.Cell I) :
    SSet.Edge (pt.{u} I) (corolla n) :=
  nerve.edgeMk (DeltaN.cellHom.{u} I c).op

end NDelta

variable {C : SSet.{u}}

/-- A map `p : C ⟶ N((Δⁿ)ᵒᵖ)` of simplicial sets is a *`Δⁿ`-monoidal infinity-category*, an
infinity-category with `n` compatible tensor products, if it is a coCartesian fibration and,
for every object `I = ([i₁], …, [iₙ])`, the edges from `I` to the corolla `([1], …, [1])` given
by the cells of `I` have associated functors, from the fibre of `p` over `I` to the fibre over
the corolla, whose product is an equivalence from the fibre over `I` to the product of copies
of the fibre over the corolla indexed by the cells of `I`.

Convention: the base is the nerve of the opposite of the n-fold product of the simplex category, in the universe of C; an edge from I to J is a morphism from J to I. The source identifies these objects with the infinity-categories that are monoidal for the little n-cubes operad.

See more: haugseng-higher-morita p.57 ; haugseng-higher-morita p.30 -/
class IsDeltaMonoidal (n : ℕ) (p : C ⟶ NDelta.{u} n) : Prop where
  /-- The map is a coCartesian fibration. -/
  isCoCartesianFibration : IsCoCartesianFibration p
  /-- The Segal condition: the functors associated to the cell edges exhibit the fibre over `I`
  as equivalent to the product of copies of the fibre over the corolla. -/
  segal : ∀ I : Fin n → SimplexCategory,
    ∃ F : DeltaN.Cell I → ((fibre p (NDelta.pt I) : SSet.{u}) ⟶ fibre p (NDelta.corolla n)),
      (∀ c, IsAssociatedFunctor p (NDelta.cellEdge I c) (F c)) ∧ IsEquivalence (Pi.lift F)

/-- The underlying infinity-category of a `Δⁿ`-monoidal infinity-category
`p : C ⟶ N((Δⁿ)ᵒᵖ)`: the fibre of `p` over the corolla `([1], …, [1])`.

See more: gaitsgory-rozenblyum-vol1 p.72
Convention: a functor from `Δᵒᵖ` is given by the coCartesian fibration that classifies it, whose value at `[1]` is this fibre; the same fibre is taken for every number `n` of tensor products and for any map `p`. -/
abbrev deltaUnderlying (n : ℕ) (p : C ⟶ NDelta.{u} n) : C.Subcomplex :=
  fibre p (NDelta.corolla n)

end InfinityCat
