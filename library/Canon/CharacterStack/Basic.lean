/-
The character stack of a topological space for an affine group scheme over a field.
-/
import Canon.CharacterStack.Torsor
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.CategoryTheory.FiberedCategory.BasedCategory

/-!
# Character stacks

Let `G = Spec H` be an affine group scheme over a field `k` and let `X` be a topological
space.  For a path-connected `X` with a base point `x`, the homomorphisms from the fundamental
group of `X` at `x` to the points of `G` form a space over `k`, on which `G` acts by
conjugation; the character stack of `X` is the quotient stack of this space by `G`.  For a
general `X` it is the product of the character stacks of the path components of `X`.

A stack over `k` is used through its category of points: the objects are the points with
values in commutative `k`-algebras, and the category comes with the functor to `k`-algebras
that sends a point to the algebra in which it takes its values.

## Main definitions

* `CharacterStack.HomQuotientPoint k H Γ R`: the points with values in `R` of the quotient stack
  by conjugation of the space of homomorphisms from a group `Γ` to `Spec H`.
* `CharacterStack k H X`: the character stack of the space `X`, as a category over the
  category of commutative `k`-algebras.
-/

open CategoryTheory

open scoped TensorProduct

universe u w

noncomputable section

namespace CharacterStack

open AffineGroup

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {R : Type u} [CommRing R] [Algebra k R] {S : Type u} [CommRing S] [Algebra k S]
  {T : Type u} [CommRing T] [Algebra k T] {Γ : Type w} [Group Γ]

/-- The homomorphism `ρ` from a group `Γ` to the points of `G = Spec H` with values in the
functions on a `G`-torsor `P` is **equivariant** for the conjugation action: the map from `P`
to the space of homomorphisms `Γ → G` that it defines sends `p g` to the conjugate
`γ ↦ g⁻¹ * (ρ γ) p * g` of its value at `p`.  The condition is stated for the universal points
`p` of `P` and `g` of `G`, which take their values in `P.carrier ⊗ H` and multiply to the
coaction. -/
def IsConjEquivariant (P : Torsor k H R) (ρ : Γ →* Points k H P.carrier) : Prop :=
  ∀ γ : Γ, Points.map P.coact (ρ γ) =
    (Points.of (Algebra.TensorProduct.includeRight : H →ₐ[k] P.carrier ⊗[k] H))⁻¹ *
      Points.map Algebra.TensorProduct.includeLeft (ρ γ) *
        Points.of (Algebra.TensorProduct.includeRight : H →ₐ[k] P.carrier ⊗[k] H)

/-- A point with values in the commutative `k`-algebra `R` of the quotient stack
`[Hom(Γ, G) / G]`, for a group `Γ` and `G = Spec H` acting by conjugation on the space of
homomorphisms `Γ → G`: a `G`-torsor `P` over `Spec R` with a `G`-equivariant map from `P` to
the space of homomorphisms.  The map is given by the homomorphism from `Γ` to the points of
`G` with values in the functions on `P` that it sends the universal point of `P` to. -/
def HomQuotientPoint (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H]
    (Γ : Type w) [Group Γ] (R : Type u) [CommRing R] [Algebra k R] : Type (max (u + 1) w) :=
  { x : (P : Torsor k H R) × (Γ →* Points k H P.carrier) // IsConjEquivariant x.1 x.2 }

namespace HomQuotientPoint

/-- The torsor of a point of the quotient stack. -/
def torsor (x : HomQuotientPoint k H Γ R) : Torsor k H R :=
  x.1.1

/-- The equivariant map of a point of the quotient stack, as a homomorphism to the points of
the group with values in the functions on the torsor. -/
def rep (x : HomQuotientPoint k H Γ R) : Γ →* Points k H x.torsor.carrier :=
  x.1.2

/-- The algebra map `φ` between the functions on the torsors of the points `x` over `R` and
`y` over `S` of the quotient stack is a **map of points** over the algebra map `f : R → S`:
it is a map of torsors over `f`, and it carries the equivariant map of `x` to that of `y`. -/
def IsHom (f : R →ₐ[k] S) (x : HomQuotientPoint k H Γ R) (y : HomQuotientPoint k H Γ S)
    (φ : x.torsor.carrier →ₐ[k] y.torsor.carrier) : Prop :=
  Torsor.IsHom f x.torsor y.torsor φ ∧ ∀ γ : Γ, Points.map φ (x.rep γ) = y.rep γ

theorem IsHom.id (x : HomQuotientPoint k H Γ R) :
    IsHom (AlgHom.id k R) x x (AlgHom.id k x.torsor.carrier) :=
  ⟨Torsor.IsHom.id _, fun _ => rfl⟩

theorem IsHom.comp {f : R →ₐ[k] S} {f' : S →ₐ[k] T} {x : HomQuotientPoint k H Γ R}
    {y : HomQuotientPoint k H Γ S} {z : HomQuotientPoint k H Γ T}
    {φ : x.torsor.carrier →ₐ[k] y.torsor.carrier} {ψ : y.torsor.carrier →ₐ[k] z.torsor.carrier}
    (hφ : IsHom f x y φ) (hψ : IsHom f' y z ψ) : IsHom (f'.comp f) x z (ψ.comp φ) :=
  ⟨hφ.1.comp hψ.1, fun γ => by rw [Points.map_comp, hφ.2, hψ.2]⟩

end HomQuotientPoint

end CharacterStack

namespace CharacterStack

variable (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H]
  (X : Type w) [TopologicalSpace X]

/-- The objects of the character stack of the space `X`: a commutative `k`-algebra and, for
every path component `c` of `X`, a point with values in it of the quotient by conjugation of
the space of homomorphisms from the fundamental group of `X`, at a base point chosen in `c`,
to the group. -/
def Obj : Type (max (u + 1) w) :=
  (R : CommAlgCat.{u} k) ×
    ∀ c : ZerothHomotopy X, HomQuotientPoint k H (FundamentalGroup X c.out) R

variable {k H X}

/-- The morphisms of the character stack: a map of the base algebras and over it, for every
path component, a map of points of the quotient stack. -/
def Hom (x y : Obj k H X) : Type (max u w) :=
  { p : (x.1 ⟶ y.1) × ∀ c : ZerothHomotopy X,
      (x.2 c).torsor.carrier →ₐ[k] (y.2 c).torsor.carrier //
    ∀ c : ZerothHomotopy X, HomQuotientPoint.IsHom p.1.hom (x.2 c) (y.2 c) (p.2 c) }

instance instCategory : Category (Obj k H X) where
  Hom := Hom
  id x := ⟨(𝟙 x.1, fun _ => AlgHom.id k _), fun _ => HomQuotientPoint.IsHom.id _⟩
  comp φ ψ := ⟨(φ.1.1 ≫ ψ.1.1, fun c => (ψ.1.2 c).comp (φ.1.2 c)),
    fun c => (φ.2 c).comp (ψ.2 c)⟩

end CharacterStack

/-- The **character stack** `Ch_G(X)` of a topological space `X`, for the affine group scheme
`G = Spec H` over the field `k`, given by its category of points over the category of
commutative `k`-algebras.

For a path component `c` of `X` with a base point `x`, the homomorphisms from the fundamental
group `π₁(X, x)` to `G` form a space over `k`: its points with values in `R` are the group
homomorphisms `π₁(X, x) → G(R)`, and `G` acts on it by conjugation.  The character stack of
the component is the quotient stack of this space by `G`: a point with values in `R` is a
`G`-torsor `P` over `Spec R` with a `G`-equivariant map from `P` to the space of
homomorphisms, and a morphism over an algebra map `R → S` is a map of the torsors over it
that is compatible with the maps to the space of homomorphisms.  The character stack of `X`
is the product of these stacks over all path components: an object over `R` is a family,
indexed by the path components, of points with values in `R` of the quotient stacks, and a
morphism over an algebra map is a family of morphisms over it.  For empty `X` the product is
empty and the character stack is a point.
The fundamental group is Mathlib's, in which the product `p * q` is the class of the loop `q`
followed by the loop `p`.

See more: brochier-jordan-snyder-dualizability p.15
See more: bzbj-integrating-quantum-groups p.5
Convention: a stack over k is its category of points in commutative k-algebras with the functor to these algebras; G is any affine group scheme over k, finite type is not asked; torsors are faithfully flat, G acting on the right; base points are chosen by `Quotient.out`, any choice gives an equivalent stack. -/
def CharacterStack (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H]
    (X : Type w) [TopologicalSpace X] :
    BasedCategory.{max u w, max (u + 1) w} (CommAlgCat.{u} k) where
  obj := CharacterStack.Obj k H X
  p :=
    { obj := fun x => x.1
      map := fun {x y} (φ : CharacterStack.Hom x y) => φ.1.1
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
