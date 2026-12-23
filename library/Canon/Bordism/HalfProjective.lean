/-
Half-projective topological quantum field theories.
-/
import Canon.Lemmas.Bordism.Cospan
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Half-projective topological quantum field theories

A half-projective topological quantum field theory with respect to an element `x` of a
commutative ring `R` assigns modules over `R` to closed oriented manifolds and linear maps to
classes of oriented bordisms, as a topological quantum field theory does, but the value of a
gluing of `W₁` and `W₂` is `x ^ μ(W₁, W₂)` times the composite of the values, where `μ(W₁, W₂)`
is the rank of the connecting homomorphism of the Mayer–Vietoris sequence of the gluing from the
first homology of the glued bordism to the zeroth homology of the common end.

## Main definitions

* `BordismB.seamMap W₁ W₂`: the map from the zeroth rational homology of the common end of two
  composable bordisms to the sum of the zeroth homologies of the two bordisms.
* `BordismB.gluingRank W₁ W₂`: the number `μ(W₁, W₂)`, the dimension of the kernel of this map.
* `BordismB.HalfProjectiveTQFT m R x`: the half-projective theories on closed oriented
  `m`-manifolds over `R` with respect to `x`.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace BordismB

variable {m : ℕ} {M N P : ClosedOrientedManifold m}

/-- The map from the zeroth rational homology of the common end `N` of two composable bordisms
`W₁ : M → N` and `W₂ : N → P` to the sum of the zeroth rational homologies of `W₁` and of `W₂`,
induced by the two inclusions of `N`. The zeroth homology of a space is the vector space with
the connected components of the space as a basis, and the map sends a component of `N` to the
pair of the components of `W₁` and of `W₂` that contain it. -/
def seamMap (W₁ : BordismB M N) (W₂ : BordismB N P) :
    (ConnectedComponents N.carrier →₀ ℚ) →ₗ[ℚ]
      (ConnectedComponents W₁.carrier →₀ ℚ) × (ConnectedComponents W₂.carrier →₀ ℚ) :=
  (Finsupp.lmapDomain ℚ ℚ W₁.compOut).prod (Finsupp.lmapDomain ℚ ℚ W₂.compIn)

/-- The number `μ(W₁, W₂)` of two composable bordisms `W₁ : M → N` and `W₂ : N → P`: the rank of
the connecting homomorphism `δ : H₁(X) → H₀(N)` of the Mayer–Vietoris sequence of a gluing `X`
of `W₁` and `W₂` along `N`. The image of `δ` is the kernel of the map
`H₀(N) → H₀(W₁) ⊕ H₀(W₂)` of the two inclusions, and the number is the dimension of this
kernel. -/
def gluingRank (W₁ : BordismB M N) (W₂ : BordismB N P) : ℕ :=
  Module.finrank ℚ (LinearMap.ker (seamMap W₁ W₂))

/-- A **half-projective topological quantum field theory** of dimension `m + 1` over a
commutative ring `R` with respect to an element `x` of `R`. It assigns

* to every closed oriented `m`-manifold `M` a module `obj M` over `R`;
* to every class `f` of oriented bordisms from `M` to `N` a linear map
  `map f : obj M → obj N`.

It satisfies the requirements on a topological quantum field theory, with the functoriality
under composition replaced by a twisted rule:

* the class of the cylinder over `M`, the identity of `M`, goes to the identity of `obj M`;
* for bordisms `W₁ : M → N` and `W₂ : N → P`, the class of the gluing of `W₁` and `W₂` along
  `N` goes to `x ^ μ(W₁, W₂)` times the composite of the map of `W₁` followed by the map of
  `W₂`, where `μ(W₁, W₂)` is the rank of the connecting homomorphism `H₁(X) → H₀(N)` of the
  Mayer–Vietoris sequence of the glued bordism `X`;
* there are isomorphisms `unitIso : R ≅ obj ∅` and
  `tensorIso M N : obj M ⊗ obj N ≅ obj (M ⊔ N)`, natural in the classes of bordisms and
  compatible with the associativity, unit and exchange isomorphisms of the disjoint union and of
  the tensor product of modules, as for a symmetric monoidal functor.

See more: ohtsuki-problems-invariants p.126
Convention: any dimension `m + 1` is allowed, the source's being `m = 2`; the rank of the connecting homomorphism `δ` is the dimension of its image, by exactness the kernel of `H₀(N ∩ M; ℚ) → H₀(M; ℚ) ⊕ H₀(N; ℚ)`, with `H₀` the free module on the connected components; the duality of the modules of `M` and of `M` with the opposite orientation and their finite generation are not fields: they follow from the fields, for every `x`, because the gluings of the zigzag identities have `μ = 0`. -/
structure HalfProjectiveTQFT (m : ℕ) (R : Type) [CommRing R] (x : R) where
  /-- The module of a closed oriented manifold. -/
  obj : ClosedOrientedManifold m → ModuleCat.{0} R
  /-- The linear map of a class of bordisms. -/
  map : ∀ {M N : ClosedOrientedManifold m}, (M ⟶ N) → (obj M ⟶ obj N)
  /-- The class of the cylinder goes to the identity. -/
  map_id : ∀ M : ClosedOrientedManifold m, map (𝟙 M) = 𝟙 (obj M)
  /-- The twisted rule for the composite of two classes of bordisms. -/
  map_comp : ∀ {M N P : ClosedOrientedManifold m} (W₁ : BordismB M N) (W₂ : BordismB N P),
    map ((Hom.mk W₁ : M ⟶ N) ≫ (Hom.mk W₂ : N ⟶ P)) =
      x ^ gluingRank W₁ W₂ • (map (Hom.mk W₁ : M ⟶ N) ≫ map (Hom.mk W₂ : N ⟶ P))
  /-- The isomorphism from the ground ring to the module of the empty manifold. -/
  unitIso : 𝟙_ (ModuleCat.{0} R) ≅ obj (𝟙_ (ClosedOrientedManifold m))
  /-- The isomorphism from the tensor product of the modules of two manifolds to the module of
  their disjoint union. -/
  tensorIso : ∀ M N : ClosedOrientedManifold m, obj M ⊗ obj N ≅ obj (M ⊗ N)
  /-- The isomorphisms `tensorIso` are natural. -/
  tensorIso_natural : ∀ {M N M' N' : ClosedOrientedManifold m} (f : M ⟶ N) (g : M' ⟶ N'),
    (map f ⊗ₘ map g) ≫ (tensorIso N N').hom = (tensorIso M M').hom ≫ map (f ⊗ₘ g)
  /-- The isomorphisms `tensorIso` are compatible with the associativity isomorphisms. -/
  associativity : ∀ M N P : ClosedOrientedManifold m,
    (tensorIso M N).hom ▷ obj P ≫ (tensorIso (M ⊗ N) P).hom ≫ map (α_ M N P).hom =
      (α_ (obj M) (obj N) (obj P)).hom ≫ obj M ◁ (tensorIso N P).hom ≫
        (tensorIso M (N ⊗ P)).hom
  /-- The isomorphisms `unitIso` and `tensorIso` are compatible with the left unit
  isomorphisms. -/
  left_unitality : ∀ M : ClosedOrientedManifold m,
    (λ_ (obj M)).hom = unitIso.hom ▷ obj M ≫ (tensorIso (𝟙_ _) M).hom ≫ map (λ_ M).hom
  /-- The isomorphisms `unitIso` and `tensorIso` are compatible with the right unit
  isomorphisms. -/
  right_unitality : ∀ M : ClosedOrientedManifold m,
    (ρ_ (obj M)).hom = obj M ◁ unitIso.hom ≫ (tensorIso M (𝟙_ _)).hom ≫ map (ρ_ M).hom
  /-- The isomorphisms `tensorIso` are compatible with the exchange isomorphisms. -/
  braided : ∀ M N : ClosedOrientedManifold m,
    (tensorIso M N).hom ≫ map (β_ M N).hom = (β_ (obj M) (obj N)).hom ≫ (tensorIso N M).hom

end BordismB
