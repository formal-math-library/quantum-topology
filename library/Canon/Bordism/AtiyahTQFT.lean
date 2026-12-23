/-
Topological quantum field theories given by Atiyah's data: a functor on the cobordism category
with comparison isomorphisms for disjoint unions and for the empty manifold.
-/
import Canon.Bordism.TQFT

/-!
# Topological quantum field theories in the form of Atiyah's axioms

A topological quantum field theory of dimension `n + 1` is given by a functor `Z` from the
category of closed oriented `n`-manifolds and classes of oriented cobordisms to vector spaces,
by isomorphisms `Φ_{M,M'} : Z(M) ⊗ Z(M') → Z(M ⊔ M')` and by an isomorphism `Φ : k → Z(∅)`,
which together make `Z` a symmetric monoidal functor.

* `BordismB.AtiyahTQFT n D`: the theories of dimension `n + 1` with values in a symmetric
  monoidal category `D`, given by these data.

The notion `BordismB.TQFT` of `Canon.Bordism.TQFT` is the same kind of theory with the
comparison isomorphisms held in a symmetric monoidal structure of the functor.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace BordismB

/-- A **topological quantum field theory** of dimension `n + 1` with values in a symmetric
monoidal category `D`, in the form of Atiyah's axioms.  It consists of

* a functor `Z` to `D` from the cobordism category: the category of closed oriented smooth
  `n`-manifolds, whose morphisms are the classes of oriented cobordisms, composed by gluing,
  the identity of `M` being the class of the cylinder over `M`;
* for all closed oriented `n`-manifolds `M` and `M'`, an isomorphism
  `Φ M M' : Z(M) ⊗ Z(M') ≅ Z(M ⊔ M')`;
* an isomorphism `Φ₀ : 𝟙 ≅ Z(∅)` from the unit object of `D`, the ground field `k` for the
  vector spaces over `k`, to the value of `Z` on the empty manifold.

These data are to make `Z` a symmetric monoidal functor, from the cobordism category with the
disjoint union as tensor product, the empty manifold as unit and the classes of the exchange
diffeomorphisms `M ⊔ M' ≃ M' ⊔ M` as symmetry: the isomorphisms `Φ M M'` are natural in `M` and
`M'` and compatible with the associativity isomorphisms of the two categories, `Φ₀` and
`Φ M ∅` give the unit isomorphism `Z(M) ⊗ 𝟙 ≅ Z(M)` of `D`, and `Z` takes the class of the
exchange `M ⊔ M' ≃ M' ⊔ M` to the symmetry `Z(M) ⊗ Z(M') ≅ Z(M') ⊗ Z(M)` of `D`, between the
isomorphisms `Φ`.  This is stated as: a symmetric monoidal structure of the functor `Z` exists
whose tensor comparison isomorphisms are the `Φ M M'` and whose unit isomorphism is `Φ₀`.

See more: juhasz-tqft-via-surgery p.9
See more: juhasz-tqft-via-surgery p.10
See more: carqueville-runkel-introductory-lectures-tqft p.8
Convention: the target is any symmetric monoidal category, the source's case being the vector spaces `ModuleCat k` over a field `k` with unit object `k`; the cobordism category is `BordismB.ClosedOrientedManifold n` with its symmetric monoidal structure, whose cobordisms carry collars of their ends. -/
structure AtiyahTQFT (n : ℕ) (D : Type u) [Category.{v} D] [MonoidalCategory D]
    [SymmetricCategory D] where
  /-- The functor from the cobordism category. -/
  Z : ClosedOrientedManifold n ⥤ D
  /-- The isomorphisms `Z(M) ⊗ Z(M') ≅ Z(M ⊔ M')`. -/
  Φ : ∀ M M' : ClosedOrientedManifold n, Z.obj M ⊗ Z.obj M' ≅ Z.obj (M.sum M')
  /-- The isomorphism from the unit object to the value on the empty manifold. -/
  Φ₀ : 𝟙_ D ≅ Z.obj (ClosedOrientedManifold.empty n)
  /-- The data make `Z` a symmetric monoidal functor. -/
  isSymmetricMonoidal : ∃ _ : Z.Braided,
    (∀ M M' : ClosedOrientedManifold n, Functor.Monoidal.μIso Z M M' = Φ M M') ∧
      Functor.Monoidal.εIso Z = Φ₀

end BordismB
