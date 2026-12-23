import Canon.AlgebraicGeometry.Perverse.Mixed
import Canon.AlgebraicGeometry.WeilConjectures.Weight
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

universe v₁ u₁ u v

open CategoryTheory Polynomial

namespace AlgebraicGeometry.Scheme

/-- The étale `X`-schemes `u : U → X` with `U` affine and connected (nonempty): the objects of the
index category `S_X`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, Remark 5.2.3, unnumbered.
Catalogue: rt-def-index-category-s-x-affine-connected-tale-x-schemes. -/
def affineConnectedEtale (X : Scheme.{u}) : ObjectProperty X.Etale :=
  fun U ↦ IsAffine U.left ∧ ConnectedSpace U.left

/-- The index category `S_X`: étale `X`-schemes `U` with `U` affine and connected, with
`X`-morphisms between them; the full subcategory of the small étale site `X.Etale`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, Remark 5.2.3, unnumbered.
Catalogue: rt-def-index-category-s-x-affine-connected-tale-x-schemes. -/
abbrev AffineConnectedEtale (X : Scheme.{u}) :=
  X.affineConnectedEtale.FullSubcategory

end AlgebraicGeometry.Scheme

/-- A finite-dimensional `E`-space `V` with an arbitrary linear automorphism, the geometric
Frobenius `F_{q^n} = φ^{-n}` (`φ(x) = x^q`), for `k = F_q` a finite field and `k_n = F_{q^n}` its
degree-`n` extension. This is an arbitrary action of `ℤ`, the Weil group `W(k̄ / k_n)`, through
the geometric Frobenius; continuity is not recorded. A continuous action of `Gal(k̄ / k_n)` gives
such a module. For `E = Q̄_ℓ` this is `H^i(Y, u^*K)` computed from a model of `u : Y → X` over
`F_{q^n}` (`FrobeniusCohomology.modelCohomology`).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 5.1.12.
Catalogue: rt-def-weights-h-i-finite-type-morphism-u-y-x. -/
structure FrobeniusModule (k : Type u) [Field k] [Fintype k] (E : Type v) [Field E] [CharZero E]
    [IsAlgClosed E] where
  /-- The underlying space, `H^i(Y, u^*K)`. -/
  V : Type v
  /-- The additive group structure of `V`. -/
  [addCommGroup : AddCommGroup V]
  /-- The `E`-vector space structure of `V`. -/
  [module : Module E V]
  /-- `V` is finite-dimensional over `E`. -/
  [finiteDimensional : FiniteDimensional E V]
  /-- The degree `n ≥ 1` of the field of definition `F_{q^n}` of the model. -/
  degree : ℕ+
  /-- The action of the geometric Frobenius `F_{q^n}`, the generator of the Weil group
  `W(k̄ / k_n) ≅ ℤ`. -/
  frobenius : V ≃ₗ[E] V

namespace FrobeniusModule

attribute [instance] addCommGroup module finiteDimensional

variable {k : Type u} [Field k] [Fintype k] {E : Type v} [Field E] [CharZero E] [IsAlgClosed E]

/-- The restriction of `M` to the finite-index subgroup `W(k̄ / k_{nm}) ⊆ W(k̄ / k_n)`: the
same space, degree `n * m`, and Frobenius `F_{q^{nm}} = (F_{q^n})^m`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 5.1.12.
Catalogue: rt-def-weights-h-i-finite-type-morphism-u-y-x. -/
def restrict (M : FrobeniusModule k E) (m : ℕ+) : FrobeniusModule k E where
  V := M.V
  degree := M.degree * m
  frobenius := M.frobenius ^ (m : ℕ)

/-- An isomorphism `M ≅ N`: the degrees agree, and a linear isomorphism `M.V ≃ N.V` intertwines
the geometric Frobenii. Two models of `H^i(Y, u^*K)` are related by such an isomorphism after
restriction to a common `F_{q^{nm}}`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 5.1.12.
Catalogue: rt-def-weights-h-i-finite-type-morphism-u-y-x. -/
structure Iso (M N : FrobeniusModule k E) where
  /-- The models are defined over the same field `F_{q^n}`. -/
  degree_eq : M.degree = N.degree
  /-- The underlying linear isomorphism. -/
  toLinearEquiv : M.V ≃ₗ[E] N.V
  /-- It intertwines the geometric Frobenii. -/
  map_frobenius : ∀ v, toLinearEquiv (M.frobenius v) = N.frobenius (toLinearEquiv v)

/-- The weights of `M` (of `H^i(Y, K)`): the integers `w` such that some eigenvalue `α` of the
geometric Frobenius `F_{q^n}` is a Weil number of weight `w` relative to `q^n`, `q = |k|`
(`IsWeilNumber`): `α` is algebraic and all its complex conjugates (the complex roots of its
minimal polynomial over `ℚ`) have absolute value `(q^n)^{w/2}`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 5.1.12.
Catalogue: rt-def-weights-h-i-finite-type-morphism-u-y-x. -/
def weights (M : FrobeniusModule k E) : Set ℤ :=
  {w | ∃ α : E, Module.End.HasEigenvalue (M.frobenius : Module.End E M.V) α ∧
    IsWeilNumber (Fintype.card k ^ (M.degree : ℕ)) w α}

end FrobeniusModule

open AlgebraicGeometry Limits

set_option linter.checkUnivs false in
/-- The geometric layer of 5.1.12, as a parameter: an `ℓ`-adic cohomology formalism over the
finite field `k = F_q` with coefficients in `E`. It consists of a pullback–tensor formalism
`X ↦ D(X)` on schemes (a category of constructible complexes of the kind `D^b_c`), and, for
every finite extension `L = F_{q^n}` of `k`, every `L`-scheme `s : Y → Spec L` and every
`K ∈ D(Y)`, the cohomology `H^i(Y ⊗_L k̄, K)` with its geometric Frobenius `F_{q^n}`, a
`FrobeniusModule` of degree `n = [L : k]`. Base change to a finite extension `L'` of `L`
(`Y' = Y ×_{Spec L} Spec L'`, with `K` pulled back to `Y'`) is sent to the restriction to
`W(k̄ / L')`: the two modules are isomorphic (`FrobeniusModule.Iso`). The cohomology is
transported along isomorphisms: an isomorphism `e : Y ≅ Y'` of `L`-schemes and an isomorphism
`(e.hom)^*K' ≅ K` give `H^i(Y, K) ≅ H^i(Y', K')`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 5.1.11–5.1.12.
Catalogue: rt-def-weights-h-i-finite-type-morphism-u-y-x. -/
structure FrobeniusCohomology (k : Type u) [Field k] [Fintype k] (E : Type v) [Field E]
    [CharZero E] [IsAlgClosed E] where
  /-- `X ↦ D(X)` with its inverse images `f^*` (for mixed complexes, `D^b_m(X, Q̄_ℓ)`). -/
  formalism : CategoryTheory.PullbackTensorFormalism.{v₁, u₁} Scheme.{u}
  /-- `H^i(Y ⊗_L k̄, K)` with the geometric Frobenius `F_{|L|}`, for `Y` over `L`. -/
  cohomology (L : Type u) [Field L] [Fintype L] [Algebra k L] {Y : Scheme.{u}}
    (s : Y ⟶ Spec (CommRingCat.of L)) (K : formalism.Fiber Y) (i : ℤ) : FrobeniusModule k E
  /-- A model over `L = F_{q^n}` has degree `n = [L : k]`. -/
  degree_cohomology (L : Type u) [Field L] [Fintype L] [Algebra k L] {Y : Scheme.{u}}
    (s : Y ⟶ Spec (CommRingCat.of L)) (K : formalism.Fiber Y) (i : ℤ) :
    ((cohomology L s K i).degree : ℕ) = Module.finrank k L
  /-- Base change to `L'` is sent to `FrobeniusModule.restrict`. -/
  cohomology_baseChange (L L' : Type u) [Field L] [Fintype L] [Algebra k L] [Field L']
    [Fintype L'] [Algebra k L'] [Algebra L L'] [IsScalarTower k L L'] {Y : Scheme.{u}}
    (s : Y ⟶ Spec (CommRingCat.of L)) (K : formalism.Fiber Y) (i : ℤ) :
    ∃ m : ℕ+, Nonempty (FrobeniusModule.Iso
      (cohomology L' (pullback.snd s (Spec.map (CommRingCat.ofHom (algebraMap L L'))))
        ((formalism.inverseImage
          (pullback.fst s (Spec.map (CommRingCat.ofHom (algebraMap L L'))))).obj K) i)
      ((cohomology L s K i).restrict m))
  /-- Transport of structure: an isomorphism `e : Y ≅ Y'` of `L`-schemes and an isomorphism
  `(e.hom)^*K' ≅ K` in `D(Y)` give an isomorphism `H^i(Y, K) ≅ H^i(Y', K')`. -/
  cohomology_iso (L : Type u) [Field L] [Fintype L] [Algebra k L] {Y Y' : Scheme.{u}}
    (s : Y ⟶ Spec (CommRingCat.of L)) (s' : Y' ⟶ Spec (CommRingCat.of L)) (e : Y ≅ Y')
    (he : e.hom ≫ s' = s) (K : formalism.Fiber Y) (K' : formalism.Fiber Y')
    (φ : (formalism.inverseImage e.hom).obj K' ≅ K) (i : ℤ) :
    Nonempty (FrobeniusModule.Iso (cohomology L s K i) (cohomology L s' K' i))

namespace FrobeniusCohomology

variable {k : Type u} [Field k] [Fintype k] {E : Type v} [Field E] [CharZero E] [IsAlgClosed E]

/-- `H^i(Y, u^*K)` computed from a model: for `X_o` over `k = F_q` (`sX : X_o → Spec k`),
`K_o ∈ D(X_o)`, a finite extension `L = F_{q^n}` of `k` and a model
`u_L : Y_L → X_o ⊗_k L` of `u : Y → X` over `L`, the `FrobeniusModule`
`H^i(Y_L ⊗_L k̄, u_L^*K)` of degree `n`, where `K` is pulled back along `Y_L → X_o ⊗_k L → X_o`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 5.1.12.
Catalogue: rt-def-weights-h-i-finite-type-morphism-u-y-x. -/
noncomputable def modelCohomology (H : FrobeniusCohomology k E) {X : Scheme.{u}}
    (sX : X ⟶ Spec (CommRingCat.of k)) (K : H.formalism.Fiber X) (L : Type u) [Field L]
    [Fintype L] [Algebra k L] {Y : Scheme.{u}}
    (u : Y ⟶ pullback sX (Spec.map (CommRingCat.ofHom (algebraMap k L)))) (i : ℤ) :
    FrobeniusModule k E :=
  H.cohomology L (u ≫ pullback.snd _ _)
    ((H.formalism.inverseImage (u ≫ pullback.fst _ _)).obj K) i

/-- The weights of `H^i(Y, K)` for `K_o ∈ D(X_o)` and `u : Y → X` of finite type: the weights
of the `FrobeniusModule` `H^i(Y, u^*K)` of a model `u_L : Y_L → X_o ⊗_k L` of `u` over
`L = F_{q^n}`. They do not depend on the model: base change is sent to `restrict`, and
isomorphic models have isomorphic cohomology (`FrobeniusCohomology.cohomology_iso`).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 5.1.12.
Catalogue: rt-def-weights-h-i-finite-type-morphism-u-y-x. -/
def weights (H : FrobeniusCohomology k E) {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of k))
    (K : H.formalism.Fiber X) (L : Type u) [Field L] [Fintype L] [Algebra k L] {Y : Scheme.{u}}
    (u : Y ⟶ pullback sX (Spec.map (CommRingCat.ofHom (algebraMap k L)))) (i : ℤ) : Set ℤ :=
  (H.modelCohomology sX K L u i).weights

end FrobeniusCohomology
