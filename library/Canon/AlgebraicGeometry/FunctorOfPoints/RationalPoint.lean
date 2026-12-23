import Canon.AlgebraicGeometry.Moduli.Basic
import Canon.AlgebraicGeometry.Variety.Geometric
import Mathlib.CategoryTheory.Yoneda

universe u v w

open CategoryTheory Opposite

namespace MvPolynomial

variable {k : Type u} {σ : Type v} {ι : Type w} [Field k]

/-- The `k`-rational points (`k`-points) of the affine variety `X ⊆ 𝔸ⁿ_k` cut out by a system of
polynomial equations `fᵢ = 0`, `fᵢ ∈ k[x_σ]`, that is of `X = Spec k[x_σ]/(fᵢ)`: the tuples
`a ∈ k^σ` with `fᵢ(a) = 0` for every `i`.

Original citation: Poonen, Rational Points on Varieties, §2.3.1.
See more: Poonen, Lectures on rational points on curves (2006), §1.1, after Definition 1.1.1;
Definition 1.2.4.
Catalogue: nt-def-k-rational-point. -/
def rationalPoints (f : ι → MvPolynomial σ k) : Set (σ → k) :=
  {a | ∀ i, eval a (f i) = 0}

/-- Membership in `rationalPoints f` unfolds to the system of equations `fᵢ(a) = 0`.

Original citation: Poonen, Rational Points on Varieties, §2.3.1.
See more: Poonen, Lectures on rational points on curves (2006), §1.1, after Definition 1.1.1;
Definition 1.2.4.
Catalogue: nt-def-k-rational-point. -/
@[simp]
lemma mem_rationalPoints {f : ι → MvPolynomial σ k} {a : σ → k} :
    a ∈ rationalPoints f ↔ ∀ i, eval a (f i) = 0 :=
  Iff.rfl

end MvPolynomial

namespace AlgebraicGeometry

variable {S : Scheme.{u}}

/-- Let `F : Schemes_Sᵒᵖ → Sets` be a functor. An `S`-scheme `M` together with a natural
transformation `ι : F → h_M` is a coarse moduli space for `F` if:
(i) for every `S`-scheme `M'` and every morphism `φ : F → h_{M'}` there is a unique
`S`-morphism `g : M → M'` (inducing `h_g : h_M → h_{M'}`) with `φ = ι ≫ h_g`;
(ii) for the fields `k` and morphisms specified in the standard definition, the map on points given by `ι`
is a bijection.

Original citation: Poonen, Rational Points on Varieties, Definition 2.3.7.
See more: Hoskins, Moduli problems and geometric invariant theory, Definition 2.24; Edidin, Notes on
the construction of the moduli space of curves, arXiv:math/9805101, Definition 1.2.
Catalogue: nt-def-coarse-moduli-space-2. -/
structure IsCoarseModuliSpace (F : (Over S)ᵒᵖ ⥤ Type u) (M : Over S) (ι : F ⟶ yoneda.obj M) :
    Prop where
  /-- Condition (i): every `φ : F ⟶ h_{M'}` factors as `ι ≫ h_g` for a unique `g : M ⟶ M'`. -/
  existsUnique_factor (M' : Over S) (φ : F ⟶ yoneda.obj M') :
    ∃! g : M ⟶ M', ι ≫ yoneda.map g = φ
  /-- Condition (ii): `ι` is bijective on `Spec k`-points for `k` algebraically closed. -/
  bijective_app (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (.of k) ⟶ S) :
    Function.Bijective (ι.app (op (Over.mk s)))

end AlgebraicGeometry
