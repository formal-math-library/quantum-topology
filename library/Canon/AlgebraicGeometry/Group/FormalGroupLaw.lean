import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.Nilpotent.Lemmas

noncomputable section

universe u v

open CategoryTheory

namespace AlgebraicGeometry

variable {R : Type u} [CommRing R]

/-- The formal completion `Ĝ(B) = ker (G(B) → G(B / Nil(B)))` of a commutative group functor `G`
on `R`-algebras at its identity `e`: the points of `G` with values in `B` that reduce to `e` on
`B_red`. For a group scheme of finite presentation these are the points factoring through an
infinitesimal neighbourhood of `e`, i.e. the `B`-points of the formal completion along `e`.
See more: Behrens, Topological automorphic forms, §1.2, unnumbered (p. 6).
Catalogue: ht-def-trivializable-algebraic-group. -/
def formalCompletionAtIdentity (G : CommAlgCat.{u} R ⥤ AddCommGrpCat.{v}) (B : CommAlgCat.{u} R) :
    AddSubgroup (G.obj B) :=
  (G.map (CommAlgCat.ofHom (Ideal.Quotient.mkₐ R (nilradical B)))).hom.ker

/-- A *coordinate* `x` of a commutative group functor `G` at its identity `e`: for every
`R`-algebra `B` a bijection `x_B : Ĝ(B) ≃ Nil(B)` between the formal completion at `e` and the
nilpotent elements of `B`, with `x(e) = 0`, natural in `B`. Equivalently an isomorphism of formal
schemes `Ĝ ≅ Spf R[[x]] = Â¹` vanishing at `e`; a function `x` on a neighbourhood of `e` in a
1-dimensional smooth `G` with `x(e) = 0` and `dx` generating `T_e^* G` induces one.
See more: Behrens, Topological automorphic forms, §1.2, unnumbered (p. 6).
Catalogue: ht-def-trivializable-algebraic-group. -/
structure Coordinate (G : CommAlgCat.{u} R ⥤ AddCommGrpCat.{v}) where
  /-- The bijection `x_B : Ĝ(B) ≃ Nil(B)`. -/
  equiv (B : CommAlgCat.{u} R) : formalCompletionAtIdentity G B ≃ nilradical B
  /-- The coordinate vanishes at the identity: `x(e) = 0`. -/
  equiv_zero (B : CommAlgCat.{u} R) : (equiv B 0 : B) = 0
  /-- Naturality: `x_C(G(φ)(g)) = φ(x_B(g))` for an `R`-algebra map `φ : B → C`. -/
  equiv_naturality {B C : CommAlgCat.{u} R} (φ : B ⟶ C) (g : G.obj B)
    (hg : g ∈ formalCompletionAtIdentity G B)
    (hφg : (G.map φ).hom g ∈ formalCompletionAtIdentity G C) :
    (equiv C ⟨(G.map φ).hom g, hφg⟩ : C) = φ.hom (equiv B ⟨g, hg⟩)

/-- A (1-dimensional commutative algebraic) group `G` over `R` is *trivializable* if it admits a
coordinate at the identity. For `G` smooth of relative dimension one this holds iff the line
bundle `T_e G` over `Spec R` is trivial.
See more: Behrens, Topological automorphic forms, §1.2, unnumbered (p. 6).
Catalogue: ht-def-trivializable-algebraic-group. -/
def IsTrivializable (G : CommAlgCat.{u} R ⥤ AddCommGrpCat.{v}) : Prop :=
  Nonempty (Coordinate G)

namespace Coordinate

variable (R) in
/-- The test algebra `R[x₁, x₂]/(x₁, x₂)ⁿ` of `(n-1)`-jets in two variables, on which the
coefficients of total degree `< n` of `F_G(x₁, x₂)` are read off.
See more: Behrens, Topological automorphic forms, §1.2, unnumbered (p. 6).
Catalogue: ht-con-formal-group-law-of-an-algebraic-group. -/
abbrev jetAlgebra (n : ℕ) : CommAlgCat.{u} R :=
  CommAlgCat.of R (MvPolynomial (Fin 2) R ⧸ MvPolynomial.idealOfVars (Fin 2) R ^ n)

variable (R) in
/-- The class of the variable `x_{i+1}` in `R[x₁, x₂]/(x₁, x₂)ⁿ`, a nilpotent element.
See more: Behrens, Topological automorphic forms, §1.2, unnumbered (p. 6).
Catalogue: ht-con-formal-group-law-of-an-algebraic-group. -/
def jetVar (n : ℕ) (i : Fin 2) : nilradical (jetAlgebra R n) :=
  ⟨Ideal.Quotient.mk _ (MvPolynomial.X i), mem_nilradical.2 <|
    show IsNilpotent (Ideal.Quotient.mk (MvPolynomial.idealOfVars (Fin 2) R ^ n)
      (MvPolynomial.X i)) from ⟨n, by
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) n⟩⟩

variable {G : CommAlgCat.{u} R ⥤ AddCommGrpCat.{v}}

/-- The group law in the coordinate on the universal pair of points: with `gᵢ = x⁻¹(xᵢ)` in
`Ĝ(R[x₁, x₂]/(x₁, x₂)ⁿ)`, the element `x(g₁ + g₂)`, which is `F_G(x₁, x₂)` modulo `(x₁, x₂)ⁿ`.
See more: Behrens, Topological automorphic forms, §1.2, unnumbered (p. 6).
Catalogue: ht-con-formal-group-law-of-an-algebraic-group. -/
def universalSum (x : Coordinate G) (n : ℕ) : nilradical (jetAlgebra R n) :=
  x.equiv _ ((x.equiv _).symm (jetVar R n 0) + (x.equiv _).symm (jetVar R n 1))

/-- The formal group law `F_G(x₁, x₂) ∈ R[[x₁, x₂]]` of a trivializable group `G` in the
coordinate `x`: the group law `G × G → G` expressed in `x`, `x(g₁ + g₂) = F_G(x(g₁), x(g₂))`.
Its coefficient at a monomial `m` of total degree `d` is the coefficient of `m` in (any lift of)
`x(g₁ + g₂) ∈ R[x₁, x₂]/(x₁, x₂)^(d+1)`, as in `MvPowerSeries.toAdicCompletionInv`. That it is a
formal group law (unitality, associativity, commutativity of `G`) is the catalogued result.
See more: Behrens, Topological automorphic forms, §1.2, unnumbered (p. 6).
Catalogue: ht-con-formal-group-law-of-an-algebraic-group. -/
def formalGroupLaw (x : Coordinate G) : MvPowerSeries (Fin 2) R := fun m =>
  MvPolynomial.coeff m (Quotient.out ((x.universalSum (Finsupp.degree m + 1) :
    jetAlgebra R (Finsupp.degree m + 1)) :
      MvPolynomial (Fin 2) R ⧸ MvPolynomial.idealOfVars (Fin 2) R ^ (Finsupp.degree m + 1)))

end Coordinate

end AlgebraicGeometry
