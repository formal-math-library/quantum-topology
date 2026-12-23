import Canon.AlgebraicTopology.Quasicategory.TwoCategory.Adjunction
import Canon.AlgebraicTopology.Quasicategory.Operad.Algebra
import Canon.InfinityCat.CoherentNerve
import Canon.RingTheory.Poisson.DeformationQuantization
import Mathlib.RingTheory.GradedAlgebra.Basic

universe w v u

open CategoryTheory Bicategory Simplicial

namespace CategoryTheory.SimplicialCategory.QuasiPseudofunctor

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  {D : Type w} [Category.{v} D] [SimplicialCategory D]

/-- The image `F(α) : F(s) → F(s')` of a 1-morphism `α : s → s'` under a simplicial
functor.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Appendix Introduction,
§1.5, p. 422.
Catalogue: rt-def-right-left-adjointable-functor-categories-subcategories-func. -/
noncomputable def mapHom (F : EnrichedFunctor SSet.{v} C D) {x y : C} (α : x ⟶ y) :
    F.obj x ⟶ F.obj y :=
  (CoherentNerve.underlying F).map α

/-- `F : S → T` is *right-adjointable*: for every 1-morphism `α : s → s'` of `S`, the
1-morphism `F(α)` admits a right adjoint in `T^{ordn}`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Appendix Introduction,
§1.5, p. 422.
Catalogue: rt-def-right-left-adjointable-functor-categories-subcategories-func. -/
def IsRightAdjointable (F : EnrichedFunctor SSet.{v} C D) : Prop :=
  ∀ ⦃x y : C⦄ (α : x ⟶ y),
    Bicategory.IsLeftAdjoint (B := HomotopyBicategory.{v} D) (a := F.obj x) (b := F.obj y)
      (mapHom F α)

/-- `F : S → T` is *left-adjointable*: for every 1-morphism `α : s → s'` of `S`, the
1-morphism `F(α)` admits a left adjoint in `T^{ordn}`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Appendix Introduction,
§1.5, p. 422.
Catalogue: rt-def-right-left-adjointable-functor-categories-subcategories-func. -/
def IsLeftAdjointable (F : EnrichedFunctor SSet.{v} C D) : Prop :=
  ∀ ⦃x y : C⦄ (α : x ⟶ y),
    Bicategory.IsRightAdjoint (B := HomotopyBicategory.{v} D) (a := F.obj y) (b := F.obj x)
      (mapHom F α)

variable (C D)

/-- `Funct(S, T)^{right-lax}_R ⊂ Funct(S, T)^{right-lax}`: the full subcategory of the
*left*-adjointable functors (the 1-morphisms `F(α)` are right adjoints). It is carried by its
class of objects. An (∞,2)-category is here a simplicial category with quasi-categories as mapping
objects, and a functor is a simplicial functor, so it respects identities and composition; when `S`
is cofibrant, every functor from `S` to `T` is equivalent to such a one.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Appendix Introduction,
§1.5, p. 422.
Catalogue: rt-def-right-left-adjointable-functor-categories-subcategories-func. -/
def functRightLaxR : Set (EnrichedFunctor SSet.{v} C D) := {F | IsLeftAdjointable F}

/-- `Funct(S, T)^{left-lax}_L ⊂ Funct(S, T)^{left-lax}`: the full subcategory of the
*right*-adjointable functors (the 1-morphisms `F(α)` are left adjoints). It is carried by its
class of objects, which are simplicial functors as in `functRightLaxR`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Appendix Introduction,
§1.5, p. 422.
Catalogue: rt-def-right-left-adjointable-functor-categories-subcategories-func. -/
def functLeftLaxL : Set (EnrichedFunctor SSet.{v} C D) := {F | IsRightAdjointable F}

end CategoryTheory.SimplicialCategory.QuasiPseudofunctor

/-- The Poisson algebra `H^*(A)` of an `E_3`-algebra `A`, unsheared: the output of the construction
for `n = 3`. (The source says `n > 1`, but the `E_n` bracket has cohomological degree, hence weight,
`1 - n`, which is `-2` only for `n = 3`.) It is a commutative
`k`-algebra `A` with a `G_m`-action, recorded as its weight grading `𝒜 : ℤ → Submodule k A`, and
a Poisson bracket (a `PoissonAlgebra k A`: alternating, Jacobi, Leibniz) of weight `-2`,
`{𝒜 i, 𝒜 j} ⊆ 𝒜 (i + j - 2)`. Convention: `𝒜 i` is the part coming from cohomological degree
`i`, which is `G_gr`-weight `-i` under BZSV's rule `λ·f(m) = f(λ⁻¹m)` (§6.8.1).
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §D.3, unnumbered, p. 423.
Catalogue: rt-con-shifted-poisson-bracket-en-algebra. -/
structure UnshearedPoissonAlgebra (k : Type u) {A : Type v} [CommRing k] [CommRing A]
    [Algebra k A] (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜] extends PoissonAlgebra k A where
  bracket_mem {i j : ℤ} {a b : A} (ha : a ∈ 𝒜 i) (hb : b ∈ 𝒜 j) : bracket a b ∈ 𝒜 (i + j - 2)
