import Canon.CategoryTheory.Triangulated.Octahedron
import Canon.RingTheory.WeylAlgebra.Holonomic
import Canon.AlgebraicGeometry.Perverse.Constructible
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Submodule
import Mathlib.Algebra.MvPolynomial.PDeriv

noncomputable section

open CategoryTheory Opposite Limits Pretriangulated TopologicalSpace

universe u v w

namespace WeylAlgebra

variable {R : Type u} [CommRing R] {n : ℕ}

/-- The monomial `X^I = X_1^{i_1} ⋯ X_n^{i_n}` of the Weyl algebra `D(n)`, `I ∈ ℕ^n`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 20, prose.
Catalogue: rt-not-multi-index-notation. -/
def xPow (I : Fin n →₀ ℕ) : WeylAlgebra R (Fin n) := (List.ofFn fun i => X i ^ I i).prod

/-- The monomial `∂^J = ∂_1^{j_1} ⋯ ∂_n^{j_n}` of the Weyl algebra `D(n)`, `J ∈ ℕ^n`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 20, prose.
Catalogue: rt-not-multi-index-notation. -/
def dPow (J : Fin n →₀ ℕ) : WeylAlgebra R (Fin n) := (List.ofFn fun i => D i ^ J i).prod

end WeylAlgebra

namespace MvPolynomial

variable {R : Type u} [CommRing R] {n : ℕ}

/-- The differential operator `∂^J = ∂_1^{j_1} ⋯ ∂_n^{j_n}` on `R[X_1,…,X_n]`, `∂_i` the
partial derivative `∂/∂X_i`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 20, prose.
Catalogue: rt-not-multi-index-notation. -/
def iteratedPDeriv (J : Fin n →₀ ℕ) : Module.End R (MvPolynomial (Fin n) R) :=
  (List.ofFn fun i => (pderiv i).toLinearMap ^ J i).prod

end MvPolynomial

namespace PresheafOfModules

variable {X : TopCat.{u}} {R : (Opens X)ᵒᵖ ⥤ RingCat.{u}}

/-- The canonical extension `Ḡ` of a submodule `G` of `M|_U`: the submodule of `M` with
`Ḡ(V) = {s ∈ M(V) | s|_{V∩U} ∈ G(V∩U)}`. Here `M|_U` is Mathlib's restriction
`(pushforward₀ U.isOpenEmbedding.functor R).obj M` along `Opens U ⥤ Opens X`, and `V ∩ U` is
the image in `X` of the open `V ∩ U` of `U`. For `R = O_X` this is the source's `O_X`-module
version, for `R = D_X` its `D_X`-module version.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §2, unnumbered, p. 80.
Catalogue: rt-def-canonical-extension-submodule-along-open-immersion. -/
def Submodule.canonicalExtension {M : PresheafOfModules.{v} R} {U : Opens X}
    (G : ((pushforward₀ U.isOpenEmbedding.functor R).obj M).Submodule) : M.Submodule where
  obj V := (G.obj (op ((Opens.map U.inclusion').obj V.unop))).comap
    (M.restrictₛₗ (CategoryTheory.homOfLE
      ((Opens.functor_map_eq_inf U V.unop).le.trans inf_le_left)).op)
  map {V V'} f s hs := by
    have comp {A B E : (Opens X)ᵒᵖ} (i : A ⟶ B) (j : B ⟶ E) (x : M.obj A) :
        M.restrictₛₗ j (M.restrictₛₗ i x) = M.restrictₛₗ (i ≫ j) x :=
      (M.map_comp_apply i j x).symm
    have key := G.map ((Opens.map U.inclusion').op.map f) hs
    change M.restrictₛₗ _ (M.restrictₛₗ _ s) ∈ G.obj _ at key
    change M.restrictₛₗ _ (M.restrictₛₗ f s) ∈ G.obj _
    rw [comp] at key ⊢
    exact key

end PresheafOfModules

namespace DModule

/-- The de Rham functor `DR : C ⥤ C'` from holonomic `D_X`-complexes to constructible complexes,
the dualities `D` on both sides (contravariant) and the natural comparison
`DR ∘ D ⟶ D ∘ DR`. Neither DR nor the dualities are in Mathlib; they are data.
See more: Bernstein, *Algebraic theory of D-modules*, §5, unnumbered.
Catalogue: rt-con-error-term-measuring-failure-dr-commute-duality. -/
structure DeRhamDualityDatum (C : Type*) (C' : Type*) [Category C] [Category C'] where
  /-- The de Rham functor `DR`. -/
  deRham : C ⥤ C'
  /-- The duality `D` on holonomic complexes. -/
  dual : Cᵒᵖ ⥤ C
  /-- The (Verdier) duality `D` on constructible complexes. -/
  dual' : C'ᵒᵖ ⥤ C'
  /-- The comparison morphism `DR(D F) ⟶ D(DR F)`, natural in `F`. -/
  comparison : dual ⋙ deRham ⟶ deRham.op ⋙ dual'

namespace DeRhamDualityDatum

variable {C : Type*} {C' : Type*} [Category C] [Category C'] [Preadditive C'] [HasZeroObject C']
  [HasShift C' ℤ] [∀ n : ℤ, Functor.Additive (shiftFunctor C' n)] [Pretriangulated C']

/-- The distinguished triangle `DR(D F) ⟶ D(DR F) ⟶ Err(F) ⟶ DR(D F)[1]` on the comparison
morphism, with a chosen cone (TR1); the cone is unique up to non-unique isomorphism.
See more: Bernstein, *Algebraic theory of D-modules*, §5, unnumbered.
Catalogue: rt-con-error-term-measuring-failure-dr-commute-duality. -/
def errorTriangle (d : DeRhamDualityDatum C C') (F : C) : Triangle C' :=
  Triangle.mk (d.comparison.app (op F))
    (distinguished_cocone_triangle (d.comparison.app (op F))).choose_spec.choose
    (distinguished_cocone_triangle (d.comparison.app (op F))).choose_spec.choose_spec.choose

/-- The error term `Err(F) = Cone(DR(D F) ⟶ D(DR F))`, measuring the failure of DR to commute
with duality at `F`.
See more: Bernstein, *Algebraic theory of D-modules*, §5, unnumbered.
Catalogue: rt-con-error-term-measuring-failure-dr-commute-duality. -/
def errorTerm (d : DeRhamDualityDatum C C') (F : C) : C' := (d.errorTriangle F).obj₃

end DeRhamDualityDatum

end DModule
