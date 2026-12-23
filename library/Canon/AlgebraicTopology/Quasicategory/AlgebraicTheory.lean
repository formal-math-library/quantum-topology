import Canon.AlgebraicTopology.Quasicategory.CommMon
import Canon.CategoryTheory.InfinityTwo.Basic

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial

noncomputable section

namespace SSet

/-- The discrete simplicial set `{0, …, n - 1}`, the indexing diagram of `n`-fold (co)products.
See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines,
Definition B.1.
Catalogue: ht-def-lawvere-theory. -/
abbrev finDiscrete (n : ℕ) : SSet.{u} :=
  (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} (Fin n))

/-- `s` is an `n`-fold coproduct of `x`: the apex of a colimit cocone on the constant diagram.
See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines,
Definition B.1.
Catalogue: ht-def-lawvere-theory. -/
def IsCoproductPower (X : SSet.{u}) (x s : X _⦋0⦌) (n : ℕ) : Prop :=
  ∃ c : (coconeSpace (const (X := finDiscrete n) x)) _⦋0⦌,
    coconeApex c = s ∧ IsColimitCocone c

/-- `s` is an `n`-fold product `x^n`: an `n`-fold coproduct in `X.op` (`n = 0`: terminal).
See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines,
Definition B.1.
Catalogue: ht-def-lawvere-theory. -/
def IsProductPower (X : SSet.{u}) (x s : X _⦋0⦌) (n : ℕ) : Prop :=
  IsCoproductPower X.op (opObjEquiv.symm x) (opObjEquiv.symm s) n

/-- An *absolute colimit*: a colimit cocone that every functor to a quasi-category preserves.
See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines,
§Appendix B, unnumbered, prose before Proposition B.4.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.5.2.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §3.7.2.
Catalogue: ht-def-eilenberg-moore-category. -/
def IsAbsoluteColimit {K X : SSet.{u}} {p : K ⟶ X} (c : (coconeSpace p) _⦋0⦌) : Prop :=
  IsColimitCocone c ∧ ∀ (E : SSet.{u}) [E.Quasicategory] (G : X ⟶ E), MapsToColimit G c

/-- A *monad* `M` on a quasi-category `C`, presented by its ∞-category of modules `Mod_M(C)` and
forgetful functor `U : Mod_M(C) ⟶ C`: `U` is right adjoint to the free functor `F` (in `QCat`),
conservative, and every simplicial object of `Mod_M(C)` whose image under `U` has an absolute
colimit has a colimit preserved by `U`. The monad is `U F`.
See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines,
§Appendix B, unnumbered, prose before Proposition B.4.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.5.2.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §3.7.2.
Catalogue: ht-def-eilenberg-moore-category. -/
structure MonadicFunctor (C : QCat.{u}) where
  /-- The ∞-category `Mod_M(C)` of `M`-modules. -/
  modules : QCat.{u}
  /-- The forgetful functor `U : Mod_M(C) ⟶ C`. -/
  forget : modules ⟶ C
  /-- The free functor `F : C ⟶ Mod_M(C)`. -/
  free : C ⟶ modules
  /-- The adjunction `F ⊣ U`. -/
  adj : Bicategory.Adjunction free forget
  /-- `U` is conservative: it reflects equivalences (isomorphisms of homotopy categories). -/
  conservative : (hoFunctor.map forget.hom).toFunctor.ReflectsIsomorphisms
  /-- A simplicial object whose image under `U` has an absolute colimit has a colimit, which
  `U` preserves. -/
  createsColimits (X : nerve (AsSmall.{u} SimplexCategoryᵒᵖ) ⟶ modules.obj)
    (c : (coconeSpace (X ≫ forget.hom)) _⦋0⦌) : IsAbsoluteColimit c →
      ∃ d : (coconeSpace X) _⦋0⦌, IsColimitCocone d ∧ MapsToColimit forget.hom d

/-- An *algebraic theory*: an ∞-category `T` with finite products and a distinguished object
`1_T` such that every object is a finite power `1_T^n` (`N(Fin)^op → T` is essentially
surjective).
See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines,
Definition B.1.
Catalogue: ht-def-lawvere-theory. -/
structure AlgebraicTheory where
  /-- The underlying ∞-category `T`. -/
  carrier : SSet.{u}
  /-- `T` is a quasi-category. -/
  quasicategory : carrier.Quasicategory
  /-- `T` has finite products. -/
  hasFiniteProducts : HasFiniteProducts carrier
  /-- The distinguished object `1_T`. -/
  one : carrier _⦋0⦌
  /-- Every object is a finite power of `1_T`. -/
  isPower (t : carrier _⦋0⦌) : ∃ n : ℕ, IsProductPower carrier one t n

/-- A *morphism of algebraic theories* `F : T ⟶ T'`: it preserves finite products and carries
`1_T` to an object equivalent to `1_T'`.
See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines,
Definition B.1.
Catalogue: ht-def-lawvere-theory. -/
def AlgebraicTheory.IsHom (A B : AlgebraicTheory.{u}) (F : A.carrier ⟶ B.carrier) : Prop :=
  PreservesFiniteProducts F ∧ Nonempty ((Truncated.HomotopyCategory.mk (F.app _ A.one) :
    hoFunctor.obj B.carrier) ≅ Truncated.HomotopyCategory.mk B.one)

/-- `Mod_T(C)`, the models of `T` in `C`: the full subcategory of the functor ∞-category
`Fun(T, C)` (the internal hom `(ihom T).obj C`) on the functors `T ⟶ C` preserving finite
products.
See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines,
Definition B.2.
Catalogue: ht-def-model-of-an-algebraic-theory. -/
def models (T C : SSet.{u}) : ((ihom T).obj C).Subcomplex :=
  fullSubcomplex _ fun F => PreservesFiniteProducts (homOfVertex F)

namespace MonadicFunctor

variable {S : QCat.{u}} (M : MonadicFunctor S) (pt : S.obj _⦋0⦌)

/-- A *finite free* `M`-module: one equivalent to `F(s)`, `s` a finite coproduct of `pt`.
See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines,
§Appendix B, unnumbered, prose after Proposition B.4.
Catalogue: ht-con-the-theory-t-m-associated-to-a-monad-on-spaces-and-the-compa. -/
def IsFiniteFree (x : M.modules.obj _⦋0⦌) : Prop :=
  ∃ (n : ℕ) (s : S.obj _⦋0⦌), IsCoproductPower S.obj pt s n ∧
    Nonempty ((Truncated.HomotopyCategory.mk x : hoFunctor.obj M.modules.obj) ≅
      Truncated.HomotopyCategory.mk (M.free.hom.app _ s))

/-- The theory `T_M = (Mod_M^ff(S))^op`: the opposite of the full subcategory of `M`-modules
spanned by the finite free `M`-modules.
See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines,
§Appendix B, unnumbered, prose after Proposition B.4.
Catalogue: ht-con-the-theory-t-m-associated-to-a-monad-on-spaces-and-the-compa. -/
def theory : SSet.{u} := (fullSubcomplex M.modules.obj (M.IsFiniteFree pt) : SSet.{u}).op

end MonadicFunctor

end SSet
