import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.CategoryTheory.Presentable.DGCategory.Conventions
import Canon.InfinityCat.EdgeSubcomplex
import Canon.InfinityCat.PrLTensor

universe w u

open CategoryTheory Limits MonoidalCategory Simplicial

namespace SSet

/-- `G : ∏ᵢ Cᵢ ⟶ T` *exhibits `T` as the Lurie tensor product* `⊗ᵢ Cᵢ` of the family `C`: there
are a Lurie tensor product `P` of `C` (`SSet.LurieTensorProduct`: stable cocomplete, and the exact
continuous functors out of it are the functors out of `∏ᵢ Cᵢ` that are exact and continuous in
each variable) and a categorical equivalence `f : ⊗ᵢ Cᵢ ⟶ T` with
`P.pair ≫ f` naturally equivalent to `G`. Such a `T` is meant as the value of the monoidal
operation `(Cᵢ, i ∈ I) ↦ ⊗_{i ∈ I} Cᵢ`, up to equivalence; the identification is not proved.
The index type is any type in the universe of the factors (the source's `I` is a finite set).
No term of `SSet.LurieTensorProduct` is exhibited in the library: existence is not proved.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 1, §6.1.3 and
§6.1.4, unnumbered (pdf p. 94, printed p. 57).
Catalogue: ht-con-lurie-tensor-product-of-stable-categories. -/
def IsLurieTensorFunctor.{w', u'} {I : Type u'} (C : I → SSet.{u'}) {T : SSet.{u'}}
    (G : ∏ᶜ C ⟶ T) : Prop :=
  ∃ P : LurieTensorProduct.{w'} C, ∃ f : P.carrier ⟶ T, IsCategoricalEquivalence f ∧
    ∃ H : Homotopy (P.pair ≫ f) G, H.ComponentwiseInvertible

end SSet

namespace ComplementaryLemmas

open InfinityCat SSet

/-- The members of a family of infinity-categories are stable and have small colimits. -/
def IsStableFamily (X : CatFamily.{u}) : Prop :=
  ∀ i, IsStableCategory (X.member i) ∧ HasSmallColimits.{w} (X.member i)

/-- `(1-Cat^{St,cocmpl}_cont)^{⊗,Fin∗} ⊂ 1-Cat^{×,Fin∗}`: the 1-full subcategory of the Cartesian
operad of infinity-categories on the families `(Cᵢ)` of stable ones with small colimits and the
families of functors `∏_{φ(i) = j} Cᵢ ⟶ D_j` that preserve small colimits in each variable.  Such
functors between stable infinity-categories are exact in each variable.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 1, §6.1.1,
unnumbered.
Catalogue: rt-con-symmetric-monoidal-data-fibration-stable-cocomplete-categori. -/
noncomputable def stableOperad : CatInftyTimes.{u}.Subcomplex :=
  edgeSubcomplex _ {e | ∃ (X Y : CatFamily.{u}) (f : X ⟶ Y), IsStableFamily.{w} X ∧
    IsStableFamily.{w} Y ∧ PresentableFamily.IsMultilinear.{w} f ∧
      (CoherentNerve.ofNerve CatFamily.{u}).app (.op ⦋1⦌) (ComposableArrows.mk₁ f) = e}

/-- The *Lurie symmetric monoidal structure* on stable infinity-categories with small colimits: the
map of `stableOperad` to `N(Fin∗)`.  Its coCartesian edges `(Cᵢ) ⟶ (D_j)` exhibit `D_j` as the Lurie
tensor product of the `Cᵢ` with `φ(i) = j`.  That there are enough of them, so that the structure is
a symmetric monoidal infinity-category, is Theorem 6.1.2 of the source, not proved here.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 1, §6.1.3,
unnumbered.
Catalogue: ht-con-lurie-tensor-product-of-stable-categories. -/
noncomputable def lurieStructure : (stableOperad.{w, u} : SSet.{u + 1}) ⟶ NFin.{u + 1} :=
  stableOperad.{w}.ι ≫ CatInftyTimes.proj

end ComplementaryLemmas
