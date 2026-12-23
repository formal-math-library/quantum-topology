import Canon.AlgebraicTopology.Quasicategory.Additive
import Canon.InfinityCat.PrL

/-!
# Preadditive and additive presentable ∞-categories

The presentable ∞-categories that are preadditive, and those that are additive, span full
sub-∞-categories of the ∞-category `InfinityCat.PrL` of presentable ∞-categories and
cocontinuous maps.

## Main definitions

* `SSet.PrLPre`: the ∞-category of preadditive presentable ∞-categories.
* `SSet.PrLAdd`: the ∞-category of additive presentable ∞-categories.
-/

universe w u

open CategoryTheory

namespace SSet

/-- `PrLPre ⊆ PrL`: the full sub-∞-category of the ∞-category `InfinityCat.PrL` of presentable
∞-categories whose objects are the preadditive (semiadditive) ones. Its maps are all cocontinuous
maps between them, and a map is invertible in it exactly when it is an equivalence.
See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines,
p. 12, prose.
Catalogue: ht-not-notation-prlpre-and-prladd. -/
noncomputable def PrLPre : InfinityCat.PrL.{w, u}.Subcomplex :=
  InfinityCat.fullSubcomplex _ {v | IsSemiadditive (v.obj ⟨⟨0⟩⟩).carrier}

/-- `PrLAdd ⊆ PrL`: the full sub-∞-category of the ∞-category `InfinityCat.PrL` of presentable
∞-categories whose objects are the additive ones. Its maps are all cocontinuous maps between
them, and a map is invertible in it exactly when it is an equivalence.
See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines,
p. 12, prose.
Catalogue: ht-not-notation-prlpre-and-prladd. -/
noncomputable def PrLAdd : InfinityCat.PrL.{w, u}.Subcomplex :=
  InfinityCat.fullSubcomplex _ {v | IsAdditive (v.obj ⟨⟨0⟩⟩).carrier}

end SSet
