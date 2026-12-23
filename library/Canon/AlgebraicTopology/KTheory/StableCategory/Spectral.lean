import Canon.AlgebraicTopology.KTheory.StableCategory.Exact

universe w u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial

/-- `κ` is an *uncountable regular cardinal*: the standing cardinal of Blumberg–Gepner–Tabuada §8
(a fixed infinite regular cardinal larger than `ω`).
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, Notation 8.2.
Catalogue: ht-not-fixed-cardinal-and-compact-small-stable-categories-catex. -/
def Cardinal.IsUncountableRegular (κ : Cardinal.{w}) : Prop :=
  Cardinal.aleph0 < κ ∧ κ.IsRegular

namespace SSet

/-- `Fun^ex(B, A) ⊆ Fun(B, A)`, the full sub-∞-category spanned by the exact functors. It is the
∞-category of exact functors, not the spectral category `rep(B, A) = Υ(Fun^ex(B, A))` built on it.
Exact is ours: zero objects and pushout squares preserved (`SSet.IsExactFunctor`); the source
takes small stable `B`, `A` (idempotent complete where `rep(B, A)` is formed); the definition is
formed for all simplicial sets, and for a non-stable `B` it can be all of `Fun(B, A)`.
Not claimed: that for stable `B`, `A` this exactness is the source's (finite limits and
colimits preserved).
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, Definition 2.12.
Catalogue: ht-def-category-of-exact-functors-between-stable-categories. -/
noncomputable def exactFunctors (B A : SSet.{u}) : ((ihom B).obj A).Subcomplex :=
  fullSubcomplex _ fun F => IsExactFunctor (homOfVertex F)

/-- `A` is a `κ`-*compact* object of `Catex∞`: a small stable ∞-category that is essentially
`κ`-small, categorically equivalent to a simplicial set with fewer than `κ` nondegenerate
simplices.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, Notation 8.2.
Catalogue: ht-not-fixed-cardinal-and-compact-small-stable-categories-catex. -/
def IsCatExCompact (κ : Cardinal.{w}) (A : SSet.{u}) : Prop :=
  CatEx.Obj.{w, u} Cardinal.aleph0 A ∧ ∃ (K : SSet.{u}) (e : K ⟶ A),
    IsWeakCategoricalEquivalence e ∧
      Cardinal.lift.{w} (Cardinal.mk (Σ n : ℕ, K.nonDegenerate n)) < Cardinal.lift.{u} κ

/-- `(Catex∞)^κ`: the full subcategory of `Catex∞` on the `κ`-compact small stable ∞-categories.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, Notation 8.2.
Catalogue: ht-not-fixed-cardinal-and-compact-small-stable-categories-catex. -/
abbrev CatExCompact (κ : Cardinal.{w}) : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun X : CatEx.{w, u} Cardinal.aleph0 =>
    IsCatExCompact.{w, u} κ X.obj.obj

end SSet
