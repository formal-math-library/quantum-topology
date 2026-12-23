import Canon.AlgebraicTopology.Quasicategory.Presentable.Basic
/-!
# Lurie's tensor product of presentable ∞-categories

Functors of two variables that preserve small colimits in each of them, and the tensor product of
presentable ∞-categories and its unit by their universal properties.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

namespace SSet

/-- A functor `G : C × D ⟶ E` preserves small colimits separately in each variable if, for every
object `d` of `D`, the functor `G(-, d) : C ⟶ E` and, for every object `c` of `C`, the functor
`G(c, -) : D ⟶ E` preserve small (`w`-small) colimits.
See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines, §3,
unnumbered (paragraphs opening the discussion of PrL).
See more: Groth, A short course on ∞-categories, Theorem 5.31.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, p. 22, prose
(recalled before Definition 3.1.24).
Catalogue: ht-thm-symmetric-monoidal-structure-on-presentable-categories. -/
def PreservesSmallColimitsSeparately.{w, u} {C D E : SSet.{u}} (G : C ⊗ D ⟶ E) : Prop :=
  (∀ d : D _⦋0⦌, PreservesSmallColimits.{w} (lift (𝟙 C) (const d) ≫ G)) ∧
    ∀ c : C _⦋0⦌, PreservesSmallColimits.{w} (lift (const c) (𝟙 D) ≫ G)

/-- `Fun^{L,L}(C × D, E)`: the full sub-∞-category of `Fun(C × D, E)` on the functors that preserve
small colimits separately in each variable.
See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines, §3,
unnumbered (paragraphs opening the discussion of PrL).
See more: Groth, A short course on ∞-categories, Theorem 5.31.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, p. 22, prose
(recalled before Definition 3.1.24).
Catalogue: ht-thm-symmetric-monoidal-structure-on-presentable-categories. -/
noncomputable def funPreservingColimitsSeparately.{w, u} (C D E : SSet.{u}) :
    ((ihom (C ⊗ D)).obj E).Subcomplex :=
  fullSubcomplex _ fun G => PreservesSmallColimitsSeparately.{w} (homOfVertex G)

/-- `pair : C × D ⟶ T` exhibits `T` as the *Lurie tensor product* `C ⊗ D`: `T` is presentable,
`pair` preserves small colimits separately in each variable, and for every presentable `E`
restriction along `pair` carries `Fun^L(T, E)` into `Fun^{L,L}(C × D, E)` by an equivalence of
∞-categories (an equivalence in the homotopy 2-category `SSet.QCat`). So `C ⊗ D` corepresents
`E ↦ Fun^{L,L}(C × D, E)` on `Pr^L`.
See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines, §3,
unnumbered (paragraphs opening the discussion of PrL).
See more: Groth, A short course on ∞-categories, Theorem 5.31.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, p. 22, prose
(recalled before Definition 3.1.24).
Catalogue: ht-thm-symmetric-monoidal-structure-on-presentable-categories. -/
def IsLurieTensorProduct.{w, u} {C D T : SSet.{u}} (pair : C ⊗ D ⟶ T) : Prop :=
  IsPresentable.{w} T ∧ PreservesSmallColimitsSeparately.{w} pair ∧
    ∀ E : SSet.{u}, IsPresentable.{w} E →
      ∃ (r : (funPreservingColimits.{w} T E : SSet.{u}) ⟶
          funPreservingColimitsSeparately.{w} C D E)
        (h₁ : (funPreservingColimits.{w} T E : SSet.{u}).Quasicategory)
        (h₂ : (funPreservingColimitsSeparately.{w} C D E : SSet.{u}).Quasicategory),
        r ≫ (funPreservingColimitsSeparately.{w} C D E).ι =
            (funPreservingColimits.{w} T E).ι ≫ (pre pair).app E ∧
          ∃ e : Bicategory.Equivalence (⟨_, h₁⟩ : QCat.{u}) ⟨_, h₂⟩,
            e.hom = ObjectProperty.homMk r

/-- The object `t` exhibits `T` as the *unit* of the Lurie tensor product: `T` is presentable and
for every presentable `E` evaluation at `t`, `Fun^L(T, E) ⟶ E`, is an equivalence of
∞-categories (in the homotopy 2-category `SSet.QCat`). This is the nullary case of the universal
property of `C ⊗ D`. In the sources' regime `u ≥ w + 1` the unit is the ∞-category of spaces,
`Fun^L(S, E) ≃ E`. At `u = w` presentable objects are (up to equivalence) complete lattices and
the unit is `Δ[1]` at its top vertex.
See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines, §3,
unnumbered (paragraphs opening the discussion of PrL).
See more: Groth, A short course on ∞-categories, Theorem 5.31.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, p. 22, prose
(recalled before Definition 3.1.24).
Catalogue: ht-thm-symmetric-monoidal-structure-on-presentable-categories. -/
def IsLurieTensorUnit.{w, u} {T : SSet.{u}} (t : T _⦋0⦌) : Prop :=
  IsPresentable.{w} T ∧ ∀ (E : SSet.{u}) (hE : IsPresentable.{w} E),
    ∃ (h : (funPreservingColimits.{w} T E : SSet.{u}).Quasicategory)
      (e : Bicategory.Equivalence (⟨_, h⟩ : QCat.{u}) ⟨E, hE.1⟩),
      e.hom = ObjectProperty.homMk ((funPreservingColimits.{w} T E).ι ≫ evalAt E t)

end SSet
