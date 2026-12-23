import Canon.AlgebraicTopology.ModelCategory.CompactlyGenerated.Recognition
import Canon.AlgebraicTopology.ModelCategory.Homotopy
import Mathlib.CategoryTheory.Localization.Predicate
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

universe w w' v u

open CategoryTheory Limits

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] [ModelCategory C]

/-- `W` is a *subcategory of weak equivalences containing `H`*: a class of weak equivalences
in the sense of Definition 14.1.4 (identities, retracts, two-out-of-three) that contains every
weak equivalence of the model category `C`. A map is *`W`-acyclic* (for `W = L`, *`L`-acyclic*)
if it lies in `W`.
Original citation: May, Ponto, More Concise Algebraic Topology, §19.1.
See more: May–Sigurdsson, Parametrized Homotopy Theory, arXiv:math/0411656, Definition 4.5.4.
Catalogue: ht-def-w-acyclic-map. -/
class IsAcyclicClass (W : MorphismProperty C) : Prop extends W.IsWeakEquivalenceClass where
  /-- Every weak equivalence of the model structure is `W`-acyclic. -/
  weakEquivalences_le : weakEquivalences C ≤ W

section Local

variable (W : MorphismProperty C) {D : Type w} [Category.{w'} D] (γ : C ⥤ D)

/-- An object `A` is *`W`-colocal* (*`W`-resolvant*) if it is cofibrant and, for every
`f : X ⟶ Y` in `W`, the map `f_* : [A, X] ⟶ [A, Y]` of morphism sets of `HoM` is a bijection.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.1.1.
See more: Lurie, Kerodon, Definition 9.1.1.1.
Catalogue: ht-def-colocal-object-and-colocalization. -/
def IsColocalObject [γ.IsLocalization (weakEquivalences C)] (A : C) : Prop :=
  IsCofibrant A ∧ ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f →
    Function.Bijective (fun g : γ.obj A ⟶ γ.obj X ↦ g ≫ γ.map f)

/-- A map `r : A ⟶ X` is a *`W`-colocalization* (*resolution*) of `X` if it lies in `W` and
its source `A` is `W`-colocal.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.1.1.
See more: Lurie, Kerodon, Definition 9.1.1.1.
Catalogue: ht-def-colocal-object-and-colocalization. -/
def IsColocalizationMap [γ.IsLocalization (weakEquivalences C)] {A X : C} (r : A ⟶ X) :
    Prop :=
  W r ∧ IsColocalObject W γ A

/-- An object `Z` is *`W`-local* if it is fibrant and, for every `ξ : X ⟶ Y` in `W`, the map
`ξ^* : [Y, Z] ⟶ [X, Z]` of morphism sets of `HoM` is a bijection.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.2.1.
See more: Lawson, An introduction to Bousfield localization, arXiv:2002.03888, Definition 3.1 (A =
HoM); Barwick, On (enriched) left Bousfield localizations of model categories, arXiv:0708.2067.
Catalogue: ht-def-local-object-and-localization-bousfield-localization. -/
def IsLocalObject [γ.IsLocalization (weakEquivalences C)] (Z : C) : Prop :=
  IsFibrant Z ∧ ∀ ⦃X Y : C⦄ (ξ : X ⟶ Y), W ξ →
    Function.Bijective (fun g : γ.obj Y ⟶ γ.obj Z ↦ γ.map ξ ≫ g)

end Local

section Fibrations

variable (W : MorphismProperty C)

/-- The class `F_W` of *`W`-fibrations*: the maps having the right lifting property with respect
to `W ∩ C`, the `W`-acyclic cofibrations.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.2.4.
See more: Barnes–Roitzheim, Stable left and right Bousfield localisations, arXiv:1204.5384; Lawson, An
introduction to Bousfield localization, arXiv:2002.03888; Rezk, A cartesian presentation of weak
n-categories, arXiv:0901.3602.
Catalogue: ht-def-l-fibration-and-l-fibrant-object. -/
def localFibrations : MorphismProperty C :=
  (W ⊓ cofibrations C).rlp

/-- An object `Z` is *`W`-fibrant* if the map `Z ⟶ ∗` to the terminal object is a
`W`-fibration.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.2.4.
See more: Barnes–Roitzheim, Stable left and right Bousfield localisations, arXiv:1204.5384; Lawson, An
introduction to Bousfield localization, arXiv:2002.03888; Rezk, A cartesian presentation of weak
n-categories, arXiv:0901.3602.
Catalogue: ht-def-l-fibration-and-l-fibrant-object. -/
def IsLocalFibrant (Z : C) : Prop :=
  localFibrations W (terminal.from Z)

end Fibrations

/-- A subcategory of weak equivalences `W` (`W.IsWeakEquivalenceClass`)
*has good spools* if for every `W`-acyclic cofibration `i : A ⟶ X` between cofibrant objects
there are a spool `Spl i` (formed with a good cylinder `Q` for `A`), a cylinder `P` for `X` and
a map of cylinders `c : Q.I ⟶ P.I` over `i`, such that the induced map `k : Spl i ⟶ P.I` is a
`W`-acyclic cofibration. `Cyl X = P` and `Cyl i = c` are existentially quantified; `c` commutes
with both `i₀ + i₁` and the projections. The usual `Cyl X` is very good; that is
dropped here: `P` is any cylinder.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.5.11.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: ht-def-good-spools-for-a-subcategory-of-weak-equivalences. -/
def HasGoodSpools (W : MorphismProperty C) : Prop :=
  W.IsWeakEquivalenceClass ∧
    ∀ ⦃A X : C⦄ (i : A ⟶ X), W i → Cofibration i → IsCofibrant A → IsCofibrant X →
      ∃ (Q : Cylinder A) (_ : Q.IsGood) (P : Cylinder X) (c : Q.I ⟶ P.I)
        (hc : Q.i ≫ c = coprod.map i i ≫ P.i), c ≫ P.π = Q.π ≫ i ∧
        W (Q.spoolComparison P i c hc) ∧ Cofibration (Q.spoolComparison P i c hc)

end HomotopicalAlgebra
