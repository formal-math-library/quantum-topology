import Mathlib.AlgebraicTopology.RelativeCellComplex.Basic
import Canon.CategoryTheory.MorphismProperty.Retract
import Canon.CategoryTheory.LiftingProperties.LiftingFunction
import Canon.CategoryTheory.SmallObject.RelativeSmall

namespace CategoryTheory.MorphismProperty

universe w v u

variable {C : Type u} [Category.{v} C]

/-- A class `P` of maps is *left saturated* if (i) it is a subcategory (contains identities,
closed under composition) containing all isomorphisms; (ii) it is closed under retracts;
(iii) it is closed under coproducts (indexed by types in `w`); (iv) it is closed under cobase
change; (v) it is closed under transfinite composition (of well-ordered shapes in `w`).
Riehl's *weakly saturated* class is the same notion, as (i) follows from (v)
(not proved here).
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 14.1.7.
See more: Joyal–Tierney, Quasi-categories vs Segal spaces, arXiv:math/0607820, Definition 7.4; Lurie,
Higher Algebra.
Original citation: Riehl, Categorical Homotopy Theory, §11.1.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Definition A.1.2.2; Joyal–Tierney,
Quasi-categories vs Segal spaces, arXiv:math/0607820, Definition 7.4.
Catalogue: ht-def-saturated-class-of-morphisms. -/
@[pp_with_univ]
class IsLeftSaturated (P : MorphismProperty C) : Prop extends P.IsMultiplicative,
    P.IsStableUnderRetracts, IsStableUnderCoproducts.{w} P, P.IsStableUnderCobaseChange,
    IsStableUnderTransfiniteComposition.{w} P where
  /-- Every isomorphism lies in `P`. -/
  isomorphisms_le : isomorphisms C ≤ P

/-- A class `P` of maps is *right saturated* if it is a subcategory containing the isomorphisms,
closed under retracts, products, base change and transfinite sequential limits: the dual notion,
i.e. `P.op` is left saturated in `Cᵒᵖ`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 14.1.7.
See more: Joyal–Tierney, Quasi-categories vs Segal spaces, arXiv:math/0607820, Definition 7.4.
Original citation: Riehl, Categorical Homotopy Theory, §11.1.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Definition A.1.2.2, Proposition A.1.2.3.
Catalogue: ht-def-saturated-class-of-morphisms. -/
@[pp_with_univ]
def IsRightSaturated (P : MorphismProperty C) : Prop :=
  P.op.IsLeftSaturated.{w}

end CategoryTheory.MorphismProperty

namespace HomotopicalAlgebra

open CategoryTheory Limits

universe w w' t v u

variable {C : Type u} [Category.{v} C] {α : Type t} {A B : α → C} (g : ∀ a, A a ⟶ B a)

/-- A map `f : X ⟶ Y` is a *relative `I`-cell complex* (for `I` the family `g`) if for some
ordinal `λ` (a well-ordered type `J` with least element) it is the transfinite composite of a
`λ`-sequence `Z` with `Z₀ = X` in which each `Z_{j+1}` is a pushout of a coproduct of maps of `I`
along an attaching map `∐ A_q ⟶ Z_j`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.1.1.
See more: Riehl–Verity, The theory and practice of Reedy categories, arXiv:1304.6871, Definition 5.4.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition C.2.4.
See more: Riehl–Verity, The theory and practice of Reedy categories, arXiv:1304.6871, Definition 5.4;
Athorne, The coalgebraic structure of cell complexes, arXiv:1202.6034.
See more: Schwede, Symmetric spectra, §1.1, unnumbered (I-injectives, I-cofibrations and I-cell
complexes).
Catalogue: ht-def-relative-cell-complex-2. -/
@[pp_with_univ]
def IsRelativeCellComplex {X Y : C} (f : X ⟶ Y) : Prop :=
  ∃ (J : Type w') (_ : LinearOrder J) (_ : OrderBot J) (_ : SuccOrder J) (_ : WellFoundedLT J),
    Nonempty (RelativeCellComplex.{w} (fun (_ : J) ↦ g) f)

/-- An object `X` is an *`I`-cell complex* if the map from the initial object to `X` is a
relative `I`-cell complex.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.1.1.
See more: Riehl–Verity, The theory and practice of Reedy categories, arXiv:1304.6871, Definition 5.4.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition C.2.4.
See more: Riehl–Verity, The theory and practice of Reedy categories, arXiv:1304.6871, Definition 5.4;
Athorne, The coalgebraic structure of cell complexes, arXiv:1202.6034.
See more: Schwede, Symmetric spectra, §1.1, unnumbered (I-injectives, I-cofibrations and I-cell
complexes).
Catalogue: ht-def-relative-cell-complex-2. -/
@[pp_with_univ]
def IsCellComplex [HasInitial C] (X : C) : Prop :=
  IsRelativeCellComplex.{w, w'} g (initial.to X)

/-- A *sequential* (*classical*) relative `I`-cell complex: a relative `I`-cell `ω`-complex,
i.e. one whose stages are indexed by `ℕ`, so `Y = colim_n Z_n`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.1.2.
See more: May–Sigurdsson, Parametrized Homotopy Theory, arXiv:math/0411656, Definition 4.5.1(i);
Rognes, Spectral Sequences; Guillou–May, Enriched model categories and presheaf categories,
arXiv:1110.3567.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 5.4.
Catalogue: ht-def-sequential-classical-relative-i-cell-complex. -/
@[pp_with_univ]
def IsSequentialRelativeCellComplex {X Y : C} (f : X ⟶ Y) : Prop :=
  Nonempty (RelativeCellComplex.{w} (fun (_ : ℕ) ↦ g) f)

namespace RelativeCellComplex

variable {J : Type w'} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
  {β : J → Type t} {A' B' : (j : J) → β j → C} {basicCell : (j : J) → (i : β j) → A' j i ⟶ B' j i}
  {X Y : C} {f : X ⟶ Y}

/-- A relative cell complex is *simple* if exactly one cell is attached at each successor stage:
the index set of cells of every `AttachCells` structure has exactly one element.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.1.1.
See more: Riehl–Verity, The theory and practice of Reedy categories, arXiv:1304.6871, Definition 5.4.
Catalogue: ht-def-simple-relative-i-cell-complex. -/
def IsSimple (c : RelativeCellComplex.{w} basicCell f) : Prop :=
  ∀ (j : J) (hj : ¬ IsMax j), Nonempty (Unique (c.attachCells j hj).ι)

/-- A relative cell complex indexed by `J` is *regular* if the order type of `J` is a regular
cardinal `κ` (i.e. `κ.ord`) and every successor stage attaches fewer than `κ` cells.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.1.4.
See more: Makkai–Rosický–Vokřínek, On a fat small object argument, arXiv:1304.6974, §2.
Catalogue: ht-def-regular-relative-i-cell-complex. -/
def IsRegular (c : RelativeCellComplex.{w} basicCell f) : Prop :=
  ∃ κ : Cardinal.{w'}, κ.IsRegular ∧ Ordinal.type (α := J) (· < ·) = κ.ord ∧
    ∀ (j : J) (hj : ¬ IsMax j),
      Cardinal.lift.{w'} (Cardinal.mk (c.attachCells j hj).ι) < Cardinal.lift.{w} κ

end RelativeCellComplex

end HomotopicalAlgebra
