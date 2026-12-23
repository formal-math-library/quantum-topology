import Canon.AlgebraicTopology.ModelCategory.CompactlyGenerated.Recognition
import Canon.AlgebraicTopology.ModelCategory.TopCat
import Canon.CategoryTheory.ModelCategory.FibrantObjects
import Canon.Topology.CWComplex.Classical.Basic
import Mathlib.AlgebraicTopology.EilenbergSteenrod
import Mathlib.Data.DFinsupp.Defs
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Topology.Category.TopCat.Sphere

universe v u

open CategoryTheory Limits MorphismProperty Set Topology

namespace HomotopicalAlgebra

variable (C : Type u) [Category.{v} C]

/-- A category with weak equivalences and cofibrations (for instance a model category) is *left
proper* if weak equivalences are stable under cobase change along cofibrations: in a pushout
square where one leg is a cofibration and `f : A ⟶ B` is a weak equivalence, the induced map on
the pushout is a weak equivalence.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.4.1.
See more: Joyal–Tierney, Quasi-categories vs Segal spaces, arXiv:math/0607820, §7, after Definition
7.7; Hovey–Shipley–Smith, Symmetric spectra, arXiv:math/9801077, Definition 5.4.1.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 5.4.1.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, p. 19, prose.
See more: Antieau–Elmanto, A primer for unstable motivic homotopy theory, Definition 3.26.
See more: Rezk, Introduction to model categories and homotopy theory, §2.6, unnumbered.
Original citation: Riehl, Categorical Homotopy Theory.
See more: Joyal–Tierney, Quasi-categories vs Segal spaces, arXiv:math/0607820, §7, prose after
Definition 7.7; Balchin–Garner, Bousfield localisation and colocalisation of one-dimensional model
structures, arXiv:1801.02775.
Catalogue: ht-def-left-proper-model-category. -/
abbrev IsLeftProper [CategoryWithWeakEquivalences C] [CategoryWithCofibrations C] : Prop :=
  (weakEquivalences C).IsStableUnderCobaseChangeAgainst (cofibrations C)

/-- A category with weak equivalences, cofibrations and fibrations (for instance a model category)
is *proper* when it is left proper and also right proper (`HomotopicalAlgebra.IsRightProper`: the
dual condition, with weak equivalences stable under base change along fibrations).
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.4.1.
See more: Joyal–Tierney, Quasi-categories vs Segal spaces, arXiv:math/0607820, §7, after Definition
7.7; Hovey–Shipley–Smith, Symmetric spectra, arXiv:math/9801077, Definition 5.4.1.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 5.4.1.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, p. 19, prose.
See more: Antieau–Elmanto, A primer for unstable motivic homotopy theory, Definition 3.26.
See more: Rezk, Introduction to model categories and homotopy theory, §2.6, unnumbered.
Original citation: Riehl, Categorical Homotopy Theory.
See more: Joyal–Tierney, Quasi-categories vs Segal spaces, arXiv:math/0607820, §7, prose after
Definition 7.7; Balchin–Garner, Bousfield localisation and colocalisation of one-dimensional model
structures, arXiv:1801.02775.
Catalogue: ht-def-left-proper-model-category. -/
abbrev IsProper [CategoryWithWeakEquivalences C] [CategoryWithCofibrations C]
    [CategoryWithFibrations C] : Prop :=
  IsLeftProper C ∧ IsRightProper C

variable [ModelCategory C]

/-- The *left gluing lemma*: for spans `A ←i– C₀ –k→ B` and `A' ←j– C₀' –l→ B'` with `i`, `j`
cofibrations and a map of spans `(f, g, h)` of weak equivalences, the induced map `φ` between any
pushouts `A ∪_{C₀} B ⟶ A' ∪_{C₀'} B'` is a weak equivalence.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.4.3.
See more: Malkiewich, Spectra and stable homotopy theory (draft, 2023), Lemma 5.2.32 and the remark
after it (dual); Weibel, The K-book, Chapter IV, Definition 8.1.
Catalogue: ht-def-gluing-lemma. -/
def LeftGluingLemma : Prop :=
  ∀ ⦃C₀ A B C₀' A' B' P P' : C⦄ (i : C₀ ⟶ A) (k : C₀ ⟶ B) (j : C₀' ⟶ A') (l : C₀' ⟶ B')
    (f : A ⟶ A') (g : C₀ ⟶ C₀') (h : B ⟶ B') (inl : A ⟶ P) (inr : B ⟶ P) (inl' : A' ⟶ P')
    (inr' : B' ⟶ P') (φ : P ⟶ P'), IsPushout i k inl inr → IsPushout j l inl' inr' →
    i ≫ f = g ≫ j → k ≫ h = g ≫ l → inl ≫ φ = f ≫ inl' → inr ≫ φ = h ≫ inr' →
    cofibrations C i → cofibrations C j → weakEquivalences C f → weakEquivalences C g →
    weakEquivalences C h → weakEquivalences C φ

/-- The *right gluing lemma*: for cospans `A –i→ C₀ ←k– B` and `A' –j→ C₀' ←l– B'` with `i`, `j`
fibrations and a map of cospans `(f, g, h)` of weak equivalences, the induced map `φ` between any
pullbacks `A ×_{C₀} B ⟶ A' ×_{C₀'} B'` is a weak equivalence.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.4.3.
See more: Malkiewich, Spectra and stable homotopy theory (draft, 2023), Lemma 5.2.32 and the remark
after it (dual); Weibel, The K-book, Chapter IV, Definition 8.1.
Catalogue: ht-def-gluing-lemma. -/
def RightGluingLemma : Prop :=
  ∀ ⦃C₀ A B C₀' A' B' P P' : C⦄ (i : A ⟶ C₀) (k : B ⟶ C₀) (j : A' ⟶ C₀') (l : B' ⟶ C₀')
    (f : A ⟶ A') (g : C₀ ⟶ C₀') (h : B ⟶ B') (fst : P ⟶ A) (snd : P ⟶ B) (fst' : P' ⟶ A')
    (snd' : P' ⟶ B') (φ : P ⟶ P'), IsPullback fst snd i k → IsPullback fst' snd' j l →
    i ≫ g = f ≫ j → k ≫ g = h ≫ l → φ ≫ fst' = fst ≫ f → φ ≫ snd' = snd ≫ h →
    fibrations C i → fibrations C j → weakEquivalences C f → weakEquivalences C g →
    weakEquivalences C h → weakEquivalences C φ

end HomotopicalAlgebra

namespace TopCat

open HomotopicalAlgebra unitInterval

namespace modelCategoryQuillen

/-- The q-model structure on spaces: weak equivalences the weak homotopy equivalences.
Original citation: May, Ponto, More Concise Algebraic Topology.
See more: May–Sigurdsson, Parametrized Homotopy Theory, arXiv:math/0411656, Definition 4.5.9; Theorem
4.5.10 (G trivial).
Catalogue: ht-def-q-model-structure. -/
scoped instance instWeakEquivalences : CategoryWithWeakEquivalences TopCat.{u} :=
  ⟨quillenWeakEquivalencesOf (𝟭 TopCat.{u})⟩

/-- The q-model structure on spaces: fibrations the Serre fibrations.
Original citation: May, Ponto, More Concise Algebraic Topology.
See more: May–Sigurdsson, Parametrized Homotopy Theory, arXiv:math/0411656, Definition 4.5.9; Theorem
4.5.10 (G trivial).
Catalogue: ht-def-q-model-structure. -/
scoped instance instFibrations : CategoryWithFibrations TopCat.{u} :=
  ⟨fun _ _ p => IsSerreFibration p⟩

/-- The q-model structure on spaces: cofibrations the retracts of relative `I`-cell complexes.
Original citation: May, Ponto, More Concise Algebraic Topology.
See more: May–Sigurdsson, Parametrized Homotopy Theory, arXiv:math/0411656, Definition 4.5.9; Theorem
4.5.10 (G trivial).
Catalogue: ht-def-q-model-structure. -/
scoped instance instCofibrations : CategoryWithCofibrations TopCat.{u} :=
  ⟨HomotopicalAlgebra.cellRetracts.{u, u} fun n : ℕ => diskBoundaryInclusion.{u} n⟩

end modelCategoryQuillen

end TopCat

namespace Topology.CWSpace

/-- The cell count `κ(X)`: the cardinal of the set of all cells, of every dimension, of the CW
complex `X`.
Original citation: May, Ponto, More Concise Algebraic Topology, §19.3.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: ht-not-the-regular-cardinal-and-the-cell-count-x. -/
def numCells (X : Type u) [TopologicalSpace X] [CWSpace X] : Cardinal.{u} :=
  Cardinal.mk (Σ n, _root_.Topology.CWComplex.cell (univ : Set X) n)

end Topology.CWSpace

namespace TopPair.HomologyPretheory

variable (E : HomologyPretheory.{u} AddCommGrpCat.{u} (ComplexShape.down ℤ)) (κ : Cardinal.{u})

/-- The cardinal of the underlying set of `⊕_{n ∈ ℤ} E_n(∗)`.
Original citation: May, Ponto, More Concise Algebraic Topology, §19.3.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: ht-not-the-regular-cardinal-and-the-cell-count-x. -/
def coefficientCardinal : Cardinal.{u} :=
  Cardinal.mk (Π₀ n : ℤ, (E.H n).obj (TopCat.of PUnit.{u + 1}))

/-- `κ` is a regular cardinal at least the cardinal of `⊕_{n ∈ ℤ} E_n(∗)`.
Original citation: May, Ponto, More Concise Algebraic Topology, §19.3.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: ht-not-the-regular-cardinal-and-the-cell-count-x. -/
def IsCoefficientBound : Prop := κ.IsRegular ∧ E.coefficientCardinal ≤ κ

/-- The class `K`: maps isomorphic, as arrows, to the inclusion `A ⟶ B` of a subcomplex of a CW
complex `B` with `κ(B) ≤ κ` and with the `E`-homology of the pair `(B, A)` vanishing in every
degree.
Original citation: May, Ponto, More Concise Algebraic Topology.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-not-the-class-k-and-a-generating-set-k-of-small-acyclic-cw-pairs. -/
def acyclicCWPairs : MorphismProperty TopCat.{u} := fun _ _ i =>
  ∃ (B : Type u) (_ : TopologicalSpace B) (_ : CWSpace B)
    (A : RelCWComplex.Subcomplex (univ : Set B)), CWSpace.numCells B ≤ κ ∧
    (∀ n, IsZero ((E.Hₚ n).obj (TopPair.ofSubset (X := TopCat.of B) A))) ∧
    Nonempty (CategoryTheory.Arrow.mk i ≅
      CategoryTheory.Arrow.mk (TopCat.ofHom ⟨((↑) : A → B), continuous_subtype_val⟩))

/-- A set `K` of representatives of the class `K`: a family of maps in the class such that every
map of the class is isomorphic, as an arrow, to one of them.
Original citation: May, Ponto, More Concise Algebraic Topology.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-not-the-class-k-and-a-generating-set-k-of-small-acyclic-cw-pairs. -/
structure AcyclicCWPairGenerators where
  /-- the index set -/
  ι : Type u
  /-- the subcomplexes -/
  src : ι → TopCat.{u}
  /-- the ambient complexes -/
  tgt : ι → TopCat.{u}
  /-- the inclusions -/
  map (a : ι) : src a ⟶ tgt a
  /-- every map of the family is in the class `K` -/
  mem (a : ι) : E.acyclicCWPairs κ (map a)
  /-- every map of the class `K` is isomorphic to one of the family -/
  exists_iso ⦃X Y : TopCat.{u}⦄ (f : X ⟶ Y) :
    E.acyclicCWPairs κ f →
      ∃ a, Nonempty (CategoryTheory.Arrow.mk f ≅ CategoryTheory.Arrow.mk (map a))

end TopPair.HomologyPretheory
