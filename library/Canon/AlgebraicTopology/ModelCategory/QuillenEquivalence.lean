import Canon.AlgebraicTopology.ModelCategory.Quillen
import Canon.AlgebraicTopology.Quasicategory.TwoCategory
import Mathlib.AlgebraicTopology.ModelCategory.Bifibrant
import Mathlib.AlgebraicTopology.SimplicialNerve
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

universe v₁ v₂ u₁ u₂ v u

open CategoryTheory Limits HomotopicalAlgebra Simplicial

namespace CategoryTheory.Adjunction

variable {M : Type u₁} [Category.{v₁} M] [ModelCategory M]
  {N : Type u₂} [Category.{v₂} N] [ModelCategory N] {F : M ⥤ N} {G : N ⥤ M}

/-- A Quillen adjunction (Quillen adjoint pair) `F ⊣ G` between model categories: the left adjoint
`F` preserves cofibrations and trivial cofibrations (condition (ii); (i), (iii), (iv) are
equivalent to it).
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 16.2.1.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Definition 4.3.1; Definition 4.5.1(iii); Shulman, Comparing composites of left and right derived
functors, arXiv:0706.2868, Example 5.3.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition C.3.5.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, A.2.5; Riehl, Homotopical categories: from
model categories to (∞,1)-categories, arXiv:1904.00886, Definitions 4.3.1 and 4.5.1(iii);
Hovey–Shipley–Smith, Symmetric spectra, arXiv:math/9801077, Definition 4.1.1.
Original citation: Riehl, Categorical Homotopy Theory, Exercise 11.3.15.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Definitions 4.3.1 and 4.5.1(iii); Hovey–Shipley–Smith, Symmetric spectra, arXiv:math/9801077,
Definition 4.1.1; Bergner–Rezk, Comparison of models for (∞,n)-categories, I, arXiv:1204.2013,
Definition 2.1.
See more: Antieau–Elmanto, A primer for unstable motivic homotopy theory, Definition 3.19.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 2.3.7.
See more: Lurie, Higher Topos Theory (arXiv version numbering), arXiv:math/0608040, §A.2.5;
Proposition A.2.5.1; May–Sigurdsson, Parametrized Homotopy Theory, arXiv:math/0411656;
Hovey–Shipley–Smith, Symmetric spectra, arXiv:math/9801077, Definition 4.1.1.
See more: Dugger, A primer on homotopy colimits, §8.1, unnumbered.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 4.1.1, first sentence.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 4.1.1, second sentence.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition A.1.
See more: Antieau–Elmanto, A primer for unstable motivic homotopy theory, Definition 3.23.
Original citation: Riehl, Categorical Homotopy Theory, p. 140.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Definitions 4.3.1 and 4.5.1(iii); Hovey–Shipley–Smith, Symmetric spectra, arXiv:math/9801077,
Definition 4.1.1; Bergner–Rezk, Comparison of models for (∞,n)-categories, I, arXiv:1204.2013,
Definition 2.1.
Catalogue: ht-def-quillen-adjunction. -/
structure IsQuillen (adj : F ⊣ G) : Prop where
  /-- `F` sends cofibrations to cofibrations -/
  cofibrations_le : cofibrations M ≤ (cofibrations N).inverseImage F
  /-- `F` sends trivial cofibrations to trivial cofibrations -/
  trivialCofibrations_le : trivialCofibrations M ≤ (trivialCofibrations N).inverseImage F

/-- A Quillen equivalence: a Quillen adjunction `F ⊣ G` such that for `X` cofibrant and `Y`
fibrant, a map `f : F X ⟶ Y` is a weak equivalence iff its adjunct `X ⟶ G Y` is.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 16.2.1.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Definition 4.3.1; Definition 4.5.1(iii); Shulman, Comparing composites of left and right derived
functors, arXiv:0706.2868, Example 5.3.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition C.3.5.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Definitions 4.3.1 and 4.5.1(iii); Hovey–Shipley–Smith, Symmetric spectra, arXiv:math/9801077,
Definition 4.1.1; Bergner–Rezk, Comparison of models for (∞,n)-categories, I, arXiv:1204.2013,
Definition 2.1.
Original citation: Riehl, Categorical Homotopy Theory, Exercise 11.3.15.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Definitions 4.3.1 and 4.5.1(iii); Hovey–Shipley–Smith, Symmetric spectra, arXiv:math/9801077,
Definition 4.1.1; Bergner–Rezk, Comparison of models for (∞,n)-categories, I, arXiv:1204.2013,
Definition 2.1.
See more: Antieau–Elmanto, A primer for unstable motivic homotopy theory, Definition 3.19.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 2.3.7.
See more: Lurie, Higher Topos Theory (arXiv version numbering), arXiv:math/0608040, §A.2.5;
Proposition A.2.5.1; May–Sigurdsson, Parametrized Homotopy Theory, arXiv:math/0411656;
Hovey–Shipley–Smith, Symmetric spectra, arXiv:math/9801077, Definition 4.1.1.
See more: Dugger, A primer on homotopy colimits, §8.1, unnumbered.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 4.1.1, first sentence.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 4.1.1, second sentence.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition A.1.
See more: Antieau–Elmanto, A primer for unstable motivic homotopy theory, Definition 3.23.
Original citation: Riehl, Categorical Homotopy Theory, p. 140.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Definitions 4.3.1 and 4.5.1(iii); Hovey–Shipley–Smith, Symmetric spectra, arXiv:math/9801077,
Definition 4.1.1; Bergner–Rezk, Comparison of models for (∞,n)-categories, I, arXiv:1204.2013,
Definition 2.1.
Catalogue: ht-def-quillen-adjunction. -/
structure IsQuillenEquivalence (adj : F ⊣ G) : Prop extends adj.IsQuillen where
  /-- between cofibrant and fibrant objects, `f` is a weak equivalence iff its adjunct is -/
  weakEquivalence_iff (X : M) (Y : N) [IsCofibrant X] [IsFibrant Y] (f : F.obj X ⟶ Y) :
    WeakEquivalence f ↔ WeakEquivalence (adj.homEquiv X Y f)

/-- A connective Quillen equivalence with respect to homotopy-invariant classes `P`, `Q` of
connective objects of `M`, `N`: a Quillen adjunction `F ⊣ G` whose derived functors preserve
connectivity and which satisfies the Quillen equivalence condition on connective objects.
That is, for `X` cofibrant connective and `Y` fibrant connective, `f : F X ⟶ Y` is a weak
equivalence iff its adjunct `X ⟶ G Y` is.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, p. 5, prose (before
Theorem 0.10).
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, orientations, and Thom spectra
via rigid infinite loop space theory, §5.5, unnumbered.
Catalogue: ht-def-connective-quillen-equivalence. -/
structure IsConnectiveQuillenEquivalence (adj : F ⊣ G) (P : ObjectProperty M)
    (Q : ObjectProperty N) : Prop extends adj.IsQuillen where
  /-- connectivity in `M` is invariant under weak equivalence -/
  prop_iff ⦃X X' : M⦄ (w : X ⟶ X') [WeakEquivalence w] : P X ↔ P X'
  /-- connectivity in `N` is invariant under weak equivalence -/
  prop_iff' ⦃Y Y' : N⦄ (w : Y ⟶ Y') [WeakEquivalence w] : Q Y ↔ Q Y'
  /-- the left derived functor preserves connectivity -/
  map_prop (X : M) [IsCofibrant X] : P X → Q (F.obj X)
  /-- the right derived functor preserves connectivity -/
  map_prop' (Y : N) [IsFibrant Y] : Q Y → P (G.obj Y)
  /-- between cofibrant and fibrant connective objects, `f` is a weak equivalence iff its
  adjunct is -/
  weakEquivalence_iff (X : M) (Y : N) [IsCofibrant X] [IsFibrant Y] : P X → Q Y →
    ∀ f : F.obj X ⟶ Y, WeakEquivalence f ↔ WeakEquivalence (adj.homEquiv X Y f)

end CategoryTheory.Adjunction

namespace SSet

/-- The ∞-category `Gpd∞` of ∞-groupoids: the full ∞-subcategory of `Cat∞` spanned by the Kan
complexes, i.e. the simplicial nerve of the full simplicial subcategory of `ι_* qCat` on them.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles, R-module
Thom spectra, and twisted R-homology, §2.1, unnumbered.
Catalogue: ht-con-the-categories-cat-of-categories-and-gpd-of-groupoids. -/
noncomputable def quasicategoryOfKanComplexes : SSet.{u + 1} :=
  SimplicialNerve (ObjectProperty.FullSubcategory
    (fun X : QCat.{u} => KanComplex X.obj : ObjectProperty QCat.KanCore.{u}))

end SSet

namespace HomotopicalAlgebra

/-- The ∞-category `N(M^cf)` of a simplicial model category `M`: the simplicial nerve of the
full simplicial subcategory of cofibrant-fibrant objects.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles, R-module
Thom spectra, and twisted R-homology, §2.1, unnumbered.
Catalogue: ht-con-the-categories-cat-of-categories-and-gpd-of-groupoids. -/
noncomputable def bifibrantSimplicialNerve (M : Type u) [Category.{v} M] [ModelCategory M]
    [SimplicialCategory M] [SimplicialModelCategory M] : SSet.{max u v} :=
  SimplicialNerve (BifibrantObject M)

end HomotopicalAlgebra
