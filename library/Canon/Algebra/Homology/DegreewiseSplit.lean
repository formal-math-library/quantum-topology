import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.CategoryTheory.MorphismProperty.Basic

universe v u

open CategoryTheory Limits

namespace HomologicalComplex

variable {V : Type u} [Category.{v} V] [HasZeroMorphisms V] {ι : Type*}

variable (V) in
/-- The r-cofibrations: the maps `f : X ⟶ Y` of complexes which are degreewise split
monomorphisms, i.e. every component `f.f i : X.X i ⟶ Y.X i` admits a retraction in `V`. The
retractions are not required to commute with the differentials.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 18.3.3.
See more: Barthel–May–Riehl, Six model structures for DG-modules over DGAs, arXiv:1310.1159,
Definition 1.11; Lurie, Higher Algebra, Remark 1.3.2.15; Blumberg–Mandell, Localization for THH(ku),
arXiv:1111.4003.
Catalogue: ht-def-degreewise-split-monomorphism-epimorphism-of-chain-complexes. -/
def degreewiseSplitMonomorphisms (c : ComplexShape ι) :
    MorphismProperty (HomologicalComplex V c) :=
  fun _ _ f => ∀ i, IsSplitMono (f.f i)

variable (V) in
/-- The r-fibrations: the maps `f : X ⟶ Y` of complexes which are degreewise split
epimorphisms, i.e. every component `f.f i : X.X i ⟶ Y.X i` admits a section in `V`. The
sections are not required to commute with the differentials.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 18.3.3.
See more: Barthel–May–Riehl, Six model structures for DG-modules over DGAs, arXiv:1310.1159,
Definition 1.11; Lurie, Higher Algebra, Remark 1.3.2.15; Blumberg–Mandell, Localization for THH(ku),
arXiv:1111.4003.
Catalogue: ht-def-degreewise-split-monomorphism-epimorphism-of-chain-complexes. -/
def degreewiseSplitEpimorphisms (c : ComplexShape ι) :
    MorphismProperty (HomologicalComplex V c) :=
  fun _ _ f => ∀ i, IsSplitEpi (f.f i)

end HomologicalComplex

namespace CategoryTheory.ShortComplex

variable {V : Type u} [Category.{v} V] [Preadditive V] {ι : Type*} {c : ComplexShape ι}

/-- A short complex `X ⟶ Y ⟶ Z` of complexes is `R`-split (degreewise split) if in every
degree `i` the short complex `X.X i ⟶ Y.X i ⟶ Z.X i` in `V` admits a splitting: a retraction of
`X.X i ⟶ Y.X i` and a section of `Y.X i ⟶ Z.X i` whose two idempotents sum to `𝟙 (Y.X i)`. Such
a sequence is short exact; the splittings need not commute with the differentials.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 18.3.3.
See more: Barthel–May–Riehl, Six model structures for DG-modules over DGAs, arXiv:1310.1159,
Definition 1.11; Lurie, Higher Algebra, Remark 1.3.2.15; Blumberg–Mandell, Localization for THH(ku),
arXiv:1111.4003.
Catalogue: ht-def-degreewise-split-monomorphism-epimorphism-of-chain-complexes. -/
def IsDegreewiseSplit (S : ShortComplex (HomologicalComplex V c)) : Prop :=
  ∀ i, Nonempty (S.map (HomologicalComplex.eval V c i)).Splitting

end CategoryTheory.ShortComplex
