import Mathlib.Algebra.Homology.HomotopyCofiber
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

universe u v

open CategoryTheory Limits

namespace HomologicalComplex

variable (V : Type u) [Category.{v} V] {ι : Type*}

/-- The category of short exact sequences `0 → A → B → C → 0` of chain complexes: its objects
are the short complexes of chain complexes that are short exact, and its morphisms are the
commutative diagrams of chain maps between them (Mathlib's morphisms of `ShortComplex`). It is
the full subcategory of `ShortComplex (HomologicalComplex V c)` on the short exact objects.
See more: Friedl, Algebraic Topology I–VI, §43.4, definition p. 1115 and Remark after Lemma 43.10.
Catalogue: ht-def-category-of-chain-complexes. -/
abbrev ShortExactSequence [HasZeroMorphisms V] (c : ComplexShape ι) : Type _ :=
  ObjectProperty.FullSubcategory fun S : ShortComplex (HomologicalComplex V c) => S.ShortExact

variable {V} [Preadditive V] [HasBinaryBiproducts V] {c : ComplexShape ι} [DecidableRel c.Rel]

/-- The cone `Cone(C) = C(Id)` on a chain complex: the algebraic mapping cone of the identity
chain map, with `Cone(C)_n = C_{n-1} ⊕ C_n` and `∂(a, b) = (-∂a, a + ∂b)`. This formula is the
`ComplexShape.down` reading of a declaration stated for any shape `c`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 11.21.
See more: Lück, A Basic Introduction to Surgery Theory, §2.2, Definition 2.6 and preceding text;
Adams-Florou, Homeomorphisms, homotopy equivalences and chain complexes (PhD thesis),
arXiv:1205.3024, Definition 7.21; Friedman, Singular intersection homology (2019 manuscript), A.3.
Catalogue: ht-def-algebraic-cone-on-a-chain-complex. -/
noncomputable abbrev cone (K : HomologicalComplex V c) : HomologicalComplex V c :=
  HomologicalComplex.homotopyCofiber (𝟙 K)

end HomologicalComplex

namespace ChainComplex

variable {V : Type u} [Category.{v} V] [HasZeroMorphisms V]

/-- A chain complex `⋯ → C₂ → C₁ → C₀` is acyclic if `H_i(C) = 0` for all `i > 0`, i.e. it is
exact in every positive degree; `H₀(C)` is not constrained. (Mathlib's
`HomologicalComplex.Acyclic` also asks exactness in degree `0`.)
The definition is read of the displayed sequence, which ends at `C₀`: exactness is
asked at each `C_i` with `i > 0` and nothing is asked at `C₀`.
The word is also used in a second sense. That use is read as
exactness in every degree, degree `0` included (it excludes a non-zero complex concentrated in
degree `0`); that sense is `HomologicalComplex.Acyclic`, not `ChainComplex.IsAcyclic`. The
library keeps both senses, each under its own name.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 2.21.
See more: Goerss–Schemmerhorn, Model Categories and Simplicial Methods, arXiv:math/0609537, §1.1.
Catalogue: ht-def-acyclic-chain-complex. -/
def IsAcyclic (C : ChainComplex V ℕ) : Prop :=
  ∀ i : ℕ, 0 < i → C.ExactAt i

end ChainComplex
