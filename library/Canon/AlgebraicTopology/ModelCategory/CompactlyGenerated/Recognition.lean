import Canon.AlgebraicTopology.ModelCategory.CompactlyGenerated
import Canon.CategoryTheory.SmallObject.RelativeCellComplex

universe w w' w'' t v u v₁ u₁

open CategoryTheory MonoidalCategory Limits Opposite MorphismProperty

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C]

/-- A class `W` of maps is a *class of weak equivalences* (a subcategory of weak equivalences) if
it contains every identity, is closed under retracts, and has the two-out-of-three property:
for composable maps `u`, `v` with composite `w`, if two of `u`, `v`, `w` lie in `W`, then so
does the third. This includes closure under composition.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 14.1.4.
See more: May–Sigurdsson, Parametrized Homotopy Theory, arXiv:math/0411656, Definition 4.5.4;
Hovey–Shipley–Smith, Symmetric spectra, arXiv:math/9801077.
Catalogue: ht-def-class-of-weak-equivalences-2-out-of-3-property. -/
class IsWeakEquivalenceClass (W : MorphismProperty C) : Prop
    extends W.ContainsIdentities, W.IsStableUnderRetracts, W.HasTwoOutOfThreeProperty

end CategoryTheory.MorphismProperty

namespace HomotopicalAlgebra

section Cells

variable {C : Type u} [Category.{v} C] {α : Type t} {A B : α → C} (g : ∀ a, A a ⟶ B a)

/-- Let `κ` be a cardinal. An object `X` is *`κ`-small with respect to `I`* (the family `g`) if,
for every regular cardinal `μ ≥ κ` and every relative `I`-cell complex indexed by `μ`, the
canonical comparison map from the colimit of the homs from `X` into the stages of the
`μ`-sequence to the homs from `X` into its colimit is a bijection. Equivalently, `M(X, -)`
preserves the colimit of the `μ`-sequence.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.1.7.
See more: Hovey, Monoidal model categories, arXiv:math/9803002, Definition 1.5.
Catalogue: ht-def-smallness-with-respect-to-a-class-of-maps. -/
@[pp_with_univ]
def IsCardinalCellSmall (X : C) (κ : Cardinal.{w'}) : Prop :=
  ∀ (μ : Cardinal.{w'}) [Fact μ.IsRegular] [OrderBot μ.ord.ToType], κ ≤ μ →
    ∀ ⦃Y Z : C⦄ (f : Y ⟶ Z) (c : RelativeCellComplex.{w} (fun (_ : μ.ord.ToType) ↦ g) f),
      PreservesColimit c.F (coyoneda.obj (op X))

/-- An object `X` is *small with respect to `I`* if it is `κ`-small with respect to `I` for
some cardinal `κ`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.1.7.
See more: Hovey, Monoidal model categories, arXiv:math/9803002, Definition 1.5.
Catalogue: ht-def-smallness-with-respect-to-a-class-of-maps. -/
@[pp_with_univ]
def IsCellSmall (X : C) : Prop :=
  ∃ κ : Cardinal.{w'}, IsCardinalCellSmall.{w} g X κ

/-- The set `I` permits the small object argument: the domain of every map
of `I` is small with respect to `I`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.1.7.
See more: Hovey, Monoidal model categories, arXiv:math/9803002, Definition 1.5.
Catalogue: ht-def-smallness-with-respect-to-a-class-of-maps. -/
@[pp_with_univ]
def PermitsSmallObjectArgument : Prop :=
  ∀ a, IsCellSmall.{w, w'} g (A a)

/-- An object `X` is compact with respect to `I` if, for every relative `I`-cell complex
`Y ⟶ Z` of length `ω` with stages `Z_n` (so `Z = colim_n Z_n`), the hom functor out of `X`
preserves this colimit: the canonical map from `colim_n M(X, Z_n)` to `M(X, colim_n Z_n)` is a
bijection.
The number of cells attached at each stage is unbounded.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.1.6.
See more: May–Sigurdsson, Parametrized Homotopy Theory, arXiv:math/0411656, Definition 4.5.1(ii);
Barthel–May–Riehl, Six model structures for DG-modules over DGAs, arXiv:1310.1159; Malkiewich,
Spectra and stable homotopy theory, Definition 5.1.11.
Catalogue: ht-def-compactness-with-respect-to-a-class-of-maps. -/
@[pp_with_univ]
def IsCellCompact (X : C) : Prop :=
  ∀ ⦃Y Z : C⦄ (f : Y ⟶ Z) (c : RelativeCellComplex.{w} (fun (_ : ℕ) ↦ g) f),
    PreservesColimit c.F (coyoneda.obj (op X))

/-- The set `I` permits the compact object argument: the domain of every
map of `I` is compact with respect to `I`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.1.6.
See more: May–Sigurdsson, Parametrized Homotopy Theory, arXiv:math/0411656, Definition 4.5.1(ii);
Barthel–May–Riehl, Six model structures for DG-modules over DGAs, arXiv:1310.1159; Malkiewich,
Spectra and stable homotopy theory, Definition 5.1.11.
Catalogue: ht-def-compactness-with-respect-to-a-class-of-maps. -/
@[pp_with_univ]
def PermitsCompactObjectArgument : Prop :=
  ∀ a, IsCellCompact.{w} g (A a)

/-- The retracts, in the arrow category, of the relative `I`-cell complexes of every length
(`λ`-complexes for every ordinal `λ` in the universe `w'`).
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.1.1.
See more: Barthel–May–Riehl, Six model structures for DG-modules over DGAs, arXiv:1310.1159,
Definition 6.2, 6.5 (ω-complexes); Riehl, arXiv:1904.00886, Definition 3.1.9 (transfinite);
Riehl–Verity, The theory and practice of Reedy categories, arXiv:1304.6871, Definition 5.4.
Catalogue: ht-def-cellular-class-generated-by-i. -/
@[pp_with_univ]
def cellRetracts : MorphismProperty C :=
  retracts fun _ _ f ↦ IsRelativeCellComplex.{w, w'} g f

/-- The retracts, in the arrow category, of the relative `I`-cell `ω`-complexes.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.1.1.
See more: Barthel–May–Riehl, Six model structures for DG-modules over DGAs, arXiv:1310.1159,
Definition 6.2, 6.5 (ω-complexes); Riehl, arXiv:1904.00886, Definition 3.1.9 (transfinite);
Riehl–Verity, The theory and practice of Reedy categories, arXiv:1304.6871, Definition 5.4.
Catalogue: ht-def-cellular-class-generated-by-i. -/
@[pp_with_univ]
def sequentialCellRetracts : MorphismProperty C :=
  retracts fun _ _ f ↦ IsSequentialRelativeCellComplex.{w} g f

/-- The class `C(I)`: the retracts of relative `I`-cell complexes. When `I` is compact,
May–Ponto reinterpret `C(I)` as the retracts of relative `I`-cell `ω`-complexes only.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.1.1.
See more: Barthel–May–Riehl, Six model structures for DG-modules over DGAs, arXiv:1310.1159,
Definition 6.2.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.1.6.
See more: May–Sigurdsson, Parametrized Homotopy Theory, arXiv:math/0411656, Definition 4.5.1(ii).
Catalogue: ht-def-cellular-class-generated-by-i.
Catalogue: ht-def-compactness-with-respect-to-a-class-of-maps. -/
@[pp_with_univ]
def cellularClass : MorphismProperty C := fun _ _ f ↦
  (PermitsCompactObjectArgument.{w} g → sequentialCellRetracts.{w} g f) ∧
    (¬ PermitsCompactObjectArgument.{w} g → cellRetracts.{w, w'} g f)

end Cells

namespace ModelCategory

variable (C : Type u) [Category.{v} C] [ModelCategory C]

/-- Sets `I` and `J` *generating* the model structure `(W, C, F)` of `C`: families of maps
indexed by types in `w` such that `F = J□` and the acyclic fibrations are exactly the maps
with the right lifting property with respect to `I`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.2.1.
See more: May–Sigurdsson, Parametrized Homotopy Theory, arXiv:math/0411656, Definition 4.5.3;
Schwede–Shipley, Algebras and modules in monoidal model categories, arXiv:math/9801082.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 5.9.
Catalogue: ht-def-compactly-generated-model-structure. -/
structure Generators where
  /-- the index set of the generating cofibrations `I` -/
  ιI : Type w
  /-- the domains of the maps of `I` -/
  A : ιI → C
  /-- the codomains of the maps of `I` -/
  B : ιI → C
  /-- the generating cofibrations -/
  i (a : ιI) : A a ⟶ B a
  /-- the index set of the generating acyclic cofibrations `J` -/
  ιJ : Type w
  /-- the domains of the maps of `J` -/
  K : ιJ → C
  /-- the codomains of the maps of `J` -/
  L : ιJ → C
  /-- the generating acyclic cofibrations -/
  j (b : ιJ) : K b ⟶ L b
  /-- the fibrations are the maps with the right lifting property with respect to `J` -/
  rlp_J : (ofHoms j).rlp = fibrations C
  /-- the acyclic fibrations are the maps with the right lifting property with respect to `I` -/
  rlp_I : (ofHoms i).rlp = trivialFibrations C

/-- A model category `C` (bicomplete, as May–Ponto assume throughout) is *compactly generated*
if its model structure is generated by sets `I` and `J` that are compact, that is, that permit
the compact object argument.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.2.1.
See more: May–Sigurdsson, Parametrized Homotopy Theory, arXiv:math/0411656, Definition 4.5.3; Ramero,
∞-Categories and Homotopical Algebra, 4.3.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 5.9.
Catalogue: ht-def-compactly-generated-model-structure. -/
class IsCompactlyGenerated : Prop where
  /-- `C` is complete -/
  hasLimits : HasLimits C
  /-- `C` is cocomplete -/
  hasColimits : HasColimits C
  /-- compact generating sets exist -/
  exists_generators : ∃ G : Generators.{w} C,
    PermitsCompactObjectArgument.{w} G.i ∧ PermitsCompactObjectArgument.{w} G.j

/-- MMSS's *compactly generated* model category, for `U : C ⥤ D` with `D` tensored over spaces:
the model structure is generated by sets `I` and `J` that satisfy the Cofibration Hypothesis
and whose domains are compact relative to h-cofibration sequences.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.2.1.
See more: May–Sigurdsson, Parametrized Homotopy Theory, arXiv:math/0411656, Definition 4.5.3; Ramero,
∞-Categories and Homotopical Algebra, 4.3.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 5.9.
Catalogue: ht-def-compactly-generated-model-structure. -/
def IsCompactlyGeneratedAlong {D : Type u₁} [Category.{v₁} D]
    [MonoidalLeftAction TopCat.{w''} D] (U : C ⥤ D) : Prop :=
  HasLimits C ∧ HasColimits C ∧ ∃ G : Generators.{w} C,
    CofibrationHypothesis.{w} U (ofHoms G.i) ∧ CofibrationHypothesis.{w} U (ofHoms G.j) ∧
      (∀ a, IsCompactRelHCofibrations U (G.A a)) ∧ ∀ b, IsCompactRelHCofibrations U (G.K b)

end ModelCategory

end HomotopicalAlgebra
