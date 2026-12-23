import Canon.CategoryTheory.Enriched.LiftingProperties
import Canon.CategoryTheory.Enriched.Limits.Weighted
import Canon.Topology.Category.DeltaGenerated
import Mathlib.AlgebraicTopology.ModelCategory.Basic
import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj
import Mathlib.Topology.Homotopy.HomotopyGroup

universe w v u v' u'

open CategoryTheory Limits MonoidalCategory Opposite HomotopicalAlgebra unitInterval Topology

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- A class `F` of morphisms is an *injective class* if every morphism `f` factors as `f = i ≫ q`
with `q ∈ F` and `i` having the left lifting property with respect to every morphism of `F`.
See more: Schwede, Symmetric spectra, §3, unnumbered, immediately after Definition 3.3.
Catalogue: ht-def-injective-class-2. -/
def MorphismProperty.IsInjectiveClass (F : MorphismProperty C) : Prop :=
  F.llp.HasFactorization F

namespace Functor

variable {D : Type u'} [Category.{v'} D]

/-- A functor `R : D ⥤ C` to a model category *creates a model structure* on `D` if `D` has a
model structure whose weak equivalences, resp. fibrations, are the maps `f` with `R f` a weak
equivalence, resp. fibration, and whose cofibrations are the maps with the left lifting property
with respect to the maps that are both fibrations and weak equivalences in this sense.
See more: Schwede, Symmetric spectra, Definition 1.4.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §3, unnumbered (p. 9, prose).
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.3.5(ii).
See more: Balchin–Garner, Bousfield localisation and colocalisation of one-dimensional model
structures, arXiv:1801.02775, Definition 1 (projectively lifted); Lenz, G-global homotopy theory and
algebraic K-theory, arXiv:2012.12676, Definition 1.1.7; Barthel–May–Riehl, Six model structures for
DG-modules over DGAs, arXiv:1310.1159, 6.3.
Catalogue: ht-def-created-model-structure. -/
def CreatesModelStructure [ModelCategory C] (R : D ⥤ C) : Prop :=
  ∃ M : ModelCategory D, letI := M;
    weakEquivalences D = (weakEquivalences C).inverseImage R ∧
    fibrations D = (fibrations C).inverseImage R ∧
    cofibrations D = ((fibrations C).inverseImage R ⊓ (weakEquivalences C).inverseImage R).llp

/-- A functor `F : C ⥤ D` *detects and preserves weak equivalences* of the full subcategory of
`C` on the objects satisfying `P` if a map `f` between such objects is a weak equivalence if and
only if `F f` is.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 4.1.5.
Catalogue: ht-def-a-functor-detects-and-preserves-weak-equivalences-of-a-subca. -/
def DetectsAndPreservesWeakEquivalencesOn [CategoryWithWeakEquivalences C]
    [CategoryWithWeakEquivalences D] (F : C ⥤ D) (P : ObjectProperty C) : Prop :=
  ∀ ⦃X Y : C⦄, P X → P Y → ∀ f : X ⟶ Y, weakEquivalences C f ↔ weakEquivalences D (F.map f)

end Functor

/-- The lifting comparison map `A(i*, p*) : A(X, E) ⟶ A(A, E) ×_{A(A, B)} A(X, B)` of a
`V`-enriched category, for `i : A ⟶ X` and `p : E ⟶ B`, induced by `A(i, E)` and `A(X, p)`: the
pullback-corner map `(eHomSq V i p).π` of `CategoryTheory.eHomSq`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, (5.11).
Catalogue: ht-not-the-lifting-property-comparison-map-a-i-p. -/
noncomputable abbrev liftingComparison (V : Type u') [Category.{v'} V] [MonoidalCategory V]
    [HasPullbacks V] [EnrichedOrdinaryCategory V C] {A X E B : C} (i : A ⟶ X) (p : E ⟶ B) :
    (X ⟶[V] E) ⟶ (eHomSq V i p).pt :=
  (eHomSq V i p).π

end CategoryTheory

namespace TopCat

/-- A map of spaces `q` is a *Serre fibration*: it has the homotopy lifting property for `Iⁿ`.
See more: Friedl, Algebraic Topology I–VI, §112.1, first definition, (3); Rădulescu-Banu, Cofibrations
in homotopy theory, arXiv:math/0610009, Definition 3.1.14; Rognes, Spectral Sequences, Definition
4.1.1.
See more: May, A Concise Course in Algebraic Topology, §1, unnumbered (p. 49).
Original citation: Riehl, Categorical Homotopy Theory, Example 11.1.3.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §4, Lemma on Serre
fibrations and cubes; Rognes, Spectral Sequences, Definition 4.1.1.
Catalogue: ht-def-serre-fibration. -/
def IsSerreFibration {X Y : TopCat.{w}} (q : X ⟶ Y) : Prop :=
  ∀ (n : ℕ) (g : C(I^(Fin n), X)) (H : C((I^(Fin n)) × I, Y)), (∀ c, H (c, 0) = q.hom (g c)) →
    ∃ G : C((I^(Fin n)) × I, X), (∀ c, G (c, 0) = g c) ∧ q.hom.comp G = H

end TopCat

namespace DeltaGenerated

/-- Delta-generated spaces are cartesian monoidal: the tensor product is the categorical product
of `DeltaGenerated`, the Delta-generated (k-ified) product of spaces.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition 4.2.
See more: Miller, Lectures on Algebraic Topology.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 5.12.
Catalogue: ht-def-topological-model-category. -/
noncomputable instance cartesianMonoidalCategory : CartesianMonoidalCategory DeltaGenerated.{w} :=
  .ofHasFiniteProducts

end DeltaGenerated
