import Canon.AlgebraicTopology.SimplicialCategory.DwyerKan
import Canon.Topology.Category.CompactlyGenerated
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.CategoryTheory.Quotient
import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.Topology.Homotopy.Equiv

universe w u u₁ u₂

open CategoryTheory Topology

namespace CompactlyGenerated

/-- A compactly generated space `X` has the homotopy type of a CW complex: there are a Hausdorff
space `Y` whose points form a CW complex and a homotopy equivalence `X ≃ₕ Y`.
Original citation: May, Ponto, More Concise Algebraic Topology.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §5, definition of CW space
and HCWSP.
Catalogue: ht-def-homotopy-category-5. -/
def HasCWHomotopyType : ObjectProperty CompactlyGenerated.{u, u} := fun X =>
  ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T2Space Y),
    Nonempty (Topology.CWComplex (Set.univ : Set Y)) ∧ Nonempty (ContinuousMap.HomotopyEquiv X Y)

/-- The full subcategory of `U` on the compactly generated spaces satisfying
`HasCWHomotopyType`, i.e. those homotopy equivalent to a Hausdorff CW complex.
Original citation: May, Ponto, More Concise Algebraic Topology.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §5, definition of CW space
and HCWSP.
Catalogue: ht-def-homotopy-category-5. -/
abbrev CWHomotopyType : Type (u + 1) := HasCWHomotopyType.{u}.FullSubcategory

/-- Two maps of CW homotopy types are related when they are homotopic.
Original citation: May, Ponto, More Concise Algebraic Topology.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §5, definition of CW space
and HCWSP.
Catalogue: ht-def-homotopy-category-5. -/
def homotopicRel : HomRel CWHomotopyType.{u} := fun _ _ f g =>
  (ConcreteCategory.hom f.hom).Homotopic (ConcreteCategory.hom g.hom)

/-- May–Ponto's homotopy category `HoU`: the quotient of `CWHomotopyType` (spaces of CW
homotopy type), with maps identified when homotopic.
Original citation: May, Ponto, More Concise Algebraic Topology.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §5, definition of CW space
and HCWSP.
Catalogue: ht-def-homotopy-category-5. -/
def HomotopyCategory : Type (u + 1) := CategoryTheory.Quotient homotopicRel.{u}

/-- The category structure of `HoU`, that of the quotient by homotopy.
Original citation: May, Ponto, More Concise Algebraic Topology.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §5, definition of CW space
and HCWSP.
Catalogue: ht-def-homotopy-category-5. -/
instance : Category.{u} HomotopyCategory.{u} :=
  inferInstanceAs (Category (CategoryTheory.Quotient homotopicRel))

/-- The quotient functor `U ⊇ CW homotopy types → HoU`, sending a map to its homotopy class.
Original citation: May, Ponto, More Concise Algebraic Topology.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §5, definition of CW space
and HCWSP.
Catalogue: ht-def-homotopy-category-5. -/
def toHomotopyCategory : CWHomotopyType.{u} ⥤ HomotopyCategory.{u} :=
  Quotient.functor _

end CompactlyGenerated

namespace CategoryTheory.EnrichedCategory

variable {M : Type u} [EnrichedCategory TopCat.{w} M]

/-- For maps `p α : m → mα` (points of the mapping spaces `M(m, mα)`) and an object `x`, the
comparison `M(x, m) → ∏_α M(x, mα)`, `f ↦ (p α ∘ f)_α`; it is natural in `x`.
Original citation: Riehl, Categorical Homotopy Theory, §3.0.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Example 1.2.13.1.
Catalogue: ht-def-homotopy-product. -/
def homotopyProductComparison {ι : Type w} {m : M} {mα : ι → M}
    (p : ∀ i, (m ⟶[TopCat.{w}] mα i)) (x : M) :
    (x ⟶[TopCat.{w}] m) ⟶ TopCat.of (∀ i, (x ⟶[TopCat.{w}] mα i)) :=
  TopCat.ofHom ⟨fun f i => eComp TopCat.{w} x m (mα i) (f, p i), continuous_pi fun i =>
    (eComp TopCat.{w} x m (mα i)).hom.continuous.comp (continuous_id.prodMk continuous_const)⟩

/-- `m` with maps `p α : m → mα` is a homotopy product of the family `mα` in the topologically
enriched category `M`: for every object `x` the comparison `M(x, m) → ∏_α M(x, mα)` is a weak
homotopy equivalence (here: the induced map of singular simplicial sets, `TopCat.toSSet.map`,
is a weak equivalence of simplicial sets).
Original citation: Riehl, Categorical Homotopy Theory, §3.0.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Example 1.2.13.1.
Catalogue: ht-def-homotopy-product. -/
def IsHomotopyProduct {ι : Type w} {m : M} {mα : ι → M} (p : ∀ i, (m ⟶[TopCat.{w}] mα i)) :
    Prop :=
  ∀ x : M, SSet.IsWeakEquivalence (TopCat.toSSet.map (homotopyProductComparison p x))

end CategoryTheory.EnrichedCategory

/-- `S_* : Top-Cat ⥤ sSet-Cat`: a topological category becomes the simplicial category with the
same objects and mapping spaces the total singular complexes `Sing C(x, y)`.
Original citation: Riehl, Categorical Homotopy Theory, p. 221-222.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, §1.1.4, prose after Remark 1.1.4.3.
Catalogue: ht-con-induced-change-of-base-adjunction-between-simplicial-categor. -/
noncomputable abbrev TopCat.singularChangeOfBase :
    EnrichedCat.{w, w + 1, u} TopCat.{w} ⥤ EnrichedCat.{w, w + 1, u} SSet.{w} :=
  EnrichedCat.changeOfBase TopCat.toSSet

namespace CategoryTheory.EnrichedFunctor

variable {C : Type u₁} [EnrichedCategory TopCat.{w} C] {D : Type u₂} [EnrichedCategory TopCat.{w} D]

/-- A `Top`-functor `F : C → D` is a weak (Dwyer–Kan) equivalence of topological categories:
`hF : hC → hD` is essentially surjective and every `C(x, y) → D(Fx, Fy)` is a weak homotopy
equivalence; that is, `S_* F` is a Dwyer–Kan equivalence of simplicial categories (`π₀ Sing` is
`π₀`, and weak homotopy equivalences are the maps `f` with `Sing f` a weak equivalence).
Original citation: Riehl, Categorical Homotopy Theory, p. 222.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Definition 1.1.3.6; Bergner–Rezk, Comparison
of models for (∞,n)-categories, I, arXiv:1204.2013, Definition 3.3.
Catalogue: ht-def-dwyer-kan-equivalence. -/
def IsTopologicalDwyerKanEquivalence (F : EnrichedFunctor TopCat.{w} C D) : Prop :=
  (F.transportEnrichment TopCat.toSSet).IsDwyerKanEquivalence

end CategoryTheory.EnrichedFunctor
