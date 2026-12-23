/-
The canonical morphism from the two-sided bar construction of an algebra on `[-1, 1]`.
-/
import Canon.Lemmas.ComparisonTheorems.RelativeTensor.Proofs.PairColimits
import Canon.Lemmas.FurtherNotions.GluedExcision.Comparison

/-!
# The canonical morphism from the two-sided bar construction

An algebra on `[-1, 1]` with values in a symmetric monoidal ∞-category is an associative algebra `A`
with a right module `M` and a left module `N`.  A cocone with the vertex `Y` under its values on the
disc-like subsets gives a morphism to `Y` from the relative tensor product `M ⊗_A N`, which is the
realisation of the two-sided bar construction.

## Main definition and results

* `ComparisonTheorems.IntervalModules.IsBarMorphism`: this morphism.
* `ComparisonTheorems.IntervalModules.IsBarMorphism.isInvertibleEdge_iff`: it is an equivalence exactly
  when the cocone is a colimit cocone.
* `ComparisonTheorems.IntervalModules.exists_isBarMorphism`: it exists as soon as `M ⊗_A N` does.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Set
open InfinityCat FactorizationHomology ComparisonTheorems.IntervalAlgebra
open FurtherNotions.GluedExcision (IsFollowedBy exists_isFollowedBy
  isColimitCocone_iff_isInvertibleEdge)

namespace ComparisonTheorems.IntervalModules

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {T : (IntervalOp.{u} (Icc (-1 : ℝ) 1)).1 ⟶ V}
  {E : assocRL.{u + 1}.1 ⟶ V} {X Y : (underlying q : SSet.{u + 1}) _⦋0⦌}
  {c : nerve (IntervalOp.Disc.{u} (Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶ (underlying q : SSet.{u + 1})}

/-- Let `c` be a cocone with the vertex `Y` under the values on the disc-like subsets of `[-1, 1]`
of the algebra with two modules `E`.  The morphism `u` from `X` to `Y` *is the one that `c` gives on
the two-sided bar construction*:

* `X` is the geometric realisation of the two-sided bar construction `S`, by the colimit cocone `b`;
* `t` consists of morphisms from the values on the disc-like subsets to `X`.  A subset that contains
  both end points has the value `S` at the number of its gaps, and there `t` is `b`;
* `t` followed by `u` is `c`. -/
def IsBarMorphism (q : V ⟶ NFin.{u + 1}) (E : assocRL.{u + 1}.1 ⟶ V)
    {X Y : (underlying q : SSet.{u + 1}) _⦋0⦌}
    (c : nerve (IntervalOp.Disc.{u} (Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶ (underlying q : SSet.{u + 1}))
    (u : Edge X Y) : Prop :=
  ∃ S b t, IsBarConstruction q E S ∧ (ι₀ ≫ b = S ∧ IsColimitCocone b X) ∧
    (ι₁ ≫ t = SSet.const X ∧
      AreEquivalentFunctors (nerveMap BothEnds.ι ▷ Δ[1] ≫ t) (gaps ▷ Δ[1] ≫ b)) ∧
    ι₀ ≫ c = ι₀ ≫ t ∧ IsFollowedBy t u c

variable [IsSymmetricMonoidal q] (hE : IsAlgebraOf (Icc (-1) 1) q E T)
  (h₀ : ι₀ ≫ c = valueDiagram hE.2.1) (h₁ : ι₁ ≫ c = SSet.const Y)

include hE h₀ h₁

/-- **The morphism from the bar construction is an equivalence** exactly when the cocone is a
colimit cocone. -/
theorem IsBarMorphism.isInvertibleEdge_iff {u : Edge X Y} (hu : IsBarMorphism q E c u) :
    IsInvertibleEdge u ↔ IsColimitCocone c Y := by
  have : Quasicategory (underlying q : SSet.{u + 1}) := quasicategory_fibre q _
  obtain ⟨S, b, t, hS, ⟨hb₀, hb⟩, ⟨ht, hbt⟩, hct, hu⟩ := hu
  have ht₀ := hct.symm.trans h₀
  have key := (((colimits_of_intervals ⟨‹_›, hE.2.1, hE.2.2.1⟩ hE.1 hE.2.2.2).2.2 S hS).2 t X ht₀
    ht).2.2 b hb₀ hb.1 hbt
  exact (isColimitCocone_iff_isInvertibleEdge (key.2 hb) hct h₁ hu).symm

/-- **If the relative tensor product exists**, there is a morphism from it. -/
theorem exists_isBarMorphism (hX : IsRelativeTensorProduct q E X) :
    ∃ u : Edge X Y, IsBarMorphism q E c u := by
  have : Quasicategory (underlying q : SSet.{u + 1}) := quasicategory_fibre q _
  obtain ⟨k₁, -, k₃⟩ := colimits_of_intervals ⟨‹_›, hE.2.1, hE.2.2.1⟩ hE.1 hE.2.2.2
  obtain ⟨t, ht₀, ht⟩ := (k₁ X).2 hX
  obtain ⟨S, hS, -⟩ := hX
  obtain ⟨-, ⟨b, hb₀, hb₁, hb⟩, key⟩ := (k₃ S hS).2 t X ht₀ ht.1
  obtain ⟨u, hu⟩ := exists_isFollowedBy ht (h₀.trans ht₀.symm) h₁
  exact ⟨u, S, b, t, hS, ⟨hb₀, (key b hb₀ hb₁ hb).1 ht⟩, ⟨ht.1, hb⟩, h₀.trans ht₀.symm, hu⟩

/-- **A colimit cocone** is one for which the relative tensor product exists and each morphism from
it is an equivalence. -/
theorem isColimitCocone_iff_isBarMorphism : IsColimitCocone c Y ↔
    (∃ X, ∃ u : Edge X Y, IsBarMorphism q E c u) ∧
      ∀ X (u : Edge X Y), IsBarMorphism q E c u → IsInvertibleEdge u := by
  refine ⟨fun h => ⟨⟨Y, exists_isBarMorphism hE h₀ h₁ ?_⟩, fun X u hu =>
    (hu.isInvertibleEdge_iff hE h₀ h₁).2 h⟩, fun ⟨⟨X, u, hu⟩, h⟩ =>
      (hu.isInvertibleEdge_iff hE h₀ h₁).1 (h X u hu)⟩
  exact ((colimits_of_intervals ⟨‹_›, hE.2.1, hE.2.2.1⟩ hE.1 hE.2.2.2).1 Y).1 ⟨c, h₀, h⟩

end ComparisonTheorems.IntervalModules
