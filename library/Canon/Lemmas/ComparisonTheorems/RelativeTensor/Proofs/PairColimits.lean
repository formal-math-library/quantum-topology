import Canon.InfinityCat.EquivalentFunctors
import Canon.Lemmas.ComparisonTheorems.RelativeTensor.BarConstruction
import Canon.Lemmas.ComparisonTheorems.RelativeTensor.BarOfEnds
import Canon.Lemmas.ComparisonTheorems.RelativeTensor.Proofs.GapColimits
import Canon.Lemmas.InfinityCat.ForgetConservative
import Canon.Lemmas.FurtherNotions.GluedExcision.Models.RelativeTensor
import Canon.Lemmas.SatakeTheory.Tori.Orbit.ModuleOrbits

/-!
# Relative tensor products as colimits over the disc-like subsets of `[-1, 1]`

A locally constant symmetric monoidal functor on the disc-like open subsets of `[-1, 1]` yields a
right and a left module over one algebra.  The colimits of its values are the relative tensor
products of the two modules.  On the subsets that contain both end points the values are the terms
of the two-sided bar construction of the modules, after the count of gaps.

## Main results

* `ComparisonTheorems.IntervalModules.areNaturallyEquivalent_bar`
* `ComparisonTheorems.IntervalModules.colimits_of_intervals`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Set
open InfinityCat FactorizationHomology ComparisonTheorems.IntervalAlgebra CobordismGeneral.Localisation

namespace ComparisonTheorems.IntervalModules

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {T : (IntervalOp.{u} (Icc (-1 : ℝ) 1)).1 ⟶ V}
  {E : assocRL.{u + 1}.1 ⟶ V}

/-- The values of a locally constant functor at isotopy equivalences are invertible. -/
theorem isInvertibleEdge_valueDiagram (hT : IntervalOp.IsAlgebra (Icc (-1 : ℝ) 1) q T)
    {U U' : IntervalOp.Disc.{u} (Icc (-1 : ℝ) 1)} (a : U ⟶ U')
    (ha : IntervalOp.IsIsotopyEquivalence (Icc (-1) 1) U.down.1 U'.down.1) :
    IsInvertibleEdge (Edge.mk' ((valueDiagram hT.2.1).app (op ⦋1⦌) (ComposableArrows.mk₁ a))) :=
  FurtherNotions.GluedExcision.isInvertibleEdge_of_isIsotopyEquivalence hT
    (Subcomplex.lift_ι _ _) a ha

/-- On the disc-like sets with both ends, the values of a functor are the terms of the bar
construction of the algebra that it yields, after the count of gaps. -/
theorem areNaturallyEquivalent_bar (hT : IsSymMonFunctor (IntervalOp (Icc (-1 : ℝ) 1)).2 q T)
    (hET : AreNaturallyEquivalentOver q (nerveMap (IntervalFam.toOperators (Icc (-1) 1)) ≫ E)
      (IntervalFam.discs (Icc (-1) 1) ≫ T))
    {S : nerve (AsSmall.{u + 1} SimplexCategoryᵒᵖ) ⟶ (underlying q : SSet.{u + 1})}
    (hS : IsBarConstruction q E S) :
    AreNaturallyEquivalent (nerveMap BothEnds.ι ≫ valueDiagram hT) (gaps ≫ S) :=
  SatakeTheory.areNaturallyEquivalent_of_fibre (areNaturallyEquivalentOver_bar hT hET hS)

/-- The colimits of the values of a functor are the relative tensor products of the modules that it
yields, and the cocones under the values are those under the bar construction. -/
theorem colimits_of_intervals (hT : IntervalOp.IsAlgebra (Icc (-1 : ℝ) 1) q T)
    (hE : IsOperadMap assocRL.2 q E)
    (hET : AreNaturallyEquivalentOver q (nerveMap (IntervalFam.toOperators (Icc (-1) 1)) ≫ E)
      (IntervalFam.discs (Icc (-1) 1) ≫ T)) :
    let ends : nerve BothEnds.{u}.FullSubcategory ⟶ nerve (IntervalOp.Disc.{u} (Icc (-1 : ℝ) 1)) :=
      nerveMap BothEnds.ι
    (∀ X, (∃ c : nerve (IntervalOp.Disc.{u} (Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶ _,
        ι₀ ≫ c = valueDiagram hT.2.1 ∧ IsColimitCocone c X) ↔ IsRelativeTensorProduct q E X) ∧
    (∃ S, IsBarConstruction q E S) ∧
    ∀ S, IsBarConstruction q E S →
      AreEquivalentFunctors (ends ≫ valueDiagram hT.2.1) (gaps ≫ S) ∧
      ∀ (c : nerve (IntervalOp.Disc.{u} (Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶ _) X,
        ι₀ ≫ c = valueDiagram hT.2.1 → ι₁ ≫ c = SSet.const X →
        (IsColimitCocone c X ↔ IsColimitCocone (ends ▷ Δ[1] ≫ c) X) ∧
        (∃ h, ι₀ ≫ h = S ∧ ι₁ ≫ h = SSet.const X ∧
          AreEquivalentFunctors (ends ▷ Δ[1] ≫ c) (gaps ▷ Δ[1] ≫ h)) ∧
        ∀ h, ι₀ ≫ h = S → ι₁ ≫ h = SSet.const X →
          AreEquivalentFunctors (ends ▷ Δ[1] ≫ c) (gaps ▷ Δ[1] ≫ h) →
            (IsColimitCocone c X ↔ IsColimitCocone h X) := by
  intro ends
  have := hT.1.isCoCartesianFibration.1
  have : Quasicategory (underlying q : SSet.{u + 1}) := quasicategory_fibre _ _
  have : Quasicategory (Δ[1] : SSet.{u + 1}) := SSet.ChainColimit.quasicategory_stdSimplex 1
  have : Quasicategory (nerve BothEnds.{u}.FullSubcategory ⊗ Δ[1]) := quasicategory_tensorObj _ _
  have hinv {U U'} (a : U ⟶ U') := isInvertibleEdge_valueDiagram hT a
  have key {S} (hS : IsBarConstruction q E S) := areNaturallyEquivalent_bar hT.2.1 hET hS
  have hex := exists_isBarConstruction hT.1 hE
  refine ⟨fun X => ⟨fun hX => hex.imp fun S hS =>
      ⟨hS, (RelativeTensor.hasColimitAt_iff_of_gaps hinv (key hS)).1 hX⟩, fun ⟨S, hS, hX⟩ =>
        (RelativeTensor.hasColimitAt_iff_of_gaps hinv (key hS)).2 hX⟩, hex, fun S hS =>
    ⟨natEquiv_of_areNaturallyEquivalent (key hS), fun c X h₀ h₁ => ⟨?_, ?_, ?_⟩⟩⟩
  · exact (FurtherNotions.GluedExcision.isColimitCocone_containsEnds_iff h₁ fun a => by
      rw [h₀]
      exact hinv a).symm
  · obtain ⟨b, hb₀, hb₁, hb⟩ := RelativeTensor.exists_induced_cocone (key hS) h₀ h₁
    exact ⟨b, hb₀, hb₁, natEquiv_of_areNaturallyEquivalent hb⟩
  · intro b hb₀ hb₁ hb
    exact RelativeTensor.isColimitCocone_iff_of_induced hinv h₀ h₁ hb₁
      (areNaturallyEquivalent_of_natEquiv hb)

end ComparisonTheorems.IntervalModules
