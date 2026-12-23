/-
Algebras over the ∞-operad AssocRL on families of basic intervals.
-/
import Canon.Lemmas.FactorizationHomology.AssocRL.EndIntervals
import Canon.Lemmas.FactorizationHomology.AssocRL.Inert
import Canon.Lemmas.FactorizationHomology.AssocRL.Isotopies
import Canon.Lemmas.FactorizationHomology.AssocRL.NestedEnds

/-!
# Algebras over `AssocRL` on families of basic intervals

Every inert morphism of the category of operators of `AssocRL` comes from families of basic
intervals of `[-1, 1]`.  So the algebras over `AssocRL` are the maps that send the inert morphisms
of these families to coCartesian edges.

## Main results

* `ComparisonTheorems.IntervalAlgebra.exists_toOperators_eq`
* `ComparisonTheorems.IntervalAlgebra.isOperadMap_of_isCoCartesianEdge_toOperators`
-/

universe u

open CategoryTheory Set SSet Simplicial Opposite
open FactorizationHomology FactorizationHomology.IntervalOp InfinityCat

noncomputable section

namespace ComparisonTheorems.IntervalAlgebra

open AssocRL AssocRL.Operators

/-- The box `[-1, 1]` fits every colour. -/
theorem fits_unitBox (c : Colour) : Fits c unitBox := by
  constructor <;> simp [unitBox]

/-- **Every inert morphism of operators comes from families of basic intervals** of `[-1, 1]`. -/
theorem exists_toOperators_eq {X Y : Operators.{u + 1}} {e : X ⟶ Y} (he : IsInert e) :
    ∃ (X' Y' : IntervalFam.{u} (Icc (-1) 1)) (f : X' ⟶ Y'), IsInert f.1 ∧
      (nerveMap (IntervalFam.toOperators (Icc (-1) 1))).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
        ComposableArrows.mk₁ e := by
  have hc : ∀ {k : ℕ} (σ : Fin k → Colour), (fun i => IntervalFam.colour (Icc (-1) 1)
      (endInterval (σ i) unitBox)) = σ := fun σ => funext fun i =>
    (fits_unitBox (σ i)).colour_endInterval
  let I {k : ℕ} (σ : Fin k → Colour) (i : Fin k) : {I : Set ℝ // IsBasic (Icc (-1) 1) I} :=
    ⟨_, (fits_unitBox (σ i)).isBasic⟩
  let f : IntervalFam.of.{u} (I X.colour) ⟶ IntervalFam.of (I Y.colour) :=
    ⟨recolour (hc X.colour) (hc Y.colour) e, fun i j hij => ?_, fun j => ?_⟩
  · refine ⟨_, _, f, ⟨he.1, fun i j hij => ?_⟩, ?_⟩
    · exact ((fits_unitBox _).colour_endInterval.trans (he.2 i j hij)).trans
        (fits_unitBox _).colour_endInterval.symm
    · exact (nerveMap_app_mk₁ _ _).trans (mk₁_recolour (hc X.colour) (hc Y.colour) e)
  · exact (congrArg (endInterval · unitBox) (he.2 i j hij)).subset
  · obtain ⟨i, hi, -⟩ := he.1 j
    exact (congrArg (List.Pairwise _) (fibre_eq_singleton he.1 hi)).mpr
      (List.pairwise_singleton _ _)

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {S : assocRL.{u + 1}.1 ⟶ V}

/-- On families of basic intervals an algebra over `AssocRL` sends inert morphisms to coCartesian
edges. -/
theorem isCoCartesianEdge_toOperators {J : Set ℝ} (hS : IsOperadMap assocRL.2 q S)
    {X Y : IntervalFam.{u} J} {f : X ⟶ Y} (hf : IsInert f.1) :
    IsCoCartesianEdge q
      ((nerveMap (IntervalFam.toOperators J) ≫ S).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) :=
  (congrArg (fun e => IsCoCartesianEdge q (S.app _ e)) (nerveMap_app_mk₁ _ f)).mpr
    (hS.2 _ ((isInertEdgeOver_assocRL_iff f.1).2 hf)).2

/-- **The algebras over `AssocRL`** are the maps over pointed finite sets that send inert morphisms
of families of basic intervals of `[-1, 1]` to coCartesian edges. -/
theorem isOperadMap_of_isCoCartesianEdge_toOperators (hS : S ≫ q = assocRL.2)
    (h : ∀ {X Y : IntervalFam.{u} (Icc (-1) 1)} (f : X ⟶ Y), IsInert f.1 → IsCoCartesianEdge q
      ((nerveMap (IntervalFam.toOperators (Icc (-1) 1)) ≫ S).app (op ⦋1⦌)
        (ComposableArrows.mk₁ f))) : IsOperadMap assocRL.2 q S := by
  refine ⟨hS, fun e he => ⟨?_, ?_⟩⟩
  · exact (congrArg (fun φ => NFin.IsInertEdge (φ.app _ e)) hS).mpr he.1
  · obtain ⟨X, Y, e, rfl⟩ := ComposableArrows.mk₁_surjective e
    obtain ⟨X', Y', f, hf, hfe⟩ := exists_toOperators_eq ((isInertEdgeOver_assocRL_iff e).1 he)
    exact (congrArg (fun e => IsCoCartesianEdge q (S.app _ e)) hfe).mp (h f hf)

end ComparisonTheorems.IntervalAlgebra

end
