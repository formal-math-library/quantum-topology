/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComparisonTheorems.PennerAnalytic.AnalyticClosure
import Canon.Lemmas.ComparisonTheorems.PennerAnalytic.PtolemyChange
import Canon.FurtherNotions.PennerAnalytic.Statements

/-!
# Proof of the comparison of the two real-analytic structures

* `ComparisonTheorems.PennerAnalytic.isRealAnalytic_iff_isRealAnalyticIn_proved`.
-/

open Topology

namespace ComparisonTheorems.PennerAnalytic

open Teichmuller DecoratedSpace

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}

/-- **The real-analytic functions on decorated Teichmüller space are those of Penner.**

Route: Penner's theorem that lambda lengths are coordinates is
`Teichmuller.exists_homeomorph_lambdaLength`, and his Ptolemy transformations along flips are
`ComparisonTheorems.PennerAnalytic.isPtolemyComposite_range_iff`.  The comparison itself is not in the
source.  Lengths are analytic in lambda lengths as in Penner's construction of the Fuchsian group:
traces and horocycle lengths are Laurent polynomials in them
(`ComparisonTheorems.PennerAnalytic.exists_analyticOnNhd_lengthFunction`,
`ComparisonTheorems.PennerAnalytic.exists_analyticOnNhd_horocycleLength`), and a closed curve has positive
length at every point or at none (`ComparisonTheorems.PennerAnalytic.lengthFunction_pos_or_eq_zero`), so
that the inverse hyperbolic cosine is taken where it is analytic.  Conversely a lambda length is an
analytic function of the length of one closed curve and of two horocycles
(`Teichmuller.isRealAnalytic_lambdaLength`), and analytic functions of such functions are of the
same kind (`ComparisonTheorems.PennerAnalytic.isRealAnalytic_comp`).  A surface with these numbers has an
ideal triangulation (`ComparisonTheorems.PennerAnalytic.exists_idealTriangulation`). -/
theorem isRealAnalytic_iff_isRealAnalyticIn_proved (hS : Surface.IsPuncturedSurface ι g n)
    (hn : 1 ≤ n) (hgn : 2 < 2 * g + n) :
    (∃ F E : Type, Nonempty (Surface.IdealTriangulation S F E)) ∧
    (∀ (F E : Type) [Fintype E] (T : Surface.IdealTriangulation S F E),
      (∃ Λ : DecoratedSpace ι ≃ₜ (E → {r : ℝ // 0 < r}),
        ∀ x e, (Λ x e : ℝ) = pennerCoordinate x (T.edgeSet e)) ∧
      (∀ (F' E' : Type) [Fintype E'] (T' : Surface.IdealTriangulation S F' E'),
        (∀ e, IsRealAnalyticIn T fun x : DecoratedSpace ι =>
          pennerCoordinate x (T'.edgeSet e)) ∧
        ∀ (a : Set.range (fun e => IsotopyClass.mk (T.edgeSet e)) → {r : ℝ // 0 < r})
          (b : Set.range (fun e => IsotopyClass.mk (T'.edgeSet e)) → {r : ℝ // 0 < r}),
          IsotopyClass.IsPtolemyComposite ⟨_, a⟩ ⟨_, b⟩ ↔ ∃ x : DecoratedSpace ι,
            (∀ e, (a ⟨_, e, rfl⟩ : ℝ) = pennerCoordinate x (T.edgeSet e)) ∧
              ∀ e, (b ⟨_, e, rfl⟩ : ℝ) = pennerCoordinate x (T'.edgeSet e)) ∧
      (∀ f : DecoratedSpace ι → ℝ, IsRealAnalytic f ↔ IsRealAnalyticIn T f) ∧
      (∀ c : C(Circle, S), IsRealAnalyticIn T fun x : DecoratedSpace ι =>
        FiniteAreaSpace.lengthFunction c x.forget) ∧
      (∀ q : {q : Sbar // q ∉ Set.range ι}, IsRealAnalyticIn T fun x : DecoratedSpace ι =>
        (x.horocycleLength q : ℝ)) ∧
      ∀ e, IsRealAnalytic fun x : DecoratedSpace ι => pennerCoordinate x (T.edgeSet e)) ∧
    (∀ A, IsIdealArc ι A → IsRealAnalytic fun x : DecoratedSpace ι => pennerCoordinate x A) ∧
    ∀ f : DecoratedSpace ι → ℝ, IsRealAnalytic f ↔
      ∀ (F E : Type) [Fintype E] (T : Surface.IdealTriangulation S F E), IsRealAnalyticIn T f := by
  obtain ⟨F₀, E₀, ⟨T₀⟩⟩ := exists_idealTriangulation hS hn hgn
  have : Finite E₀ := T₀.finite_edges
  have := Fintype.ofFinite E₀
  refine ⟨⟨F₀, E₀, ⟨T₀⟩⟩, fun F E _ T => ?_, fun A _ =>
    (isRealAnalytic_iff_exists_analyticOnNhd hS T₀ _).2
      (exists_analyticOnNhd_pennerCoordinate hS T₀ A),
    fun f => ⟨fun hf F E _ T => (isRealAnalytic_iff_exists_analyticOnNhd hS T f).1 hf,
      fun h => (isRealAnalytic_iff_exists_analyticOnNhd hS T₀ f).2 (h F₀ E₀ T₀)⟩⟩
  obtain ⟨-, -, han, Λ, hΛ⟩ := exists_homeomorph_lambdaLength hS T
  exact ⟨⟨Λ, hΛ⟩, fun F' E' _ T' =>
      ⟨fun e => exists_analyticOnNhd_pennerCoordinate hS T (T'.edgeSet e),
        isPtolemyComposite_range_iff hS T T'⟩,
    isRealAnalytic_iff_exists_analyticOnNhd hS T, exists_analyticOnNhd_lengthFunction hS T,
    exists_analyticOnNhd_horocycleLength hS T, han⟩

end ComparisonTheorems.PennerAnalytic
