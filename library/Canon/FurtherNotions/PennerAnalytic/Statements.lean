/-
The real-analytic structure of decorated Teichmüller space in lengths and in lambda lengths.
-/
import Canon.FurtherNotions.PennerAnalytic
import Canon.Surface.IdealTriangulation
import Canon.Surface.Punctured
import Canon.Teichmuller.Decorated
import Canon.Teichmuller.IdealArc
import Canon.Teichmuller.LambdaLength
import Canon.Teichmuller.PtolemyComposite

/-!
# Two descriptions of the real-analytic structure

The library calls a function on decorated Teichmüller space real-analytic when it is locally a
real-analytic function of the lengths of finitely many closed curves and horocycles
(`Teichmuller.DecoratedSpace.IsRealAnalytic`).  Penner's structure has the lambda lengths of the
ideal triangulations as its charts (`ComparisonTheorems.PennerAnalytic.IsRealAnalyticIn`).  Both give the
same functions.

## Main statements

* `ComparisonTheorems.PennerAnalytic.isRealAnalytic_iff_isRealAnalyticIn`: the comparison.
-/

open Topology

namespace ComparisonTheorems.PennerAnalytic

open Teichmuller DecoratedSpace

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}

/-- **The real-analytic functions on decorated Teichmüller space are those of Penner.**  Let `S` be
a closed surface of genus `g` with `n ≥ 1` punctures, `2g + n > 2`; it is orientable, and nothing
below depends on an orientation.  There are ideal triangulations, and for each of them, `T`, with
`λ e = exp (δ e / 2)` the lambda length of the edge `e`:

* the `λ e` are the components of a homeomorphism `Λ` of the decorated Teichmüller space onto the
  open orthant;
* for a second triangulation `T'` the change of coordinates `Λ' ∘ Λ⁻¹` is real-analytic, and it is
  the composite of the Ptolemy transformations along flips from `T` to `T'`;
* a function `f` is near each point a real-analytic function of the lengths of finitely many closed
  curves and horocycles if and only if `f ∘ Λ⁻¹` is real-analytic on the orthant;
* in particular the length of every closed curve and of every horocycle is real-analytic in the
  coordinates `λ`, and each `λ e` is locally a real-analytic function of finitely many of them.

The last holds for the lambda length of every ideal arc.  So a function is real-analytic in the
sense of the library if and only if it is real-analytic in all charts of Penner's atlas.

Catalogue: qt-thm-w-std-bridge-2-49-is-real-analytic
First proved or stated (we believe): This library. -/
theorem isRealAnalytic_iff_isRealAnalyticIn (hS : Surface.IsPuncturedSurface ι g n) (hn : 1 ≤ n)
    (hgn : 2 < 2 * g + n) :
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
      ∀ (F E : Type) [Fintype E] (T : Surface.IdealTriangulation S F E), IsRealAnalyticIn T f :=
  sorry

end ComparisonTheorems.PennerAnalytic
