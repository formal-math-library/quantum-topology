/-
Tests for twist-reduced diagrams.
-/
import Canon.Diagram.MontesinosDiagram.Sanity
import Canon.Diagram.TwistReduced
import Canon.Diagram.TwistRegions.Sanity
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.FurtherTheory.Montesinos.TwistReduced
import Canon.Lemmas.FurtherTheory.TwistEquivalence

/-!
# Tests for `Canon.Diagram.TwistReduced`

* Properties: twist equivalence is an equivalence relation; crossings of one twist region are twist
  equivalent; in a twist-reduced alternating diagram every two-edge loop of the all-`A` state graph
  lies in one twist region.
* Examples: pretzel link diagrams with at least three bands of at least two crossings are twist
  reduced, and so are the standard diagrams of the trefoil, with one class, and of the figure-eight
  knot, with two classes.
* Failures: the prime, reduced, alternating pretzel diagram `P(-1, -2, -1, -2)` is not twist
  reduced, since the crossings of its two bands of one crossing are twist equivalent: it has three
  classes of twist-equivalent crossings and four twist regions.
-/

namespace FurtherTheory.TwistReducedSanity

open Diagram Diagram.TwistRegionsSanity

/-- Twist equivalence is an equivalence relation: two curves that cross at a common crossing pass
the same two crossings. -/
theorem equivalence_isTwistEquivalent (D : PD) : Equivalence (IsTwistEquivalent D) :=
  isTwistEquivalent_equivalence D

/-- Crossings of one twist region are twist equivalent. -/
theorem isTwistEquivalent_of_sameTwistRegion {D : PD} {c c' : D.Crossing}
    (h : D.SameTwistRegion c c') : IsTwistEquivalent D c c' :=
  FurtherTheory.isTwistEquivalent_of_sameTwistRegion h

/-- In a twist-reduced alternating diagram every two-edge loop lies in one twist region. -/
theorem twoEdgeLoopsInTwistRegions {D : PD} (h : IsTwistReduced D) (ha : D.IsAlternating) :
    D.TwoEdgeLoopsInTwistRegions :=
  h.twoEdgeLoopsInTwistRegions ha

/-- Pretzel link diagrams with at least three bands of at least two crossings are twist reduced. -/
theorem isTwistReduced_pretzel {k : List ℤ} (h₁ : 3 ≤ k.length) (h₂ : ∀ n ∈ k, 2 ≤ |n|) :
    IsTwistReduced (pretzel k) :=
  (MontesinosDiagramSanity.isAdmissibleMontesinos_pretzel h₁ h₂).isTwistReduced (by
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    intro n hn
    have : (2 : ℚ) ≤ |(n : ℚ)| := by exact_mod_cast h₂ n hn
    rw [abs_div, abs_one, div_lt_one (by linarith)]
    linarith)

/-- The trefoil: all crossings are twist equivalent. -/
theorem trefoil : IsTwistReduced Example.trefoilLeft ∧
    ∀ c c', IsTwistEquivalent Example.trefoilLeft c c' := by
  have h : ∀ c c', c = c' ∨ Example.trefoilLeft.BoundBigon c c' := by decide +kernel
  exact ⟨isTwistReduced_iff.2 fun c c' _ => (h c c').elim (fun h => h ▸ .refl _) (.rel _ _),
    by decide +kernel⟩

/-- The figure-eight knot: there are two classes of two crossings. -/
theorem figureEight : IsTwistReduced Example.figureEight ∧
    ∀ c, (Finset.univ.filter (IsTwistEquivalent Example.figureEight c)).card = 2 := by
  refine ⟨isTwistReduced_iff.2 fun c c' h => ?_, by decide +kernel⟩
  have key : ∀ c c', IsTwistEquivalent Example.figureEight c c' →
      c = c' ∨ Example.figureEight.BoundBigon c c' := by decide +kernel
  exact (key c c' h).elim (fun h => h ▸ .refl _) (.rel _ _)

/-- In `P(-1, -2, -1, -2)` there are three classes of two twist-equivalent crossings: each band of
two crossings is one, and the crossings `0` and `3` of the two bands of one crossing form the third,
although each of them is a twist region by itself. -/
theorem classes_pretzel_1212 :
    (∀ c c', IsTwistEquivalent (pretzel [-1, -2, -1, -2]) c c' ↔
      c = c' ∨ s(c.val, c'.val) ∈ ({s(0, 3), s(1, 2), s(4, 5)} : Finset (Sym2 ℕ))) ∧
      ∀ c c', (pretzel [-1, -2, -1, -2]).SameTwistRegion c c' → (c.val = 0 ∨ c.val = 3) →
        c' = c := by
  refine ⟨by decide +kernel, fun c c' h hc => ?_⟩
  have key : ∀ c : (pretzel [-1, -2, -1, -2]).Crossing, c.val = 0 ∨ c.val = 3 →
      ∀ x, ¬ (pretzel [-1, -2, -1, -2]).BoundBigon c x ∧
        ¬ (pretzel [-1, -2, -1, -2]).BoundBigon x c := by decide +kernel
  exact eq_of_forall_not_boundBigon (key c hc) h

/-- The pretzel diagram `P(-1, -2, -1, -2)` is connected, prime, reduced and alternating, but not
twist reduced. -/
theorem not_isTwistReduced_pretzel_1212 :
    ((pretzel [-1, -2, -1, -2]).IsConnected ∧ (pretzel [-1, -2, -1, -2]).IsPrime ∧
      (pretzel [-1, -2, -1, -2]).IsReduced ∧ (pretzel [-1, -2, -1, -2]).IsAlternating) ∧
      ¬ IsTwistReduced (pretzel [-1, -2, -1, -2]) :=
  ⟨not_twoEdgeLoopsInTwistRegions_pretzel_1212.1, fun h =>
    not_twoEdgeLoopsInTwistRegions_pretzel_1212.2
      (h.twoEdgeLoopsInTwistRegions not_twoEdgeLoopsInTwistRegions_pretzel_1212.1.2.2.2)⟩

end FurtherTheory.TwistReducedSanity
