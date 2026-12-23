/-
Curves of the two diagrams of a saddle with a common branch off the disc.
-/
import Canon.Lemmas.Diagram.SaddleTransfer

/-!
# Curves with a common branch off a saddle disc

Let a code `Q` be placed off a disc on two plane diagrams `D` and `D'` that have the same
branches off the open disc, every dart on a common branch.  A curve of `D` and a curve of `D'`
with a common branch off the open disc both pass through the closed disc, or carry a common dart
of `Q`, or both meet neither the closed disc nor a crossing
(`Diagram.PD.IsSaddleMarking.sharesBranchOff_cases`).
-/

open Metric Set

namespace Diagram

namespace PlaneDiagram

variable {k k' : ℕ} {D : PlaneDiagram k} {D' : PlaneDiagram k'}
  {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ}

/-- A curve of `D` off the closed disc has common branches with one curve of `D'` only. -/
theorem SameBranch.eq_of_forall_notMem_closedBall
    (h1 : ∀ i s, D i s ∉ ball x r → ∃ j t, D.SameBranch D' i s j t)
    {i : Fin k} (hi : ∀ s, D i s ∉ closedBall x r) {s s' : ℝ} {j j' : Fin k'} {t t' : ℝ}
    (h : D.SameBranch D' i s j t) (h' : D.SameBranch D' i s' j' t') : j = j' := by
  obtain ⟨j₀, hj₀, -⟩ := exists_forall_sameBranch h1 hi
  obtain ⟨t₁, ht₁⟩ := hj₀ s
  obtain ⟨t₂, ht₂⟩ := hj₀ s'
  exact (h.sameParam_right ht₁).1.trans (h'.sameParam_right ht₂).1.symm

end PlaneDiagram

namespace PD

variable {k k' : ℕ} {D : PlaneDiagram k} {D' : PlaneDiagram k'}
  {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {Q : PD} {c : Q.Crossing} {out : Q.Dart → Bool}
  {comp : Q.Dart → Fin k} {par : Q.Dart → ℝ} {comp' : Q.Dart → Fin k'} {par' : Q.Dart → ℝ}

/-- **Curves with a common branch off the disc.**  Let the code `Q` be placed off a disc on the
plane diagrams `D` and `D'`, which have the same branches off the open disc, every dart on a
common branch.  Let the curve `i` of `D` and the curve `j` of `D'` have a common branch off the
open disc.  Then both curves meet the closed disc; or a dart of `Q` away from the saddle crossing
is placed on `i` in `D` and on `j` in `D'`; or both curves meet neither a crossing nor the closed
disc. -/
theorem IsSaddleMarking.sharesBranchOff_cases (hm : Q.IsSaddleMarking c out D x r comp par)
    (hm' : Q.IsSaddleMarking c out D' x r comp' par')
    (hsb : ∀ d, D.SameBranch D' (comp d) (par d) (comp' d) (par' d))
    (h1 : ∀ i s, D i s ∉ Metric.ball x r → ∃ j t, D.SameBranch D' i s j t)
    (h2 : ∀ j t, D' j t ∉ Metric.ball x r → ∃ i s, D.SameBranch D' i s j t)
    {i : Fin k} {j : Fin k'} (hij : D.SharesBranchOff D' x r i j) :
    ((∃ t, D i t ∈ closedBall x r) ∧ ∃ t, D' j t ∈ closedBall x r) ∨
      (∃ u : Q.Dart, u.1 ≠ c ∧ comp u = i ∧ comp' u = j) ∨
      ((∀ t, D i t ∉ D.crossings) ∧ (∀ t, D i t ∉ closedBall x r) ∧
        (∀ t, D' j t ∉ D'.crossings) ∧ ∀ t, D' j t ∉ closedBall x r) := by
  obtain ⟨s, t, -, hst⟩ := hij
  by_cases hi : ∃ t, D i t ∈ closedBall x r
  · -- a curve of `D'` off the closed disc is a curve of `D` off the closed disc
    refine Or.inl ⟨hi, ?_⟩
    by_contra hj
    have hj' : ∀ t, D' j t ∉ closedBall x r := fun t ht => hj ⟨t, ht⟩
    have h2s : ∀ j t, D' j t ∉ Metric.ball x r → ∃ i s, D'.SameBranch D j t i s := fun j t ht =>
      (h2 j t ht).imp fun i hi => hi.imp fun s hs => hs.symm
    obtain ⟨i₀, hi₀, hi₀'⟩ := PlaneDiagram.exists_forall_sameBranch h2s hj'
    obtain ⟨s₁, hs₁⟩ := hi₀ t
    have hii : i = i₀ := (hst.symm.sameParam_right hs₁).1
    obtain ⟨t', ht'⟩ := hi
    obtain ⟨t'', ht''⟩ := hi₀' t'
    rw [hii, ht''.1] at ht'
    exact hj' t'' ht'
  · have hi' : ∀ t, D i t ∉ closedBall x r := fun t ht => hi ⟨t, ht⟩
    obtain ⟨j₀, hj₀, hj₀'⟩ := PlaneDiagram.exists_forall_sameBranch h1 hi'
    have hjj : j = j₀ := by
      obtain ⟨t₁, ht₁⟩ := hj₀ s
      exact (hst.sameParam_right ht₁).1
    by_cases hc : ∃ t, D i t ∈ D.crossings
    · -- a crossing on the curve is the place of a dart
      refine Or.inr (Or.inl ?_)
      obtain ⟨t₀, ht₀⟩ := hc
      obtain ⟨c', hc', hpt⟩ := hm.bij.surjOn ht₀
      obtain ⟨hp1, hp2⟩ := hm.point c' hc'
      have key : ∀ u : Q.Dart, comp u = i → comp' u = j := fun u hu =>
        PlaneDiagram.SameBranch.eq_of_forall_notMem_closedBall h1 hi' (hu ▸ hsb u) hst
      rcases D.sameParam_or_sameParam hp1 hpt.symm hp2 with hsp | hsp
      · exact ⟨(c', 0), hc', hsp.1.symm, key _ hsp.1.symm⟩
      · exact ⟨(c', 1), hc', hsp.1.symm, key _ hsp.1.symm⟩
    · refine Or.inr (Or.inr ⟨fun t ht => hc ⟨t, ht⟩, hi', fun t ht => ?_, fun t ht => ?_⟩)
      · rw [PlaneDiagram.crossings_eq_of_sameBranch hm.free hm'.free h1 h2] at ht
        obtain ⟨s', hs'⟩ := hj₀' t
        rw [hjj, hs'.1] at ht
        exact hc ⟨s', ht⟩
      · obtain ⟨s', hs'⟩ := hj₀' t
        rw [hjj, hs'.1] at ht
        exact hi' s' ht

end PD

end Diagram
