/-
Periodic domains of a pair as multi-periodic domains.
-/
import Canon.FloerAnalysis.HatComplex
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.ISO.MultiSplit
import Canon.Lemmas.FloerAnalysis.Stab.CrossingCharts

/-!
# Periodic domains of a pair in a multi-diagram

A periodic domain of two families of a multi-diagram is a multi-periodic domain, as near every
point it is locally constant off the two families.  So the pairs of an admissible multi-diagram
are admissible, and points that filter the multi-diagram filter every pair.

## Main results

* `FloerAnalysis.MultiDiagram.isMultiPeriodicDomain_of_pair`: the domain is multi-periodic.
* `FloerAnalysis.MultiDiagram.IsAdmissible.pair`: the pairs are admissible.
* `FloerAnalysis.MultiDiagram.vanishesOnPeriodic_pair`: the pairs are filtered.
-/

open Set Manifold3

noncomputable section

namespace FloerAnalysis.MultiDiagram

variable {n : ℕ} (D : MultiDiagram n) {i j : Fin n}

/-- **A periodic domain of a pair is multi-periodic.** -/
theorem isMultiPeriodicDomain_of_pair (h : i ≠ j) {P : D.Surface → ℤ}
    (hP : IsPeriodicDomain univ (circleSet (D.curve i)) (circleSet (D.curve j)) (range D.w) P) :
    D.IsMultiPeriodicDomain P := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  set C : Fin n → Set D.Surface := fun m => ⋃ c, range (D.curve m c)
  have hsplit : IsSplit (C i) (C j) P := isSplit_of_isPeriodicDomain
    (isClosed_familySet D.isCurveFamily_curve i) (isClosed_familySet D.isCurveFamily_curve j)
    (fun y hy => (D.pair i j h).exists_isCrossingChart hy) hP
  intro l
  refine isPeriodicDomain_of_isSplit (fun p => ?_) hP.2.1
  obtain ⟨U, hU, hpU, f, g, hf, hg, hfg⟩ := hsplit p
  set O : Set D.Surface := ⋃ m ∈ {m | m ≠ l}, C m
  have hsub : ∀ m, m ≠ l → C m ⊆ O := fun m hm => subset_biUnion_of_mem (u := C) hm
  have hmono : ∀ {f : D.Surface → ℤ} {m}, m ≠ l → ContinuousOn f (U \ C m) →
      ContinuousOn f (U \ O) := fun hm hf => hf.mono (sdiff_subset_sdiff_right (hsub _ hm))
  by_cases hi : l = i
  · subst hi
    exact ⟨U, hU, hpU, f, g, hf, hmono h.symm hg, fun x hx =>
      hfg x ⟨hx.1, fun hx' => hx.2 (hx'.imp id fun hj => hsub j h.symm hj)⟩⟩
  by_cases hj : l = j
  · subst hj
    refine ⟨U, hU, hpU, g, f, hg, hmono h hf, fun x hx => ?_⟩
    rw [hfg x ⟨hx.1, fun hx' => hx.2 (hx'.symm.imp id fun hi' => hsub i h hi')⟩, add_comm]
  · exact ⟨U, hU, hpU, 0, fun x => f x + g x, continuousOn_const,
      (hmono (Ne.symm hi) hf).add (hmono (Ne.symm hj) hg), fun x hx => by
        rw [hfg x ⟨hx.1, fun hx' => hx.2 (Or.inr (hx'.elim (fun e => hsub i (Ne.symm hi) e)
          fun e => hsub j (Ne.symm hj) e))⟩]
        simp⟩

variable {D}

/-- The pairs of an admissible multi-diagram are admissible. -/
theorem IsAdmissible.pair (hD : D.IsAdmissible) (h : i ≠ j) : (D.pair i j h).IsAdmissible := by
  intro P hP hpos p hp
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  set U : Set D.Surface := univ \ (circleSet (D.curve i) ∪ circleSet (D.curve j))
  have hU : IsOpen U := isOpen_univ.sdiff ((isClosed_familySet D.isCurveFamily_curve i).union
    (isClosed_familySet D.isCurveFamily_curve j))
  have hsub : ∀ x ∉ ⋃ l, ⋃ c, range (D.curve l c), x ∈ U := fun x hx =>
    ⟨mem_univ _, fun hm => hx (hm.elim (fun e => mem_iUnion.2 ⟨i, e⟩)
      fun e => mem_iUnion.2 ⟨j, e⟩)⟩
  by_contra hne
  obtain ⟨q, hq, hqD⟩ := D.dense_compl_curves.inter_open_nonempty _ hU.connectedComponentIn
    ⟨p, mem_connectedComponentIn hp⟩
  obtain ⟨-, r, hr, hneg⟩ := hD P (D.isMultiPeriodicDomain_of_pair h hP)
    ⟨q, hqD, by rwa [hP.1 p hp q hq]⟩
  exact absurd (hpos r (hsub r hr)) (not_le.2 hneg)

/-- Points that filter a multi-diagram filter its pairs. -/
theorem vanishesOnPeriodic_pair {z : Finset D.Surface}
    (hz : ∀ φ, D.IsMultiPeriodicDomain φ → ∑ p ∈ z, φ p = 0) (h : i ≠ j) :
    (D.pair i j h).VanishesOnPeriodic z := fun P hP =>
  hz P (D.isMultiPeriodicDomain_of_pair h hP)

end FloerAnalysis.MultiDiagram
