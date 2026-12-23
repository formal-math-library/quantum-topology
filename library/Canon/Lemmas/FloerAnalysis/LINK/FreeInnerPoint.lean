/-
The only point inside the disc of a small free pair stays inside the small one.
-/
import Canon.Lemmas.FloerAnalysis.LINK.FreeInnerTimes
import Canon.Lemmas.FloerAnalysis.LINK.FreeZone
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.NeckGeometry
import Mathlib.Analysis.Complex.AbsMax

/-!
# The only point inside

A tuple with exactly one point in a coordinate disc and none in the rest of its closure is in
the target of the split chart of that disc.

## Main results

* `FloerAnalysis.Link.mem_target_of_countP_eq_one`: one point inside.
* `FloerAnalysis.Link.mem_target_of_forall_norm_lt`: all inner points deep inside.
-/

open Set Filter Metric Topology SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

variable {k : ℕ} {P : LinkPointed k} {A : AnalyticData P.D} {J : P.Path} {j₀ : Fin k}
  {S : FreeSetup P A J j₀} {δ t : ℝ}

open Classical

/-- The tuples with one point in the disc and the others off the closed disc are split tuples. -/
theorem mem_target_of_countP_eq_one {y : SymmetricProductSpace P.D.Surface (P.D.d + 1)}
    (h1 : (points y).countP (· ∈ coordDisc S.coord δ) = 1)
    (hc : ∀ a ∈ points y, a ∈ coordDisc S.coord δ ∨ a ∉ closure (coordDisc S.coord δ)) :
    y ∈ (Stab.splitChart (d := P.D.d) (coordOuter S.coord δ) (isOpen_coordDisc S.coord δ)
      (disjoint_coordOuter_coordDisc S.coord δ)).target :=
  (Stab.mem_splitChart_target_iff _ _ _).2
    ⟨fun a ha => (hc a ha).symm.imp id id, by convert h1⟩

/-- If the point inside is in a smaller disc, the tuple is split at that disc. -/
theorem mem_target_of_forall_norm_lt {ρ : ℝ} (hρδ : ρ ≤ δ)
    {y : SymmetricProductSpace P.D.Surface (P.D.d + 1)}
    (h1 : (points y).countP (· ∈ coordDisc S.coord δ) = 1)
    (hc : ∀ a ∈ points y, a ∈ coordDisc S.coord δ ∨ a ∉ closure (coordDisc S.coord δ))
    (hρ : ∀ a ∈ points y, a ∈ coordDisc S.coord δ → ‖S.coord.coord 0 a‖ < ρ) :
    y ∈ (Stab.splitChart (d := P.D.d) (coordOuter S.coord ρ) (isOpen_coordDisc S.coord ρ)
      (disjoint_coordOuter_coordDisc S.coord ρ)).target := by
  have hsub : coordDisc S.coord ρ ⊆ coordDisc S.coord δ := fun a ha =>
    ⟨ha.1, ball_subset_ball hρδ ha.2⟩
  have hin : ∀ a ∈ points y, (a ∈ coordDisc S.coord ρ ↔ a ∈ coordDisc S.coord δ) := fun a ha =>
    ⟨fun h => hsub h, fun h => ⟨h.1, mem_ball_zero_iff.2 (hρ a ha h)⟩⟩
  refine mem_target_of_countP_eq_one ?_ fun a ha => ?_
  · exact (Multiset.countP_congr rfl fun a ha => propext (hin a ha)).trans h1
  · rcases hc a ha with h | h
    · exact Or.inl ((hin a ha).2 h)
    · exact Or.inr fun h' => h (closure_mono hsub h')

end FloerAnalysis.Link

end
