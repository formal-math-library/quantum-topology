/-
First lemmas: the surface of a side.
-/
import Canon.Lemmas.FloerAnalysis.Diag.Assembly
import Canon.Lemmas.FloerAnalysis.Diag.Frame
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.GenericStructureExists
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.Placed

/-!
# The surface of a side: first lemmas

## Main results

* `FloerAnalysis.MOV.exists_collar`: the product neighbourhood;
-/

noncomputable section

open Set Filter Function Module Topology
open scoped Manifold ContDiff

namespace FloerAnalysis.MOV

open Canon

variable {M : ClosedOrientedManifold 3}

/-- A product neighbourhood of the frontier of a set to which a low side is moved by flows, with
the set at the negative heights. -/
theorem exists_collar {N : SplittingNode M} {U : Set M.carrier}
    (hU : IsFlowMovable 3 N.middle.lowSide U) :
    ∃ C : N.middle.surface.carrier × ℝ → M.carrier,
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C ∧ Injective C ∧
        (∀ p t, C (p, t) ∈ U ↔ t < 0) ∧ range (Diag.level C) = frontier U := by
  induction hU with
  | refl =>
    refine ⟨N.middle.collar, N.middle.isLocalDiffeomorph, N.middle.injective, fun p t => ?_, ?_⟩
    · refine ⟨fun h => ?_, fun h => .inr ⟨(p, t), ⟨mem_univ _, h⟩, rfl⟩⟩
      rcases h with h | ⟨⟨q, r⟩, ⟨-, hr⟩, he⟩
      · have : N.middle.collar (p, t) ∈ (N.flow.lowGraph ∪ N.flow.highGraph)ᶜ :=
          N.middle.range_eq ▸ mem_range_self _
        exact absurd (Or.inl h) this
      · obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (N.middle.injective he)
        exact hr
    · rw [N.middle.closure_lowSide.1]
      ext x
      simp [Diag.level]
  | @tail A B _ hAB ih =>
    obtain ⟨ψ, Y, hY, hψ, rfl⟩ := hAB
    obtain ⟨C, hC, hinj, hmem, hr⟩ := ih
    set h := hψ.timeDiffeo 1
    refine ⟨h ∘ C, h.isLocalDiffeomorph_diffeomorph_comp_iff.2 hC, h.injective.comp hinj,
      fun p t => h.injective.mem_set_image.trans (hmem p t), ?_⟩
    rw [show ψ 1 '' A = h '' A from rfl,
      show frontier (h '' A) = h '' frontier A from (h.toHomeomorph.image_frontier A).symm, ← hr]
    exact range_comp h (Diag.level C)

end FloerAnalysis.MOV

end
