/-
Smooth disoriented surfaces of every type.
-/
import Canon.Lemmas.Checks.DisorientedCobordism.CutType
import Canon.Lemmas.Checks.DisorientedCobordism.PatternCobordism
import Canon.Lemmas.Checks.DisorientedCobordism.Proofs.PatternGluing
import Canon.Lemmas.Checks.DisorientedCobordism.Proofs.PatternOfType

/-!
# The realisation of types of disoriented surfaces

## Main result

* `ClarkMorrisonWalker.SmoothCobordism.exists_smoothCobordism`: every type is the type of a smooth
  disoriented surface.
-/

open Sum

noncomputable section

namespace ClarkMorrisonWalker.SmoothCobordism

variable {S T : DisorientedSmoothing}

/-- **Every type is the type of a smooth disoriented surface**, glued from a pattern. -/
theorem exists_smoothCobordism (Y : DisorientedSurface S T) :
    ∃ M : SmoothCobordism S T, M.HasType Y := by
  obtain ⟨P, d, e, s, r, hc, hi, hχ, hm, hr, heuler⟩ := exists_pattern Y
  obtain ⟨G⟩ := P.nonempty_gluing
  let D (R : (G.cobordism 0).Region) : ℕ := Y.dots (r (e.symm ((G.cut 0).regionEquiv.symm R)))
  refine ⟨G.cobordism D, (G.cut D).hasType_of_hasDatum Y e hc hi hχ s r (fun m => ?_) hr heuler
    fun p => ?_⟩
  · obtain ⟨k, rfl⟩ := P.endMark.surjective m
    have h := (G.cut D).arcAt_endMark k.1 k.2
    rw [hm, P.endMark.symm_apply_apply, ← h]
    obtain ⟨a, b⟩ := k
    cases b <;> rfl
  · exact congrArg (fun q => Y.dots (r q))
      (e.symm_apply_eq.2 ((G.cut 0).regionEquiv.symm_apply_apply (e p))).symm

end ClarkMorrisonWalker.SmoothCobordism
