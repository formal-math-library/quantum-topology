import Canon.FockGoncharov.CanonicalX.Proofs.Duality.AtomicA.Segments
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Twice

/-!
# The segment criterion and the exchange of ends

Exchanging the two ends of some edges renames the pieces of the leaves and keeps their edges and
positions, so it does not affect the segment criterion, nor the shear.

## Main results

* `SameUpToEnds.rightLeftNonpos`: the criterion on the renamed graph.
-/

namespace ConjectureProofs.FGDuality

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The next piece of a renamed piece. -/
theorem leafNext_conj (Γ : TrivalentRibbonGraph E) {σ : Equiv.Perm (E × Bool)}
    (hσ : ∀ d, (σ d).1 = d.1) (m : E → ℤ) (d : E × Bool) (u : ℤ) :
    leafNext (Γ.conj σ) m (σ d, u) =
      (σ (leafNext Γ m (d, u)).1, (leafNext Γ m (d, u)).2) := by
  have hod : ∀ y, σ (otherEnd y) = otherEnd (σ y) := fun y => by
    have := Equiv.congr_fun (mul_otherEnd_of_fst hσ) y
    simpa using this
  rcases lt_or_ge u 0 with hu | hu
  · rw [leafNext_of_neg _ m hu, leafNext_of_neg _ m hu]
    have e : (Γ.conj σ).left (σ d) = σ (Γ.left d) :=
      (Γ.conj σ).rot.injective ((rot_left (Γ.conj σ) (σ d)).trans
        (by rw [conj_rot, rot_left, hod]))
    rw [e, hσ]
  · rw [leafNext_of_nonneg _ m hu, leafNext_of_nonneg _ m hu]
    have e : (Γ.conj σ).right (σ d) = σ (Γ.right d) := by
      rw [right_apply, right_apply, ← hod, conj_rot]
    rw [e, hσ]

/-- **The segment criterion on the graph with some ends exchanged.** -/
theorem SameUpToEnds.rightLeftNonpos {Γ Γ' : TrivalentRibbonGraph E} (h : SameUpToEnds Γ Γ')
    {m W : E → ℤ} (hm : RightLeftNonpos Γ' m W) : RightLeftNonpos Γ m W := by
  obtain ⟨σ, hσ, rfl⟩ := h
  have it : ∀ (n : ℕ) (s : (E × Bool) × ℤ), (leafNext (Γ.conj σ) m)^[n] (σ s.1, s.2) =
      (σ ((leafNext Γ m)^[n] s).1, ((leafNext Γ m)^[n] s).2) := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro s
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, leafNext_conj Γ hσ m]
  intro s hs n hn
  have h1 := hm (σ s.1, s.2) (by rw [hσ]; exact hs) n (by rw [it]; exact hn)
  simp only [segmentSum, it, hσ] at h1
  exact h1

end ConjectureProofs.FGDuality
