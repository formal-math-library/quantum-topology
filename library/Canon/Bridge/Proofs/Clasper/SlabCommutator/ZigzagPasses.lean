/-
The passes of the standard zigzag, towards Habiro's Theorem 5.12 on pure braid commutators.
-/
import Canon.Bridge.Proofs.Clasper.SlabCommutator.DataRealised
import Canon.Bridge.Proofs.Clasper.SlabCommutator.Zigzag

/-!
# The passes of the zigzag

The zigzag passes the box of its passes up and down by turns, as often as is asked for.

## Main results

* `Canon.SlabTangle.exists_isPasses_zigzag`
-/

noncomputable section

open Set
open Canon.BraidGroup (ofWord toPerm pureBraidGroup)

namespace Canon.SlabTangle

variable {n R : ℕ}

/-- The zigzag passes its box up and down by turns, at times ordered as the passes. -/
theorem exists_isPasses_zigzag {ε a : ℝ} (hε : IsPassWidth R ε) {g : ℝ → ℝ}
    (hg : IsPassCoord n R ε g) :
    ∃ τ : Fin n → Fin (2 * R + 1) → ℝ → ℝ,
      IsPasses (zigzag n R hε a) (zigzagBox g)
        (fun i k => (passIndex n R).symm (i, k)) τ := by
  have hex : ∀ (k : Fin (2 * R + 1)) (z : ℝ), ∃ t, z ∈ Icc (-1 : ℝ) 2 →
      |zigPhase R t - ((k : ℝ) + 1 / 2)| < 1 / 4 ∧ zigHeight R t = 1 / 2 + (z - 1 / 2) / 15 := by
    intro k z
    by_cases hz : z ∈ Icc (-1 : ℝ) 2
    · obtain ⟨t, ht, -⟩ := existsUnique_zigHeight_eq R k (z := 1 / 2 + (z - 1 / 2) / 15)
        ⟨by linarith [hz.1], by linarith [hz.2]⟩
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose T hT using hex
  have hsides : ∀ k, ∀ z ∈ Icc (-1 : ℝ) 2, ∀ z' ∈ Icc (-1 : ℝ) 2, z < z' →
      zigHeight R (T k z) < zigHeight R (T k z') := fun k z hz z' hz' h => by
    rw [(hT k z hz).2, (hT k z' hz').2]
    linarith
  refine ⟨fun _ => T, fun i j k l e => Prod.mk.inj ((passIndex n R).symm.injective e),
    fun _ k z hz => ?_, fun i k z hz => ?_, fun _ k l hkl z hz z' hz' => ?_,
    fun _ k hev z hz z' hz' hlt => ?_, fun _ k hod z hz z' hz' hlt => ?_⟩
  · obtain ⟨-, -, h1, h2⟩ := zigPhase_pass_bounds k (hT k z hz).1
    exact ⟨by linarith, by linarith⟩
  · show zigzagArc R ε a i (T k z) = _
    rw [zigzagArc_pass i k (hT k z hz).1, (hT k z hz).2]
    ext c
    fin_cases c <;> simp [zigzagBox, slotLine_eq, hg.apply, passPos_symm]
  · refine (zigPhase_strictMono R).lt_iff_lt.1 ?_
    obtain ⟨⟨-, h1⟩, -⟩ := zigPhase_pass_bounds k (hT k z hz).1
    obtain ⟨⟨h2, -⟩, -⟩ := zigPhase_pass_bounds l (hT l z' hz').1
    have : ((k : ℕ) : ℝ) + 1 ≤ (l : ℕ) := by exact_mod_cast hkl
    linarith
  · have h := zigHeight_strictMonoOn_pass R k
    rw [if_pos hev] at h
    exact (h.lt_iff_lt (hT k z hz).1 (hT k z' hz').1).1 (hsides k z hz z' hz' hlt)
  · have h := zigHeight_strictMonoOn_pass R k
    rw [if_neg (Nat.not_even_iff_odd.2 hod)] at h
    exact (h.lt_iff_gt (hT k z hz).1 (hT k z' hz').1).1 (hsides k z hz z' hz' hlt)

variable {M : ℕ} {d : MoveData n 0 M}

end Canon.SlabTangle

end
