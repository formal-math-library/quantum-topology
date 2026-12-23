import Canon.FoamCategories.Webster.Proofs.CapPositions

/-!
# The reflection in positions

Turning diagrams upside down fixes the dots and the crossings in a position.

## Main results

* `FloerLinks.Webster.flip_dotPos`, `FloerLinks.Webster.flip_crossPos`: they are fixed.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster

open KLR KLR.StendhalTriple

variable {I : Type u} {k : Type v} [Field k] {Q : I → I → MvPolynomial (Fin 2) k} {n : ℕ}
  {lam : Fin n → I → ℕ} {ν : Multiset I}

/-- The reflection of the crossing in a position of a triple. -/
theorem flip_tauAt (s : StendhalTriple lam ν) (p : ℕ) :
    StendhalAlgebra.flip Q lam (StendhalAlgebra.tauAt Q s p) =
      StendhalAlgebra.tauAt Q (s.swapPos p) p := by
  refine StendhalAlgebra.tauAt_induction Q s p
    (P := fun y => StendhalAlgebra.flip Q lam y = StendhalAlgebra.tauAt Q (s.swapPos p) p)
    (fun a h hp => ?_) (fun m t h hp => ?_) (fun m r h hp => ?_) fun h => ?_
  · rw [← hp, h.swapPos_eq, StendhalAlgebra.flip_cross, StendhalAlgebra.tauAt_cross]
    rfl
  · rw [← hp, h.swapPos_eq, StendhalAlgebra.flip_up, StendhalAlgebra.tauAt_down Q h rfl]
  · rw [← hp, h.swapPos_eq', StendhalAlgebra.flip_down, StendhalAlgebra.tauAt_up Q h rfl]
  · rw [map_zero]
    rcases h with h | ⟨h1, h2⟩
    · exact (StendhalAlgebra.tauAt_eq_zero_of_le Q _ h).symm
    · have hw : (s.swapPos p).word = s.word := by
        obtain ⟨l₁, l₂, he, hl, -⟩ := exists_split_pair h1 h2
        rw [word_swapPos, he, hl, Canon.KLR.swapAt_append]
      exact (StendhalAlgebra.tauAt_eq_zero_of_red Q _ (by rw [hw, h1]) (by rw [hw, h2])).symm

/-- The reflection fixes the dots in a position, violated arrangements included. -/
theorem flip_xPos (p : ℕ) :
    StendhalAlgebra.flip Q lam (StendhalAlgebra.xPos Q lam ν p) =
      StendhalAlgebra.xPos Q lam ν p := by
  rw [StendhalAlgebra.xPos, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : ∃ a, blackPos s.kappa a = p
  · obtain ⟨a, rfl⟩ := h
    rw [StendhalAlgebra.xAt_blackPos Q s rfl, StendhalAlgebra.flip_dot]
  · rw [StendhalAlgebra.xAt_eq_zero Q s fun a ha => h ⟨a, ha⟩, map_zero]

/-- The reflection fixes the crossings in a position, violated arrangements included. -/
theorem flip_tauPos (p : ℕ) :
    StendhalAlgebra.flip Q lam (StendhalAlgebra.tauPos Q lam ν p) =
      StendhalAlgebra.tauPos Q lam ν p := by
  rw [StendhalAlgebra.tauPos, map_sum]
  have hinv : Function.Involutive fun s : StendhalTriple lam ν => s.swapPos p :=
    fun s => s.swapPos_swapPos p
  rw [← hinv.bijective.sum_comp fun s => StendhalAlgebra.tauAt Q s p]
  exact Finset.sum_congr rfl fun s _ => flip_tauAt s p

/-- **The reflection fixes a dot in a position.** -/
theorem flip_dotPos (p : ℕ) :
    TensorProductAlgebra.flip Q lam (dotPos Q lam p : TensorProductAlgebra Q lam ν) =
      dotPos Q lam p := by
  rw [dotPos, TensorProductAlgebra.flip_mk, flip_xPos]

/-- **The reflection fixes a crossing in a position.** -/
theorem flip_crossPos (p : ℕ) :
    TensorProductAlgebra.flip Q lam (crossPos Q lam p : TensorProductAlgebra Q lam ν) =
      crossPos Q lam p := by
  rw [crossPos, TensorProductAlgebra.flip_mk, flip_tauPos]

end FloerLinks.Webster

end
