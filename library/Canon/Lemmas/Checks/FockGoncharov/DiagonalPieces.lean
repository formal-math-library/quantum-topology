import Canon.FockGoncharov.CanonicalX

/-!
# The coordinates of a tropical point, read from its curves

The curves of an integral tropical point of the `X`-space are recovered from its coordinates by
`FockGoncharov.XTropicalPoint.next` and `FockGoncharov.XTropicalPoint.switches`.  Here the
coordinates are read back from the curves: the coordinate of an edge counts the pieces of the curves
that run diagonally along the edge, with the sign `+` for those that enter by a left turn and leave
by a right turn and the sign `-` for the others.

## Main results

* `Checks.DiagonalPieces.card_sub_card`: the signed number of the diagonal pieces along an edge.
* `Checks.DiagonalPieces.next_eq_iff`: the turns at the two ends of a piece.
-/

open FockGoncharov TrivalentRibbonGraph

namespace Checks.DiagonalPieces

variable {E : Type*} [Fintype E] [DecidableEq E] {Γ : TrivalentRibbonGraph E}
  (l : XTropicalPoint Γ)

/-- The diagonal pieces are the pieces that are diagonal. -/
theorem mem_switches_iff (s : (E × Bool) × ℤ) : s ∈ l.switches ↔ l.IsSwitch s := by
  obtain ⟨d, j⟩ := s
  simp only [XTropicalPoint.switches, XTropicalPoint.IsSwitch, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq]
  constructor
  · rintro ⟨d, j, h, rfl, rfl⟩
    omega
  · exact fun h => ⟨d, j, by omega, rfl, rfl⟩

omit [Fintype E] in
/-- A piece leaves its edge by a right turn exactly when its position is not negative. -/
theorem next_eq_right_iff (s : (E × Bool) × ℤ) : (l.next s).1 = Γ.right s.1 ↔ 0 ≤ s.2 := by
  have h : Γ.left s.1 ≠ Γ.right s.1 := fun h => by
    have h₁ : Γ.rot (Γ.rot (otherEnd s.1)) = otherEnd s.1 := by
      have := congrArg Γ.rot h
      simpa [left, right] using this.symm
    exact Γ.rot_ne _ ((congrArg Γ.rot h₁).symm.trans (Γ.rot_rot_rot _))
  rw [XTropicalPoint.next]
  split_ifs with hs
  · exact ⟨fun h' => absurd h' h, fun h' => absurd hs (not_lt.2 h')⟩
  · exact ⟨fun _ => not_lt.1 hs, fun _ => rfl⟩

omit [Fintype E] in
/-- **The turns at the ends of a piece.**  The piece in position `j` along an edge leaves the edge
by a right turn exactly when `0 ≤ j`.  It enters the edge by a left turn, that is, run backwards it
leaves the edge by a right turn, exactly when `j` is less than the coordinate of the edge. -/
theorem next_eq_iff (s : (E × Bool) × ℤ) :
    ((l.next s).1 = Γ.right s.1 ↔ 0 ≤ s.2) ∧
      ((l.next (l.rev s)).1 = Γ.right (l.rev s).1 ↔ s.2 < l.coord s.1.1) := by
  refine ⟨next_eq_right_iff l s, (next_eq_right_iff l (l.rev s)).trans ?_⟩
  simp only [XTropicalPoint.rev]
  omega

/-- **The coordinate of an edge is the signed number of the diagonal pieces along it**: those that
enter by a left turn and leave by a right turn count `1`, the others `-1`. -/
theorem card_sub_card (d : E × Bool) :
    ((l.switches.filter fun s => s.1 = d ∧ 0 ≤ s.2).card : ℤ) -
      (l.switches.filter fun s => s.1 = d ∧ s.2 < 0).card = l.coord d.1 := by
  have h₁ : (l.switches.filter fun s => s.1 = d ∧ 0 ≤ s.2) =
      (Finset.Ico 0 (l.coord d.1)).image (Prod.mk d) := by
    ext ⟨d', j⟩
    simp only [Finset.mem_filter, mem_switches_iff, XTropicalPoint.IsSwitch, Finset.mem_image,
      Finset.mem_Ico, Prod.mk.injEq]
    constructor
    · rintro ⟨h, rfl, hj⟩
      exact ⟨j, by omega, rfl, rfl⟩
    · rintro ⟨j, hj, rfl, rfl⟩
      exact ⟨by omega, rfl, hj.1⟩
  have h₂ : (l.switches.filter fun s => s.1 = d ∧ s.2 < 0) =
      (Finset.Ico (l.coord d.1) 0).image (Prod.mk d) := by
    ext ⟨d', j⟩
    simp only [Finset.mem_filter, mem_switches_iff, XTropicalPoint.IsSwitch, Finset.mem_image,
      Finset.mem_Ico, Prod.mk.injEq]
    constructor
    · rintro ⟨h, rfl, hj⟩
      exact ⟨j, by omega, rfl, rfl⟩
    · rintro ⟨j, hj, rfl, rfl⟩
      exact ⟨by omega, rfl, hj.2⟩
  have hi : Function.Injective (Prod.mk d : ℤ → (E × Bool) × ℤ) := Prod.mk_right_injective d
  rw [h₁, h₂, Finset.card_image_of_injective _ hi, Finset.card_image_of_injective _ hi,
    Int.card_Ico, Int.card_Ico]
  omega

end Checks.DiagonalPieces
