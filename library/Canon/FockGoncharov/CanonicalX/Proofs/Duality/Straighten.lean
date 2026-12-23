import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IXFlip.GoodPositive
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Straighten.Flip

/-!
# Straightening the leaves that join two holes

For an `X`-point without negative hole sum there is a sequence of flips after which every leaf
that joins two holes is straight: it runs diagonally along a single edge. A flip at a suitable
most crossed edge always lowers the number of crossings.

## Main statements

* `exists_straight`: the sequence of flips.
-/

namespace ConjectureProofs.FGDuality.Straighten

open FockGoncharov FockGoncharov.TrivalentRibbonGraph FockGoncharov.XTropicalPoint Function IXFlip

variable {E : Type*} [Fintype E] [DecidableEq E] {Γ : TrivalentRibbonGraph E}

/-- No hole sum becomes negative under a flip. -/
theorem holeSum_flipPoint_nonneg {l : XTropicalPoint Γ} (hD : ∀ p, 0 ≤ l.holeSum p) (k : E)
    (p : (Γ.flip k).Hole) : 0 ≤ (flipPoint k l).holeSum p := by
  obtain ⟨P, rfl⟩ := (flipHole Γ k).surjective p
  rw [flipPoint, holeSum_tropXFlip, ofCoord_coord]
  exact hD P

/-- **A crossed point has fewer crossings after a suitable flip.** -/
theorem exists_flip_card_lt {l : XTropicalPoint Γ} (hD : ∀ p, 0 ≤ l.holeSum p)
    (hne : crosses l ≠ ∅) :
    ∃ k, ¬ Γ.IsLoop k ∧ (crosses (flipPoint k l)).card < (crosses l).card := by
  obtain ⟨⟨d, j⟩, hdj⟩ := Finset.nonempty_iff_ne_empty.2 hne
  obtain ⟨d₀, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun d => (crossesOn l d).card) ⟨d, Finset.mem_univ d⟩
  have hle : ∀ e, (crossesOn l e).card ≤ (crossesOn l d₀).card := fun e =>
    hmax e (Finset.mem_univ e)
  have hM : 0 < (crossesOn l d₀).card :=
    lt_of_lt_of_le (Finset.card_pos.2 ⟨j, (mem_crossesOn hD).2 ((mem_crosses hD).1 hdj)⟩) (hle d)
  by_contra hno
  refine false_of_forall_isNeutral hD hM hle rfl fun e he => ?_
  by_cases hk : Γ.IsLoop e.1
  · refine isNeutral_of_adjacent hD hM hle he ?_
    have ho := (card_crossesOn_otherEnd hD e).trans he
    obtain ⟨k, b⟩ := e
    rcases hk with h | h <;> cases b
    · exact Or.inl ((congrArg (fun x => (crossesOn l x).card) h).trans ho)
    · refine Or.inr ?_
      rw [← h, Γ.rot_rot_rot]
      exact ho
    · refine Or.inr ?_
      rw [← h, Γ.rot_rot_rot]
      exact ho
    · exact Or.inl ((congrArg (fun x => (crossesOn l x).card) h).trans ho)
  · have hD' := holeSum_flipPoint_nonneg hD e.1
    refine isNeutral_of_not_lt hD hk hD' rfl hM hle he fun hlt => hno ⟨e.1, hk, ?_⟩
    have key : ∀ d : E × Bool, d.1 = e.1 →
        (crossesOn (flipPoint e.1 l) d).card < (crossesOn l d).card := by
      rintro ⟨f, b⟩ hf
      obtain ⟨k, c⟩ := e
      obtain rfl : f = k := hf
      have h1 := card_crossesOn_otherEnd hD' (f, c)
      have h2 := card_crossesOn_otherEnd hD (f, c)
      have ho : otherEnd (f, c) = (f, !c) := rfl
      rw [ho] at h1 h2
      dsimp only at hlt h1 h2 he ⊢
      cases b <;> cases c <;> simp only [Bool.not_false, Bool.not_true] at h1 h2 hlt he ⊢ <;> omega
    rw [card_crosses, card_crosses]
    refine Finset.sum_lt_sum (fun d _ => ?_) ⟨e, Finset.mem_univ e, key e rfl⟩
    by_cases hd : d.1 = e.1
    · exact (key d hd).le
    · exact (card_crossesOn_flip (hk := hk) (hD := hD) hD' hd).le

/-- **Arcs are edges in a suitable chart.** For an `X`-point without negative hole sum some
sequence of flips leads to a chart in which every leaf that joins two holes has its first
diagonal piece for its last one. -/
theorem exists_straight (Γ : TrivalentRibbonGraph E) (x : E → ℤ)
    (hD : ∀ p, 0 ≤ (XTropicalPoint.ofCoord x : XTropicalPoint Γ).holeSum p) :
    ∃ w : List E, ∀ t ∈
      (XTropicalPoint.ofCoord (tropXChart Γ x w) : XTropicalPoint (flips Γ w)).initial,
      (XTropicalPoint.ofCoord (tropXChart Γ x w) : XTropicalPoint (flips Γ w)).lastTime t = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, (crosses (XTropicalPoint.ofCoord x : XTropicalPoint Γ)).card = n :=
    ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing Γ x with
  | _ n ih =>
    by_cases h : crosses (XTropicalPoint.ofCoord x : XTropicalPoint Γ) = ∅
    · exact ⟨[], fun t ht => lastTime_eq_zero hD h ht⟩
    · obtain ⟨k, -, hlt⟩ := exists_flip_card_lt hD h
      obtain ⟨w, hw⟩ := ih _ (hn ▸ hlt) (Γ.flip k) (tropXFlip Γ k x)
        (holeSum_flipPoint_nonneg hD k) rfl
      exact ⟨k :: w, hw⟩

end ConjectureProofs.FGDuality.Straighten
