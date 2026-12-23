import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IXFlip.GoodPositive
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Reversal.Monogon
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Reversal.PetalCurves
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Tropical

/-!
# Reversing the windings at a hole

When a hole of a ribbon graph has another hole on the other side of one of its edges, the integral
points of the `X`-space have a bijection that changes the sign of the sum around this hole, keeps
the other sums and keeps the function of the curves: it is the petal move in a chart in which the
hole is surrounded by a petal. So the points with given sums around the holes correspond to those
with the absolute values of these sums. On a connected graph with at least two holes this holds for
all sums.

## Main statements

* `ConjectureProofs.FGDuality.Reversal.exists_reverse_hole`, `exists_equiv_natAbs`.
-/

namespace ConjectureProofs.FGDuality.Reversal

open FockGoncharov FockGoncharov.TrivalentRibbonGraph FockGoncharov.XTropicalPoint

variable {E : Type*} [DecidableEq E] (Γ : TrivalentRibbonGraph E)

/-- The reversed word takes the coordinates of an `X`-point back. -/
theorem tropXChart_flips_reverse (x : E → ℤ) (w : List E) :
    tropXChart (flips Γ w) (tropXChart Γ x w) w.reverse = x := by
  induction w generalizing Γ x with
  | nil => rfl
  | cons k w ih =>
    rw [List.reverse_cons, tropXChart_append]
    show tropXFlip (flips (flips (Γ.flip k) w) w.reverse) k
      (tropXChart (flips (Γ.flip k) w) (tropXChart (Γ.flip k) (tropXFlip Γ k x) w) w.reverse) = x
    rw [ih, ← flips_append, (sameUpToEnds_flips_reverse (Γ.flip k) w).tropXFlip_eq,
      tropXFlip_tropXFlip]

/-- The word takes back what the reversed word from its end computes. -/
theorem tropXChart_reverse_flips (y : E → ℤ) (w : List E) :
    tropXChart Γ (tropXChart (flips Γ w) y w.reverse) w = y := by
  induction w generalizing Γ y with
  | nil => rfl
  | cons k w ih =>
    rw [List.reverse_cons, tropXChart_append, flips_cons]
    show tropXChart (Γ.flip k) (tropXFlip Γ k (tropXFlip (flips (flips (Γ.flip k) w) w.reverse) k
      (tropXChart (flips (Γ.flip k) w) y w.reverse))) w = y
    have h : SameUpToEnds (Γ.flip k) (flips (flips (Γ.flip k) w) w.reverse) :=
      flips_append (Γ := Γ.flip k) w w.reverse ▸ sameUpToEnds_flips_reverse (Γ.flip k) w
    have h' : SameUpToEnds Γ ((flips (flips (Γ.flip k) w) w.reverse).flip k) :=
      (sameUpToEnds_flip_flip Γ k).trans (h.flip k)
    rw [← h'.tropXFlip_eq, tropXFlip_tropXFlip, ih]

variable [Fintype E]

/-- **Reversing the windings at one hole.** -/
theorem exists_reverse_hole {P : Γ.Hole} (hP : ∃ d, Γ.hole d = P ∧ Γ.hole (otherEnd d) ≠ P) :
    ∃ R : (E → ℤ) ≃ (E → ℤ), ∀ x,
      (∀ p, (ofCoord (R x) : XTropicalPoint Γ).holeSum p =
        if p = P then -(ofCoord x : XTropicalPoint Γ).holeSum p
        else (ofCoord x : XTropicalPoint Γ).holeSum p) ∧
      (ofCoord (R x) : XTropicalPoint Γ).curveValue coord =
        (ofCoord x : XTropicalPoint Γ).curveValue coord := by
  obtain ⟨w, d, hd, hd'⟩ := exists_monogon Γ hP
  let R : (E → ℤ) → (E → ℤ) := fun x =>
    tropXChart (flips Γ w) (petalMove (flips Γ w) d (tropXChart Γ x w)) w.reverse
  have hR : ∀ x, tropXChart Γ (R x) w = petalMove (flips Γ w) d (tropXChart Γ x w) :=
    fun x => tropXChart_reverse_flips Γ _ w
  have hinv : Function.Involutive R := fun x => by
    show tropXChart (flips Γ w) (petalMove (flips Γ w) d (tropXChart Γ (R x) w)) w.reverse = x
    rw [hR, petalMove_petalMove hd, tropXChart_flips_reverse]
  refine ⟨hinv.toPerm R, fun x => ⟨fun p => ?_, ?_⟩⟩
  · rw [← IXFlip.holeSum_chart Γ x w p, ← IXFlip.holeSum_chart Γ (hinv.toPerm R x) w p]
    show (ofCoord (tropXChart Γ (R x) w) : XTropicalPoint (flips Γ w)).holeSum _ = _
    rw [hR, holeSum_petalMove hd, hd']
    simp only [(flipsHole Γ w).apply_eq_iff_eq]
  · rw [← IXFlip.curveValue_chart Γ x (a := coord) (fun e => .coord e) w,
      ← IXFlip.curveValue_chart Γ (hinv.toPerm R x) (a := coord) (fun e => .coord e) w]
    show (ofCoord (tropXChart Γ (R x) w) : XTropicalPoint (flips Γ w)).curveValue _ = _
    refine curveValue_petalMove hd ?_ _ fun e => aAtlas_ne_zero Γ w e
    exact hR x

/-- **The points with given sums around the holes correspond to those with the absolute values
of these sums**, with the same function of the curves, when every hole with a negative sum has
another hole on the other side of one of its edges. -/
theorem exists_equiv_natAbs (D : Γ.Hole → ℤ)
    (hD : ∀ P, D P < 0 → ∃ d, Γ.hole d = P ∧ Γ.hole (otherEnd d) ≠ P) :
    ∃ R : (E → ℤ) ≃ (E → ℤ), ∀ x,
      ((ofCoord x : XTropicalPoint Γ).holeSum = D ↔
        (ofCoord (R x) : XTropicalPoint Γ).holeSum = fun p => |D p|) ∧
      (ofCoord (R x) : XTropicalPoint Γ).curveValue coord =
        (ofCoord x : XTropicalPoint Γ).curveValue coord := by
  induction hn : (Finset.univ.filter fun p => D p < 0).card using Nat.strong_induction_on
    generalizing D with
  | _ n ih =>
    by_cases h : ∃ P, D P < 0
    · obtain ⟨P, hP⟩ := h
      obtain ⟨R, hR⟩ := exists_reverse_hole Γ (hD P hP)
      let D' : Γ.Hole → ℤ := fun p => if p = P then -D p else D p
      have hneg : ∀ p, D' p < 0 → D p < 0 := fun p => by
        simp only [D']
        split_ifs with h <;> first | (subst h; omega) | exact id
      have hlt : (Finset.univ.filter fun p => D' p < 0).card < n := by
        rw [← hn]
        refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun p => ?_).2 ⟨P, ?_⟩)
        · simpa using hneg p
        · simp [D', hP, hP.le]
      obtain ⟨R', hR'⟩ := ih _ hlt D' (fun p hp => hD p (hneg p hp)) rfl
      refine ⟨R.trans R', fun x => ⟨?_, ?_⟩⟩
      · have habs : (fun p => |D' p|) = fun p => |D p| := funext fun p => by
          simp only [D']
          split_ifs <;> simp
        rw [Equiv.trans_apply, ← habs, ← (hR' (R x)).1]
        simp only [funext_iff, (hR x).1, D']
        refine forall_congr' fun p => ?_
        split_ifs <;> omega
      · rw [Equiv.trans_apply, (hR' (R x)).2, (hR x).2]
    · push Not at h
      refine ⟨Equiv.refl _, fun x => ⟨?_, rfl⟩⟩
      simp only [Equiv.refl_apply, funext_iff]
      refine forall_congr' fun p => ?_
      rw [abs_of_nonneg (h p)]

omit [DecidableEq E] [Fintype E] in
/-- In a connected graph with at least two holes every hole has another hole on the other side of
one of its edges. -/
theorem exists_otherSide (hΓ : Γ.IsConnected) [Nontrivial Γ.Hole] (P : Γ.Hole) :
    ∃ d, Γ.hole d = P ∧ Γ.hole (otherEnd d) ≠ P := by
  by_contra hcon
  push Not at hcon
  obtain ⟨Q, hQ⟩ := exists_ne P
  obtain ⟨a, ha⟩ := hole_surjective Γ P
  obtain ⟨b, rfl⟩ := hole_surjective Γ Q
  refine hQ ?_
  clear hQ
  induction hΓ.2 a b with
  | refl => exact ha
  | @tail c c' _ hstep ih =>
    rcases hstep with rfl | rfl
    · exact hole_rot_eq Γ hcon ih
    · exact hcon _ ih

end ConjectureProofs.FGDuality.Reversal
