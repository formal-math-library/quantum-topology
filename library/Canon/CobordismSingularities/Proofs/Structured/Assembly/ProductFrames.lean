import Canon.CobordismSingularities.Collar.Proofs.EncodeProduct
import Canon.CobordismSingularities.Structured.Proofs.Collar.SmoothingWalls
import Canon.CobordismSingularities.Structured.Proofs.Excision.Walls
import Canon.CobordismSingularities.Structured.ProductGraphs
import Canon.Lemmas.CobordismSingularities.Test.WallSlice
import Canon.Lemmas.CobordismSingularities.Structured.ProductTopWall

/-!
# Coordinates and combinations in the products with moved fibres

The slots of a bordism with free boundary are the coordinates at the top of the point datum, and
moved fibres leave them free.  The combination of the box
vectors of a moved frame with components in the directions of a link is that of the collar frame.

## Main results

* `CobordismSingularities.Collar.push_wallCoord`: the slots.
* `CobordismSingularities.Collar.boxComb_slots`: the combinations.
* `CobordismSingularities.Structured.exists_isOver_boxComb`: combinations of vectors over a point
  of a link.
-/

open Bundle Set HigherBord Canon.Bordism
open CobordismSingularities.Excision (collarComb)

noncomputable section

namespace CobordismSingularities.Collar

open Structured.Excision (boxComb boxFrame)

variable {n k : ℕ}

/-- The slots of a bordism with free boundary are the coordinates at the top of the point
datum. -/
theorem wallSlot_eq_wallCoord (k : ℕ) : wallSlot k = wallCoord k := by
  funext p
  cases p with
  | zero => exact wallSlot_zero k
  | succ p => rfl

/-- A sequence put at the coordinates at the top is one put at the slots. -/
theorem push_wallCoord (k : ℕ) (v : ℕ → ℝ) : push (wallCoord k) v = wallSlotEmb k v :=
  congrArg (fun ι : ℕ → ℕ => Function.extend ι v (0 : ℕ → ℝ)) (wallSlot_eq_wallCoord k).symm

/-- **The box combination with components in the directions of a link** is the combination of the
collar frame: the radial component goes to the vector after the frame. -/
theorem boxComb_slots (hk : k < n) (f : Fin n → Ambient n)
    (u : EuclideanSpace ℝ (Fin (n - (k + 1) + 1))) :
    boxComb (k + 1) f (slots k u) = collarComb hk f u := by
  classical
  unfold boxComb collarComb
  let e : Fin (n - (k + 1) + 1) → Fin n :=
    Fin.lastCases ⟨k, hk⟩ fun q => ⟨q + (k + 1), by omega⟩
  have he : Function.Injective e := by
    intro a b h
    induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
      simp [e, Fin.ext_iff] at h ⊢ <;> omega
  refine (Fintype.sum_of_injective e he _ _ (fun d hd => ?_) fun q => ?_).symm
  · have h₁ : (d : ℕ) < k := by
      by_contra h
      refine hd ?_
      rcases eq_or_lt_of_le (not_lt.1 h) with h' | h'
      · exact ⟨Fin.last _, by simp [e, h']⟩
      · refine ⟨Fin.castSucc ⟨(d : ℕ) - (k + 1), by omega⟩, ?_⟩
        simp only [e, Fin.lastCases_castSucc]
        exact Fin.ext (show (d : ℕ) - (k + 1) + (k + 1) = d by omega)
    rw [slots, if_neg (by omega), dif_neg (by omega), zero_smul]
  · induction q using Fin.lastCases with
    | last =>
      simp only [e, Fin.lastCases_last, slots, boxFrame, ↓reduceIte]
      rw [if_neg (by simp), dif_pos trivial]
      exact congrArg (fun x => u (Fin.last _) • f x) (Fin.ext rfl)
    | cast q =>
      simp only [e, Fin.lastCases_castSucc, slots, boxFrame]
      rw [if_neg (by omega), dif_pos ⟨by omega, by omega⟩, if_pos (Nat.le_add_left _ _)]
      exact congrArg₂ (fun c x => c • f x)
        (congrArg (fun x => u (Fin.castSucc x)) (Fin.ext (by simp))) (Fin.ext (by simp))

end CobordismSingularities.Collar

namespace CobordismSingularities.Structured

open Structured.Excision (ConfigShape StratumRep IsWalls IsOver boxComb boxFrame)

variable {n k l : ℕ}

/-- Moved vectors leave the slots free. -/
theorem moved_bodySlot_eq_zero {X : StructuredSingularityDatum n (k + 1)}
    {α : C(ExtSimplex l, X.TopFrame)} {S : SmoothingGraph k l} (hS : X.IsSmoothing α S)
    {j : Fin (k + 1)} {s : ExtSimplex l} {e p : PointVector} (h : ((s, e), p) ∈ S j) (q : ℕ) :
    p.1 (bodySlot k q) = 0 ∧ p.2 (bodySlot k q) = 0 := by
  obtain ⟨σ, hσ, -, -, hfree, -⟩ := hS.1 j
  rw [hσ] at h
  obtain ⟨x, hx, he⟩ := h
  obtain rfl : σ x = p := congrArg Prod.snd he
  exact hfree x hx q

/-- **Combinations over a point of a link**: the combination of the box vectors of a
representative over it is the offset of the combination in the link plus the combination of the
representative below. -/
theorem exists_isOver_boxComb {X : ConfigShape n k} {i : Fin k} {β : StratumRep X i.succ}
    (hβ : IsWalls i β) {j : ℕ} {Q : Type} {e pt : ℕ → ℝ} {r r' : Excision.Rep Q n j}
    (h : IsOver β e r pt r') (a : Fin n → ℝ) :
    ∃ V, ((e, boxComb j r.vec a), (pt, V)) ∈ β.walls j ∧
      boxComb j r'.vec a = (V, 0) + boxComb i.succ β.vec (boxComb j r.vec a).2 := by
  refine hβ.exists_sum h.offset Finset.univ a fun d _ => ?_
  unfold boxFrame
  split_ifs
  · exact h.vec _
  · exact h.vec _
  · refine ⟨0, h.offset, ?_⟩
    show (0 : Ambient n) = 0 + Excision.boxCombₗ i.succ β.vec 0
    rw [map_zero, add_zero]

end CobordismSingularities.Structured
