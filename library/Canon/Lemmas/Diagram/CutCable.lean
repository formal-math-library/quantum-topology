import Canon.Lemmas.Diagram.CutOpenCable
import Canon.Lemmas.Diagram.CableCircles
import Canon.Lemmas.StateCircles.CableCap

/-!
# The cable of a knot diagram, cut open along an arc

For an oriented diagram `D`, a dart `d₀` and a number `k`, the cable of `D` with `k` copies of
every component is cut along the `k` parallel copies of the arc at `d₀`.  The result is a tangle
code with `k` bottom and `k` top points; the copies are numbered from a fixed side of the
oriented strand, and the copy `i` ends at the bottom point `i` (its end at `d₀`) and at the top
point `i`.

* `Diagram.PD.cableCutOpen`: the cut cable.
* `Diagram.PD.closedSumAt_cutCable_swap`: closed up again along the cut, its state sum is the
  Kauffman state sum of the cable.
* `Diagram.PD.closedSumAt_cutCable_cap`, `Diagram.PD.closedSumAt_cutCable_cap_top`:
  for a knot diagram with a crossing, a closing pairing of the cut cable with `k + 2` copies that
      joins two
  neighbouring bottom points (or top points) can be replaced by the pairing of the cut cable
  with `k` copies in which the two copies are removed and the points joined to their far ends
  are joined to each other; the state sum gets a factor `-A² - A⁻²` when the far ends were
  joined to each other.
-/

namespace Diagram

namespace PD

open StateCircles TemperleyLiebB Sum

variable (D : PD) (o : D.Orientation) (d₀ : D.Dart)

/-- A strand arrives at a crossing at the dart opposite to the one at which it leaves, in terms
of the two smoothings. -/
theorem out_smooth_false_smooth_true (d : D.Dart) :
    o.out (D.smooth (fun _ => false) (D.smooth (fun _ => true) d)) = !o.out d := by
  rw [D.smooth_false_smooth_true]
  exact o.out_opp d

/-- The cable of `D` with `k` copies of every component, cut open along the `k` parallel copies
of the arc at the dart `d₀`: a tangle code with `k` bottom and `k` top points.  The copies are
numbered from a fixed side of the strand directed by `o`; the `i`-th copy ends at the bottom
point `i`, where it leaves the crossings at `d₀`, and at the top point `i`. -/
noncomputable def cableCutOpen (k : ℕ) : TangleB.RawPD k k :=
  (D.cable fun _ => k).cutOpen
    ((D.cable fun _ => k).modelCutDart_injective (D.cableEquiv k) (t := fun d => !D.isOver d)
      (out := o.out) d₀)
    ((D.cable fun _ => k).edge_modelCutDart_ne D.isBase o.out_edge
      (D.out_smooth_false_smooth_true o) (D.cableEquiv k) (D.cableEquiv_edge k) d₀)

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The cut cable, closed up again along the cut, has the state sum of the cable. -/
theorem closedSumAt_cutCable_swap (k : ℕ) :
    (D.cableCutOpen o d₀ k).closedSumAt A Sum.swap = LinkPoly.bracketAt A (D.cable fun _ => k) :=
  closedSumAt_cutOpen_swap _ _ _ A

/-- The state sum of the cut cable of a diagram without closed components without crossings,
closed up by a map `κ` of the end points, in the dart model of the cable. -/
theorem closedSumAt_cutCable (hl : D.loops = 0) (k : ℕ)
    (κ : Fin k ⊕ Fin k → Fin k ⊕ Fin k) :
    (D.cableCutOpen o d₀ k).closedSumAt A κ =
      stateSumAt A (Cable.cutEdge D.edge (D.smooth fun _ => false) (D.smooth fun _ => true)
          (fun d => !D.isOver d) o.out k d₀ κ)
        (Cable.pairA (D.smooth fun _ => false) k) (Cable.pairB (D.smooth fun _ => true) k)
        (fun y => ((D.cableEquiv k).symm y).1) (fun _ => 0) Finset.univ :=
  (D.cable fun _ => k).closedSumAt_cutOpen_model D.isBase o.out_edge
    (D.out_smooth_false_smooth_true o) (D.cableEquiv k) (D.cableEquiv_edge k) A
    (by rw [D.loops_cable_const, hl, Nat.mul_zero]) (D.cableEquiv_smooth_false k)
    (D.cableEquiv_smooth_true k) d₀ _ _ κ

/-- The crossings of the cable, read off the dart model, with its two smoothings. -/
theorem isSmoothingPair_cableEquiv (k : ℕ) :
    IsSmoothingPair (Cable.edge D.edge (D.smooth fun _ => false) (D.smooth fun _ => true)
        (fun d => !D.isOver d) k)
      (Cable.pairA (D.smooth fun _ => false) k) (Cable.pairB (D.smooth fun _ => true) k)
      (fun y => ((D.cableEquiv k).symm y).1) :=
  (D.cable fun _ => k).isSmoothingPair.of_equiv (D.cableEquiv k) (D.cableEquiv_edge k)
    (D.cableEquiv_smooth_false k) (D.cableEquiv_smooth_true k)

/-- Every crossing of the cable comes from a dart and a pair of copies. -/
theorem surjective_cableEquiv_symm_fst (k : ℕ) :
    Function.Surjective fun y : D.Dart × Fin k × Fin k => ((D.cableEquiv k).symm y).1 :=
  fun c => ⟨D.cableEquiv k (c, 0), by simp⟩

variable {k j : ℕ} {κ₂ : Fin (k + 2) ⊕ Fin (k + 2) → Fin (k + 2) ⊕ Fin (k + 2)}
  {κ₀ : Fin k ⊕ Fin k → Fin k ⊕ Fin k}

/-- **A cap on two neighbouring copies of the cut cable of a knot.**  Let `D` be a knot diagram
with a crossing and `κ₂` a pairing of the end points of its cut cable with `k + 2` copies that
joins the bottom points `j` and `j + 1`.  Let `κ₀` be the pairing of the end points of the cut
cable with `k` copies obtained by removing the copies `j` and `j + 1` and joining the points
that `κ₂` joins to the top points `j` and `j + 1`.  Then the state sum of the first cut cable
closed up by `κ₂` is that of the second closed up by `κ₀`, times `-A² - A⁻²` when `κ₂` joins the
top points `j` and `j + 1` to each other. -/
theorem closedSumAt_cutCable_cap (hl : D.loops = 0)
    (hK : ∀ d d', o.out d = o.out d' → (Cable.baseStrandPerm D.isBase).SameCycle d d')
    (hj : j ≤ k) (hκ : ∀ p, κ₂ (κ₂ p) = p) (hκne : ∀ p, κ₂ p ≠ p)
    (hκ₀ : ∀ p, κ₀ (κ₀ p) = p) (hκ₀ne : ∀ p, κ₀ p ≠ p)
    (hcap : κ₂ (inl ⟨j, by omega⟩) = inl ⟨j + 1, by omega⟩)
    (hsp : ∀ w, Sum.map (skipTwo j) (skipTwo j) (κ₀ w) =
      splice κ₂ (inr ⟨j, by omega⟩) (inr ⟨j + 1, by omega⟩)
        (Sum.map (skipTwo j) (skipTwo j) w)) :
    (D.cableCutOpen o d₀ (k + 2)).closedSumAt A κ₂ =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^
          (if κ₂ (inr ⟨j, by omega⟩) = inr ⟨j + 1, by omega⟩ then 1 else 0) *
        (D.cableCutOpen o d₀ k).closedSumAt A κ₀ := by
  have hj0 : j < k + 2 := by omega
  have hj1 : j + 1 < k + 2 := by omega
  rw [D.closedSumAt_cutCable o d₀ A hl, D.closedSumAt_cutCable o d₀ A hl]
  have hne : ∀ x : Fin k ⊕ Fin k, ¬ (Sum.map (skipTwo j) (skipTwo j) x = inr ⟨j, hj0⟩ ∨
      Sum.map (skipTwo j) (skipTwo j) x = inr ⟨j + 1, hj1⟩) := by
    rintro (i | i) (e | e)
    · exact inl_ne_inr e
    · exact inl_ne_inr e
    · exact skipTwo_ne_left j i (congrArg Fin.val (inr_injective e))
    · exact skipTwo_ne_right j i (congrArg Fin.val (inr_injective e))
  refine Cable.stateSumAt_cutEdge_cap D.isBase o.out_edge (D.out_smooth_false_smooth_true o) hK
    d₀ hj (skipTwo_val j) (D.isSmoothingPair_cableEquiv (k + 2)) (D.isSmoothingPair_cableEquiv k)
    (D.surjective_cableEquiv_symm_fst (k + 2)) (D.surjective_cableEquiv_symm_fst k) A _ _
    hκ hκne hκ₀ hκ₀ne hcap ?_ ?_ ?_
  · intro x h1 h2
    rw [hsp, splice, if_neg (hne x), if_neg h1, if_neg h2]
  · intro x h1
    rw [hsp, splice, if_neg (hne x), if_pos h1]
  · intro x h1
    have h2 : κ₂ (Sum.map (skipTwo j) (skipTwo j) x) ≠ inr ⟨j, hj0⟩ := by
      rw [h1]
      exact fun e => by
        have := congrArg Fin.val (inr_injective e)
        simp at this
    rw [hsp, splice, if_neg (hne x), if_neg h2, if_pos h1]

/-- **A cap on two neighbouring copies of the cut cable of a knot, at the top.**  The statement
of `Diagram.PD.closedSumAt_cutCable_cap` with the bottom and the top points exchanged. -/
theorem closedSumAt_cutCable_cap_top (hl : D.loops = 0)
    (hK : ∀ d d', o.out d = o.out d' → (Cable.baseStrandPerm D.isBase).SameCycle d d')
    (hj : j ≤ k) (hκ : ∀ p, κ₂ (κ₂ p) = p) (hκne : ∀ p, κ₂ p ≠ p)
    (hκ₀ : ∀ p, κ₀ (κ₀ p) = p) (hκ₀ne : ∀ p, κ₀ p ≠ p)
    (hcap : κ₂ (inr ⟨j, by omega⟩) = inr ⟨j + 1, by omega⟩)
    (hsp : ∀ w, Sum.map (skipTwo j) (skipTwo j) (κ₀ w) =
      splice κ₂ (inl ⟨j, by omega⟩) (inl ⟨j + 1, by omega⟩)
        (Sum.map (skipTwo j) (skipTwo j) w)) :
    (D.cableCutOpen o d₀ (k + 2)).closedSumAt A κ₂ =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^
          (if κ₂ (inl ⟨j, by omega⟩) = inl ⟨j + 1, by omega⟩ then 1 else 0) *
        (D.cableCutOpen o d₀ k).closedSumAt A κ₀ := by
  have hj0 : j < k + 2 := by omega
  have hj1 : j + 1 < k + 2 := by omega
  rw [D.closedSumAt_cutCable o d₀ A hl, D.closedSumAt_cutCable o d₀ A hl]
  have hne : ∀ x : Fin k ⊕ Fin k, ¬ (Sum.map (skipTwo j) (skipTwo j) x = inl ⟨j, hj0⟩ ∨
      Sum.map (skipTwo j) (skipTwo j) x = inl ⟨j + 1, hj1⟩) := by
    rintro (i | i) (e | e)
    · exact skipTwo_ne_left j i (congrArg Fin.val (inl_injective e))
    · exact skipTwo_ne_right j i (congrArg Fin.val (inl_injective e))
    · exact inr_ne_inl e
    · exact inr_ne_inl e
  refine Cable.stateSumAt_cutEdge_cap_top D.isBase o.out_edge (D.out_smooth_false_smooth_true o)
    hK d₀ hj (skipTwo_val j) (D.isSmoothingPair_cableEquiv (k + 2))
    (D.isSmoothingPair_cableEquiv k) (D.surjective_cableEquiv_symm_fst (k + 2))
    (D.surjective_cableEquiv_symm_fst k) A _ _ hκ hκne hκ₀ hκ₀ne hcap ?_ ?_ ?_
  · intro x h1 h2
    rw [hsp, splice, if_neg (hne x), if_neg h1, if_neg h2]
  · intro x h1
    rw [hsp, splice, if_neg (hne x), if_pos h1]
  · intro x h1
    have h2 : κ₂ (Sum.map (skipTwo j) (skipTwo j) x) ≠ inl ⟨j, hj0⟩ := by
      rw [h1]
      exact fun e => by
        have := congrArg Fin.val (inl_injective e)
        simp at this
    rw [hsp, splice, if_neg (hne x), if_neg h2, if_pos h1]

end PD

end Diagram
