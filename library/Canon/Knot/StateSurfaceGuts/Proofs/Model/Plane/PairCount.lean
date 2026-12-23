/-
Pairs of lower faces joined by bands.
-/
import Canon.Diagram.ReducedStateGraph
import Canon.Knot.StateSurface.Proofs.CodeBridge
import Canon.Knot.StateSurfaceGuts.Proofs.StepOne.StateMap
import Canon.Lemmas.Diagram.SubgraphBoundary

/-!
# Pairs of lower faces joined by bands

A lower face of a compressed state system is a circle in a piece, and a band runs inside one
piece from one circle to another.  Circles and pieces make a forest, so two bands between the same
circles lie in one piece: the pairs of lower faces joined by bands are as many as the edges of
the reduced state graph.

## Main results

* `SkeinStructure.Guts.IsPrimed.ncard_range_pair`: the pairs of faces are as many as the pairs
  of circles.
* `SkeinStructure.Guts.StateMap.ncard_range_pair_eq_edgeSet`: as many as the edges of the
  reduced state graph.
-/

open Set Equiv Equiv.Perm Diagram
open SkeinStructure.StateSurface (circleAt_acrossBand circleAt_eq_iff_dartCircle)

noncomputable section

namespace SkeinStructure.Guts

/-- Two functions that separate the same points take equally many values. -/
theorem ncard_range_eq_of_iff {α β β' : Type*} {f : α → β} {g : α → β'}
    (h : ∀ x y, f x = f y ↔ g x = g y) : (range f).ncard = (range g).ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr ((Setoid.quotientKerEquivRange f).symm.trans
    ((Quotient.congrRight h).trans (Setoid.quotientKerEquivRange g)))

namespace IsPrimed

variable {S γ : Type*} [Finite S] {σ₀ σ τ : Perm S} {lo : S → γ}

/-- Two bands between the same circles lie in one piece. -/
theorem pieces_of_same_ends (h : IsPrimed σ₀ σ τ lo) {x y : S} (hne : lo x ≠ lo (τ x))
    (he : s(lo x, lo (τ x)) = s(lo y, lo (τ y))) : pieces σ τ x y := by
  have hcard := h.card_vertices
  rw [h.vertices] at hcard
  have hτ : ∀ z, pieces σ τ z (τ z) := fun z =>
    (le_sup_right : SameCycle.setoid τ ≤ pieces σ τ) (sameCycle_apply_right.2 SameCycle.rfl)
  rcases Sym2.eq_iff.1 he with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
  · exact Setoid.rel_of_card_of_rel hcard (r := Setoid.ker lo) e₁ e₂ (hτ x) (hτ y) hne
  · exact Setoid.trans' _ (Setoid.rel_of_card_of_rel hcard (r := Setoid.ker lo) e₁ e₂ (hτ x)
      (Setoid.symm' _ (hτ y)) hne) (Setoid.symm' _ (hτ y))

/-- **The pairs of lower faces joined by bands are as many as the pairs of circles.** -/
theorem ncard_range_pair (h : IsPrimed σ₀ σ τ lo) (hne : ∀ x, lo x ≠ lo (τ x)) {Φ : Type*}
    (face : S → Φ) (hface : ∀ a b, face a = face b ↔ lo a = lo b ∧ pieces σ τ a b) :
    (range fun x => s(face x, face (τ x))).ncard = (range fun x => s(lo x, lo (τ x))).ncard := by
  have hτ : ∀ z, pieces σ τ z (τ z) := fun z =>
    (le_sup_right : SameCycle.setoid τ ≤ pieces σ τ) (sameCycle_apply_right.2 SameCycle.rfl)
  refine ncard_range_eq_of_iff fun x y => ⟨fun e => ?_, fun e => ?_⟩
  · rcases Sym2.eq_iff.1 e with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;>
      rw [((hface _ _).1 e₁).1, ((hface _ _).1 e₂).1]
    exact Sym2.eq_swap
  · have hxy := h.pieces_of_same_ends (hne x) e
    have hxy' : pieces σ τ (τ x) (τ y) :=
      Setoid.trans' _ (Setoid.symm' _ (hτ x)) (Setoid.trans' _ hxy (hτ y))
    refine Sym2.eq_iff.2 ((Sym2.eq_iff.1 e).imp (fun ⟨e₁, e₂⟩ => ⟨(hface _ _).2 ⟨e₁, hxy⟩,
      (hface _ _).2 ⟨e₂, hxy'⟩⟩) fun ⟨e₁, e₂⟩ => ⟨(hface _ _).2 ⟨e₁, ?_⟩, (hface _ _).2 ⟨e₂, ?_⟩⟩)
    exacts [Setoid.trans' _ hxy (hτ y), Setoid.trans' _ (Setoid.symm' _ (hτ x)) hxy]

end IsPrimed

namespace StateMap

variable (D : Canon.UnorientedDiagram)

/-- The circles at the two ends of a gap are those at the two ends of its band. -/
theorem lo_across (x : Slot D) :
    lo D (across D x) = D.circleAt (D.arcPartner true x.1) :=
  circleAt_acrossBand x.1

/-- **The pairs of lower faces joined by bands are as many as the edges of the reduced state
graph.** -/
theorem ncard_range_pair_eq_edgeSet (P : Diagram.PD) (o : P.Orientation) (hA : P.IsAAdequate)
    {σ₀ σ : Perm (Slot (P.toLinkDiagram o).toUnorientedDiagram)}
    (h : IsPrimed σ₀ σ (across _) (lo _)) {Φ : Type*}
    (face : Slot (P.toLinkDiagram o).toUnorientedDiagram → Φ)
    (hface : ∀ a b, face a = face b ↔
      lo _ a = lo _ b ∧ pieces σ (across _) a b) :
    (range fun x => s(face x, face (across _ x))).ncard =
      (P.reducedStateGraph fun _ : Fin P.numCrossings => false).edgeSet.ncard := by
  have hA' := (P.isAAdequate_toLinkDiagram_iff o).2 hA
  set q := P.dartCircle fun _ : Fin P.numCrossings => false
  let D := (P.toLinkDiagram o).toUnorientedDiagram
  rw [h.ncard_range_pair (fun x => by
    rw [lo_across D x]; exact (hA'.circleAt_ne _).symm) face hface]
  let pair : Fin P.numCrossings → Sym2 (P.Circle fun _ => false) := fun c => s(q (c, 0), q (c, 2))
  have hedge : (P.reducedStateGraph fun _ : Fin P.numCrossings => false).edgeSet = range pair := by
    ext e
    constructor
    · intro he
      obtain ⟨u, v, he', c, hc⟩ := Graph.exists_isLink_of_mem_edgeSet he
      exact ⟨c, (he'.trans hc).symm⟩
    · rintro ⟨c, rfl⟩
      exact Graph.IsLink.edge_mem (x := q (c, 0)) (y := q (c, 2)) ⟨rfl, c, rfl⟩
  have hband : ∀ z : Fin P.numCrossings × Fin 4,
      s(q (P.slotDart o z), q (P.slotDart o (D.arcPartner true z))) = pair z.1 := fun z => by
    have hz : P.slotDart o (D.arcPartner true z) =
        P.smooth (fun _ => true) (P.slotDart o z) :=
      (P.slotDart_smoothPartner o Finset.univ z).trans
        (by rw [show (fun c : P.Crossing => decide (c ∈ Finset.univ)) = fun _ => true from
          funext fun c => decide_eq_true (Finset.mem_univ c)])
    rw [hz, P.sym2_dartCircle_smooth_true, Diagram.PD.slotDart_fst]
  have hrange : range pair = range fun x : Slot D => pair x.1.1 :=
    subset_antisymm (range_subset_iff.2 fun c => ⟨⟨(c, 1), Or.inl rfl⟩, rfl⟩)
      (range_subset_iff.2 fun x => ⟨_, rfl⟩)
  rw [hedge, hrange]
  refine ncard_range_eq_of_iff fun x y => ?_
  show s(lo D x, lo D (across D x)) = s(lo D y, lo D (across D y)) ↔
    pair x.1.1 = pair y.1.1
  rw [lo_across D x, lo_across D y, lo, lo, ← hband x.1, ← hband y.1, Sym2.eq_iff, Sym2.eq_iff]
  exact or_congr (and_congr (circleAt_eq_iff_dartCircle _ _) (circleAt_eq_iff_dartCircle _ _))
    (and_congr (circleAt_eq_iff_dartCircle _ _) (circleAt_eq_iff_dartCircle _ _))

end StateMap

end SkeinStructure.Guts

end
