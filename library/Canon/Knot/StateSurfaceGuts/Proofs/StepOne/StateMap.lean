/-
The first primed system of a planar adequate code.
-/
import Canon.Knot.StateSurface.Proofs.FibreFaces
import Canon.Knot.StateSurfaceGuts.Proofs.StepOne.Primed
import Canon.Lemmas.Combinatorics.CycleAgreement
import Canon.Lemmas.CombinatorialMap.FirstReturn
import Canon.Other.Proofs.Knot.Diagram.Cable

/-!
# The state graph of a code as a map

The edges of the white faces of a code are the slots that face their bands: the edge of a slot
runs from its band along the circle to the next band on that side.  The walk round a white face
follows this boundary backwards, over the band of a slot and back along the side that is reached;
the gap of an edge is that band, and the slot facing it from the other end is the other edge of
the gap.  In the upper ball an edge is joined along this band, past the undercrossing, to the
corner at the far side of the circle at its other end.  The vertices of this map are the sides of
circles that carry bands.

For a planar code Euler's formula gives the inequality that makes this the first system of
`SkeinStructure.Guts.IsPrimed`, and for an adequate one the sides with the faces are its nodes.

## Main definitions

* `SkeinStructure.Guts.StateMap.faceWalk`, `SkeinStructure.Guts.StateMap.across`,
  `SkeinStructure.Guts.StateMap.lo`: the first system.

## Main results

* `SkeinStructure.Guts.StateMap.isPrimed`: it is primed.
* `SkeinStructure.Guts.StateMap.isUpperNodes`: the nodes of the upper ball.
-/

noncomputable section

open Equiv Equiv.Perm Canon Canon.UnorientedDiagram
open SkeinStructure.StateSurface (acrossBand facesBand_acrossBand acrossBand_acrossBand
  circleAt_acrossBand faceNext_eq)

namespace SkeinStructure.Guts.StateMap

variable (D : Canon.UnorientedDiagram)

/-- An edge of a white face: a slot that faces its band. -/
abbrev Slot : Type := {x : Fin D.numCrossings × Fin 4 // D.FacesBand x}

/-- The slot facing the same band from its other end. -/
def overBand : Perm (Slot D) :=
  Function.Involutive.toPerm (fun x => ⟨acrossBand x.1, facesBand_acrossBand x.2⟩)
    fun x => Subtype.ext (acrossBand_acrossBand x.1)

/-- The next slot on the same side of a circle. -/
def nextOnSide : Perm (Slot D) :=
  LinkDiagram.firstReturnPerm D.nextSlot D.FacesBand

/-- The walk round the white faces, with the band of each edge at its end. -/
def faceWalk : Perm (Slot D) :=
  (nextOnSide D)⁻¹ * overBand D

/-- The slot at the other end of the band. -/
def across : Perm (Slot D) :=
  overBand D

/-- The circle of a slot. -/
def lo (x : Slot D) : Sym2 D.Side :=
  D.circleAt x.1

/-- The walk round the faces of the code. -/
def facePerm : Perm (Fin D.numCrossings × Fin 4) :=
  D.edge.trans (Equiv.prodCongr (Equiv.refl _) (Equiv.subRight 1))

/-- The opposite side of the same circle. -/
def otherSide : D.Side → D.Side :=
  Quotient.map D.edge fun _ _ h => Quotient.exact (side_edge_congr (Quotient.sound h))

/-- The circle of a side. -/
def circleOf (s : D.Side) : Sym2 D.Side :=
  s(s, otherSide D s)

/-- A choice of one of the two sides of each circle. -/
def sideBit (s : D.Side) : Bool :=
  decide (Finite.equivFin _ s < Finite.equivFin _ (otherSide D s))

/-- The node of the corner of a slot: its face and its side. -/
def node (x : Slot D) : Quotient (SameCycle.setoid (facePerm D)) × D.Side :=
  (Quotient.mk _ x.1, D.side x.1)

/-- The node at the far side of the circle at the other end of the band of a slot. -/
def parent (x : Slot D) : Quotient (SameCycle.setoid (facePerm D)) × D.Side :=
  (Quotient.mk _ (D.arcPartner true x.1), D.side (D.arcPartner true x.1))

variable {D}

/-- A band passed twice is passed back. -/
theorem overBand_mul_self : overBand D * overBand D = 1 :=
  Equiv.ext fun x => Subtype.ext (acrossBand_acrossBand x.1)

/-- The gap is an involution. -/
theorem across_across (x : Slot D) : across D (across D x) = x := by
  rw [← mul_apply, across, overBand_mul_self, one_apply]

/-- The rotation at the vertices follows the sides backwards. -/
theorem faceWalk_mul_across : faceWalk D * across D = (nextOnSide D)⁻¹ := by
  rw [faceWalk, across, mul_assoc, overBand_mul_self, mul_one]

/-- The next slot on a side is the first one met along it. -/
theorem nextOnSide_spec (x : Slot D) :
    ∃ k, (nextOnSide D x).1 = (⇑D.nextSlot)^[k + 1] x.1 ∧
      ∀ j < k, ¬D.FacesBand ((⇑D.nextSlot)^[j + 1] x.1) :=
  ⟨_, rfl, (LinkDiagram.returnTime_spec D.nextSlot D.FacesBand x.2).2⟩

/-- The next slot on a side is on that side. -/
theorem side_nextOnSide (x : Slot D) : D.side (nextOnSide D x).1 = D.side x.1 :=
  LinkDiagram.apply_firstReturn D.nextSlot D.FacesBand D.side side_nextSlot x

/-- The next edge of the face is on the side reached over the band. -/
theorem side_faceWalk (x : Slot D) : D.side (faceWalk D x).1 = D.side (acrossBand x.1) := by
  have h := side_nextOnSide (faceWalk D x)
  rw [faceWalk, mul_apply, ← mul_apply (nextOnSide D), mul_inv_cancel, one_apply] at h
  exact h.symm

/-- The slots of one side make one cycle. -/
theorem sameCycle_nextOnSide_iff (x y : Slot D) :
    (nextOnSide D).SameCycle x y ↔ D.side x.1 = D.side y.1 := by
  rw [side_eq_iff]
  refine CombinatorialMapB.sameCycle_iff_of_firstReturn _ _ _ Subtype.val_injective
    (fun z => ?_) x y
  obtain ⟨k, hk, hk'⟩ := nextOnSide_spec z
  exact ⟨k, hk, fun m hm h => hk' m hm (by obtain ⟨w, hw⟩ := h; exact hw ▸ w.2)⟩

/-- A step of the face walk passes to the other circle at the band. -/
theorem lo_faceWalk (x : Slot D) : lo D (faceWalk D x) = lo D (across D x) :=
  circleAt_eq_of_side_eq (side_faceWalk x)

/-- The two ends of a band are on different circles in an adequate code. -/
theorem lo_faceWalk_ne (hA : D.IsAAdequate) (x : Slot D) : lo D (faceWalk D x) ≠ lo D x := by
  show D.circleAt (faceWalk D x).1 ≠ D.circleAt x.1
  rw [circleAt_eq_of_side_eq (side_faceWalk x), circleAt_acrossBand]
  exact hA.circleAt_ne _

/-- After the gap the face walk comes back to the circle. -/
theorem lo_faceWalk_across (x : Slot D) : lo D (faceWalk D (across D x)) = lo D x := by
  rw [lo_faceWalk, across_across]

/-- Away from the bands the face runs along the circle, and both reach a band at once. -/
theorem facesBand_facePerm (x : Fin D.numCrossings × Fin 4) :
    (D.FacesBand (facePerm D x) ↔ D.FacesBand (D.nextSlot x)) ∧
      (¬D.FacesBand (D.nextSlot x) → facePerm D x = D.nextSlot x) ∧
      (D.FacesBand (D.nextSlot x) → facePerm D x = acrossBand (D.nextSlot x)) := by
  rw [show facePerm D x = SkeinStructure.StateSurface.faceNext x from rfl, faceNext_eq]
  by_cases h : D.FacesBand (D.nextSlot x)
  · rw [if_pos h]
    exact ⟨iff_of_true (facesBand_acrossBand h) h, fun h' => absurd h h', fun _ => rfl⟩
  · rw [if_neg h]
    exact ⟨Iff.rfl, fun _ => rfl, fun h' => absurd h' h⟩

/-- The walk round the white faces comes from the first slot facing a band along the face. -/
theorem faceWalk_inv_spec (z : Slot D) :
    ∃ k, ((faceWalk D)⁻¹ z).1 = (⇑(facePerm D))^[k + 1] z.1 ∧
      ∀ m < k, ¬D.FacesBand ((⇑(facePerm D))^[m + 1] z.1) := by
  have hinv : (faceWalk D)⁻¹ = overBand D * nextOnSide D := by
    rw [faceWalk, mul_inv_rev, inv_inv, inv_eq_of_mul_eq_one_left (overBand_mul_self (D := D))]
  obtain ⟨k, hk, hk'⟩ := nextOnSide_spec z
  have hwalk : ∀ j ≤ k, (⇑(facePerm D))^[j] z.1 = (⇑D.nextSlot)^[j] z.1 := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih (by omega), Function.iterate_succ_apply']
      refine (facesBand_facePerm _).2.1 ?_
      rw [← Function.iterate_succ_apply' (f := D.nextSlot)]
      exact hk' j (by omega)
  refine ⟨k, ?_, fun m hm h => hk' m hm (hwalk (m + 1) (by omega) ▸ h)⟩
  rw [hinv, Function.iterate_succ_apply', hwalk k le_rfl, (facesBand_facePerm _).2.2]
  · show acrossBand (nextOnSide D z).1 = _
    rw [hk, Function.iterate_succ_apply']
  · rw [← Function.iterate_succ_apply' (f := D.nextSlot), ← hk]
    exact (nextOnSide D z).2

/-- The white faces are the faces of the code, seen at the slots. -/
theorem sameCycle_faceWalk_iff (x y : Slot D) :
    (faceWalk D).SameCycle x y ↔ (facePerm D).SameCycle x.1 y.1 := by
  rw [← sameCycle_inv]
  refine CombinatorialMapB.sameCycle_iff_of_firstReturn _ _ _ Subtype.val_injective
    (fun z => ?_) x y
  obtain ⟨k, hk, hk'⟩ := faceWalk_inv_spec z
  exact ⟨k, hk, fun m hm h => hk' m hm (by obtain ⟨w, hw⟩ := h; exact hw ▸ w.2)⟩

/-- The other side of the other side is the side. -/
theorem otherSide_otherSide (s : D.Side) : otherSide D (otherSide D s) = s := by
  induction s using Quotient.inductionOn with
  | _ x => exact congrArg (Quotient.mk _) (D.edge_edge x)

/-- The two sides of a circle differ. -/
theorem otherSide_ne (s : D.Side) : otherSide D s ≠ s := by
  induction s using Quotient.inductionOn with
  | _ x => exact side_edge_ne x

/-- The chosen side is one of the two. -/
theorem sideBit_otherSide (s : D.Side) : sideBit D (otherSide D s) = !sideBit D s := by
  have hne : Finite.equivFin _ (otherSide D s) ≠ Finite.equivFin _ s :=
    (Finite.equivFin _).injective.ne (otherSide_ne s)
  rw [sideBit, sideBit, otherSide_otherSide, ← decide_not, decide_eq_decide]
  exact ⟨fun h => h.not_gt, fun h => lt_of_le_of_ne (not_lt.1 h) hne⟩

/-- There are two sides to each circle. -/
theorem card_side : Nat.card D.Side = 2 * Nat.card (Quotient (Setoid.ker (lo D))) := by
  have hrange : Set.range (lo D) = Set.range (circleOf D) := by
    refine subset_antisymm (Set.range_subset_iff.2 fun x => ⟨D.side x.1, rfl⟩)
      (Set.range_subset_iff.2 fun s => ?_)
    induction s using Quotient.inductionOn with
    | _ x =>
      by_cases hx : D.FacesBand x
      · exact ⟨⟨x, hx⟩, rfl⟩
      · exact ⟨⟨_, (facesBand_arcPartner x).2 hx⟩, circleAt_arcPartner x⟩
  rw [Nat.card_congr (Setoid.quotientKerEquivRange (lo D)), hrange]
  have h : Nat.card D.Side = Nat.card (↥(Set.range (circleOf D)) × Bool) := by
    refine Nat.card_congr (Equiv.ofBijective
      (fun s => (⟨circleOf D s, s, rfl⟩, sideBit D s)) ⟨fun s t h => ?_, ?_⟩)
    · simp only [Prod.ext_iff, Subtype.ext_iff, circleOf, Sym2.eq_iff] at h
      rcases h.1 with ⟨e, -⟩ | ⟨e, -⟩
      · exact e
      · have h2 := h.2
        rw [e, sideBit_otherSide] at h2
        exact absurd h2 (Bool.not_ne_self _)
    · rintro ⟨⟨_, s, rfl⟩, b⟩
      by_cases hb : sideBit D s = b
      · exact ⟨s, by simp [hb]⟩
      · refine ⟨otherSide D s, Prod.ext (Subtype.ext ?_) ?_⟩
        · simp only [circleOf, otherSide_otherSide]
          exact Sym2.eq_swap
        · simp only [sideBit_otherSide]
          cases b <;> simp_all
  rw [h, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm]

/-- Two slots face each band. -/
theorem card_slot : Nat.card (Slot D) = 2 * D.numCrossings := by
  let f : Fin D.numCrossings × Bool → Slot D := fun p =>
    ⟨(p.1, if p.2 then 1 else 3), by cases p.2 <;> simp [FacesBand]⟩
  have hf : f.Bijective := by
    refine ⟨fun p q h => ?_, fun ⟨⟨c, s⟩, hs⟩ => ?_⟩
    · obtain ⟨c, b⟩ := p
      obtain ⟨c', b'⟩ := q
      cases b <;> cases b' <;> simp [f] at h ⊢ <;> exact h
    · obtain rfl | rfl : s = 1 ∨ s = 3 := hs
      exacts [⟨(c, true), rfl⟩, ⟨(c, false), rfl⟩]
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_prod, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_bool, mul_comm]

/-- A slot and the one over its band make one crossing. -/
theorem eq_or_eq_overBand {x y : Slot D} (h : x.1.1 = y.1.1) : y = x ∨ y = overBand D x := by
  obtain ⟨⟨c, s⟩, hs⟩ := x
  obtain ⟨⟨c', t⟩, ht⟩ := y
  obtain rfl : c = c' := h
  obtain rfl | rfl : s = 1 ∨ s = 3 := hs <;> obtain rfl | rfl : t = 1 ∨ t = 3 := ht <;>
    simp [overBand, acrossBand, arcPartner_false_apply, arcPartner_true_apply]

/-- Each band is one gap. -/
theorem card_cycles_across :
    Nat.card (Quotient (SameCycle.setoid (across D))) = D.numCrossings := by
  have hle : SameCycle.setoid (across D) ≤ Setoid.ker fun x : Slot D => x.1.1 := by
    refine sameCycle_setoid_le_of_step _ _ fun x => ?_
    show x.1.1 = (across D x).1.1
    simp [across, overBand, acrossBand, arcPartner_fst]
  rw [Nat.card_eq_of_bijective (Quotient.lift (fun x : Slot D => x.1.1) fun _ _ h => hle h)
    ⟨?_, fun c => ⟨Quotient.mk _ ⟨(c, 1), Or.inl rfl⟩, rfl⟩⟩,
    Nat.card_eq_fintype_card, Fintype.card_fin]
  intro q q'
  induction q using Quotient.inductionOn with
  | _ x =>
    induction q' using Quotient.inductionOn with
    | _ y =>
      intro h
      rcases eq_or_eq_overBand (x := x) (y := y) h with e | e
      · rw [e]
      · rw [e, ← across]
        exact Quotient.sound (sameCycle_apply_right.2 SameCycle.rfl)

/-- The faces of the code are the cycles of its face walk. -/
theorem card_cycles_facePerm :
    Nat.card (Quotient (SameCycle.setoid (facePerm D))) = D.numFaces := by
  let T : Perm (Fin D.numCrossings × Fin 4) := (D.edge * facePerm D * D.edge⁻¹)⁻¹
  have hT : ∀ x, T x = D.turn (D.edge x) := fun x => by
    rw [Perm.inv_eq_iff_eq, mul_apply, mul_apply, Perm.eq_inv_iff_eq.2 (D.edge_edge _)]
    simp [facePerm, UnorientedDiagram.turn]
  rw [numFaces, numClassesUnder_eq_card_quotient
    (fun a b h => T.injective ((hT a).trans (h.trans (hT b).symm))) Function.injective_id]
  refine Nat.card_congr (Quotient.congr D.edge fun a b => ?_)
  have hiff : (facePerm D).SameCycle a b ↔ T.SameCycle (D.edge a) (D.edge b) := by
    rw [sameCycle_inv, sameCycle_conj, Perm.coe_inv, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply]
  refine hiff.trans ⟨fun h => ?_, fun h => ?_⟩
  · refine SameCycle.rel_of_forall_rel_apply (Relation.EqvGen.is_equivalence _) (fun z => ?_) h
    exact .rel _ _ (Or.inl (hT z).symm)
  · suffices key : ∀ u v, Relation.EqvGen (fun x y => D.turn (D.edge x) = y ∨ id x = y) u v →
        T.SameCycle u v from key _ _ h
    intro u v huv
    induction huv with
    | rel u v h =>
      rcases h with rfl | rfl
      · exact ⟨1, by rw [zpow_one, hT]⟩
      · exact SameCycle.rfl
    | refl u => exact SameCycle.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ i₁ i₂ => exact i₁.trans i₂

/-- Circles and pieces join no more than the code does. -/
theorem card_ker_lo_sup_le :
    Nat.card (Quotient (Setoid.ker (lo D) ⊔ pieces (faceWalk D) (across D))) ≤
      numClassesUnder D.edge D.turn := by
  have hover : ∀ y, (Setoid.ker (lo D) ⊔ pieces (faceWalk D) (across D)) y (overBand D y) := by
    intro y
    refine (le_sup_right : pieces (faceWalk D) (across D) ≤ _) ?_
    exact (le_sup_right : SameCycle.setoid (across D) ≤ pieces (faceWalk D) (across D))
      (sameCycle_apply_right.2 SameCycle.rfl)
  let rep : Fin D.numCrossings × Fin 4 → Slot D := fun x =>
    ⟨(x.1, ![1, 1, 3, 3] x.2), by obtain ⟨c, s⟩ := x; fin_cases s <;> simp [FacesBand]⟩
  have hrep : ∀ x, D.circleAt (rep x).1 = D.circleAt x := by
    rintro ⟨c, s⟩
    fin_cases s
    · exact circleAt_arcPartner (c, 0)
    · rfl
    · exact circleAt_arcPartner (c, 2)
    · rfl
  have hturn : D.turn.Injective := fun a b h => by
    simpa [UnorientedDiagram.turn, Prod.ext_iff] using h
  rw [numClassesUnder_eq_card_quotient D.edge.injective hturn]
  refine Nat.card_le_card_of_surjective
    (Quotient.lift (fun x => Quotient.mk _ (rep x)) fun x y h => ?_) fun q => ?_
  · induction h with
    | rel u v h =>
      rcases h with rfl | rfl
      · refine Quotient.sound ((le_sup_left : Setoid.ker (lo D) ≤ _) ?_)
        exact (hrep u).trans ((circleAt_edge u).symm.trans (hrep _).symm)
      · obtain ⟨c, s⟩ := u
        have h13 : overBand D ⟨(c, 1), Or.inl rfl⟩ = ⟨(c, 3), Or.inr rfl⟩ := by
          simp [overBand, acrossBand, arcPartner_false_apply, arcPartner_true_apply]
        have h := Quotient.sound (s := Setoid.ker (lo D) ⊔ pieces (faceWalk D) (across D))
          (hover ⟨(c, 1), Or.inl rfl⟩)
        rw [h13] at h
        fin_cases s
        exacts [rfl, h, rfl, h.symm]
    | refl u => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ i₁ i₂ => exact i₁.trans i₂
  · induction q using Quotient.inductionOn with
    | _ y =>
      refine ⟨Quotient.mk _ y.1, congrArg (Quotient.mk _) (Subtype.ext ?_)⟩
      obtain ⟨⟨c, s⟩, hs⟩ := y
      obtain rfl | rfl : s = 1 ∨ s = 3 := hs <;> rfl

/-- **The state graph of a planar code is a primed system.** -/
theorem isPrimed (hD : D.IsPlanar) : IsPrimed (faceWalk D) (faceWalk D) (across D) (lo D) := by
  refine IsPrimed.base_of_euler (fun x => ?_) ?_
  · rw [← mul_apply, faceWalk_mul_across]
    have h := side_nextOnSide ((nextOnSide D)⁻¹ x)
    rw [← mul_apply, mul_inv_cancel, one_apply] at h
    exact circleAt_eq_of_side_eq h.symm
  · rw [faceWalk_mul_across, card_slot, card_cycles_across]
    have hinv : SameCycle.setoid (nextOnSide D)⁻¹ = SameCycle.setoid (nextOnSide D) :=
      Setoid.ext fun _ _ => sameCycle_inv
    rw [hinv]
    have h₁ := Setoid.card_quotient_eq_add_card_not_range (SameCycle.setoid D.nextSlot)
      (SameCycle.setoid (nextOnSide D)) Subtype.val fun a b =>
        (sameCycle_nextOnSide_iff a b).trans side_eq_iff
    have h₂ := Setoid.card_quotient_eq_add_card_not_range (SameCycle.setoid (facePerm D))
      (SameCycle.setoid (faceWalk D)) Subtype.val sameCycle_faceWalk_iff
    have h₃ := card_cycles_avoiding_eq (f := D.nextSlot) (g := facePerm D) (p := D.FacesBand)
      (fun x => (facesBand_facePerm x).2.1) fun x => (facesBand_facePerm x).1
    simp only [Slot] at h₁ h₂ h₃ ⊢
    have h₄ := card_cycles_facePerm (D := D)
    have h₅ : Nat.card (Quotient (SameCycle.setoid D.nextSlot)) =
        2 * Nat.card (Quotient (Setoid.ker (lo D))) := card_side
    have h₆ := card_ker_lo_sup_le (D := D)
    have h₇ : D.numFaces = D.numCrossings + 2 * numClassesUnder D.edge D.turn := hD
    omega

/-- **The nodes of the upper ball** of a planar adequate code. -/
theorem isUpperNodes (hD : D.IsPlanar) (hA : D.IsAAdequate) :
    IsUpperNodes (faceWalk D) (across D) (lo D) (node D) (parent D)
      (fun x => circleOf D x.2) fun x => sideBit D x.2 := by
  have hside : ∀ a b, lo D a = lo D b → pieces (faceWalk D) (across D) a b →
      D.side a.1 = D.side b.1 := fun a b hl hb => by
    have := (isPrimed hD).vertices.ge ⟨hl, hb⟩
    rw [faceWalk_mul_across] at this
    exact (sameCycle_nextOnSide_iff a b).1 (sameCycle_inv.1 this)
  refine ⟨fun a b => ?_, fun a => rfl, fun a => ?_,
    fun a b hl hb => congrArg (sideBit D) (hside a b hl hb), fun a => ?_, fun a => ?_⟩
  · refine ⟨fun h => ?_, fun ⟨h, hl⟩ => Prod.ext (Quotient.sound ((sameCycle_faceWalk_iff a b).1 h))
      (hside a b hl ((le_sup_left : _ ≤ pieces _ _) h))⟩
    exact ⟨(sameCycle_faceWalk_iff a b).2 (Quotient.exact (congrArg Prod.fst h)),
      circleAt_eq_of_side_eq (congrArg Prod.snd h)⟩
  · show D.circleAt (D.arcPartner true a.1) = D.circleAt (faceWalk D a).1
    rw [← circleAt_acrossBand, circleAt_eq_of_side_eq (side_faceWalk a)]
  · show sideBit D (D.side (D.arcPartner true a.1)) = !sideBit D (D.side (faceWalk D a).1)
    rw [SkeinStructure.StateSurface.side_bandPartner_eq, side_faceWalk]
    exact sideBit_otherSide (D := D) (D.side (acrossBand a.1))
  · exact lo_faceWalk_ne hA a

end SkeinStructure.Guts.StateMap

end
