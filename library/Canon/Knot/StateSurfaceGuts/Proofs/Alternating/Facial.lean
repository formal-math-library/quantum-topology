/-
Chords with a facial partner and a partner on the other side are facial.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.StepOne.Prism

/-!
# Facial partners

A chord with a partner between neighbouring edges on one side and any partner on the other side
lies between neighbouring edges itself.  Below the plane the band at the facial partner gives a
second partner, so a chord that is not facial would make the white face of its partners a bigon,
which has no room for a partner above.  Above the plane the facial partner is a band that joins
the far circles of the chord.

Route: Futer–Kalfagianni–Purcell, Proposition 4.13 and Step 1 of the proof of Proposition 4.18.
Departure: only one partner is asked for on either side, as one of the two is facial.

## Main results

* `SkeinStructure.Guts.DiscSystem.IsLabelled.isFacial_of_facial_partner`
-/

noncomputable section

namespace SkeinStructure.Guts

namespace Clusters

variable {α φ β γ N : Type*} {C : Clusters α φ β γ N}

/-- Partners above may be turned over. -/
theorem UpPartner.swap {a b a' b' : α} (h : C.UpPartner a b a' b') (hd : C.disc a = C.disc b) :
    C.UpPartner b a b' a' :=
  ⟨h.disc_eq.symm, by rw [← h.disc_eq, ← hd]; exact h.disc_ne, h.upRel_snd, h.upRel_fst⟩

namespace IsBanded

variable {across : α → α}

/-- A chord with a facial partner below and a partner above is facial. -/
theorem facial_of_facial_lowPartner (hC : C.IsBanded across) {a b g a' b' : α}
    (hd : C.disc a = C.disc b) (hne : a ≠ b) (hl : C.LowPartner a b g (C.succ g))
    (hu : C.UpPartner a b a' b') : C.IsFacialPair a b := by
  by_contra hf
  have hga : C.disc g = C.disc a' := hC.disc_lowPartner_eq_disc_upPartner hd hne hf hl hu
  have hta : C.disc (across g) ≠ C.disc a := fun e => by
    obtain rfl : across g = b :=
      C.lo_inj (e.trans hd) ((hC.lo_across g).trans hl.lo_snd)
    exact hf (Or.inr (C.lo_inj ((C.disc_succ _).trans hd.symm)
      ((hC.next_across g).trans hl.lo_fst)).symm)
  have hl' : C.LowPartner a b (C.succ (across g)) (across g) :=
    ⟨C.disc_succ _, by rwa [C.disc_succ],
      by rw [C.block_succ, hC.block_across]; exact hl.block_eq,
      (hC.next_across g).trans hl.lo_fst, (hC.lo_across g).trans hl.lo_snd⟩
  have htg : C.disc (across g) = C.disc g := by
    rw [← C.disc_succ (across g), hga]
    exact hC.disc_lowPartner_eq_disc_upPartner hd hne hf hl' hu
  have ht : across g = C.succ g :=
    C.lo_inj (htg.trans (C.disc_succ g).symm) (hC.lo_across g)
  have hss : C.succ (C.succ g) = g :=
    C.lo_inj (by rw [C.disc_succ, C.disc_succ]) (by have := hC.next_across g; rwa [ht] at this)
  have hnext : C.next a = C.next a' :=
    next_eq_of_upRel (hC.block_upPartner_eq hd hne hf hl hu).symm hu.upRel_fst
  rcases eq_or_eq_succ hss hga with e | e <;> subst e
  · exact hf (Or.inl (C.lo_inj ((C.disc_succ a).trans hd)
      (hnext.trans hl.lo_snd)).symm)
  · refine C.next_ne_lo a (hnext.trans ?_)
    rw [next, hss]
    exact hl.lo_fst

/-- A chord with a facial partner above and a partner below is facial. -/
theorem facial_of_facial_upPartner (hC : C.IsBanded across) {a b g a₁ b₁ : α}
    (hd : C.disc a = C.disc b) (hne : a ≠ b) (hl : C.LowPartner a b a₁ b₁)
    (hu : C.UpPartner a b g (C.succ g)) : C.IsFacialPair a b := by
  by_contra hf
  have hK := hC.block_upPartner_eq hd hne hf hl hu
  have hKb : C.block b = C.block (C.succ g) := by
    rw [C.block_succ, hK]
    exact congrArg C.ball hd.symm
  exact hC.false_of_band hd hne hf hl ((C.block_succ g).trans hK)
    (next_eq_of_upRel hK.symm hu.upRel_fst).symm (next_eq_of_upRel hKb hu.upRel_snd).symm

end IsBanded

end Clusters

namespace DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}
  {S α φ β V N : Type*} {slot : (Σ i, Fin (D.sides i)) ≃ S} {down : Fin m → Bool}
  {C : Clusters α φ β V N} {e : S → α} {next : Equiv.Perm S} {across : S → S}
  {up : S → S → Prop}

namespace IsLabelled

/-- The slots at the ends of a facial chord are neighbours. -/
theorem isFacialPair_of_isFacial
    (h : IsLabelled D slot down (fun x => C.lo (e x)) next across up)
    (hnext : ∀ x, e (next x) = C.succ (e x)) {c : D.Chord} (hc : IsFacial c) :
    C.IsFacialPair (e (slot ⟨c.disc, c.fst⟩)) (e (slot ⟨c.disc, c.snd⟩)) := by
  have hrot : ∀ j k : Fin (D.sides c.disc), (k : ℕ) = ((j : ℕ) + 1) % D.sides c.disc →
      k = finRotate _ j := fun j k hjk => by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero j.pos.ne'
    revert j k
    rw [hn]
    intro j k hjk
    ext
    rw [hjk, finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  have hstep : ∀ j k : Fin (D.sides c.disc), k = finRotate _ j →
      C.IsFacialPair (e (slot ⟨c.disc, j⟩)) (e (slot ⟨c.disc, k⟩)) := by
    rintro j _ rfl
    rcases h.next_slot c.disc with hn | hn
    · exact Or.inl (by rw [← hn j, hnext])
    · exact Or.inr (by rw [← hnext, hn j])
  rcases hc with hc | hc
  · exact hstep _ _ (hrot _ _ hc)
  · exact Clusters.isFacialPair_comm.1 (hstep _ _ (hrot _ _ hc))

/-- **A chord with a facial partner on one side and a partner on the other is facial.** -/
theorem isFacial_of_facial_partner
    (h : IsLabelled D slot down (fun x => C.lo (e x)) next across up)
    {τ : α → α} (hC : C.IsBanded τ) (he : Function.Injective e)
    (hnext : ∀ x, e (next x) = C.succ (e x))
    (hdisc : ∀ x y, C.disc (e x) = C.disc (e y) ↔ (slot.symm x).1 = (slot.symm y).1)
    (hblock : ∀ x y, SameBlock next across x y → C.block (e x) = C.block (e y))
    (hup : ∀ x y, Relation.EqvGen up x y → C.UpRel (e x) (e y)) {c d d₀ : D.Chord}
    {b b₁ b₀ : Bool} (hdf : IsFacial d) (hp : Partner c b d b₁) (hp₀ : Partner c (!b) d₀ b₀) :
    IsFacial c := by
  refine h.isFacial_of_isFacialPair he hnext ?_
  have hd : C.disc (e (slot ⟨c.disc, c.fst⟩)) = C.disc (e (slot ⟨c.disc, c.snd⟩)) :=
    (hdisc _ _).2 (by simp)
  have hs : e (slot ⟨c.disc, c.fst⟩) ≠ e (slot ⟨c.disc, c.snd⟩) := fun eq =>
    c.ne (eq_of_heq (Sigma.mk.inj (slot.injective (he eq))).2)
  by_cases hb : b = down c.disc
  · subst hb
    obtain ⟨hl, -⟩ := h.lowPartner hdisc hblock hp
    obtain ⟨hu, -⟩ := h.upPartner hdisc hup hp₀
    rcases h.isFacialPair_of_isFacial hnext hdf with q | q <;> rw [q] at hl
    · exact hC.facial_of_facial_lowPartner hd hs hl hu
    · exact Clusters.isFacialPair_comm.1
        (hC.facial_of_facial_lowPartner hd.symm hs.symm (hl.swap hd) (hu.swap hd))
  · obtain rfl := Bool.eq_not_iff.2 hb
    rw [Bool.not_not] at hp₀
    obtain ⟨hu, -⟩ := h.upPartner hdisc hup hp
    obtain ⟨hl, -⟩ := h.lowPartner hdisc hblock hp₀
    rcases h.isFacialPair_of_isFacial hnext hdf with q | q <;> rw [q] at hu
    · exact hC.facial_of_facial_upPartner hd hs hl hu
    · exact Clusters.isFacialPair_comm.1
        (hC.facial_of_facial_upPartner hd.symm hs.symm (hl.swap hd) (hu.swap hd))

end IsLabelled

end DiscSystem

end SkeinStructure.Guts

end
