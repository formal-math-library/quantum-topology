/-
Elementary string interactions in a small disk are determined by the curves they keep.
-/
import Canon.Lemmas.BarNatan.Assembly.Unique.Compare
import Canon.Lemmas.BarNatan.Assembly.Unique.RigidMoves

/-!
# String interactions that keep the same curves

An elementary string interaction may take place in several small disks inside a record.  If it keeps
the same curves in both places, the two places give the same entries.

## Main results

* `BarNatan.LocalStep.entries_eq`: string interactions that keep the same curves.
-/

open CategoryTheory

namespace BarNatan

open OrientedTangleDiagram

variable {s₀ s : List Bool} {L L' : OrientedTangleDiagram s₀} {X Y : OrientedTangleDiagram s}
  {E F : Exchange L L' X Y}

namespace Exchange

/-- Exchanges that agree on the crossings backwards agree on them. -/
theorem SameCrossings.of_symm (h : E.symm.SameCrossings F.symm) : E.SameCrossings F :=
  ⟨h.after, h.before, fun w => (h.rest w).imp fun _ h => ⟨h.2, h.1⟩⟩

theorem SameCurves.of_symm (h : E.symm.SameCurves F.symm) : E.SameCurves F := ⟨h.after, h.before⟩

/-- Exchanges at the same crossings and curves have the same entries. -/
theorem SameCrossings.entries_eq_of_sameCurves (h : E.SameCrossings F) (h' : E.SameCurves F)
    (hk : ∀ u v, E.Keeps u v ↔ F.Keeps u v) (f : L.Entries L') : E.entries f = F.entries f :=
  h.entries_eq fun h₁ h₂ k₁ k₂ => hom_eq_hom h₁ h₂ (fun C => h'.surface_eq h₁ h₂ k₁ k₂ C hk) _

/-- Exchanges of a rigid tangle diagram that keep the same curves have the same entries. -/
theorem entries_eq_of_isRigid (hL : L.IsRigid) (hL' : L'.IsRigid ∨ L'.IsPlain)
    (hk : ∀ u v, E.Keeps u v ↔ F.Keeps u v) (f : L.Entries L') : E.entries f = F.entries f := by
  obtain ⟨h, h'⟩ := sameCrossings_and_sameCurves hk hL hL'
  exact h.entries_eq_of_sameCurves h' hk f

/-- Exchanges for a rigid tangle diagram that keep the same curves have the same entries. -/
theorem entries_eq_of_isRigid' (hL : L.IsPlain) (hL' : L'.IsRigid)
    (hk : ∀ u v, E.Keeps u v ↔ F.Keeps u v) (f : L.Entries L') : E.entries f = F.entries f := by
  obtain ⟨h, h'⟩ := sameCrossings_and_sameCurves (keeps_symm_iff hk) hL' (Or.inr hL)
  exact h.of_symm.entries_eq_of_sameCurves h'.of_symm hk f

end Exchange

/-- A saddle is a connected surface with an odd Euler characteristic. -/
theorem weightIn_saddle (a : Bool) (β : (flat a).State) (β' : (turnback a).State) :
    (Cobordism.ofLabel (O := (flat a).smoothing β) (O' := (turnback a).smoothing β')
      (fun _ => ()) (fun _ => rfl) fun _ => rfl).weightIn Finset.univ = -1 := by
  have h : (Cobordism.ofLabel (O := (flat a).smoothing β) (O' := (turnback a).smoothing β')
      (fun _ => ()) (fun _ => rfl) fun _ => rfl).degreeNum = -1 := by
    revert β β'
    revert a
    decide
  rw [Cobordism.degreeNum_eq] at h
  exact (add_zero _).symm.trans h

/-- **Elementary string interactions that keep the same curves** have the same entries. -/
theorem LocalStep.entries_eq (σ : LocalStep L L') (hk : ∀ u v, E.Keeps u v ↔ F.Keeps u v) :
    E.entries σ.entry = F.entries σ.entry := by
  cases σ with
  | r1 b a =>
    exact Exchange.entries_eq_of_isRigid (isRigid_kink b a) (Or.inr ⟨rfl, Nat.zero_le _⟩) hk _
  | r1Inv b a =>
    exact Exchange.entries_eq_of_isRigid' ⟨rfl, Nat.zero_le _⟩ (isRigid_kink b a) hk _
  | r2 a c =>
    exact Exchange.entries_eq_of_isRigid (isRigid_bigon a c) (Or.inr ⟨rfl, Nat.zero_le _⟩) hk _
  | r2Inv a c =>
    exact Exchange.entries_eq_of_isRigid' ⟨rfl, Nat.zero_le _⟩ (isRigid_bigon a c) hk _
  | r3 h a b c =>
    exact Exchange.entries_eq_of_isRigid (isRigid_triangle h a b c)
      (Or.inl (isRigid_triangle' h a b c)) hk _
  | r3Inv h a b c =>
    exact Exchange.entries_eq_of_isRigid (isRigid_triangle' h a b c)
      (Or.inl (isRigid_triangle h a b c)) hk _
  | birth b => exact Exchange.entries_eq_of_isRigid isRigid_circles (Or.inr ⟨rfl, le_rfl⟩) hk _
  | death b => exact Exchange.entries_eq_of_isRigid' ⟨rfl, le_rfl⟩ isRigid_circles hk _
  | saddle a =>
    refine (Exchange.sameCrossings_of_two rfl rfl (OrientedTangleDiagram.eq_or_eq_turnback a)
      hk).entries_eq fun h h' k k' => ?_
    refine (E.hom_homMk h h' _).trans (Eq.trans (congrArg Cob3l.homMk ?_) (F.hom_homMk k k' _).symm)
    refine Exchange.surface_eq_of_isJoined h h' k k' _ (isJoined_saddle a) hk
      (fun y y' => Quotient.inductionOn₂ y y' fun _ _ => Quotient.sound rfl) (weightIn_saddle a _ _)

end BarNatan
