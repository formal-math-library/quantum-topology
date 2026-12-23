/-
Chords with two partners on one side are facial.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Chords
import Canon.Knot.StateSurfaceGuts.Proofs.StepOne.Facial
import Canon.Knot.StateSurfaceGuts.Proofs.StepOne.PrimedLabels

/-!
# Prisms of a labelled disc system are facial

In a disc system labelled by some of the slots of a primed state system, a chord of the greatest set
closed under partners that has two partners on one side lies between neighbouring edges of its
disc.  Hence a prism over three or more discs, and so every interval bundle of negative Euler
characteristic, reaches across a gap between edges to the parabolic locus.

## Main results

* `SkeinStructure.Guts.DiscSystem.IsLabelled.isFacial_of_partners`
* `SkeinStructure.Guts.DiscSystem.IsLabelled.isFacial_of_two_le_ncard_partners`
-/

open Set

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}
  {S α φ β V N : Type*} {slot : (Σ i, Fin (D.sides i)) ≃ S} {down : Fin m → Bool}

/-- The face of a slot is the face beside its edge. -/
theorem slotFace_apply (b : Fin m → Bool) (i : Fin m) (j : Fin (D.sides i)) :
    D.slotFace slot b (slot ⟨i, j⟩) = D.edgeFace i (b i) j := by
  rw [slotFace, Equiv.symm_apply_apply]

namespace IsLabelled

variable {C : Clusters α φ β V N} {e : S → α} {next : Equiv.Perm S} {across : S → S}
  {up : S → S → Prop}

/-- Partners lie both below the plane or both above it. -/
theorem side_eq_down_iff (h : IsLabelled D slot down (fun x => C.lo (e x)) next across up)
    {c d : D.Chord} {b b' : Bool} (hp : Partner c b d b') : b = down c.disc ↔ b' = down d.disc := by
  have h' := hp.2.1
  constructor <;> rintro rfl <;> by_contra hb <;>
    simp only [← Bool.eq_not_iff] at hb <;> subst hb
  · rw [← slotFace_apply (slot := slot) down, ← slotFace_apply (slot := slot) (fun i => !down i)]
      at h'
    exact h.slotFace_ne _ _ h'
  · rw [← slotFace_apply (slot := slot) down, ← slotFace_apply (slot := slot) (fun i => !down i)]
      at h'
    exact h.slotFace_ne _ _ h'.symm

/-- A partner on the lower side is a partner of the slots below the plane. -/
theorem lowPartner (h : IsLabelled D slot down (fun x => C.lo (e x)) next across up)
    (hdisc : ∀ x y, C.disc (e x) = C.disc (e y) ↔ (slot.symm x).1 = (slot.symm y).1)
    (hblock : ∀ x y, SameBlock next across x y → C.block (e x) = C.block (e y)) {c d : D.Chord}
    {b' : Bool} (hp : Partner c (down c.disc) d b') :
    C.LowPartner (e (slot ⟨c.disc, c.fst⟩)) (e (slot ⟨c.disc, c.snd⟩))
      (e (slot ⟨d.disc, d.fst⟩)) (e (slot ⟨d.disc, d.snd⟩)) ∧ b' = down d.disc := by
  have hb' := (h.side_eq_down_iff hp).1 rfl
  subst hb'
  obtain ⟨hne, h₁, h₂⟩ := hp
  rw [← slotFace_apply (slot := slot) down, ← slotFace_apply (slot := slot) down] at h₁ h₂
  obtain ⟨hl₁, hs₁⟩ := (h.lowerFace_eq_iff _ _).1 h₁.symm
  obtain ⟨hl₂, -⟩ := (h.lowerFace_eq_iff _ _).1 h₂.symm
  refine ⟨⟨(hdisc _ _).2 (by simp), fun eq => hne ?_, hblock _ _ hs₁, hl₁, hl₂⟩, rfl⟩
  rw [hdisc] at eq
  simp only [Equiv.symm_apply_apply] at eq
  rw [eq]

/-- A partner on the upper side is a partner of the slots above the plane. -/
theorem upPartner (h : IsLabelled D slot down (fun x => C.lo (e x)) next across up)
    (hdisc : ∀ x y, C.disc (e x) = C.disc (e y) ↔ (slot.symm x).1 = (slot.symm y).1)
    (hup : ∀ x y, Relation.EqvGen up x y → C.UpRel (e x) (e y)) {c d : D.Chord} {b' : Bool}
    (hp : Partner c (!down c.disc) d b') :
    C.UpPartner (e (slot ⟨c.disc, c.fst⟩)) (e (slot ⟨c.disc, c.snd⟩))
      (e (slot ⟨d.disc, d.fst⟩)) (e (slot ⟨d.disc, d.snd⟩)) ∧ b' = !down d.disc := by
  obtain rfl : b' = !down d.disc :=
    Bool.eq_not_iff.2 fun e => Bool.not_ne_self _ ((h.side_eq_down_iff hp).2 e)
  obtain ⟨hne, h₁, h₂⟩ := hp
  rw [← slotFace_apply (slot := slot) (fun i => !down i),
    ← slotFace_apply (slot := slot) (fun i => !down i)] at h₁ h₂
  refine ⟨⟨(hdisc _ _).2 (by simp), fun eq => hne ?_, hup _ _ (h.upperFace_eq _ _ h₁),
    hup _ _ (h.upperFace_eq _ _ h₂)⟩, rfl⟩
  rw [hdisc] at eq
  simp only [Equiv.symm_apply_apply] at eq
  rw [eq]

/-- A chord between neighbouring slots is facial. -/
theorem isFacial_of_isFacialPair (h : IsLabelled D slot down (fun x => C.lo (e x)) next across up)
    (he : Function.Injective e) (hnext : ∀ x, e (next x) = C.succ (e x)) {c : D.Chord}
    (hc : C.IsFacialPair (e (slot ⟨c.disc, c.fst⟩)) (e (slot ⟨c.disc, c.snd⟩))) :
    IsFacial c := by
  have hv : ∀ {n : ℕ} (j : Fin n), (finRotate n j : ℕ) = ((j : ℕ) + 1) % n := fun {n} j => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero j.pos.ne'
    rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  have hval : ∀ {j k : Fin (D.sides c.disc)}, slot ⟨c.disc, k⟩ = next (slot ⟨c.disc, j⟩) →
      (k : ℕ) = ((j : ℕ) + 1) % D.sides c.disc ∨ (j : ℕ) = ((k : ℕ) + 1) % D.sides c.disc := by
    intro j k eq
    rcases h.next_slot c.disc with hn | hn
    · rw [hn j] at eq
      obtain rfl : k = finRotate _ j := eq_of_heq (Sigma.mk.inj (slot.injective eq)).2
      exact Or.inl (hv j)
    · obtain ⟨l, rfl⟩ := (finRotate (D.sides c.disc)).surjective j
      rw [hn l] at eq
      obtain rfl : k = l := eq_of_heq (Sigma.mk.inj (slot.injective eq)).2
      exact Or.inr (hv k)
  rcases hc with hc | hc
  · exact hval (he (hc.trans (hnext _).symm))
  · exact (hval (he (hc.trans (hnext _).symm))).symm

/-- **A chord with two partners on one side and one on the other is facial.** -/
theorem isFacial_of_partners
    (h : IsLabelled D slot down (fun x => C.lo (e x)) next across up)
    {τ : α → α} (hC : C.IsBanded τ) (he : Function.Injective e)
    (hnext : ∀ x, e (next x) = C.succ (e x))
    (hdisc : ∀ x y, C.disc (e x) = C.disc (e y) ↔ (slot.symm x).1 = (slot.symm y).1)
    (hblock : ∀ x y, SameBlock next across x y → C.block (e x) = C.block (e y))
    (hup : ∀ x y, Relation.EqvGen up x y → C.UpRel (e x) (e y)) {c d₀ d₁ d₂ : D.Chord}
    {b b₀ b₁ b₂ : Bool} (hp₁ : Partner c b d₁ b₁) (hp₂ : Partner c b d₂ b₂)
    (hne : (d₁.disc, b₁) ≠ (d₂.disc, b₂)) (hp₀ : Partner c (!b) d₀ b₀) : IsFacial c := by
  refine h.isFacial_of_isFacialPair he hnext ?_
  have hd : C.disc (e (slot ⟨c.disc, c.fst⟩)) = C.disc (e (slot ⟨c.disc, c.snd⟩)) :=
    (hdisc _ _).2 (by simp)
  have hs : e (slot ⟨c.disc, c.fst⟩) ≠ e (slot ⟨c.disc, c.snd⟩) := fun eq =>
    c.ne (eq_of_heq (Sigma.mk.inj (slot.injective (he eq))).2)
  have hslot : ∀ {d d' : D.Chord},
      C.disc (e (slot ⟨d.disc, d.fst⟩)) = C.disc (e (slot ⟨d'.disc, d'.fst⟩)) →
      d.disc = d'.disc := fun hd' => by simpa using (hdisc _ _).1 hd'
  by_cases hb : b = down c.disc
  · subst hb
    obtain ⟨hl₁, rfl⟩ := h.lowPartner hdisc hblock hp₁
    obtain ⟨hl₂, rfl⟩ := h.lowPartner hdisc hblock hp₂
    exact hC.facial_of_two_lowPartners hd hs hl₁ hl₂ (fun eq => hne (by rw [hslot eq]))
      (h.upPartner hdisc hup hp₀).1
  · obtain rfl := Bool.eq_not_iff.2 hb
    obtain ⟨hu₁, rfl⟩ := h.upPartner hdisc hup hp₁
    obtain ⟨hu₂, rfl⟩ := h.upPartner hdisc hup hp₂
    rw [Bool.not_not] at hp₀
    exact hC.facial_of_two_upPartners hd hs (h.lowPartner hdisc hblock hp₀).1 hu₁ hu₂
      (fun eq => hne (by rw [hslot eq]))

/-- **A chord of the greatest set with two partners on one side is facial.** -/
theorem isFacial_of_two_le_ncard_partners
    (h : IsLabelled D slot down (fun x => C.lo (e x)) next across up)
    {τ : α → α} (hC : C.IsBanded τ) (he : Function.Injective e)
    (hnext : ∀ x, e (next x) = C.succ (e x))
    (hdisc : ∀ x y, C.disc (e x) = C.disc (e y) ↔ (slot.symm x).1 = (slot.symm y).1)
    (hblock : ∀ x y, SameBlock next across x y → C.block (e x) = C.block (e y))
    (hup : ∀ x y, Relation.EqvGen up x y → C.UpRel (e x) (e y)) {c : D.Chord} (hc : c ∈ D.chords)
    {b : Bool} (h2 : 2 ≤ (partners c b).ncard) : IsFacial c := by
  obtain ⟨⟨i₁, b₁⟩, ⟨d₁, -, hp₁, rfl⟩, ⟨i₂, b₂⟩, ⟨d₂, -, hp₂, rfl⟩, hne⟩ :=
    (one_lt_ncard (Set.toFinite _)).1 h2
  obtain ⟨d₀, -, b₀, hp₀⟩ := isPartnerClosed_chords c hc (!b)
  exact h.isFacial_of_partners hC he hnext hdisc hblock hup hp₁ hp₂ hne hp₀

end IsLabelled

end SkeinStructure.Guts.DiscSystem

end
