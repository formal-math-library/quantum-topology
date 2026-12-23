/-
Non-facial chords have one partner disc.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.StepOne.OppositeSides

/-!
# Squares and prisms of a primed state system

A chord of a white face is a pair of its edges.  Below the plane another white face of the block
carries a partner of the chord when it has edges on the same two circles, above the plane when it
has edges on the same two upper faces.  If the polyhedra below the plane are planar, a chord
that is not between neighbouring edges and has partners on both sides has only one partner disc,
the same below and above.  So a prism over three or more white faces holds a chord between
neighbouring edges, across a piece of the parabolic locus.

Route: Futer–Kalfagianni–Purcell, Proposition 4.13 (squares between two regions compress) and the
proof of Proposition 4.18 (Step 1).  Departure: instead of three squares through two white faces,
the chord and its image under the clockwise map are compared directly.

## Main definitions

* `SkeinStructure.Guts.Clusters.LowPartner`, `SkeinStructure.Guts.Clusters.UpPartner`.
* `SkeinStructure.Guts.Clusters.IsBanded`: bands have two sides and the lower polyhedra are
  planar.

## Main results

* `SkeinStructure.Guts.Clusters.IsBanded.disc_lowPartner_eq_disc_upPartner`: a non-facial chord
  has one partner disc.
-/

namespace SkeinStructure.Guts.Clusters

variable {α φ β γ N : Type*} {C : Clusters α φ β γ N}

/-- The chord `(a', b')` is a partner of the chord `(a, b)` below the plane. -/
structure LowPartner (C : Clusters α φ β γ N) (a b a' b' : α) : Prop where
  /-- The partner is on one white face. -/
  disc_eq : C.disc a' = C.disc b'
  /-- The partner is on another white face. -/
  disc_ne : C.disc a' ≠ C.disc a
  /-- The partner is in the same block. -/
  block_eq : C.block a' = C.block a
  /-- The first edges are on one circle. -/
  lo_fst : C.lo a' = C.lo a
  /-- The second edges are on one circle. -/
  lo_snd : C.lo b' = C.lo b

/-- The chord `(a', b')` is a partner of the chord `(a, b)` above the plane. -/
structure UpPartner (C : Clusters α φ β γ N) (a b a' b' : α) : Prop where
  /-- The partner is on one white face. -/
  disc_eq : C.disc a' = C.disc b'
  /-- The partner is on another white face. -/
  disc_ne : C.disc a' ≠ C.disc a
  /-- The first edges are on one upper face. -/
  upRel_fst : C.UpRel a a'
  /-- The second edges are on one upper face. -/
  upRel_snd : C.UpRel b b'

/-- A chord between neighbouring edges. -/
def IsFacialPair (C : Clusters α φ β γ N) (a b : α) : Prop :=
  b = C.succ a ∨ a = C.succ b

/-- The slot `across g` is the other side of the band after `g`, and a chord whose clockwise
image crosses it has the same partner disc as this image. -/
structure IsBanded (C : Clusters α φ β γ N) (across : α → α) : Prop where
  lo_across : ∀ g, C.lo (across g) = C.next g
  next_across : ∀ g, C.next (across g) = C.lo g
  block_across : ∀ g, C.block (across g) = C.block g
  planar : ∀ {a b a₁ b₁ a₂ b₂ : α}, C.disc a = C.disc b → a ≠ b → ¬C.IsFacialPair a b →
    C.LowPartner a b a₁ b₁ → C.LowPartner (C.succ a) (C.succ b) a₂ b₂ → C.disc a₁ = C.disc a₂

/-- A white face with two edges has no other. -/
theorem eq_or_eq_succ {g a : α} (h : C.succ (C.succ g) = g) (ha : C.disc g = C.disc a) :
    a = g ∨ a = C.succ g := by
  obtain ⟨n, rfl⟩ := C.sameCycle_of_disc_eq ha
  clear ha
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply]
    rcases ih with e | e <;> rw [e]
    · exact Or.inr rfl
    · exact Or.inl h
  | pred n ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    rcases ih with e | e <;> rw [e]
    · exact Or.inr (Equiv.Perm.inv_eq_iff_eq.2 h.symm)
    · exact Or.inl (Equiv.Perm.inv_eq_iff_eq.2 rfl)

/-- A chord and the chord with its ends exchanged are facial together. -/
theorem isFacialPair_comm {a b : α} : C.IsFacialPair a b ↔ C.IsFacialPair b a :=
  or_comm

namespace LowPartner

/-- Partners below may be turned over. -/
theorem swap {a b a' b' : α} (h : C.LowPartner a b a' b') (hd : C.disc a = C.disc b) :
    C.LowPartner b a b' a' :=
  ⟨h.disc_eq.symm, by rw [← h.disc_eq, ← hd]; exact h.disc_ne,
    (congrArg C.ball h.disc_eq.symm).trans (h.block_eq.trans (congrArg C.ball hd)),
    h.lo_snd, h.lo_fst⟩

end LowPartner

namespace IsBanded

variable {across : α → α}

/-- No band joins the circles at the far ends of a non-facial chord with a partner below. -/
theorem false_of_band (hC : C.IsBanded across) {a b a₁ b₁ g : α} (hd : C.disc a = C.disc b)
    (hne : a ≠ b) (hf : ¬C.IsFacialPair a b) (hl : C.LowPartner a b a₁ b₁)
    (hg : C.block g = C.block a) (h₁ : C.lo g = C.next a) (h₂ : C.next g = C.next b) : False := by
  have hd' : C.disc (C.succ a) = C.disc (C.succ b) := by rw [C.disc_succ, C.disc_succ, hd]
  have hgd : C.disc g ≠ C.disc (C.succ a) := fun e => by
    obtain rfl : g = C.succ a := C.lo_inj e h₁
    have : C.succ (C.succ a) = C.succ b :=
      C.lo_inj (by rw [C.disc_succ, hd']) h₂
    exact hf (Or.inl (C.succ.injective this).symm)
  have hhd : C.disc (across g) ≠ C.disc (C.succ a) := fun e => by
    have h : across g = C.succ b := C.lo_inj (e.trans hd') (by rw [hC.lo_across]; exact h₂)
    have h' := hC.next_across g
    rw [h, h₁] at h'
    have : C.succ (C.succ b) = C.succ a :=
      C.lo_inj (by rw [C.disc_succ, hd']) h'
    exact hf (Or.inr (C.succ.injective this).symm)
  have hp : C.LowPartner (C.succ a) (C.succ b) g (C.succ g) :=
    ⟨(C.disc_succ g).symm, hgd, hg.trans (C.block_succ a).symm, h₁, h₂⟩
  have hp' : C.LowPartner (C.succ a) (C.succ b) (C.succ (across g)) (across g) :=
    ⟨C.disc_succ _, by rw [C.disc_succ]; exact hhd,
      by rw [C.block_succ, C.block_succ, hC.block_across, hg],
      (hC.next_across g).trans h₁, (hC.lo_across g).trans h₂⟩
  have hga : C.disc g = C.disc a₁ := (hC.planar hd hne hf hl hp).symm
  have hgh : C.disc (across g) = C.disc g := by
    rw [← C.disc_succ (across g), hga, hC.planar hd hne hf hl hp']
  have e₁ : across g = C.succ g :=
    C.lo_inj (hgh.trans (C.disc_succ g).symm) (hC.lo_across g)
  have e₂ : C.succ (C.succ g) = g :=
    C.lo_inj (by rw [C.disc_succ, C.disc_succ]) (by have := hC.next_across g; rwa [e₁] at this)
  rcases eq_or_eq_succ e₂ hga with rfl | rfl
  · exact C.next_ne_lo a (h₁.symm.trans hl.lo_fst)
  · have h : C.lo (C.succ b) = C.lo a := h₂.symm.trans hl.lo_fst
    exact hf (Or.inr (C.lo_inj (by rw [C.disc_succ, hd]) h).symm)

/-- A non-facial chord with a partner below has no partner above in another block. -/
theorem block_upPartner_eq (hC : C.IsBanded across) {a b a₁ b₁ a' b' : α}
    (hd : C.disc a = C.disc b) (hne : a ≠ b) (hf : ¬C.IsFacialPair a b)
    (hl : C.LowPartner a b a₁ b₁) (hu : C.UpPartner a b a' b') : C.block a' = C.block a := by
  by_contra hK
  have hne' : a' ≠ b' := fun h => next_ne_of_disc_eq hd hne (next_eq_of_upRel
    (congrArg C.ball hd) (hu.upRel_fst.trans (h ▸ hu.upRel_snd.symm)))
  obtain ⟨g, hg, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ :=
    exists_edge_between hd hne hu.disc_eq hne' hK hu.upRel_fst hu.upRel_snd
  · exact hC.false_of_band hd hne hf hl hg h₁ h₂
  · exact hC.false_of_band hd.symm hne.symm (fun h => hf (isFacialPair_comm.1 h)) (hl.swap hd)
      (hg.trans (congrArg C.ball hd)) h₁ h₂

/-- **A non-facial chord has one partner disc, the same below and above the plane.** -/
theorem disc_lowPartner_eq_disc_upPartner (hC : C.IsBanded across) {a b a₁ b₁ a' b' : α}
    (hd : C.disc a = C.disc b) (hne : a ≠ b) (hf : ¬C.IsFacialPair a b)
    (hl : C.LowPartner a b a₁ b₁) (hu : C.UpPartner a b a' b') : C.disc a₁ = C.disc a' := by
  have hK := hC.block_upPartner_eq hd hne hf hl hu
  have hK' : C.block b' = C.block b :=
    (congrArg C.ball hu.disc_eq.symm).trans (hK.trans (congrArg C.ball hd))
  have hp : C.LowPartner (C.succ a) (C.succ b) (C.succ a') (C.succ b') :=
    ⟨by rw [C.disc_succ, C.disc_succ, hu.disc_eq], by rw [C.disc_succ, C.disc_succ]; exact hu.disc_ne,
      by rw [C.block_succ, C.block_succ, hK], next_eq_of_upRel hK hu.upRel_fst.symm,
      next_eq_of_upRel hK' hu.upRel_snd.symm⟩
  rw [hC.planar hd hne hf hl hp, C.disc_succ]

/-- So a chord with partners on two discs below and one above is facial. -/
theorem facial_of_two_lowPartners (hC : C.IsBanded across) {a b a₁ b₁ a₂ b₂ a' b' : α}
    (hd : C.disc a = C.disc b) (hne : a ≠ b) (h₁ : C.LowPartner a b a₁ b₁)
    (h₂ : C.LowPartner a b a₂ b₂) (h : C.disc a₁ ≠ C.disc a₂) (hu : C.UpPartner a b a' b') :
    C.IsFacialPair a b :=
  by_contra fun hf => h ((hC.disc_lowPartner_eq_disc_upPartner hd hne hf h₁ hu).trans
    (hC.disc_lowPartner_eq_disc_upPartner hd hne hf h₂ hu).symm)

/-- And a chord with partners on two discs above and one below is facial. -/
theorem facial_of_two_upPartners (hC : C.IsBanded across) {a b a' b' a₁ b₁ a₂ b₂ : α}
    (hd : C.disc a = C.disc b) (hne : a ≠ b) (hl : C.LowPartner a b a' b')
    (h₁ : C.UpPartner a b a₁ b₁) (h₂ : C.UpPartner a b a₂ b₂) (h : C.disc a₁ ≠ C.disc a₂) :
    C.IsFacialPair a b :=
  by_contra fun hf => h ((hC.disc_lowPartner_eq_disc_upPartner hd hne hf hl h₁).symm.trans
    (hC.disc_lowPartner_eq_disc_upPartner hd hne hf hl h₂))

end IsBanded

end SkeinStructure.Guts.Clusters
