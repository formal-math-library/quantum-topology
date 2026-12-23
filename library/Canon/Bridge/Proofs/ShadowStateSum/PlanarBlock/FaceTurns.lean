/-
Turning the faces at all fingers of a block.
-/
import Canon.Bridge.Proofs.ShadowStateSum.PlanarBlock.FaceTurn

/-!
# Turning all faces of a block

Isotopies at the fingers of a block, one at each, turn the coordinates of all its faces by their
ends and the fibre of an arc near either of its ends by the isotopy there, the places along the
arcs kept.

## Main definitions

* `Canon.CraneYetter.IsFaceIsotopy`: an isotopy that may turn a face;
* `Canon.CraneYetter.blockTurn`: how the fibres of an arc turn under isotopies at all fingers.

## Main results

* `Canon.CraneYetter.UsedPicture.exists_turns`: the turned picture.
-/

open Set Function Metric

noncomputable section

namespace Canon.CraneYetter

open SphereThree

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- `H` is an isotopy from the identity of the boundary of the cone, `H'` its inverse at each
time, keeping the slots at the finger `k` in which arcs of `J` end. -/
structure IsFaceIsotopy (B : BlockArcs) (J : Set (Fin 10)) (k : Fin 5)
    (H H' : ℝ → ℂ × ℝ → ℂ × ℝ) : Prop where
  mapsTo : ∀ t, MapsTo (H t) (coneBoundaryModel false) (coneBoundaryModel false)
  mapsTo_inv : ∀ t, MapsTo (H' t) (coneBoundaryModel false) (coneBoundaryModel false)
  leftInvOn : ∀ t, LeftInvOn (H' t) (H t) (coneBoundaryModel false)
  rightInvOn : ∀ t, LeftInvOn (H t) (H' t) (coneBoundaryModel false)
  continuousOn : ContinuousOn (fun p : ℝ × ℂ × ℝ => H p.1 p.2) (univ ×ˢ coneBoundaryModel false)
  continuousOn_inv :
    ContinuousOn (fun p : ℝ × ℂ × ℝ => H' p.1 p.2) (univ ×ˢ coneBoundaryModel false)
  zero : ∀ x ∈ coneBoundaryModel false, H 0 x = x
  keeps : ∀ j ∈ J, ∀ e, (B.endAt j e).1 = k → ∀ t,
    KeepsSlot (H t) (B.endAt j e).2 ∧ KeepsSlot (H' t) (B.endAt j e).2

/-- Standing still is an isotopy. -/
theorem isFaceIsotopy_id (B : BlockArcs) (J : Set (Fin 10)) (k : Fin 5) :
    IsFaceIsotopy B J k (fun _ => id) fun _ => id where
  mapsTo _ := mapsTo_id _
  mapsTo_inv _ := mapsTo_id _
  leftInvOn _ := leftInvOn_id _
  rightInvOn _ := leftInvOn_id _
  continuousOn := continuous_snd.continuousOn
  continuousOn_inv := continuous_snd.continuousOn
  zero _ _ := rfl
  keeps _ _ _ _ _ := ⟨fun e he => ⟨e, he, id, rfl⟩, fun e he => ⟨e, he, id, rfl⟩⟩

/-- How the fibre at a time of an arc turns under isotopies at all fingers. -/
def blockTurn (B : BlockArcs) (H : Fin 5 → ℝ → ℂ × ℝ → ℂ × ℝ) (j : Fin 10) (s : ℝ) : ℂ → ℂ :=
  slotTurn (H (B.endAt j true).1 (heightTime (43 / 2 + s))) (B.endAt j true).2 true ∘
    slotTurn (H (B.endAt j false).1 (heightTime (45 / 2 - s))) (B.endAt j false).2 false

/-- Away from both ends of an arc one of the times is zero. -/
theorem heightTime_ends (s : ℝ) : heightTime (43 / 2 + s) = 0 ∨ heightTime (45 / 2 - s) = 0 := by
  by_cases h : 43 / 2 + s ≤ 383 / 16 - 1 / 256
  · exact .inl (heightTime_eq_zero h)
  · exact .inr (heightTime_eq_zero (by linarith [not_le.1 h]))

theorem slotTurn_id (m : Fin 4) (up : Bool) {e : ℂ} (he : ‖e‖ ≤ 1) :
    slotTurn id m up e = e :=
  slotTurn_zero (H := fun _ => id) (fun _ _ => rfl) m up he

/-- The isotopies at the fingers in a set, elsewhere none. -/
def turnsAt (L : Finset (Fin 5)) (H : Fin 5 → ℝ → ℂ × ℝ → ℂ × ℝ) (k : Fin 5) :
    ℝ → ℂ × ℝ → ℂ × ℝ :=
  if k ∈ L then H k else fun _ => id

variable {B : BlockArcs} {J : Set (Fin 10)} {H H' : Fin 5 → ℝ → ℂ × ℝ → ℂ × ℝ}

/-- Turning at one finger more. -/
theorem faceTurn_blockTurn (hH : ∀ k, IsFaceIsotopy B J k (H k) (H' k)) {j : Fin 10} (hj : j ∈ J)
    {L : Finset (Fin 5)} {k : Fin 5} (hk : k ∉ L) (s : ℝ) {e : ℂ} (he : ‖e‖ ≤ 1) :
    faceTurn B k (H k) j s (blockTurn B (turnsAt L H) j s e) =
      blockTurn B (turnsAt (insert k L) H) j s e := by
  have hL : ∀ k' ≠ k, turnsAt (insert k L) H k' = turnsAt L H k' := fun k' h => by
    simp [turnsAt, h]
  have hLk : turnsAt L H k = fun _ => id := by simp [turnsAt, hk]
  have hLk' : turnsAt (insert k L) H k = H k := by simp [turnsAt]
  have hkeep : ∀ up t, KeepsSlot (turnsAt L H (B.endAt j up).1 t) (B.endAt j up).2 := by
    intro up t
    simp only [turnsAt]
    split_ifs
    exacts [((hH _).keeps j hj up rfl t).1, fun e he => ⟨e, he, id, rfl⟩]
  have hzero : ∀ k' m up, ∀ e : ℂ, ‖e‖ ≤ 1 → slotTurn (turnsAt L H k' 0) m up e = e := by
    intro k' m up e he
    simp only [turnsAt]
    split_ifs
    exacts [slotTurn_zero (hH k').zero m up he, slotTurn_id m up he]
  set k₁ := (B.endAt j true).1 with hk₁
  set k₀ := (B.endAt j false).1 with hk₀
  set m₁ := (B.endAt j true).2
  set m₀ := (B.endAt j false).2
  set t₁ := heightTime (43 / 2 + s) with ht₁
  set t₀ := heightTime (45 / 2 - s) with ht₀
  have hn₀ : ‖slotTurn (turnsAt L H k₀ t₀) m₀ false e‖ ≤ 1 :=
    ((hkeep false t₀).apply_slotTurn false he).2.1
  have hn₁ : ‖slotTurn (turnsAt L H k₁ t₁) m₁ true e‖ ≤ 1 :=
    ((hkeep true t₁).apply_slotTurn true he).2.1
  simp only [faceTurn, blockTurn, comp_apply, ← hk₁, ← hk₀, ← ht₁, ← ht₀]
  by_cases h1 : k₁ = k <;> by_cases h0 : k₀ = k
  · rw [if_pos h1, if_pos h0, h1, h0, hLk', hLk]
    simp only [slotTurn_id _ _ he]
  · rw [if_pos h1, if_neg h0, h1, hLk', hLk, hL k₀ h0]
    simp only [id_eq]
    exact congrArg _ (slotTurn_id m₁ true hn₀)
  · -- turned at the first end: at each time one of the two ends stands still
    rw [if_neg h1, if_pos h0, id_eq, h0, hLk', hL k₁ h1, hLk]
    simp only [slotTurn_id _ _ he]
    have hn : ‖slotTurn (H k t₀) m₀ false e‖ ≤ 1 :=
      (((hH k).keeps j hj false h0 t₀).1.apply_slotTurn false he).2.1
    rcases heightTime_ends s with h | h
    · rw [ht₁, h, hzero _ _ _ _ he, hzero _ _ _ _ hn]
    · rw [ht₀, h, slotTurn_zero (hH k).zero _ _ he, slotTurn_zero (hH k).zero _ _ hn₁]
  · rw [if_neg h1, if_neg h0, id_eq, hL k₁ h1, hL k₀ h0]
    rfl

/-- **The picture turned at all fingers.** -/
theorem UsedPicture.exists_turns {K : Set (Fin 5)} {X : Type*} [TopologicalSpace X] {R : Set X}
    {face : Fin 5 → Set X} {faceCoord : Fin 5 → X → ℂ × ℝ} {rim : Fin 10 → Set X}
    {angle : Fin 10 → X → Circle} (P : UsedPicture B K J R face faceCoord rim angle)
    (hH : ∀ k, IsFaceIsotopy B J k (H k) (H' k)) :
    ∃ (angle' : Fin 10 → X → Circle)
      (P' : UsedPicture B K J R face (fun k y => H k 1 (faceCoord k y)) rim angle')
      (T : SphereThree ≃ₜ SphereThree),
      (∀ y, P'.picture y = T (P.picture y)) ∧ T northPole = northPole ∧
      (∀ q : E, q 1 ≤ 239 / 10 ∨ 24 ≤ q 1 → T (toSphereThree q) = toSphereThree q) ∧
      ∀ j ∈ J, ∀ y ∈ R ∩ rim j, ∀ s,
        P.picture y = toSphereThree (ribbonTube (B.arc j) (s, (angle j y : ℂ))) →
          (angle' j y : ℂ) = blockTurn B H j s (angle j y : ℂ) ∧
            P'.picture y = toSphereThree (ribbonTube (B.arc j) (s, (angle' j y : ℂ))) := by
  have key : ∀ L : Finset (Fin 5), ∃ (angle' : Fin 10 → X → Circle)
      (P' : UsedPicture B K J R face (fun k y => turnsAt L H k 1 (faceCoord k y)) rim angle')
      (T : SphereThree ≃ₜ SphereThree),
      (∀ y, P'.picture y = T (P.picture y)) ∧ T northPole = northPole ∧
      (∀ q : E, q 1 ≤ 239 / 10 ∨ 24 ≤ q 1 → T (toSphereThree q) = toSphereThree q) ∧
      ∀ j ∈ J, ∀ y ∈ R ∩ rim j, ∀ s,
        P.picture y = toSphereThree (ribbonTube (B.arc j) (s, (angle j y : ℂ))) →
          (angle' j y : ℂ) = blockTurn B (turnsAt L H) j s (angle j y : ℂ) ∧
            P'.picture y = toSphereThree (ribbonTube (B.arc j) (s, (angle' j y : ℂ))) := by
    intro L
    induction L using Finset.induction with
    | empty =>
      refine ⟨angle, P, Homeomorph.refl _, fun _ => rfl, rfl, fun _ _ => rfl,
        fun j _ y _ s hs => ⟨?_, hs⟩⟩
      simp [blockTurn, turnsAt, slotTurn_id, Circle.norm_coe]
    | insert k L hk ih =>
      obtain ⟨a₁, P₁, T₁, hP₁, hn₁, hT₁, ha₁⟩ := ih
      obtain ⟨a₂, P₂, T₂, hP₂, hn₂, hT₂, ha₂⟩ := P₁.exists_turn (hH k).mapsTo (hH k).mapsTo_inv
        (hH k).leftInvOn (hH k).rightInvOn (hH k).continuousOn (hH k).continuousOn_inv (hH k).zero
        (fun j hj => (hH k).keeps j hj)
      have hcoord : Function.update (fun k y => turnsAt L H k 1 (faceCoord k y)) k
          (fun y => H k 1 (turnsAt L H k 1 (faceCoord k y))) =
          fun k' y => turnsAt (insert k L) H k' 1 (faceCoord k' y) := by
        funext k' y
        rcases eq_or_ne k' k with rfl | hne
        · simp [turnsAt, hk]
        · simp [turnsAt, hne]
      revert P₂
      rw [hcoord]
      intro P₂ hP₂ ha₂
      refine ⟨a₂, P₂, T₁.trans T₂, fun y => by rw [hP₂, hP₁]; rfl, by simp [hn₁, hn₂],
        fun q hq => ?_, fun j hj y hy s hs => ?_⟩
      · rw [Homeomorph.trans_apply, hT₁ q hq, hT₂ q (by tauto)]
      · obtain ⟨h₁, h₁'⟩ := ha₁ j hj y hy s hs
        obtain ⟨h₂, h₂'⟩ := ha₂ j hj y hy s h₁'
        refine ⟨?_, h₂'⟩
        rw [h₂, h₁, faceTurn_blockTurn hH hj hk s (Circle.norm_coe _).le]
  have h := key Finset.univ
  rwa [show turnsAt Finset.univ H = H by funext k; simp [turnsAt]] at h

end Canon.CraneYetter

end
