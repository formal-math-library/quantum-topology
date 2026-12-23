/-
The gates of a ring of four rooms.
-/
import Canon.Lemmas.FerromagneticPoint.GateCount
import Canon.Lemmas.FerromagneticPoint.RoomPlaces

/-!
# The gates of a ring of four rooms

A ring of four rooms has four gates.  The event that all of them are open does not depend on the
spins that are not told, it is found with the bonds near the gates, and it has hardly a larger
probability than the event that moreover a wall runs through all rooms.

## Main definitions

* `AdditionalLemmas.RandomBond.toldSpins`: the told spins for a choice of the gates.
* `AdditionalLemmas.RandomBond.IsRoomTuple`: the rooms on a large torus.
* `AdditionalLemmas.RandomBond.gateTuple`: the event that the four gates are open.
* `AdditionalLemmas.RandomBond.gateNoise`: less noise near the gates.

## Main results

* `AdditionalLemmas.RandomBond.IsRoomRing.sum_gateTuple_le`: the probability of the gates.
* `AdditionalLemmas.RandomBond.IsRoomRing.le_sum_noise_gateTuple`: the probability of a wall.
-/

open Finset Real
open scoped Classical Function
open ToricCode (edgeFaces)
open ComparisonTheorems.RandomBond

namespace AdditionalLemmas.RandomBond

section Ring

variable {V E X : Type*} {ends : E → V × V} {K₀ : Set V} {u : E → ZMod 2} {φ : Fin 4 → ℤ × ℤ → V}
  {χ : Fin 4 → ℤ × ℤ × Fin 2 → E} {left top : X → ℤ × ℤ} {M m N : ℕ}

/-- The told spins for the gates `w`. -/
def toldSpins (φ : Fin 4 → ℤ × ℤ → V) (left top : X → ℤ × ℤ) (m : ℕ) (w : Fin 4 → X) : Set V :=
  {v | ∀ i, ∀ v' ∈ planeCore m (left (w i)) (top (w (i + 1))), φ i v' ≠ v}

namespace IsRoomRing

variable (h : IsRoomRing ends K₀ u φ χ left top M m N) (w : Fin 4 → X)
include h

/-- The rooms lie where the frames are injective. -/
theorem planeRoom_subset (i : Fin 4) : planeRoom m (left (w i)) (top (w (i + 1))) ⊆
    {v | (-M ≤ v.1 ∧ v.1 ≤ M + m) ∧ -M - m ≤ v.2 ∧ v.2 ≤ M} := fun v hv => by
  have h₁ := h.le_left (w i)
  have h₂ := h.le_top (w (i + 1))
  simp only [planeRoom, Set.mem_ofPred_eq] at *
  omega

/-- The told spins of a room. -/
theorem mem_toldSpins_iff {i : Fin 4} {v : ℤ × ℤ}
    (hv : v ∈ planeRoom m (left (w i)) (top (w (i + 1)))) :
    φ i v ∈ toldSpins φ left top m w ↔ v ∉ planeCore m (left (w i)) (top (w (i + 1))) := by
  refine ⟨fun h₁ h₂ => h₁ i v h₂ rfl, fun h₁ j v' hv' h₂ => ?_⟩
  rcases eq_or_ne j i with rfl | hij
  · have h₃ : v' ∈ planeRoom m (left (w j)) (top (w (j + 1))) := by
      simp only [planeRoom, planeCore, Set.mem_ofPred_eq] at hv' ⊢
      omega
    exact h₁ (h.injOn j (h.planeRoom_subset w j h₃) (h.planeRoom_subset w j hv) h₂ ▸ hv')
  · exact h.ne w j i hij v' v hv' hv h₂

/-- The spins at the bonds of a room. -/
theorem exists_of_mem_touched {i : Fin 4} {v : V}
    (hv : v ∈ touched ends (χ i '' planeBonds m (left (w i)) (top (w (i + 1))))) :
    ∃ v' ∈ planeRoom m (left (w i)) (top (w (i + 1))), φ i v' = v := by
  obtain ⟨_, ⟨e, he, rfl⟩, hv⟩ := hv
  have h₁ := planeEnds_mem_planeRoom he
  rcases h.ends_eq i e with h₂ | h₂ <;> rw [h₂] at hv <;> rcases hv with rfl | rfl
  exacts [⟨_, h₁.1, rfl⟩, ⟨_, h₁.2, rfl⟩, ⟨_, h₁.2, rfl⟩, ⟨_, h₁.1, rfl⟩]

/-- Different rooms meet in told spins. -/
theorem touched_inter_subset {i j : Fin 4} (hij : i ≠ j) :
    touched ends (χ i '' planeBonds m (left (w i)) (top (w (i + 1)))) ∩
      touched ends (χ j '' planeBonds m (left (w j)) (top (w (j + 1)))) ⊆
        toldSpins φ left top m w := fun v hv l v' hv' hl => by
  obtain ⟨a, ha, rfl⟩ := h.exists_of_mem_touched w hv.1
  obtain ⟨b, hb, hab⟩ := h.exists_of_mem_touched w hv.2
  by_cases h₁ : l = i
  · exact h.ne w l j (by rwa [h₁]) v' b hv' hb (hl.trans hab.symm)
  · exact h.ne w l i h₁ v' a hv' ha hl

/-- Different rooms have different bonds. -/
theorem disjoint {i j : Fin 4} (hij : i ≠ j) :
    Disjoint (χ i '' planeBonds m (left (w i)) (top (w (i + 1))))
      (χ j '' planeBonds m (left (w j)) (top (w (j + 1)))) := by
  refine Set.disjoint_left.2 fun e he he' => ?_
  obtain ⟨e', he₁, rfl⟩ := he
  have h₁ := planeEnds_mem_planeRoom he₁
  have h₂ : ∀ v ∈ planeCore m (left (w i)) (top (w (i + 1))),
      ((ends (χ i e')).1 = φ i v ∨ (ends (χ i e')).2 = φ i v) → False := fun v hv h₃ => by
    refine h.touched_inter_subset w hij (a := φ i v) ⟨?_, ?_⟩ i v hv rfl
    · exact ⟨_, ⟨e', he₁, rfl⟩, h₃.imp Eq.symm Eq.symm⟩
    · exact ⟨_, he', h₃.imp Eq.symm Eq.symm⟩
  rcases h.ends_eq i e' with h₃ | h₃ <;> rcases he₁ with he₁ | he₁
  · exact h₂ _ he₁ (.inl (by rw [h₃]; rfl))
  · exact h₂ _ he₁ (.inr (by rw [h₃]; rfl))
  · exact h₂ _ he₁ (.inr (by rw [h₃]; rfl))
  · exact h₂ _ he₁ (.inl (by rw [h₃]; rfl))

/-- The other bonds join told spins. -/
theorem compl_subset_inside :
    (⋃ i, χ i '' planeBonds m (left (w i)) (top (w (i + 1))))ᶜ ⊆
      inside ends (toldSpins φ left top m w) := fun e he => by
  have h₁ : ∀ i, ∀ v ∈ planeCore m (left (w i)) (top (w (i + 1))),
      ¬((ends e).1 = φ i v ∨ (ends e).2 = φ i v) := fun i v hv h₂ => by
    obtain ⟨e', rfl, h₃⟩ := h.exists_eq i v e h₂
    exact he (Set.mem_iUnion.2 ⟨i, e', h₃.imp (fun h => by rwa [h]) fun h => by rwa [h], rfl⟩)
  exact ⟨fun i v hv h₂ => h₁ i v hv (.inl h₂.symm), fun i v hv h₂ => h₁ i v hv (.inr h₂.symm)⟩

end IsRoomRing

end Ring

section Tuple

variable {V E X : Type*} {ends : E → V × V} {K₀ : Set V} {u : E → ZMod 2} {φ : Fin 4 → ℤ × ℤ → V}
  {χ : Fin 4 → ℤ × ℤ × Fin 2 → E} {left top : X → ℤ × ℤ} {M m N : ℕ}

/-- **The rooms of the gates `w` on a torus.** The origin of the plane is the face `(o, o + m)` of
the torus. -/
structure IsRoomTuple (left top : X → ℤ × ℤ) (w : Fin 4 → X) (m : ℕ) (o : ℤ)
    (x y d d' : Fin 4 → ℕ) : Prop where
  x_eq (i : Fin 4) : x i = o + (left (w i)).1
  y_eq (i : Fin 4) : y i = o + m + (top (w (i + 1))).2
  sub_eq (i : Fin 4) : y i - d i - 1 = o + m + (left (w i)).2
  add_eq (i : Fin 4) : x i + d' i = o + (top (w (i + 1))).1

namespace IsRoomRing

variable (h : IsRoomRing ends K₀ u φ χ left top M m N) {w : Fin 4 → X} {L N₁ : ℕ} {o : ℤ}
  {x y d d' : Fin 4 → ℕ} (hw : IsRoomTuple left top w m o x y d d') (i : Fin 4)
include h hw

/-- The distances between the gates of a room and its corner. -/
theorem le_dist : (4 * M ≤ d i ∧ d i + 4 * M ≤ m) ∧ 4 * M ≤ d' i ∧ d' i + 4 * M ≤ m := by
  have h₁ := h.le_sub (w i) (w (i + 1))
  have h₂ := hw.x_eq i
  have h₃ := hw.y_eq i
  have h₄ := hw.sub_eq i
  have h₅ := hw.add_eq i
  omega

/-- The place of a room on the torus. -/
theorem le_corner (ho : o = N₁ + M) :
    (N₁ ≤ x i ∧ x i ≤ N₁ + 2 * M) ∧ N₁ + m ≤ y i ∧ y i ≤ N₁ + m + 2 * M := by
  have h₁ := h.le_left (w i)
  have h₂ := h.le_top (w (i + 1))
  have h₃ := hw.x_eq i
  have h₄ := hw.y_eq i
  omega

variable [NeZero L] (hN₁ : 0 < N₁) (ho : o = N₁ + M) (hL : 2 * N₁ + 4 * M + m + 3 ≤ L)
include hN₁ ho hL

/-- A room on the torus and in the network. -/
theorem isFrame : IsFrame (edgeFaces L) ends (χ i ∘ planeBond o (o + m)) (φ i ∘ planeFace o (o + m))
    (roomBonds L (x i) (y i) m) := by
  have h₁ := h.le_corner hw i ho
  exact isFrame_room (h.ends_eq i) (h.injOn i) (h.injOn' i) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)

/-- The bonds of a room in the network. -/
theorem image_roomBonds : (χ i ∘ planeBond o (o + m)) '' roomBonds L (x i) (y i) m =
    χ i '' planeBonds m (left (w i)) (top (w (i + 1))) := by
  have h₁ := h.le_corner hw i ho
  rw [Set.image_comp, planeBond_image_roomBonds (hw.x_eq i) (hw.y_eq i) (by omega) (by omega)
    (by omega) (by omega)]

/-- The places of the faces of a room. -/
theorem planeFace_mem_planeRoom {v : ZMod L × ZMod L}
    (hv : v ∈ touched (edgeFaces L) (roomBonds L (x i) (y i) m)) :
    planeFace o (o + m) v ∈ planeRoom m (left (w i)) (top (w (i + 1))) := by
  have h₁ := h.le_corner hw i ho
  obtain ⟨e, he, hv⟩ := hv
  have h₂ := roomBonds_subset (by omega) (by omega) (by omega) he
  have h₃ : v ∈ box L (x i) (x i + m) (y i - m) (y i) := by
    rcases hv with rfl | rfl
    exacts [h₂.1, h₂.2]
  have h₄ := hw.x_eq i
  have h₅ := hw.y_eq i
  rw [mem_box] at h₃
  simp only [planeFace, planeRoom, Set.mem_ofPred_eq]
  omega

/-- The told spins of a room. -/
theorem mem_toldSpins {v : ZMod L × ZMod L}
    (hv : v ∈ touched (edgeFaces L) (roomBonds L (x i) (y i) m)) :
    (φ i ∘ planeFace o (o + m)) v ∈ toldSpins φ left top m w ↔ v ∈ (core L (x i) (y i) m)ᶜ := by
  rw [Function.comp_apply, h.mem_toldSpins_iff w (h.planeFace_mem_planeRoom hw i hN₁ ho hL hv),
    Set.mem_compl_iff, mem_core_iff (hw.x_eq i) (hw.y_eq i)]

/-- The told spins between the gates of a room. -/
theorem mem_image_planeArc {v : ZMod L × ZMod L}
    (hv : v ∈ touched (edgeFaces L) (roomBonds L (x i) (y i) m)) :
    (φ i ∘ planeFace o (o + m)) v ∈ φ i '' planeArc (left (w i)) (top (w (i + 1))) ↔
      v ∈ cornerArc L (x i) (y i) (d i) (d' i) := by
  rw [mem_cornerArc_iff (hw.x_eq i) (hw.y_eq i) (hw.sub_eq i) (hw.add_eq i)]
  refine ⟨?_, fun h₁ => ⟨_, h₁, rfl⟩⟩
  rintro ⟨v', hv', h₁⟩
  have h₂ := h.planeFace_mem_planeRoom hw i hN₁ ho hL hv
  have h₃ : v' ∈ planeRoom m (left (w i)) (top (w (i + 1))) := by
    have h₁ := h.le_sub (w i) (w (i + 1))
    simp only [planeArc, planeRoom, Set.mem_ofPred_eq] at hv' ⊢
    omega
  rwa [← h.injOn i (h.planeRoom_subset w i h₃) (h.planeRoom_subset w i h₂) h₁]

end IsRoomRing

end Tuple

/-- **Four gates** between the rooms of a ring. The event `a` is the choice of their types. -/
def gateTuple {E : Type*} (L : ℕ) [NeZero L] (x y d d' : Fin 4 → ℕ) (p : ℝ) (K : ℕ) (C : ℝ)
    (ψ : ℕ → ℝ) (θ : Fin 4 → ZMod L × ZMod L × Fin 2 → E) (j : Fin 4 → ℕ) : Set (E → ZMod 2) :=
  {t | ∃ a : Fin 4 → ZMod 2, ∀ i,
    t ∈ halfGate L (x i) (y i - d i - 1) p K C (typeSign (a i) • ψ) (j i) (θ i) ∧
      t ∈ halfGate L (x i) (y i - d' i - 1) p K C (typeSign (a (i + 1) + 1) • ψ) (j (i + 1))
        (θ i ∘ flipBond (x i + y i : ℕ))}

section Gates

variable {V E X : Type*} {ends : E → V × V} {K₀ : Set V} {u : E → ZMod 2} {φ : Fin 4 → ℤ × ℤ → V}
  {χ : Fin 4 → ℤ × ℤ × Fin 2 → E} {left top : X → ℤ × ℤ} {M m N : ℕ}

namespace IsRoomRing

variable (h : IsRoomRing ends K₀ u φ χ left top M m N) {w : Fin 4 → X} {L N₁ s s' : ℕ} {o : ℤ}
  {x y d d' : Fin 4 → ℕ} (hw : IsRoomTuple left top w m o x y d d') (i : Fin 4) (hM : 0 < M)
  (hs : s ≤ M) [NeZero L] (hN₁ : M ≤ N₁) (ho : o = N₁ + M) (hL : 2 * N₁ + 4 * M + m + 3 ≤ L)
include h hw hM hs hN₁ ho hL

omit [NeZero L] hL hN₁ in
/-- The bonds near the left gate belong to the room. -/
theorem rightDisc_subset : rightDisc L (x i) (y i - d i - 1) s ⊆ roomBonds L (x i) (y i) m := by
  have h₁ := h.le_dist hw i
  have h₂ := h.le_corner hw i ho
  exact rightDisc_subset_roomBonds (by omega) (by omega) (by omega)

omit [NeZero L] in
/-- The bonds near the upper gate belong to the room. -/
theorem flipBond_mem {e : ZMod L × ZMod L × Fin 2}
    (he : e ∈ rightDisc L (x i) (y i - d' i - 1) s) :
    flipBond (x i + y i : ℕ) e ∈ roomBonds L (x i) (y i) m := by
  have h₁ := h.le_dist hw i
  have h₂ := h.le_corner hw i ho
  exact (flipBond_mem_roomBonds rfl (by omega) (by omega) (by omega) (by omega)).2
    (rightDisc_subset_roomBonds (by omega) (by omega) (by omega) he)

/-- The gates of a room have different bonds. -/
theorem disjoint_discs (hs' : s' ≤ M) : Disjoint
    ((χ i ∘ planeBond o (o + m)) '' rightDisc L (x i) (y i - d i - 1) s)
    (((χ i ∘ planeBond o (o + m)) ∘ flipBond (x i + y i : ℕ)) ''
      rightDisc L (x i) (y i - d' i - 1) s') := by
  have h₁ := h.le_dist hw i
  have h₂ := h.le_corner hw i ho
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨e, he, rfl⟩ ⟨e', he', h₃⟩
  have h₄ := (h.isFrame hw i (by omega) ho hL).injOn
    (h.flipBond_mem hw i hM hs' hN₁ ho hL he') (h.rightDisc_subset hw i hM hs ho he) h₃
  have h₅ := (mem_box_of_mem_rightDisc he).1.1
  have h₆ := (mem_box_of_mem_rightDisc he').1.2
  rw [← h₄, edgeFaces_flipBond] at h₅
  rw [mem_box] at h₆
  have h₇ := val_natCast_sub (n := x i + y i) (u := (edgeFaces L e').2.1) (by omega) (by omega)
  simp only [Prod.fst_swap, Prod.map_snd, flipFace, mem_box, h₇] at h₅
  omega

end IsRoomRing

end Gates

section Turns

variable {V E X : Type*} {ends : E → V × V} {K₀ : Set V} {u g : E → ZMod 2} {φ : Fin 4 → ℤ × ℤ → V}
  {χ : Fin 4 → ℤ × ℤ × Fin 2 → E} {left top : X → ℤ × ℤ} {M m N : ℕ}

namespace IsRoomRing

variable (h : IsRoomRing ends K₀ u φ χ left top M m N) {w : Fin 4 → X} {L N₁ K : ℕ} {o : ℤ}
  {x y d d' j : Fin 4 → ℕ} (hw : IsRoomTuple left top w m o x y d d') (hM : 0 < M) (hK : 0 < K)
  (hj : ∀ i, radii K (j i) ≤ M) [NeZero L] (hN₁ : M ≤ N₁) (ho : o = N₁ + M)
  (hL : 2 * N₁ + 4 * M + m + 3 ≤ L) {p C : ℝ} {ψ : ℕ → ℝ} {t : E → ZMod 2}
include h hw hM hK hj hN₁ ho hL

/-- **Spins that are not told** do not matter for the gates. -/
theorem add_cut_mem_gateTuple {σ : V → ZMod 2} (hσ : ∀ v ∈ toldSpins φ left top m w, σ v = 0) :
    t + cut ends σ ∈ gateTuple L x y d d' p K C ψ (fun i => χ i ∘ planeBond o (o + m)) j ↔
      t ∈ gateTuple L x y d d' p K C ψ (fun i => χ i ∘ planeBond o (o + m)) j := by
  refine exists_congr fun a => forall_congr' fun i => and_congr ?_ ?_
  · have h₁ := h.rightDisc_subset (L := L) hw i hM (hj i) ho
    refine add_cut_mem_halfGate hK ((h.isFrame hw i (by omega) ho hL).mono h₁) fun v hv hvx =>
      hσ _ ((h.mem_toldSpins hw i (by omega) ho hL ?_).2 fun hv' => ?_)
    · obtain ⟨e, he, hv⟩ := hv
      exact ⟨e, h₁ he, hv⟩
    · exact (hvx ▸ hv'.1.1).false
  · have h₁ := fun e => h.flipBond_mem hw i hM (hj (i + 1)) hN₁ ho hL (e := e)
    refine add_cut_mem_halfGate hK ((h.isFrame hw i (by omega) ho hL).comp_flipBond h₁)
      fun v hv hvx => hσ _ ((h.mem_toldSpins hw i (by omega) ho hL (flipFace_mem_touched h₁ hv)).2
        fun hv' => ?_)
    have h₂ := h.le_corner hw i ho
    have h₃ := val_natCast_sub (n := x i + y i) (u := v.1) (by omega) (by omega)
    have h₄ := hv'.2.1
    rw [flipFace, h₃] at h₄
    omega

omit hK hj in
/-- The wall in a room. -/
theorem apply_eq_border (hg : ∀ i, ∀ e ∈ planeBonds m (left (w i)) (top (w (i + 1))),
      g (χ i e) = border planeEnds (planeArc (left (w i)) (top (w (i + 1)))) e) (i : Fin 4)
    {e : ZMod L × ZMod L × Fin 2} (he : e ∈ roomBonds L (x i) (y i) m) :
    g (χ i (planeBond o (o + m) e)) =
      border (edgeFaces L) (cornerArc L (x i) (y i) (d i) (d' i)) e := by
  have h₁ := h.le_corner hw i ho
  have h₂ : ∀ v, (planeArc (left (w i)) (top (w (i + 1)))).indicator (1 : ℤ × ℤ → ZMod 2)
      (planeFace o (o + m) v) = (cornerArc L (x i) (y i) (d i) (d' i)).indicator 1 v := fun v => by
    simp only [Set.indicator_apply, Pi.one_apply, mem_cornerArc_iff (hw.x_eq i) (hw.y_eq i)
      (hw.sub_eq i) (hw.add_eq i)]
  rw [hg i, border, border, cut_apply, cut_apply, planeEnds_of_mem_roomBonds (by omega) (by omega)
    (by omega) (by omega) he, Prod.map_fst, Prod.map_snd, h₂, h₂]
  rw [← planeBond_image_roomBonds (L := L) (hw.x_eq i) (hw.y_eq i) (by omega) (by omega) (by omega)
    (by omega)]
  exact ⟨e, he, rfl⟩

/-- **The wall** turns all gates. -/
theorem add_mem_gateTuple (hg : ∀ i, ∀ e ∈ planeBonds m (left (w i)) (top (w (i + 1))),
      g (χ i e) = border planeEnds (planeArc (left (w i)) (top (w (i + 1)))) e) :
    t + g ∈ gateTuple L x y d d' p K C ψ (fun i => χ i ∘ planeBond o (o + m)) j ↔
      t ∈ gateTuple L x y d d' p K C ψ (fun i => χ i ∘ planeBond o (o + m)) j := by
  have h₀ : ∀ a : ZMod 2, -(typeSign a • ψ) = typeSign (a + 1) • ψ := fun a => by
    rw [typeSign_add_one, neg_smul]
  have h₁ := fun i e he => h.apply_eq_border hw hM hN₁ ho hL hg i (e := e) he
  refine (Equiv.addRight (1 : Fin 4 → ZMod 2)).exists_congr fun a => forall_congr' fun i =>
    and_congr ?_ ?_
  · have h₂ := h.rightDisc_subset (L := L) hw i hM (hj i) ho
    have h₃ := h.le_dist hw i
    have h₄ := h.le_corner hw i ho
    have h₅ := hj i
    refine (add_mem_halfGate hK (fun e he => h₁ i e (h₂ he)) fun v hv hvx =>
      mem_cornerArc_left (by omega) (by omega) hv hvx).trans ?_
    rw [h₀]
    exact Iff.rfl
  · have h₂ := fun e => h.flipBond_mem hw i hM (hj (i + 1)) hN₁ ho hL (e := e)
    have h₃ := h.le_dist hw i
    have h₄ := h.le_corner hw i ho
    have h₅ := hj (i + 1)
    refine (add_mem_halfGate hK (fun e he => (h₁ i _ (h₂ e he)).trans (border_flipBond _ e))
      fun v hv hvx => mem_cornerArc_top (by omega) (by omega) (by omega) hv hvx).trans ?_
    rw [h₀]
    exact Iff.rfl

end IsRoomRing

end Turns

section Noise

variable {V E X : Type*} {ends : E → V × V} {K₀ : Set V} {u g : E → ZMod 2} {φ : Fin 4 → ℤ × ℤ → V}
  {χ : Fin 4 → ℤ × ℤ × Fin 2 → E} {left top : X → ℤ × ℤ} {M m N : ℕ}

/-- The bonds of a room at a distance of at most `s` from one of its gates. -/
def nearGates (L x y d d' s : ℕ) : Set (ZMod L × ZMod L × Fin 2) :=
  {e | e ∈ rightDisc L x (y - d - 1) s ∨
    flipBond (L := L) (x + y : ℕ) e ∈ rightDisc L x (y - d' - 1) s}

/-- The noise near the gates and away from them. -/
noncomputable def gateNoise {L : ℕ} (D : Fin 4 → Set (ZMod L × ZMod L × Fin 2))
    (θ : Fin 4 → ZMod L × ZMod L × Fin 2 → E) (p q : ℝ) (e : E) : ℝ :=
  if ∃ i, e ∈ θ i '' D i then p else q

namespace IsRoomRing

variable (h : IsRoomRing ends K₀ u φ χ left top M m N) {w : Fin 4 → X} {L N₁ : ℕ} {o : ℤ}
  {x y d d' : Fin 4 → ℕ} (hw : IsRoomTuple left top w m o x y d d') (hM : 0 < M)
  [NeZero L] (hN₁ : M ≤ N₁) (ho : o = N₁ + M) (hL : 2 * N₁ + 4 * M + m + 3 ≤ L)
include h hw hM hN₁ ho hL

omit [NeZero L] in
/-- The bonds near the gates belong to the room. -/
theorem nearGates_subset (i : Fin 4) :
    nearGates L (x i) (y i) (d i) (d' i) M ⊆ roomBonds L (x i) (y i) m := fun e he => by
  rcases he with he | he
  · exact h.rightDisc_subset hw i hM le_rfl ho he
  · exact flipBond_flipBond ((x i + y i : ℕ) : ZMod L) e ▸
      h.flipBond_mem hw i hM le_rfl hN₁ ho hL he

/-- The noise in a room. -/
theorem gateNoise_apply {p q : ℝ} (i : Fin 4) {e : ZMod L × ZMod L × Fin 2}
    (he : e ∈ roomBonds L (x i) (y i) m) :
    gateNoise (fun i => nearGates L (x i) (y i) (d i) (d' i) M) (fun i => χ i ∘ planeBond o (o + m))
      p q (χ i (planeBond o (o + m) e)) =
        if e ∈ nearGates L (x i) (y i) (d i) (d' i) M then p else q := by
  refine if_congr ⟨?_, fun h₁ => ⟨i, e, h₁, rfl⟩⟩ rfl rfl
  rintro ⟨j, e', he', h₁⟩
  have h₂ := h.nearGates_subset hw hM hN₁ ho hL j he'
  obtain rfl : j = i := by
    by_contra hij
    refine Set.disjoint_left.1 (h.disjoint w hij) (?_ : χ i (planeBond o (o + m) e) ∈ _) ?_
    · rw [← h.image_roomBonds hw j (by omega) ho hL]
      exact ⟨e', h₂, h₁⟩
    · rw [← h.image_roomBonds hw i (by omega) ho hL]
      exact ⟨e, he, rfl⟩
  rwa [← (h.isFrame hw j (by omega) ho hL).injOn h₂ he h₁]

end IsRoomRing

end Noise

/-- **The probability of four gates.**  The event `A i a` says that one side of the gate `i` has the
type `a`, and `A' i a` that the other side of the gate `i + 1` does. -/
theorem sum_noise_gates_le {E : Type*} [Fintype E] [DecidableEq E] {P : E → ℝ}
    (hP : ∀ e, 0 < P e ∧ P e < 1) {S S' : Fin 4 → Set E} (hS : ∀ i, Disjoint (S i) (S' i))
    (hSS' : Pairwise (Disjoint on fun i => S i ∪ S' i)) {A A' : Fin 4 → ZMod 2 → Set (E → ZMod 2)}
    (hA : ∀ i a, DependsOn (· ∈ A i a) (S i)) (hA' : ∀ i a, DependsOn (· ∈ A' i a) (S' i))
    {n : Fin 4 → ZMod 2 → ℝ} (h : ∀ i a, ∑ t with t ∈ A i a, noise P t = n i a)
    (h' : ∀ i a, ∑ t with t ∈ A' i a, noise P t = n (i + 1) a) {B : Set (E → ZMod 2)}
    (hB : ∀ t ∈ B, ∃ a : Fin 4 → ZMod 2, ∀ i, t ∈ A i (a i) ∧ t ∈ A' i (a (i + 1) + 1)) :
    ∑ t with t ∈ B, noise P t ≤ ∏ i, 2 * (n i 0 * n i 1) := by
  have h₀ : ∀ t, 0 ≤ noise P t := fun t => (noise_pos hP t).le
  have h₂ : ∀ (B : Set (E → ZMod 2)), ∑ t with t ∈ B, noise P t =
      noiseMean P fun t => if t ∈ B then 1 else 0 := fun B => by
    rw [sum_filter, noiseMean]
    exact sum_congr rfl fun t _ => by rw [mul_ite, mul_one, mul_zero]
  -- the gates are independent
  have h₁ : ∀ a : Fin 4 → ZMod 2, ∑ t with ∀ i, t ∈ A i (a i) ∧ t ∈ A' i (a (i + 1) + 1),
      noise P t = ∏ i, n i 0 * n i 1 := fun a => by
    have h₃ : ∀ i, noiseMean P (fun t => if t ∈ A i (a i) ∩ A' i (a (i + 1) + 1) then 1 else 0) =
        n i (a i) * n (i + 1) (a (i + 1) + 1) := fun i => by
      rw [← h, ← h', h₂, h₂, ← noiseMean_mul (hS i) (fun t t' ht => if_congr (iff_of_eq (hA i _ ht))
        rfl rfl) fun t t' ht => if_congr (iff_of_eq (hA' i _ ht)) rfl rfl]
      refine congrArg _ (funext fun t => ?_)
      rw [ite_zero_mul_ite_zero, mul_one]
      exact if_congr Iff.rfl rfl rfl
    have h₄ : noiseMean P (fun t => ∏ i,
        if t ∈ A i (a i) ∩ A' i (a (i + 1) + 1) then (1 : ℝ) else 0) =
          ∏ i, n i (a i) * n (i + 1) (a (i + 1) + 1) := by
      refine .trans ?_ (prod_congr rfl fun i _ => h₃ i)
      convert noiseMean_prod (p := P) hSS' (F := fun i t =>
        if t ∈ A i (a i) ∩ A' i (a (i + 1) + 1) then (1 : ℝ) else 0) (fun i t t' ht => if_congr
          (and_congr (iff_of_eq (hA i _ fun e he => ht e (.inl he)))
            (iff_of_eq (hA' i _ fun e he => ht e (.inr he)))) rfl rfl) univ
    have h₅ : ∏ i, n (i + 1) (a (i + 1) + 1) = ∏ i, n i (a i + 1) :=
      Fintype.prod_equiv (Equiv.addRight 1) _ _ fun i => rfl
    rw [prod_mul_distrib, h₅, ← prod_mul_distrib] at h₄
    refine .trans ?_ (h₄.trans (prod_congr rfl fun i _ => ?_))
    · rw [sum_filter, noiseMean]
      refine sum_congr rfl fun t _ => ?_
      by_cases ht : ∀ i, t ∈ A i (a i) ∧ t ∈ A' i (a (i + 1) + 1)
      · rw [if_pos ht, prod_eq_one fun i _ => if_pos (Set.mem_inter (ht i).1 (ht i).2), mul_one]
      · rw [if_neg ht]
        push Not at ht
        obtain ⟨i, hi⟩ := ht
        rw [prod_eq_zero (mem_univ i) (if_neg fun h => hi h.1 h.2), mul_zero]
    · rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (a i) with h₆ | h₆ <;> rw [h₆]
      · rw [zero_add]
      · exact mul_comm _ _
  calc _ ≤ ∑ t, ∑ a : Fin 4 → ZMod 2, if ∀ i, t ∈ A i (a i) ∧ t ∈ A' i (a (i + 1) + 1) then
        noise P t else 0 := by
        rw [sum_filter]
        refine sum_le_sum fun t _ => ?_
        have h₃ : ∀ a : Fin 4 → ZMod 2, 0 ≤ if ∀ i, t ∈ A i (a i) ∧ t ∈ A' i (a (i + 1) + 1) then
          noise P t else 0 := fun a => by split_ifs; exacts [h₀ t, le_rfl]
        split_ifs with h₄
        · obtain ⟨a, ha⟩ := hB t h₄
          exact (if_pos ha).symm.le.trans (single_le_sum (fun a _ => h₃ a) (mem_univ a))
        · exact sum_nonneg fun a _ => h₃ a
    _ = ∑ a : Fin 4 → ZMod 2, ∏ i, n i 0 * n i 1 := by
        rw [sum_comm]
        exact sum_congr rfl fun a _ => by rw [← sum_filter, h₁]
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul,
          prod_mul_distrib (f := fun _ => (2 : ℝ)), prod_const, card_univ, Fintype.card_fin]
        norm_num

section Probability

variable {V E X : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {ends : E → V × V}
  {K₀ : Set V} {u g : E → ZMod 2} {φ : Fin 4 → ℤ × ℤ → V} {χ : Fin 4 → ℤ × ℤ × Fin 2 → E}
  {left top : X → ℤ × ℤ} {M m N : ℕ}

namespace IsRoomRing

variable (h : IsRoomRing ends K₀ u φ χ left top M m N) {w : Fin 4 → X} {L L' N₁ K : ℕ} {o : ℤ}
  {x y d d' j : Fin 4 → ℕ} (hw : IsRoomTuple left top w m o x y d d') (hM : 0 < M) (hK : 0 < K)
  (hj : ∀ i, radii K (j i) ≤ M) [NeZero L] [NeZero L'] (hN₁ : M ≤ N₁) (ho : o = N₁ + M)
  (hL : 2 * N₁ + 4 * M + m + 3 ≤ L) {p C : ℝ} {ψ : ℕ → ℝ} {P : E → ℝ}
  (hP : ∀ e, 0 < P e ∧ P e < 1)
  (hPp : ∀ i, ∀ e ∈ nearGates L (x i) (y i) (d i) (d' i) M, P (χ i (planeBond o (o + m) e)) = p)
include h hw hM hK hj hN₁ ho hL hP hPp

omit [Fintype V] [DecidableEq V] in
/-- **The probability of the gates.** -/
theorem sum_gateTuple_le (hp : 0 < p ∧ p < 1) (hL' : 2 * N₁ + 3 ≤ L') {n : ℕ → ZMod 2 → ℝ}
    (hn : ∀ l a, n l a = nearProb (noise fun _ => p) (lowerRatio L' N₁ p (radii K)) C
      (typeSign a • ψ) l) :
    ∑ t with t ∈ gateTuple L x y d d' p K C ψ (fun i => χ i ∘ planeBond o (o + m)) j, noise P t ≤
      ∏ i, 2 * (n (j i) 0 * n (j i) 1) := by
  have h₁ := fun i => h.rightDisc_subset (L := L) hw i hM (hj i) ho
  have h₂ := fun i e => h.flipBond_mem hw i hM (hj (i + 1)) hN₁ ho hL (e := e)
  have h₃ := fun i => h.isFrame hw i (by omega) ho hL
  refine sum_noise_gates_le hP (fun i => h.disjoint_discs hw i hM (hj i) hN₁ ho hL (hj (i + 1)))
    (fun i i' hi => ?_)
    (A := fun i a => halfGate L (x i) (y i - d i - 1) p K C (typeSign a • ψ) (j i)
      (χ i ∘ planeBond o (o + m)))
    (A' := fun i a => halfGate L (x i) (y i - d' i - 1) p K C (typeSign a • ψ) (j (i + 1))
      ((χ i ∘ planeBond o (o + m)) ∘ flipBond (x i + y i : ℕ)))
    (fun i a => dependsOn_halfGate hK) (fun i a => dependsOn_halfGate hK)
    (n := fun i => n (j i)) (fun i a => ?_) (fun i a => ?_) fun t ht => ht
  · have h₄ : ∀ i,
        (χ i ∘ planeBond o (o + m)) '' rightDisc L (x i) (y i - d i - 1) (radii K (j i)) ∪
        ((χ i ∘ planeBond o (o + m)) ∘ flipBond (x i + y i : ℕ)) ''
          rightDisc L (x i) (y i - d' i - 1) (radii K (j (i + 1))) ⊆
            χ i '' planeBonds m (left (w i)) (top (w (i + 1))) := fun i => by
      rw [← h.image_roomBonds hw i (by omega) ho hL]
      refine Set.union_subset (Set.image_mono (h₁ i)) ?_
      rintro _ ⟨e, he, rfl⟩
      exact ⟨_, h₂ i e he, rfl⟩
    exact (h.disjoint w hi).mono (h₄ i) (h₄ i')
  · have h₄ := h.le_dist hw i
    have h₅ := h.le_corner hw i ho
    rw [hn]
    exact sum_halfGate hp hK ((hj i).trans hN₁) hL' (by omega) (by omega) (by omega)
      ((h₃ i).injOn.mono (h₁ i)) fun e he => hPp i e (.inl (rightDisc_mono L _ _ (hj i) he))
  · have h₄ := h.le_dist hw i
    have h₅ := h.le_corner hw i ho
    rw [hn]
    refine sum_halfGate hp hK ((hj (i + 1)).trans hN₁) hL' (by omega) (by omega) (by omega)
      ((h₃ i).comp_flipBond (h₂ i)).injOn fun e he => hPp i _ (.inr ?_)
    rw [flipBond_flipBond]
    exact rightDisc_mono L _ _ (hj (i + 1)) he

omit hPp hj in
/-- **A wall around the ring** runs through four gates with a probability that is hardly smaller
than that of the gates. -/
theorem le_sum_noise_gateTuple {k : ℕ} (hk : radii K k ≤ M) {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1)
    (hPr : ∀ e, r ≤ P e ∧ P e ≤ 1 / 2)
    (hg : ∀ i, ∀ e ∈ planeBonds m (left (w i)) (top (w (i + 1))),
      g (χ i e) = border planeEnds (planeArc (left (w i)) (top (w (i + 1)))) e)
    (hN : #{e | e ∉ ⋃ i, χ i '' planeBonds m (left (w i)) (top (w (i + 1))) ∧ g e ≠ 0} ≤ N)
    {s : Fin 4 → ZMod 2} (hs : ∑ i, s i = 0) {c C' : ℝ} (hc : 0 ≤ c) {n : ZMod 2 → ℝ}
    (hn : ∀ a, 0 ≤ n a) (hR : ∀ i a b, a + b = s i → c * (n a * n b) ≤
      ∑ t with (t ∈ halfGate L (x i) (y i - d i - 1) p K C (typeSign a • ψ) k id ∧
          t ∈ halfGate L (x i) (y i - d' i - 1) p K C (typeSign b • ψ) k
            (flipBond (x i + y i : ℕ))) ∧
        |log (toldRatio (edgeFaces L) (seen (P ∘ χ i ∘ planeBond o (o + m))
          (roomBonds L (x i) (y i) m)) (core L (x i) (y i) m)ᶜ
            (cornerArc L (x i) (y i) (d i) (d' i)) t) - (typeSign a + typeSign b) * ψ k| ≤ C',
        noise (P ∘ χ i ∘ planeBond o (o + m)) t) :
    c ^ 4 * (n 0 * n 1) ^ 4 ≤
      ∑ t with t ∈ gateTuple L x y d d' p K C ψ (fun i => χ i ∘ planeBond o (o + m)) (fun _ => k) ∧
        exp (-4 * C') * r ^ N * toldWeight ends P (toldSpins φ left top m w) t ≤
          toldWeight ends P (toldSpins φ left top m w) (t + g), noise P t := by
  have h₁ := fun i => h.rightDisc_subset (L := L) hw i hM hk ho
  have h₂ := fun i e => h.flipBond_mem hw i hM hk hN₁ ho hL (e := e)
  have h₃ := fun i => h.isFrame hw i (by omega) ho hL
  have h₄ := fun i => h.image_roomBonds hw i (by omega) ho hL
  refine (le_sum_noise_ring (U := fun i => φ i '' planeArc (left (w i)) (top (w (i + 1)))) hP
    (fun i j => h.disjoint w) (fun i j => h.touched_inter_subset w) (fun i e he => ?_)
    (h.compl_subset_inside w) hr hr₁ (fun e _ => hPr e) hN
    (near := fun i a => halfGate L (x i) (y i - d i - 1) p K C (typeSign a • ψ) k
      (χ i ∘ planeBond o (o + m)))
    (near' := fun i a => halfGate L (x i) (y i - d' i - 1) p K C (typeSign a • ψ) k
      ((χ i ∘ planeBond o (o + m)) ∘ flipBond (x i + y i : ℕ)))
    (fun i a t t' ht => ?_) (fun i a t t' ht => ?_) hs hc hn (ψ := ψ k) (C := C')
    fun i a b hab => (hR i a b hab).trans_eq ?_).trans_eq ?_
  · rw [← h₄] at he
    obtain ⟨e, he, rfl⟩ := he
    rw [Function.comp_apply, h.apply_eq_border hw hM hN₁ ho hL hg i he, border, border,
      ← Function.comp_apply (f := χ i), (h₃ i).cut_apply _ he, cut_apply, cut_apply]
    have h₅ : ∀ v ∈ touched (edgeFaces L) (roomBonds L (x i) (y i) m),
        (cornerArc L (x i) (y i) (d i) (d' i)).indicator (1 : ZMod L × ZMod L → ZMod 2) v =
          ((φ i '' planeArc (left (w i)) (top (w (i + 1)))).indicator 1 ∘
            φ i ∘ planeFace o (o + m)) v := fun v hv => by
      simp only [Function.comp_apply, Set.indicator_apply, Pi.one_apply,
        ← h.mem_image_planeArc hw i (by omega) ho hL hv]
    rw [h₅ _ ⟨e, he, .inl rfl⟩, h₅ _ ⟨e, he, .inr rfl⟩]
  · refine dependsOn_halfGate hK fun e he => ht e ?_
    rw [← h₄]
    exact Set.image_mono (h₁ i) he
  · refine dependsOn_halfGate hK fun e he => ht e ?_
    rw [← h₄]
    obtain ⟨e, he, rfl⟩ := he
    exact ⟨_, h₂ i e he, rfl⟩
  · rw [← h₄]
    exact sum_noise_room (h₃ i) hP (fun v => h.mem_toldSpins hw i (by omega) ho hL)
      (fun v => h.mem_image_planeArc hw i (by omega) ho hL) hK (h₁ i) (h₂ i)
  · congr!

end IsRoomRing

end Probability

section Scales

variable {V E X : Type*} {ends : E → V × V} {K₀ : Set V} {u : E → ZMod 2} {φ : Fin 4 → ℤ × ℤ → V}
  {χ : Fin 4 → ℤ × ℤ × Fin 2 → E} {left top : X → ℤ × ℤ} {K k m N : ℕ}

/-- The bonds near a gate have a small scale. -/
theorem gateScale_lt (hK : 0 < K) {i : Fin 4} {a : X} {e : E} {l : ℕ} (hl : 0 < l)
    (he : e ∈ gateBall χ left top i a (K ^ l)) : gateScale χ left top K k i a e < l := by
  refine (card_le_card (t := range (l - 1)) fun l' hl' => ?_).trans_lt (by rw [card_range]; omega)
  rw [mem_filter] at hl'
  rw [mem_range]
  by_contra! h
  exact hl'.2 (gateBall_mono i a (Nat.pow_le_pow_right hK (by omega)) he)

namespace IsRoomRing

variable (h : IsRoomRing ends K₀ u φ χ left top (K ^ k) m N) {w : Fin 4 → X} {L N₁ : ℕ} {o : ℤ}
  {x y d d' j : Fin 4 → ℕ} (hw : IsRoomTuple left top w m o x y d d') (hK : 0 < K)
  (hj : ∀ i, j i ≤ k) [NeZero L] (hN₁ : K ^ k ≤ N₁) (ho : o = N₁ + (K ^ k : ℕ))
  (hL : 2 * N₁ + 4 * K ^ k + m + 3 ≤ L) {p C : ℝ} {ψ : ℕ → ℝ}
include h hw hK hj hN₁ ho hL

/-- **Gates are found with the bonds at smaller scales.** -/
theorem dependsOn_gateTuple : DependsOn
    (· ∈ gateTuple L x y d d' p K C ψ (fun i => χ i ∘ planeBond o (o + m)) j)
    {e | ∃ i, gateScale χ left top K k i (w i) e < j i} := by
  have h₀ : ∀ i, radii K (j i) ≤ K ^ k := fun i => by
    unfold radii
    split_ifs
    exacts [zero_le, Nat.pow_le_pow_right hK (hj i)]
  have h₁ : ∀ {x' j' l : ℕ} {e : ZMod L × ZMod L × Fin 2}, e ∈ rightDisc L x' j' (radii K l) →
      0 < l ∧ radii K l = K ^ l := fun {x' j' l e} he => by
    have h₂ := (mem_box_of_mem_rightDisc he).1.1
    rw [mem_box] at h₂
    rcases l.eq_zero_or_pos with rfl | hl
    · rw [radii, if_pos rfl] at h₂
      omega
    · exact ⟨hl, if_neg hl.ne'⟩
  refine fun t t' ht => propext (exists_congr fun a => forall_congr' fun i => and_congr
    (iff_of_eq (dependsOn_halfGate hK fun e he => ht e ⟨i, ?_⟩))
    (iff_of_eq (dependsOn_halfGate hK fun e he => ht e ⟨i + 1, ?_⟩)))
  · obtain ⟨e, he, rfl⟩ := he
    obtain ⟨h₂, h₃⟩ := h₁ he
    refine gateScale_lt hK h₂ (.inl ⟨_, ?_, rfl⟩)
    have h₄ := (mem_box_of_mem_rightDisc he).1.1
    have h₅ : (edgeFaces L e).1 = (e.1, e.2.1) := by
      obtain ⟨x, y, i⟩ := e
      fin_cases i <;> rfl
    have h₆ := hw.x_eq i
    have h₇ := hw.sub_eq i
    have h₈ := h.le_dist hw i
    have h₉ := h.le_corner hw i ho
    have h₁₀ := pow_pos hK k
    rw [h₃, h₅, mem_box] at h₄
    dsimp only at h₄
    simp only [leftBall, planeBond, Set.mem_ofPred_eq]
    omega
  · obtain ⟨e, he, rfl⟩ := he
    obtain ⟨h₂, h₃⟩ := h₁ he
    refine gateScale_lt hK h₂ (.inr ⟨_, ?_, by rw [add_sub_cancel_right]; rfl⟩)
    have h₄ := (mem_box_of_mem_rightDisc he).1.2
    have h₅ : ∀ e, (edgeFaces L e).1 = (e.1, e.2.1) := fun ⟨x, y, i⟩ => by fin_cases i <;> rfl
    have h₆ := hw.y_eq i
    have h₇ := hw.add_eq i
    have h₈ := h.le_dist hw i
    have h₉ := h.le_corner hw i ho
    have h₁₀ := h₀ (i + 1)
    have h₁₁ := edgeFaces_flipBond ((x i + y i : ℕ) : ZMod L) e
    rw [h₃] at h₁₀
    rw [h₃, mem_box] at h₄
    have h₁₂ := val_natCast_sub (n := x i + y i) (u := (edgeFaces L e).2.1) (by omega) (by omega)
    have h₁₃ := val_natCast_sub (n := x i + y i) (u := (edgeFaces L e).2.2) (by omega) (by omega)
    have h₁₄ := (h₅ _).symm.trans (congrArg Prod.fst h₁₁)
    rw [Prod.fst_swap, Prod.map_snd, flipFace, Prod.mk.injEq] at h₁₄
    simp only [topBall, planeBond, Set.mem_ofPred_eq]
    rw [h₁₄.1, h₁₄.2, h₁₂, h₁₃]
    omega

end IsRoomRing

end Scales

end AdditionalLemmas.RandomBond
