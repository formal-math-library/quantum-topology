import Canon.CobordismGeneral.FramedFunctions.Proofs.Adapted

/-!
# Position above a nondegenerate block

Let the block of the first `m` coordinates of the Hessian be nondegenerate and let `ι` send the
last coordinates to the vectors with these coordinates that the Hessian makes orthogonal to the
first ones.  The pivots of the levels from `m` on are the images under `ι` of the pivots of the
pulled back form, so position from level `m` on is position of the pulled back data.  For a
function this is the passage to its restriction to the graph on which the first `m` partial
derivatives vanish.

## Main definitions

* `CobordismGeneral.FramedFunctions.IsBlockSplitting`: the hypotheses on the block and on `ι`.

## Main results

* `CobordismGeneral.FramedFunctions.IsBlockSplitting.isInPosition_iff`.
-/

open Set

noncomputable section

namespace CobordismGeneral.FramedFunctions

variable {n m r : ℕ}

/-- The block of the first `m` coordinates is nondegenerate and `ι` is the orthogonal lift of the
other `r` coordinates. -/
structure IsBlockSplitting (H : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) (m : ℕ)
    (ι : (Fin r → ℝ) →L[ℝ] (Fin n → ℝ)) : Prop where
  /-- The coordinates are the first `m` and the other `r`. -/
  dim_eq : m + r = n
  /-- The lift has the given last coordinates. -/
  apply_coord : ∀ z (i : Fin r) (j : Fin n), (j : ℕ) = m + i → ι z j = z i
  /-- The lift is orthogonal to the first coordinates. -/
  orthogonal : ∀ z, ∀ v ∈ flag n m, H (ι z) v = 0
  /-- The block is nondegenerate. -/
  regular : ∀ y ∈ flag n m, (∀ v ∈ flag n m, H y v = 0) → y = 0

namespace IsBlockSplitting

variable {H : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ} {ι : (Fin r → ℝ) →L[ℝ] (Fin n → ℝ)}
  {H' : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) →L[ℝ] ℝ}

/-- The lift shifts the flag by `m`. -/
theorem lift_mem_flag_iff (h : IsBlockSplitting H m ι) {j : ℕ} {z : Fin r → ℝ} :
    ι z ∈ flag n (m + j) ↔ z ∈ flag r j := by
  have hn := h.dim_eq
  constructor
  · intro hz i hi
    have hlt : m + (i : ℕ) < n := by omega
    rw [← h.apply_coord z i ⟨m + i, hlt⟩ rfl]
    exact hz _ (by simpa using hi)
  · intro hz i hi
    have hlt : (i : ℕ) - m < r := by omega
    rw [h.apply_coord z ⟨i - m, hlt⟩ i (by simp; omega)]
    exact hz _ (by simp; omega)

/-- A vector is the lift of its last coordinates plus a vector in the first ones. -/
theorem exists_sub_mem_flag (h : IsBlockSplitting H m ι) (u : Fin n → ℝ) :
    ∃ z, u - ι z ∈ flag n m := by
  have hn := h.dim_eq
  refine ⟨fun i ↦ u ⟨m + i, by omega⟩, fun i hi ↦ ?_⟩
  rw [Pi.sub_apply, h.apply_coord _ ⟨i - m, by omega⟩ i (by simp; omega), sub_eq_zero]
  congr 1
  ext
  simp
  omega

/-- Being orthogonal to a level of the flag above the block is read on the pulled back form. -/
theorem forall_mem_flag_iff (h : IsBlockSplitting H m ι)
    (hH : ∀ z w, H' z w = H (ι z) (ι w)) {j : ℕ} {z : Fin r → ℝ} :
    (∀ v ∈ flag n (m + j), H (ι z) v = 0) ↔ ∀ w ∈ flag r j, H' z w = 0 := by
  refine ⟨fun hz w hw ↦ by rw [hH]; exact hz _ (h.lift_mem_flag_iff.2 hw), fun hz v hv ↦ ?_⟩
  obtain ⟨w, hw⟩ := h.exists_sub_mem_flag v
  have hw' : w ∈ flag r j := h.lift_mem_flag_iff.1 <| by
    simpa using (flag n (m + j)).sub_mem hv (flag_mono (Nat.le_add_right m j) hw)
  rw [← sub_add_cancel v (ι w), map_add, h.orthogonal z _ hw, ← hH, hz w hw', add_zero]

/-- The pivots above the block are the lifts of those of the pulled back form. -/
theorem isPivot_iff (h : IsBlockSplitting H m ι) (hH : ∀ z w, H' z w = H (ι z) (ι w)) {j : ℕ}
    {u : Fin n → ℝ} : IsPivot H (m + j) u ↔ ∃ z, u = ι z ∧ IsPivot H' j z := by
  constructor
  · intro hu
    obtain ⟨z, hz⟩ := h.exists_sub_mem_flag u
    have h0 : u = ι z := sub_eq_zero.1 <| h.regular _ hz fun v hv ↦ by
      rw [map_sub, sub_apply, hu.2 v (flag_mono (Nat.le_add_right m j) hv), h.orthogonal z v hv,
        sub_zero]
    subst h0
    exact ⟨z, rfl, h.lift_mem_flag_iff.1 (by simpa [add_assoc] using hu.1),
      (h.forall_mem_flag_iff hH).1 hu.2⟩
  · rintro ⟨z, rfl, hz, hk⟩
    exact ⟨by simpa [add_assoc] using h.lift_mem_flag_iff.2 hz,
      (h.forall_mem_flag_iff hH).2 hk⟩

variable {T : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ}
  {T' : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) →L[ℝ] ℝ}
  {ω : (Fin n → ℝ) →L[ℝ] ℝ} {ω' : (Fin r → ℝ) →L[ℝ] ℝ}

/-- A level above the block is in position exactly when the level of the pulled back data is. -/
theorem isFlagStep_add_iff (h : IsBlockSplitting H m ι) (hH : ∀ z w, H' z w = H (ι z) (ι w))
    (hT : ∀ z, T' z z z = T (ι z) (ι z) (ι z)) (hω : ∀ z, ω' z = ω (ι z)) {j : ℕ} :
    IsFlagStep H T ω (m + j) ↔ IsFlagStep H' T' ω' j := by
  have hzero : ∀ z, ι z = 0 → z = 0 := fun z hz ↦ funext fun i ↦ by
    have hn := h.dim_eq
    have hlt : m + (i : ℕ) < n := by omega
    rw [← h.apply_coord z i ⟨m + i, hlt⟩ rfl, hz]
    rfl
  constructor
  · intro hs
    refine ⟨fun z hz hp hle ↦ ?_, fun z hz hp hk ↦ ?_⟩
    · rw [hω]
      exact hs.1 _ (mt (hzero z) hz) ((h.isPivot_iff hH).2 ⟨z, rfl, hp⟩) (by rwa [← hH])
    · rw [hω, hT]
      exact hs.2 _ (mt (hzero z) hz) ((h.isPivot_iff hH).2 ⟨z, rfl, hp⟩)
        (by simpa [add_assoc] using (h.forall_mem_flag_iff hH).2 hk)
  · intro hs
    refine ⟨fun u hu hp hle ↦ ?_, fun u hu hp hk ↦ ?_⟩
    all_goals obtain ⟨z, rfl, hz⟩ := (h.isPivot_iff hH).1 hp
    · rw [← hω]
      exact hs.1 z (fun h0 ↦ hu (by simp [h0])) hz (by rwa [hH])
    · rw [← hω, ← hT]
      exact hs.2 z (fun h0 ↦ hu (by simp [h0])) hz
        ((h.forall_mem_flag_iff hH).1 (by simpa [add_assoc] using hk))

/-- **Position splits at a nondegenerate block**: the data are in position exactly when the block
is and the pulled back data are. -/
theorem isInPosition_iff (h : IsBlockSplitting H m ι) (hH : ∀ z w, H' z w = H (ι z) (ι w))
    (hT : ∀ z, T' z z z = T (ι z) (ι z) (ι z)) (hω : ∀ z, ω' z = ω (ι z)) :
    IsInPosition H T ω n ↔ IsInPosition H T ω m ∧ IsInPosition H' T' ω' r := by
  have hn := h.dim_eq
  refine ⟨fun hp ↦ ⟨fun j hj ↦ hp j (by omega),
    fun j hj ↦ (h.isFlagStep_add_iff hH hT hω).1 (hp (m + j) (by omega))⟩, fun hp j hj ↦ ?_⟩
  rcases lt_or_ge j m with hjm | hjm
  · exact hp.1 j hjm
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hjm
    exact (h.isFlagStep_add_iff hH hT hω).2 (hp.2 l (by omega))

end IsBlockSplitting

end CobordismGeneral.FramedFunctions
