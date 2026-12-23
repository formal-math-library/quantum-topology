import Canon.FockGoncharov.CanonicalX.Proofs.Duality.AtomicA.Weights

/-!
# Exclusion of the other exponents

Let `l` be an `A`-lamination and `m` an exponent of its canonical function such that the shear of
`m` satisfies the first criterion with the shear of `l`. By the velocity lemma and the sign of
the pairing `m` is the coordinates of `l` minus whole classes of parallel curves. The bundle of
the strands parallel to such a curve is left by a right turn on one side and by a left turn on
the other, and on the segment between these two turns the shear of `m` would be negative. Hence
`m` is the coordinates of `l`.

## Main results

* `eq_coord_of_mem_support`: the exclusion.
* `iaPoly_coeff_of_leftRightNonneg`: the coefficient at such an exponent.
-/

namespace ConjectureProofs.FGDuality

open FockGoncharov FockGoncharov.TrivalentRibbonGraph IA

variable {E : Type*} [Fintype E] [DecidableEq E] {Γ : TrivalentRibbonGraph E}
  (l : ATropicalPoint Γ)

/-- The strand at the distance `δ` from a strand along its oriented edge. -/
def companion (δ : ℤ) (s : (E × Bool) × ℕ) : (E × Bool) × ℕ :=
  (s.1, ((s.2 : ℤ) + δ).toNat)

/-- A shift by `δ` does not change the turns of the curve through the strand. -/
def IsParallelShift (δ : ℤ) (s : (E × Bool) × ℕ) : Prop :=
  ∀ i, ((piece l (l.next^[i] s)).2 < 0 ↔ (piece l (l.next^[i] s)).2 + δ < 0)

variable {l}

/-- The shift can be read from any strand of the curve. -/
theorem IsParallelShift.iterate {δ : ℤ} {s : (E × Bool) × ℕ} (h : IsParallelShift l δ s) (n : ℕ) :
    IsParallelShift l δ (l.next^[n] s) := by
  intro i
  rw [← Function.iterate_add_apply]
  exact h (i + n)

/-- A shift that does not change the turns stays between the strands. -/
theorem IsParallelShift.bounds {δ : ℤ} {s : (E × Bool) × ℕ} (h : IsParallelShift l δ s)
    (hs : s ∈ l.strands) : 0 ≤ (s.2 : ℤ) + δ ∧ (s.2 : ℤ) + δ < l.width s.1 := by
  constructor
  · by_contra hneg
    have key : ∀ i, ((l.next^[i] s).2 : ℤ) + δ < 0 ∧ (piece l (l.next^[i] s)).2 < 0 := by
      have hleft : ∀ i, ((l.next^[i] s).2 : ℤ) + δ < 0 → (piece l (l.next^[i] s)).2 < 0 := by
        intro i hi
        rw [h i]
        simp only [piece]
        omega
      intro i
      induction i with
      | zero => exact ⟨not_le.1 hneg, hleft 0 (not_le.1 hneg)⟩
      | succ i ih =>
        have h1 : ((l.next^[i + 1] s).2 : ℤ) + δ < 0 := by
          rw [Function.iterate_succ_apply', show l.next (l.next^[i] s) =
            (Γ.left (l.next^[i] s).1, (l.next^[i] s).2) from if_pos ((piece_neg_iff l _).1 ih.2)]
          exact ih.1
        exact ⟨h1, hleft _ h1⟩
    obtain ⟨k, hk⟩ := exists_right_turn l s
    exact absurd (key k).2 (not_lt.2 hk)
  · by_contra hge
    have key : ∀ i, (l.width (l.next^[i] s).1 : ℤ) ≤ (l.next^[i] s).2 + δ ∧
        0 ≤ (piece l (l.next^[i] s)).2 := by
      have hright : ∀ i, (l.width (l.next^[i] s).1 : ℤ) ≤ (l.next^[i] s).2 + δ →
          0 ≤ (piece l (l.next^[i] s)).2 := by
        intro i hi
        refine not_lt.1 fun hlt => ?_
        have h1 := (h i).1 hlt
        have h2 : l.width (l.next^[i] s).1 = l.bundle (l.next^[i] s).1 +
            l.bundle (otherEnd (Γ.right (l.next^[i] s).1)) := rfl
        simp only [piece] at h1
        omega
      intro i
      induction i with
      | zero => exact ⟨not_lt.1 hge, hright 0 (not_lt.1 hge)⟩
      | succ i ih =>
        have hmem := (mem_strands l _).1 (iterate_mem_strands l i hs)
        have hR := mt (piece_neg_iff l _).2 (not_lt.2 ih.2)
        have h1 : (l.width (l.next^[i + 1] s).1 : ℤ) ≤ (l.next^[i + 1] s).2 + δ := by
          rw [Function.iterate_succ_apply', show l.next (l.next^[i] s) =
            (Γ.right (l.next^[i] s).1, l.width (Γ.right (l.next^[i] s).1) + (l.next^[i] s).2 -
              l.width (l.next^[i] s).1) from if_neg hR]
          simp only
          have h3 := width_right l (l.next^[i] s).1
          have h4 : l.width (l.next^[i] s).1 = l.bundle (l.next^[i] s).1 +
            l.bundle (otherEnd (Γ.right (l.next^[i] s).1)) := rfl
          have := ih.1
          omega
        exact ⟨h1, hright _ h1⟩
    obtain ⟨k, hk⟩ := exists_left_turn l hs
    exact absurd hk (not_lt.2 (key k).2)

/-- The companion is a strand. -/
theorem IsParallelShift.companion_mem {δ : ℤ} {s : (E × Bool) × ℕ} (h : IsParallelShift l δ s)
    (hs : s ∈ l.strands) : companion δ s ∈ l.strands := by
  obtain ⟨h1, h2⟩ := h.bounds hs
  rw [mem_strands]
  show ((s.2 : ℤ) + δ).toNat < l.width s.1
  omega

/-- The companion follows the strand. -/
theorem IsParallelShift.next_iterate_companion {δ : ℤ} {s : (E × Bool) × ℕ}
    (h : IsParallelShift l δ s) (hs : s ∈ l.strands) (n : ℕ) :
    l.next^[n] (companion δ s) = companion δ (l.next^[n] s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    have hmem := iterate_mem_strands l n hs
    have hb := (h.iterate n).bounds hmem
    have hh : (piece l (l.next^[n] s)).2 < 0 ↔ (piece l (l.next^[n] s)).2 + δ < 0 := h n
    rw [mem_strands] at hmem
    generalize l.next^[n] s = u at hmem hb hh
    obtain ⟨d, j⟩ := u
    simp only [piece] at hh
    simp only at hmem hb
    by_cases hL : j < l.bundle d
    · rw [show l.next (d, j) = (Γ.left d, j) from if_pos hL]
      exact if_pos (show ((j : ℤ) + δ).toNat < l.bundle d by omega)
    · rw [show l.next (d, j) = (Γ.right d, l.width (Γ.right d) + j - l.width d) from if_neg hL]
      refine (if_neg (show ¬ ((j : ℤ) + δ).toNat < l.bundle d by omega)).trans
        (Prod.ext rfl ?_)
      have h3 := width_right l d
      have h4 : l.width d = l.bundle d + l.bundle (otherEnd (Γ.right d)) := rfl
      show l.width (Γ.right d) + ((j : ℤ) + δ).toNat - l.width d =
        (((l.width (Γ.right d) + j - l.width d : ℕ) : ℤ) + δ).toNat
      omega

/-- The companion runs on a curve with the same closed path. -/
theorem IsParallelShift.route_companion {δ : ℤ} {s : (E × Bool) × ℕ}
    (h : IsParallelShift l δ s) (hs : s ∈ l.strands) :
    l.route (companion δ s) = l.route s := by
  obtain ⟨P, hP, hper, hmin⟩ := exists_period l hs
  have h1 : l.next^[P + 1] (companion δ s) = companion δ s := by
    rw [h.next_iterate_companion hs, hper]
  have h2 : ∀ k < P, l.next^[k + 1] (companion δ s) ≠ companion δ s := by
    intro k hk heq
    rw [h.next_iterate_companion hs] at heq
    refine hmin k hk (Prod.ext (Prod.mk.inj heq).1 ?_)
    have h3 := ((h.iterate (k + 1)).bounds (iterate_mem_strands l (k + 1) hs)).1
    have h4 := (h.bounds hs).1
    have h5 := (Prod.mk.inj heq).2
    omega
  rw [route_eq_map l hP h1 h2, route_eq_map l hP hper hmin]
  refine List.map_congr_left fun i _ => ?_
  rw [h.next_iterate_companion hs]
  rfl

/-- **Whole classes of curves cannot be subtracted in a stable chart.** -/
theorem not_leftRightNonneg_sub_edgeTotal {W : (E × Bool) × ℕ → ℤ} (hW : IsCurveWeight l W)
    (hroute : ∀ t ∈ l.strands, ∀ u ∈ l.strands, l.route t = l.route u → W t = W u)
    {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) (hone : 1 ≤ W s) :
    ¬ LeftRightNonneg Γ (shear Γ l.coord) (shear Γ (l.coord - edgeTotal l W)) := by
  intro hstable
  classical
  obtain ⟨P, -, hper, -⟩ := exists_period l hs
  set u : ℕ → ℤ := fun i => (piece l (l.next^[i] s)).2 with hu
  have hmod : ∀ i, u (i % (P + 1)) = u i := fun i => by
    simp only [hu, (show Function.IsPeriodicPt l.next (P + 1) s from hper).iterate_mod_apply]
  have hlt : ∀ i, i % (P + 1) ∈ Finset.range (P + 1) := fun i =>
    Finset.mem_range.2 (Nat.mod_lt _ P.succ_pos)
  obtain ⟨kL, hkL⟩ := exists_left_turn l hs
  obtain ⟨kR, hkR⟩ := exists_right_turn l s
  obtain ⟨k₁, hk₁, hmax⟩ := ((Finset.range (P + 1)).filter fun i => u i < 0).exists_max_image u
    ⟨kL % (P + 1), Finset.mem_filter.2 ⟨hlt kL, (hmod kL).le.trans_lt hkL⟩⟩
  obtain ⟨k₂, hk₂, hmin⟩ := ((Finset.range (P + 1)).filter fun i => 0 ≤ u i).exists_min_image u
    ⟨kR % (P + 1), Finset.mem_filter.2 ⟨hlt kR, hkR.trans_eq (hmod kR).symm⟩⟩
  rw [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
  have hneg : ∀ i, u i < 0 → u i ≤ u k₁ := fun i hi => by
    rw [← hmod i] at hi ⊢
    exact hmax _ (Finset.mem_filter.2 ⟨hlt i, hi⟩)
  have hnonneg : ∀ i, 0 ≤ u i → u k₂ ≤ u i := fun i hi => by
    rw [← hmod i] at hi ⊢
    exact hmin _ (Finset.mem_filter.2 ⟨hlt i, hi⟩)
  have hpar : ∀ δ, -u k₂ ≤ δ → δ < -u k₁ → IsParallelShift l δ s := by
    intro δ h1 h2 i
    constructor
    · intro hi
      have := hneg i hi
      simp only [hu] at this h1 h2 ⊢
      omega
    · intro hi
      by_contra hge
      have := hnonneg i (not_lt.1 hge)
      simp only [hu] at this h1 h2
      omega
  have hWs : ∀ k, W (l.next^[k] s) = W s := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', hW.map_next _ (iterate_mem_strands l k hs), ih]
  have hbig : ∀ k δ, -u k₂ ≤ δ → δ < -u k₁ → 1 ≤ W (companion δ (l.next^[k] s)) := by
    intro k δ h1 h2
    have hp := (hpar δ h1 h2).iterate k
    have hm := iterate_mem_strands l k hs
    rw [hroute _ (hp.companion_mem hm) _ hm (hp.route_companion hm), hWs]
    exact hone
  have hhigh : u k₂ ≤ height l W (l.next^[k₂] s) := by
    obtain ⟨n, hn⟩ : ∃ n, (l.next^[k₂] s).2 = l.bundle (l.next^[k₂] s).1 + n := by
      refine Nat.exists_eq_add_of_le ?_
      have := hk₂.2
      simp only [hu, piece] at this
      omega
    have hv : u k₂ = n := by simp only [hu, piece]; omega
    rw [height, hn, Finset.sum_range_add, bundleTotal, add_sub_cancel_left, hv]
    have hsum := Finset.card_nsmul_le_sum (Finset.range n)
      (fun i => W ((l.next^[k₂] s).1, l.bundle (l.next^[k₂] s).1 + i)) 1 fun i hi => by
        rw [Finset.mem_range] at hi
        have h1 := hbig k₂ ((i : ℤ) - n) (by omega) (by have := hk₁.2; omega)
        simp only [companion, hn] at h1
        rwa [show (((l.bundle (l.next^[k₂] s).1 + n : ℕ) : ℤ) + ((i : ℤ) - n)).toNat =
          l.bundle (l.next^[k₂] s).1 + i by omega] at h1
    simpa using hsum
  have hlow : height l W (l.next^[k₁] s) ≤ u k₁ := by
    obtain ⟨n, hn⟩ : ∃ n, l.bundle (l.next^[k₁] s).1 = (l.next^[k₁] s).2 + n := by
      refine Nat.exists_eq_add_of_le ?_
      have := hk₁.2
      simp only [hu, piece] at this
      omega
    have hv : u k₁ = -(n : ℤ) := by simp only [hu, piece]; omega
    rw [height, bundleTotal, hn, Finset.sum_range_add, sub_add_cancel_left, hv, neg_le_neg_iff]
    have hsum := Finset.card_nsmul_le_sum (Finset.range n)
      (fun i => W ((l.next^[k₁] s).1, (l.next^[k₁] s).2 + i)) 1 fun i hi => by
        rw [Finset.mem_range] at hi
        have h1 := hbig k₁ i (by have := hk₂.2; omega) (by omega)
        simp only [companion] at h1
        rwa [show (((l.next^[k₁] s).2 : ℤ) + (i : ℤ)).toNat = (l.next^[k₁] s).2 + i by omega] at h1
    simpa using hsum
  obtain ⟨m, hm⟩ : ∃ m, k₂ + (P + 1) = m + 1 + k₁ := ⟨k₂ + P - k₁, by omega⟩
  set a := l.next^[k₁] s with ha
  have ham : l.next^[m] (l.next a) = l.next^[k₂] s := by
    rw [ha, ← Function.iterate_succ_apply' l.next, ← Function.iterate_add_apply,
      show m + k₁.succ = k₂ + (P + 1) by omega, Function.iterate_add_apply, hper]
  have ha' : a ∈ l.strands := iterate_mem_strands l k₁ hs
  have hseg : strandCount l (l.next a) (m + 1) ∈ segments l := by
    refine AddSubmonoid.subset_closure ⟨_, next_mem_strands l ha', m, ?_, ?_, rfl⟩
    · rw [isEntryLeft_next_iff]
      exact hk₁.2
    · rw [ham]
      exact hk₂.2
  have h0 := segments_nonneg l hstable hseg
  rw [edgeWeight_strandCount, shear_sub] at h0
  replace h0 : 0 ≤ ∑ i ∈ Finset.range (m + 1),
      (shear Γ l.coord - shear Γ (edgeTotal l W)) (l.next^[i + 1] a).1.1 := h0
  simp only [Pi.sub_apply, Finset.sum_sub_distrib] at h0
  rw [shear_sum_next, sum_shear_edgeTotal hW ha', Function.iterate_succ_apply l.next m a,
    ham] at h0
  have h1 := hk₁.2
  have h2 := hk₂.2
  simp only [hu] at h1 h2 hhigh hlow
  rw [← ha] at h1 hlow
  omega

variable (l)

/-- **Exclusion.** An exponent of the canonical function of `l` whose shear satisfies the first
criterion with the shear of `l` is the coordinates of `l`. -/
theorem eq_coord_of_mem_support {m : E → ℤ}
    (h : LeftRightNonneg Γ (shear Γ m) (shear Γ l.coord))
    (hm : m ∈ (iaPoly l).coeff.support) : m = l.coord := by
  have h1 : 0 ≤ pairing m (shear Γ l.coord) :=
    pairing_nonneg_of_leftRightNonneg (ATropicalPoint.ofCoord m) h
  have h2 := pairing_shear_nonpos l hm
  rw [pairing_comm] at h2
  have h0 : pairing m (shear Γ l.coord) = 0 := le_antisymm h2 h1
  have h3 : LeftRightNonneg Γ (shear Γ l.coord) (shear Γ m) :=
    (leftRightNonneg_iff_rightLeftNonpos Γ _ _).2
      (rightLeftNonpos_of_pairing_eq_zero (ATropicalPoint.ofCoord m) h h0)
  obtain ⟨R, hR, -, hmR⟩ := pairing_shear_eq_zero l hm (by rw [pairing_comm, h0])
  rcases R.eq_empty_or_nonempty with rfl | ⟨r, hr⟩
  · exact funext fun e => by simpa using hmR e
  exfalso
  have hsub : m = l.coord - edgeTotal l (classWeight l R) :=
    funext fun e => by rw [Pi.sub_apply, edgeTotal_classWeight hR, hmR e]
  rw [hsub] at h3
  refine not_leftRightNonneg_sub_edgeTotal (isCurveWeight_classWeight hR)
    (fun t _ u _ htu => by unfold classWeight; rw [htu]) (hR hr) ?_ h3
  obtain ⟨-, hpos, -⟩ := next_iterate_length_route l (hR hr)
  unfold classWeight
  have hnn : ∀ r' i, 0 ≤ (if l.route r = l.route (l.next^[i] r') then (1 : ℤ) else 0) +
      (if l.route r = l.route (srev l (l.next^[i] r')) then 1 else 0) := by
    intro r' i
    split_ifs <;> omega
  refine le_trans ?_ (Finset.single_le_sum
    (fun r' _ => Finset.sum_nonneg fun i _ => hnn r' i) hr)
  refine le_trans ?_ (Finset.single_le_sum (fun i _ => hnn r i) (Finset.mem_range.2 hpos))
  simp only [Function.iterate_zero_apply, if_true]
  split_ifs <;> omega

/-- **The coefficient at a stable exponent is one at the coordinates and zero elsewhere.** -/
theorem iaPoly_coeff_of_leftRightNonneg {m : E → ℤ}
    (h : LeftRightNonneg Γ (shear Γ m) (shear Γ l.coord)) :
    (iaPoly l).coeff m = if m = l.coord then 1 else 0 := by
  split_ifs with hm
  · rw [hm, iaPoly_coeff_coord]
  · exact Finsupp.notMem_support_iff.1 fun hmem => hm (eq_coord_of_mem_support l h hmem)

end ConjectureProofs.FGDuality
