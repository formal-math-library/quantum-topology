import Canon.CobordismSingularities.Proofs.Excision.SplitCoords
import Canon.CobordismSingularities.Structured.Proofs.Extend.Bands

/-!
# The free coordinates at a cone point

At a cone point of codimension `i + 1` the links lie in the coordinates which neither the stratum
of this codimension nor its radial coordinate uses.  The coordinates of the strata `m + 1` among
these are nested, and hold the radial coordinates of the deeper codimensions alone: they give the
product bands of the strata of the links.

## Main definitions

* `CobordismSingularities.Extend.linkSlots k i m`: the free coordinates of the stratum `m + 1`.
* `CobordismSingularities.Extend.linkBandCoords`: their projections and radial coordinates.
* `CobordismSingularities.Extend.linkEmbFin`: a point of a link put in the free coordinates.

## Main results

* `CobordismSingularities.Extend.linkCoord_mem_linkSlots`: what a link puts there.
-/

open HigherBord

noncomputable section

namespace CobordismSingularities.Extend

variable {k i : ℕ}

/-- The coordinates which the link of codimension `i + 1` leaves to the stratum of that
codimension and to its radial direction are exactly those it does not use. -/
theorem mem_range_linkCoord (h : i < k) {p : ℕ} :
    p ∈ Set.range (linkCoord k i) ↔ p ∉ stratumCoords k (i + 1) ∧ p ≠ radialCoord k i := by
  simp only [stratumCoords, radialCoord, Set.mem_ofPred_eq, not_or, not_and]
  constructor
  · rintro ⟨q, rfl⟩
    rcases lt_or_ge q i with hq | hq
    · rw [linkCoord_of_lt hq]
      exact ⟨⟨by omega, fun h' => absurd h' (by omega)⟩, by omega⟩
    · rw [linkCoord_of_le hq, Nat.add_sub_cancel_left]
      exact ⟨⟨by omega, fun _ => not_dvd_linkBody i _⟩, by omega⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rcases lt_or_ge p k with hp | hp
    · refine ⟨p - (k - i), ?_⟩
      rw [linkCoord_of_lt (by omega)]
      omega
    · obtain ⟨q, hq⟩ := Excision.mem_range_linkBody.2 (h2 hp)
      refine ⟨i + q, ?_⟩
      rw [linkCoord_of_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left, hq]
      omega

/-- The coordinates of deeper strata are fewer. -/
theorem stratumCoords_anti {j j' : ℕ} (h : j ≤ j') : stratumCoords k j' ⊆ stratumCoords k j := by
  rintro p (hp | ⟨hp, hd⟩)
  · exact Or.inl (by omega)
  · exact Or.inr ⟨hp, (pow_dvd_pow 2 h).trans hd⟩

/-- The radial coordinate of codimension `m + 1` is not one of the stratum `m + 1`. -/
theorem radialCoord_notMem_stratumCoords {m : ℕ} (h : m < k) :
    radialCoord k m ∉ stratumCoords k (m + 1) := by
  rintro (hp | ⟨hp, -⟩) <;> (unfold radialCoord at hp; omega)

/-- The free coordinates of the stratum `m + 1` at a cone point of codimension `i + 1`. -/
def linkSlots (k i m : ℕ) : Set ℕ :=
  stratumCoords k (m + 1) \ insert (radialCoord k i) (stratumCoords k (i + 1))

/-- A link puts exactly the coordinates of its stratum `m + 1` in its slots. -/
theorem linkCoord_mem_linkSlots (h : i < k) {m : ℕ} (hm : m < i) (p : ℕ) :
    linkCoord k i p ∈ linkSlots k i m ↔ p ∈ stratumCoords i (m + 1) := by
  have hr := (mem_range_linkCoord h).1 ⟨p, rfl⟩
  constructor
  · rintro ⟨hs, -⟩
    rcases lt_or_ge p i with hp | hp
    · rw [linkCoord_of_lt hp] at hs
      rcases hs with hs | ⟨hs, -⟩
      · exact Or.inl (by omega)
      · omega
    · rw [linkCoord_of_le hp] at hs
      rcases hs with hs | ⟨-, hs⟩
      · omega
      · rw [Nat.add_sub_cancel_left] at hs
        refine Or.inr ⟨hp, ?_⟩
        by_cases hd : 2 ^ i ∣ p - i + 1
        · exact (pow_dvd_pow 2 hm).trans hd
        · rwa [linkBody_of_not_dvd hd] at hs
  · exact fun hp => ⟨linkCoord_mem_stratumCoords hm h.le hp,
      fun h' => h'.elim (fun e => hr.2 e) fun e => hr.1 e⟩

/-- The coordinates of the slots lie in the range of the link. -/
theorem linkSlots_subset_range (h : i < k) (m : ℕ) :
    linkSlots k i m ⊆ Set.range (linkCoord k i) := fun _ hp =>
  (mem_range_linkCoord h).2 ⟨fun h' => hp.2 (Or.inr h'), fun h' => hp.2 (Or.inl h')⟩

open scoped Classical in
/-- Keeping the coordinates of a set and deleting the others. -/
def keepCoords (N : ℕ) (A : Set ℕ) : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  ContinuousLinearMap.pi fun p =>
    if (p : ℕ) ∈ A then ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) p else 0

open scoped Classical in
/-- The kept coordinates. -/
theorem keepCoords_apply (N : ℕ) (A : Set ℕ) (e : Fin N → ℝ) (p : Fin N) :
    keepCoords N A e p = if (p : ℕ) ∈ A then e p else 0 := by
  simp only [keepCoords, ContinuousLinearMap.pi_apply]
  split_ifs <;> rfl

/-- Keeping coordinates in `ℝ^∞`. -/
theorem extendZero_keepCoords (N : ℕ) (A : Set ℕ) (e : Fin N → ℝ) :
    extendZero N (keepCoords N A e) = A.indicator (extendZero N e) := by
  classical
  funext p
  simp only [extendZero, Set.indicator_apply, keepCoords_apply]
  split_ifs <;> rfl

/-- The radial coordinate of codimension `m + 1`, zero when it is not there. -/
def radialFunctional (N k m : ℕ) : (Fin N → ℝ) →L[ℝ] ℝ :=
  if h : radialCoord k m < N then
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) ⟨radialCoord k m, h⟩
  else 0

/-- The radial coordinate in `ℝ^∞`. -/
theorem radialFunctional_apply (N k m : ℕ) (e : Fin N → ℝ) :
    radialFunctional N k m e = extendZero N e (radialCoord k m) := by
  unfold radialFunctional extendZero
  split_ifs <;> rfl

/-- The product bands at a cone point of codimension `i + 1`: the projections onto the free
coordinates of the deeper strata and the radial coordinates. -/
def linkBandCoords (N : ℕ) (h : i < k) : BandCoords (Fin N → ℝ) i where
  proj m := keepCoords N (linkSlots k i m)
  radial m := radialFunctional N k m
  proj_proj {m m'} hm x := by
    have hsub : linkSlots k i m' ⊆ linkSlots k i m := fun p hp =>
      ⟨stratumCoords_anti (Nat.succ_le_succ hm) hp.1, hp.2⟩
    constructor <;> apply extendZero_injective N <;>
      simp only [extendZero_keepCoords, Set.indicator_indicator]
    · rw [Set.inter_eq_left.2 hsub]
    · rw [Set.inter_eq_right.2 hsub]
  radial_proj {m m'} x := by
    classical
    rw [radialFunctional_apply, extendZero_keepCoords, Set.indicator_apply, radialFunctional_apply]
    have hm' := m'.isLt
    have hiff : radialCoord k (m' : ℕ) ∈ linkSlots k i m ↔ m < m' := by
      simp only [linkSlots, stratumCoords, radialCoord, Set.mem_sdiff, Set.mem_insert_iff,
        Set.mem_ofPred_eq, not_or, not_and, Fin.lt_def]
      constructor
      · rintro ⟨h1 | ⟨h1, -⟩, -⟩ <;> omega
      · intro h1
        exact ⟨Or.inl (by omega), by omega, by omega, fun h2 => absurd h2 (by omega)⟩
    simp only [hiff]

/-- A point of a link in `ℝ^M` put in the free coordinates. -/
def linkEmbFin (M N k i : ℕ) : (Fin M → ℝ) →L[ℝ] (Fin N → ℝ) :=
  ContinuousLinearMap.pi fun q => ∑ p : Fin M, if linkCoord k i (p : ℕ) = (q : ℕ) then
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M => ℝ) p else 0

/-- The coordinates of a point of the free coordinates read by a link in `ℝ^M`. -/
def linkReadFin (M N k i : ℕ) : (Fin N → ℝ) →L[ℝ] (Fin M → ℝ) :=
  ContinuousLinearMap.pi fun p => if h : linkCoord k i (p : ℕ) < N then
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) ⟨linkCoord k i p, h⟩ else 0

variable {M N : ℕ}

/-- When there is room it is the move of the coordinates of a link. -/
theorem extendZero_linkEmbFin (h : i ≤ k) (hM : ∀ p < M, linkCoord k i p < N) (e : Fin M → ℝ) :
    extendZero N (linkEmbFin M N k i e) = linkEmb k i (extendZero M e) := by
  funext q
  by_cases hq : ∃ p, linkCoord k i p = q
  · obtain ⟨p, rfl⟩ := hq
    rw [linkEmb_apply_linkCoord h]
    by_cases hp : p < M
    · simp only [extendZero, dif_pos (hM p hp), dif_pos hp, linkEmbFin,
        ContinuousLinearMap.pi_apply, sum_apply]
      rw [Finset.sum_eq_single_of_mem (⟨p, hp⟩ : Fin M) (Finset.mem_univ _)]
      · simp
      · intro p' _ hne
        rw [if_neg fun he => hne (Fin.ext (linkCoord_injective h he))]
        rfl
    · rw [extendZero, extendZero, dif_neg hp]
      split_ifs with hlt
      · simp only [linkEmbFin, ContinuousLinearMap.pi_apply, sum_apply]
        refine Finset.sum_eq_zero fun p' _ => ?_
        rw [if_neg fun he => hp ((show (p' : ℕ) = p from linkCoord_injective h he) ▸ p'.isLt)]
        rfl
      · rfl
  · rw [linkEmb_eq_zero fun p hp => hq ⟨p, hp⟩, extendZero]
    split_ifs with hlt
    · simp only [linkEmbFin, ContinuousLinearMap.pi_apply, sum_apply]
      refine Finset.sum_eq_zero fun p' _ => ?_
      rw [if_neg fun he => hq ⟨p', he⟩]
      rfl
    · rfl

/-- Reading undoes putting. -/
theorem linkReadFin_linkEmbFin (h : i ≤ k) (hM : ∀ p < M, linkCoord k i p < N)
    (e : Fin M → ℝ) : linkReadFin M N k i (linkEmbFin M N k i e) = e := by
  funext p
  have h1 := congrFun (extendZero_linkEmbFin h hM e) (linkCoord k i p)
  rw [linkEmb_apply_linkCoord h] at h1
  simp only [extendZero, dif_pos (hM p p.isLt), dif_pos p.isLt] at h1
  simpa [linkReadFin, hM p p.isLt] using h1

/-- A difference moved is the difference of the moved. -/
theorem linkEmb_sub (h : i ≤ k) (v w : ℕ → ℝ) :
    linkEmb k i (v - w) = linkEmb k i v - linkEmb k i w := by
  rw [eq_sub_iff_add_eq, ← linkEmb_add h, sub_add_cancel]

/-- The slots of a moved point are the moved coordinates of the stratum. -/
theorem indicator_linkSlots_linkEmb (h : i < k) {m : ℕ} (hm : m < i) (v : ℕ → ℝ) :
    (linkSlots k i m).indicator (linkEmb k i v) =
      linkEmb k i ((stratumCoords i (m + 1)).indicator v) := by
  classical
  funext q
  by_cases hq : ∃ p, linkCoord k i p = q
  · obtain ⟨p, rfl⟩ := hq
    rw [Set.indicator_apply, linkEmb_apply_linkCoord h.le, linkEmb_apply_linkCoord h.le,
      Set.indicator_apply]
    simp only [linkCoord_mem_linkSlots h hm]
  · rw [Set.indicator_apply, linkEmb_eq_zero fun p hp => hq ⟨p, hp⟩,
      linkEmb_eq_zero fun p hp => hq ⟨p, hp⟩]
    split_ifs <;> rfl

end CobordismSingularities.Extend
