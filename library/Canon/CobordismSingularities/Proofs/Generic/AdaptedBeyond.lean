import Canon.CobordismSingularities.Proofs.Generic.AdaptedCoordinates

/-!
# Adapted coordinates beyond the collars

Off the plateaus the adapted coordinates determine a point: the weights at a position only depend
on the radials before it, and a radial with its own switch grows strictly.  So two points of
strata whose higher radials are beyond the widths and whose adapted coordinates agree are one
point of one stratum.

## Main results

* `CobordismSingularities.Generic.eq_of_adapted_eq`: injectivity off the plateaus.
* `CobordismSingularities.Generic.eq_of_adapted_eq_of_beyond`: points beyond the collars.
-/

open Set

noncomputable section

namespace CobordismSingularities.Generic

variable {k : ℕ} {d e : ℕ → ℝ} {x x' : ℕ → ℝ} {S S' : Set ℕ}

/-- A position with positive weights and the same earlier radials determines the value there. -/
theorem apply_eq_of_adapted_eq (hd : ∀ i ∈ Finset.Icc 1 k, 0 < d i) {p : ℕ}
    (hw : ∀ i ∈ Finset.Icc 1 k, 0 < weight k d e x p i) (hlt : ∀ q, q < p → x' q = x q)
    (h : adapted k d e x p = adapted k d e x' p) : x p = x' p := by
  rw [adapted_eq_coweight_mul (x := x) (x' := x) fun _ _ _ ↦ rfl,
    adapted_eq_coweight_mul (x := x) (x' := x') fun q hq _ ↦ hlt q hq] at h
  have hown := mul_left_cancel₀ (coweight_pos hw).ne' h
  by_cases hp : p < k
  · have hi : k - p ∈ Finset.Icc 1 k := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    have hx := lt_of_weight_pos hd hp hw
    simp only [ownValue, if_pos hp] at hown
    have hs := switch_pos (hd _ hi) hx
    have hx' : d (k - p) < x' p := by
      by_contra hle
      rw [switch_of_le (hd _ hi) (not_lt.1 hle), mul_zero] at hown
      exact (mul_pos ((hd _ hi).trans hx) hs).ne' hown
    have key : ∀ {r r' : ℝ}, d (k - p) < r → r < r' →
        r * switch (d (k - p)) r < r' * switch (d (k - p)) r' := fun {r r'} hr hrr' ↦
      mul_lt_mul hrr' (monotone_switch (hd _ hi) hrr'.le) (switch_pos (hd _ hi) hr)
        (((hd _ hi).trans hr).trans hrr').le
    rcases lt_trichotomy (x p) (x' p) with hlt' | heq | hgt
    · exact absurd hown (key hx hlt').ne
    · exact heq
    · exact absurd hown (key hx' hgt).ne'
  · simpa [ownValue, hp] using hown

/-- **Off the plateaus the adapted coordinates determine the point.** -/
theorem eq_of_adapted_eq (hd : ∀ i ∈ Finset.Icc 1 k, 0 < d i) (hx : x ∈ offPlateau k d e S)
    (hx' : x' ∈ offPlateau k d e S') (h : adapted k d e x = adapted k d e x') : x = x' := by
  funext p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    by_cases hp : p ∈ S
    · exact apply_eq_of_adapted_eq hd (hx.2 p hp) (fun q hq ↦ (ih q hq).symm) (congrFun h p)
    by_cases hp' : p ∈ S'
    · exact (apply_eq_of_adapted_eq hd (hx'.2 p hp') (fun q hq ↦ ih q hq)
        (congrFun h.symm p)).symm
    · rw [hx.1 p hp, hx'.1 p hp']

/-- A point of a stratum whose higher radials are beyond the widths is off the plateaus. -/
theorem mem_offPlateau_of_beyond (hd : ∀ i ∈ Finset.Icc 1 k, 0 < d i) {j : ℕ}
    (hsupp : ∀ p, ¬InLevel k j p → x p = 0)
    (hbeyond : ∀ i, j < i → i ≤ k → d i < x (k - i)) :
    x ∈ offPlateau k d d {p | InLevel k j p} := by
  refine ⟨hsupp, fun p hp i hi ↦ ?_⟩
  obtain ⟨hi₁, hik⟩ := Finset.mem_Icc.1 hi
  have hpos : j < i → 0 < switch (d i) (x (k - i)) := fun hji ↦
    switch_pos (hd i hi) (hbeyond i hji hik)
  unfold weight
  by_cases hpi : p = k - i
  · rw [if_pos hpi]
    subst hpi
    refine hpos ?_
    rcases hp with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
  rw [if_neg hpi]
  split
  · exact one_pos
  · next hin => exact hpos (lt_of_not_ge fun hle ↦ hin (InLevel.mono hp hle))

/-- **Beyond the collars.** Points of strata whose higher radials are beyond the widths, with equal
adapted coordinates, are in one stratum and equal. -/
theorem eq_of_adapted_eq_of_beyond (hd : ∀ i ∈ Finset.Icc 1 k, 0 < d i) {j j' : ℕ} (hj : j ≤ k)
    (hj' : j' ≤ k) (hsupp : ∀ p, ¬InLevel k j p → x p = 0)
    (hsupp' : ∀ p, ¬InLevel k j' p → x' p = 0)
    (hbeyond : ∀ i, j < i → i ≤ k → d i < x (k - i))
    (hbeyond' : ∀ i, j' < i → i ≤ k → d i < x' (k - i))
    (h : adapted k d d x = adapted k d d x') : j = j' ∧ x = x' := by
  obtain rfl := eq_of_adapted_eq hd (mem_offPlateau_of_beyond hd hsupp hbeyond)
    (mem_offPlateau_of_beyond hd hsupp' hbeyond') h
  refine ⟨?_, rfl⟩
  have key : ∀ {j j' : ℕ}, j' ≤ k → (∀ p, ¬InLevel k j' p → x p = 0) →
      (∀ i, j < i → i ≤ k → d i < x (k - i)) → j' ≤ j := fun {j j'} hj' hs hb ↦ by
    by_contra hlt
    have h0 := hs (k - j') (by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> omega)
    have h1 := hb j' (by omega) hj'
    rw [h0] at h1
    exact (hd j' (Finset.mem_Icc.2 ⟨by omega, hj'⟩)).not_gt h1
  exact le_antisymm (key hj hsupp hbeyond') (key hj' hsupp' hbeyond)

end CobordismSingularities.Generic
