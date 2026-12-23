import Canon.CobordismSingularities.Proofs.Excision.CollarParts

/-!
# Doubling the coordinates of the top stratum

In length `k + 1` the body coordinates `q` of the stratum of codimension `k + 1`, those with
`2 ^ (k + 1) ∣ q + 1`, are moved linearly to those of twice their index.  At every time the map
is injective; it changes no other coordinate, so it keeps the radial coordinates, the supports of
the strata and the coordinates of all links, and it commutes with folding into the orthants.

## Main definitions

* `CobordismSingularities.Excision.doubleTop k u`: the map at the time `u`.

## Main results

* `CobordismSingularities.Excision.doubleTop_of_notMem`, `doubleTop_linkEmb`, `doubleTop_fold`.
-/

open Set

noncomputable section

namespace CobordismSingularities.Excision

variable (k : ℕ)

/-- The coordinate of half the index. -/
def halfTop (p : ℕ) : ℕ := k + 1 + ((p - (k + 1) + 1) / 2 - 1)

open Classical in
/-- The coordinates of the top stratum moved part of the way, by `u`, to those of twice their
index; the others stay. -/
def doubleTop (u : ℝ) : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
  LinearMap.pi fun p ↦ if p ∈ stratumCoords (k + 1) (k + 1) then
    (1 - u) • LinearMap.proj p +
      (if p ∈ oddCollarCoords k then 0 else u • LinearMap.proj (halfTop k p))
  else LinearMap.proj p

variable {k}

/-- The top coordinates are body coordinates. -/
theorem le_of_mem_top {p : ℕ} (hp : p ∈ stratumCoords (k + 1) (k + 1)) : k + 1 ≤ p := by
  rcases hp with hp | hp
  · omega
  · exact hp.1

/-- The other coordinates are kept. -/
theorem doubleTop_of_notMem (u : ℝ) (v : ℕ → ℝ) {p : ℕ}
    (hp : p ∉ stratumCoords (k + 1) (k + 1)) : doubleTop k u v p = v p := by
  simp [doubleTop, hp]

/-- An even top coordinate is a combination of itself and the one of half its index. -/
theorem doubleTop_even (u : ℝ) (v : ℕ → ℝ) {p : ℕ} (hp : p ∈ stratumCoords (k + 1) (k + 1))
    (he : p ∉ oddCollarCoords k) :
    doubleTop k u v p = (1 - u) * v p + u * v (halfTop k p) := by
  simp [doubleTop, hp, he]

/-- An odd top coordinate shrinks. -/
theorem doubleTop_odd (u : ℝ) (v : ℕ → ℝ) {p : ℕ} (hp : p ∈ oddCollarCoords k) :
    doubleTop k u v p = (1 - u) * v p := by
  simp [doubleTop, hp.1, hp]

/-- At the start nothing moves. -/
theorem doubleTop_zero (v : ℕ → ℝ) : doubleTop k 0 v = v := by
  funext p
  by_cases hp : p ∈ stratumCoords (k + 1) (k + 1)
  · by_cases ho : p ∈ oddCollarCoords k
    · simp [doubleTop_odd 0 v ho]
    · simp [doubleTop_even 0 v hp ho]
  · exact doubleTop_of_notMem 0 v hp

/-- The coordinate of half an even index is a top coordinate before it. -/
theorem halfTop_spec {p : ℕ} (hp : p ∈ stratumCoords (k + 1) (k + 1))
    (he : p ∉ oddCollarCoords k) :
    halfTop k p ∈ stratumCoords (k + 1) (k + 1) ∧ halfTop k p < p ∧
      p + 1 ≤ 2 * (halfTop k p + 1) := by
  have hle := le_of_mem_top hp
  have hdvd : 2 ^ (k + 2) ∣ p - (k + 1) + 1 := not_not.1 fun h ↦ he ⟨hp, h⟩
  obtain ⟨c, hc⟩ := hdvd
  have hsucc : p - (k + 1) + 1 = 2 * (2 ^ (k + 1) * c) := by rw [hc, pow_succ]; ring
  have hc0 : 0 < 2 ^ (k + 1) * c := by omega
  have hhalf : halfTop k p = k + 1 + (2 ^ (k + 1) * c - 1) := by
    rw [halfTop, hsucc, Nat.mul_div_cancel_left _ two_pos]
  refine ⟨Or.inr ⟨by omega, ?_⟩, by omega, by omega⟩
  rw [hhalf, show k + 1 + (2 ^ (k + 1) * c - 1) - (k + 1) + 1 = 2 ^ (k + 1) * c by omega]
  exact dvd_mul_right _ _

/-- A top coordinate has one of twice its index. -/
theorem exists_doublePreimage {p : ℕ} (hp : p ∈ stratumCoords (k + 1) (k + 1)) :
    ∃ q ∈ stratumCoords (k + 1) (k + 1), q ∉ oddCollarCoords k ∧ halfTop k q = p := by
  have hle := le_of_mem_top hp
  have hdvd : 2 ^ (k + 1) ∣ p - (k + 1) + 1 := by
    rcases hp with hp | hp
    · omega
    · exact hp.2
  have hq : k + 1 + (2 * (p - (k + 1) + 1) - 1) - (k + 1) + 1 = 2 * (p - (k + 1) + 1) := by omega
  have he : 2 ^ (k + 2) ∣ 2 * (p - (k + 1) + 1) := by
    rw [pow_succ, mul_comm]
    exact mul_dvd_mul_left 2 hdvd
  refine ⟨k + 1 + (2 * (p - (k + 1) + 1) - 1), Or.inr ⟨by omega, ?_⟩, fun h ↦ h.2 ?_, ?_⟩
  · exact hq.symm ▸ dvd_mul_of_dvd_right hdvd 2
  · exact hq.symm ▸ he
  · rw [halfTop, hq]
    omega

/-- At every time the map is injective. -/
theorem injective_doubleTop (u : ℝ) : Function.Injective (doubleTop k u) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ funext fun p ↦ ?_
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    have h := congrFun hv p
    by_cases hp : p ∈ stratumCoords (k + 1) (k + 1)
    · rcases eq_or_ne u 1 with rfl | hu
      · obtain ⟨q, hq, hqe, hqp⟩ := exists_doublePreimage hp
        simpa [doubleTop_even 1 v hq hqe, hqp] using congrFun hv q
      · have hu' : (1 - u) ≠ 0 := sub_ne_zero.2 hu.symm
        by_cases ho : p ∈ oddCollarCoords k
        · simpa [doubleTop_odd u v ho, hu'] using h
        · have h2 := ih _ (halfTop_spec hp ho).2.1
          simp only [Pi.zero_apply] at h2
          simpa [doubleTop_even u v hp ho, h2, hu'] using h
    · simpa [doubleTop_of_notMem u v hp] using h

/-- Sequences which agree at the top coordinates go to such sequences. -/
theorem doubleTop_congr (u : ℝ) {v w : ℕ → ℝ}
    (h : ∀ p ∈ stratumCoords (k + 1) (k + 1), v p = w p) {p : ℕ}
    (hp : p ∈ stratumCoords (k + 1) (k + 1)) : doubleTop k u v p = doubleTop k u w p := by
  by_cases ho : p ∈ oddCollarCoords k
  · simp [doubleTop_odd u _ ho, h p hp]
  · simp [doubleTop_even u _ hp ho, h p hp, h _ (halfTop_spec hp ho).1]

/-- A sequence vanishing at the top coordinates is kept. -/
theorem doubleTop_eq_self (u : ℝ) {v : ℕ → ℝ}
    (h : ∀ p ∈ stratumCoords (k + 1) (k + 1), v p = 0) : doubleTop k u v = v := by
  funext p
  by_cases hp : p ∈ stratumCoords (k + 1) (k + 1)
  · rw [doubleTop_congr u (w := 0) h hp, map_zero, h p hp]
    rfl
  · exact doubleTop_of_notMem u v hp

/-- Sets of coordinates which contain the top ones are kept. -/
theorem doubleTop_support (u : ℝ) {S : Set ℕ} (hS : stratumCoords (k + 1) (k + 1) ⊆ S)
    {v : ℕ → ℝ} (h : ∀ p ∉ S, v p = 0) : ∀ p ∉ S, doubleTop k u v p = 0 := fun p hp ↦
  (doubleTop_of_notMem u v fun ht ↦ hp (hS ht)).trans (h p hp)

/-- The top coordinates are among those of every stratum. -/
theorem top_subset_stratumCoords {j : ℕ} (hj : j ≤ k + 1) :
    stratumCoords (k + 1) (k + 1) ⊆ stratumCoords (k + 1) j := fun p hp ↦ by
  refine Or.inr ⟨le_of_mem_top hp, ?_⟩
  rcases hp with hp | hp
  · omega
  · exact (pow_dvd_pow 2 hj).trans hp.2

/-- The coordinates of a link are not top coordinates. -/
theorem linkCoord_notMem_top {i : ℕ} (hi : i ≤ k) (p : ℕ) :
    linkCoord (k + 1) i p ∉ stratumCoords (k + 1) (k + 1) := by
  intro hp
  have hle := le_of_mem_top hp
  rcases lt_or_ge p i with hpi | hpi
  · simp only [linkCoord, if_pos hpi] at hle
    omega
  simp only [linkCoord, if_neg (not_lt.2 hpi)] at hp
  have hdvd : 2 ^ (i + 1) ∣ linkBody i (p - i) + 1 := by
    rcases hp with hp | hp
    · omega
    · rw [Nat.add_sub_cancel_left] at hp
      exact (pow_dvd_pow 2 (by omega)).trans hp.2
  unfold linkBody at hdvd
  split_ifs at hdvd with h
  · obtain ⟨a, ha⟩ := h
    have hpos := Nat.two_pow_pos i
    have ha0 : 0 < a := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at ha
    rw [ha, Nat.mul_div_cancel_left _ hpos] at hdvd
    have hm : 0 < 2 ^ i * (2 * a - 1) := Nat.mul_pos hpos (by omega)
    rw [Nat.sub_add_cancel hm, pow_succ] at hdvd
    have := Nat.dvd_of_mul_dvd_mul_left hpos hdvd
    omega
  · exact h ((pow_dvd_pow 2 (Nat.le_succ i)).trans hdvd)

/-- The coordinates of links are kept. -/
theorem doubleTop_linkEmb (u : ℝ) {i : ℕ} (hi : i ≤ k) (v : ℕ → ℝ) :
    doubleTop k u (linkEmb (k + 1) i v) = linkEmb (k + 1) i v := by
  refine doubleTop_eq_self u fun p hp ↦ Function.extend_apply' _ _ _ ?_
  rintro ⟨q, rfl⟩
  exact linkCoord_notMem_top hi q hp

/-- The radial coordinates are kept. -/
theorem doubleTop_single (u : ℝ) {q : ℕ} (hq : q < k + 1) (a : ℝ) :
    doubleTop k u (Pi.single q a) = Pi.single q a :=
  doubleTop_eq_self u fun p hp ↦ Pi.single_eq_of_ne (by have := le_of_mem_top hp; omega) _

/-- The map commutes with folding radial coordinates. -/
theorem doubleTop_fold (u : ℝ) {c : ℕ} (hc : c ≤ k + 1) (v : ℕ → ℝ) :
    doubleTop k u (fold c v) = fold c (doubleTop k u v) := by
  funext p
  by_cases hp : p ∈ stratumCoords (k + 1) (k + 1)
  · have hfold : ∀ q ∈ stratumCoords (k + 1) (k + 1), ∀ w : ℕ → ℝ, fold c w q = w q :=
      fun q hq w ↦ if_neg (by have := le_of_mem_top hq; omega)
    rw [doubleTop_congr u (fun q hq ↦ hfold q hq v) hp, hfold p hp]
  · rw [doubleTop_of_notMem u _ hp]
    simp only [fold, doubleTop_of_notMem u v hp]

/-- Sequences with `N` coordinates go to sequences with `2 N + k + 1`. -/
theorem doubleTop_bound (u : ℝ) {N : ℕ} {v : ℕ → ℝ} (hv : ∀ j, N ≤ j → v j = 0) {j : ℕ}
    (hj : 2 * N + k + 1 ≤ j) : doubleTop k u v j = 0 := by
  by_cases hp : j ∈ stratumCoords (k + 1) (k + 1)
  · by_cases ho : j ∈ oddCollarCoords k
    · simp [doubleTop_odd u v ho, hv j (by omega)]
    · have := (halfTop_spec hp ho).2.2
      simp [doubleTop_even u v hp ho, hv j (by omega), hv _ (show N ≤ halfTop k j by omega)]
  · rw [doubleTop_of_notMem u v hp]
    exact hv j (by omega)

/-- The map depends continuously on the time and the sequence. -/
theorem continuous_doubleTop :
    Continuous fun q : ℝ × (ℕ → ℝ) ↦ doubleTop k q.1 q.2 := by
  refine continuous_pi fun p ↦ ?_
  by_cases hp : p ∈ stratumCoords (k + 1) (k + 1)
  · by_cases ho : p ∈ oddCollarCoords k
    · simp only [doubleTop_odd _ _ ho]
      fun_prop
    · simp only [doubleTop_even _ _ hp ho]
      fun_prop
  · simp only [doubleTop_of_notMem _ _ hp]
    fun_prop

end CobordismSingularities.Excision
