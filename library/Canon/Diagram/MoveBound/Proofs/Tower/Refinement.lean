/-
Polygons with the same image are joined by few slides.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.CornerPass
import Canon.Diagram.MoveBound.Proofs.Tower.Image
import Mathlib.Algebra.BigOperators.Fin

/-!
# Slides between polygons with the same image

Polygons with more vertices than the polygons whose image they have, and with the same image, are
joined by a polynomial number of slides.  Both are polygons through places that contain all
corners.  Of two systems of places the pointwise least contains all corners as well, and any
greater one descends to it: some vertex off the corners can go down, or some corner can be passed
by the vertex after it.

## Main results

* `LowDimensionalTopology.Tower.exists_places_of_isImage`: polygons with the same image, as places.
* `LowDimensionalTopology.Tower.slidesWithin_descend`: descending to smaller places.
* `LowDimensionalTopology.Tower.exists_slides_of_isImage`: the slides.
-/

open Set Reidemeister Function

noncomputable section

namespace LowDimensionalTopology.Tower

variable {k m m' : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {v : Fin k × ZMod m → E} {P R : Fin k → ℤ → ℝ} {p : ℤ → ℝ}

/-- Every component has a corner. -/
theorem exists_isCorner [NeZero m] (hv : IsEmbedded (cyclicNext (Fin k) m) v) (i : Fin k) :
    ∃ x, IsCorner v i x := by
  by_contra h
  push Not at h
  have hray : ∀ n ∈ Finset.range m, ∃ t > 0, stepVec v i n = (t : ℝ) • stepVec v i 0 := by
    intro n _
    have h1 := sameRay_of_not_isCorner hv (i := i) 0 n fun l _ _ => h _
    rw [zero_add] at h1
    obtain ⟨t, ht, e⟩ := h1.exists_pos_left (stepVec_ne_zero hv i _) (stepVec_ne_zero hv i _)
    exact ⟨t, ht, e.symm⟩
  choose! t ht he using hray
  have hzero : ∑ n ∈ Finset.range m, stepVec v i (n : ℤ) = 0 := by
    have := Finset.sum_range_sub (fun n : ℕ => v (i, (n : ZMod m))) m
    simpa [stepVec] using this
  rw [Finset.sum_congr rfl he, ← Finset.sum_smul] at hzero
  rcases smul_eq_zero.1 hzero with h0 | h0
  · exact (Finset.sum_pos ht ⟨0, Finset.mem_range.2 (NeZero.pos m)⟩).ne' h0
  · exact stepVec_ne_zero hv i 0 h0

/-- With more vertices than edges below, some vertex is off the corners. -/
theorem exists_not_isCorner (hp : IsPlaces m m' p) (hm : m < m') (i : Fin k) :
    ∃ j, ¬ IsCorner v i (p j) := by
  by_contra h
  push Not at h
  have hint : ∀ j, ((⌊p j⌋ : ℤ) : ℝ) = p j := fun j => by
    obtain ⟨n, hn, -⟩ := h j
    rw [hn, Int.floor_intCast]
  have hstep : ∀ N : ℕ, ⌊p 0⌋ + N ≤ ⌊p N⌋ := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have h1 := hp.strictMono (show (N : ℤ) < (N + 1 : ℕ) by push_cast; omega)
      have h2 : ⌊p N⌋ < ⌊p (N + 1 : ℕ)⌋ :=
        Int.cast_lt (R := ℝ) |>.1 (by rw [hint, hint]; exact h1)
      push_cast at *
      omega
  have h1 := hstep m'
  have h2 := hp.add_period 0
  rw [zero_add, ← hint, ← hint 0] at h2
  have h3 : (⌊p m'⌋ : ℤ) = ⌊p 0⌋ + m := by exact_mod_cast h2
  omega

/-- How far the places `P` are above the places `R`: the integers passed and the vertices not yet
in place, in one period. -/
def descent (m' : ℕ) (P R : Fin k → ℤ → ℝ) : ℕ :=
  ∑ a : Fin k × Fin m', ((⌊P a.1 (a.2 : ℕ)⌋ - ⌊R a.1 (a.2 : ℕ)⌋).toNat +
    if P a.1 (a.2 : ℕ) = R a.1 (a.2 : ℕ) then 0 else 1)

/-- The summand of the descent at a vertex is that of each of its copies. -/
theorem descentTerm_add_mul {q : ℤ → ℝ} (hp : IsPlaces m m' p) (hq : IsPlaces m m' q) (j z : ℤ) :
    ((⌊p (j + z * m')⌋ - ⌊q (j + z * m')⌋).toNat +
      if p (j + z * m') = q (j + z * m') then 0 else 1) =
    (⌊p j⌋ - ⌊q j⌋).toNat + if p j = q j then 0 else 1 := by
  have e : ∀ x : ℝ, ⌊x + (z : ℝ) * m⌋ = ⌊x⌋ + z * m := fun x => by
    rw [← Int.floor_add_intCast, Int.cast_mul, Int.cast_natCast]
  rw [hp.add_mul, hq.add_mul, e, e, add_sub_add_right_eq_sub]
  congr 1
  simp only [add_left_inj]

/-- Going down somewhere diminishes the descent. -/
theorem descent_lt [NeZero m'] {P' : Fin k → ℤ → ℝ} (hP : ∀ i, IsPlaces m m' (P i))
    (hP' : ∀ i, IsPlaces m m' (P' i)) (hR : ∀ i, IsPlaces m m' (R i))
    (hle : ∀ i j, P' i j ≤ P i j) (hRP' : ∀ i j, R i j ≤ P' i j) {i : Fin k} {j : ℤ}
    (hlt : (P' i j = R i j ∧ P i j ≠ R i j) ∨
      (⌊R i j⌋ ≤ ⌊P' i j⌋ ∧ ⌊P' i j⌋ < ⌊P i j⌋ ∧ P i j ≠ R i j)) :
    descent m' P' R < descent m' P R := by
  have hterm : ∀ l n, ((⌊P' l n⌋ - ⌊R l n⌋).toNat + if P' l n = R l n then 0 else 1) ≤
      (⌊P l n⌋ - ⌊R l n⌋).toNat + if P l n = R l n then 0 else 1 := fun l n => by
    have h1 := Int.floor_le_floor (hle l n)
    by_cases he : P l n = R l n
    · have : P' l n = R l n := le_antisymm (he ▸ hle l n) (hRP' l n)
      simp [he, this]
    · rw [if_neg he]
      split_ifs <;> omega
  have hm' : (0 : ℤ) < m' := by exact_mod_cast NeZero.pos m'
  have h0 := Int.emod_nonneg j hm'.ne'
  have h1 := Int.emod_lt_of_pos j hm'
  refine Finset.sum_lt_sum (fun a _ => hterm _ _)
    ⟨(i, ⟨(j % m').toNat, by omega⟩), Finset.mem_univ _, ?_⟩
  have e : (((j % m').toNat : ℕ) : ℤ) = j + -(j / m') * m' := by
    rw [Int.toNat_of_nonneg h0]
    linarith [Int.emod_add_mul_ediv j m', mul_comm (m' : ℤ) (j / m')]
  simp only [e, descentTerm_add_mul (hP i) (hR i), descentTerm_add_mul (hP' i) (hR i)]
  have h2 := Int.floor_le_floor (hle i j)
  have h3 := Int.floor_le_floor (hRP' i j)
  rcases hlt with ⟨ha, hb⟩ | ⟨ha, hb, hc⟩
  · rw [if_pos ha, if_neg hb, ha]
    omega
  · rw [if_neg hc]
    split_ifs <;> omega

/-- A moved vertex keeps below bounds that it and its copies keep. -/
theorem setPlace_le [NeZero m'] {q : ℤ → ℝ} (hq : IsPlaces m m' q) {j : ℤ} {x : ℝ}
    (hpq : ∀ l, p l ≤ q l) (hx : x ≤ q j) (l : ℤ) : setPlace m m' p j x l ≤ q l := by
  by_cases hl : (m' : ℤ) ∣ l - j
  · obtain ⟨z, hz⟩ := hl
    obtain rfl : l = j + z * m' := by linarith [mul_comm (m' : ℤ) z]
    rw [setPlace_add_mul, hq.add_mul]
    linarith
  · rw [setPlace_of_not_dvd hl]; exact hpq l

/-- A moved vertex keeps above bounds that it and its copies keep. -/
theorem le_setPlace [NeZero m'] {q : ℤ → ℝ} (hq : IsPlaces m m' q) {j : ℤ} {x : ℝ}
    (hqp : ∀ l, q l ≤ p l) (hx : q j ≤ x) (l : ℤ) : q l ≤ setPlace m m' p j x l := by
  by_cases hl : (m' : ℤ) ∣ l - j
  · obtain ⟨z, hz⟩ := hl
    obtain rfl : l = j + z * m' := by linarith [mul_comm (m' : ℤ) z]
    rw [setPlace_add_mul, hq.add_mul]
    linarith
  · rw [setPlace_of_not_dvd hl]; exact hqp l

/-- **Greater places descend to smaller ones**, three slides for each unit of descent. -/
theorem slidesWithin_descend [NeZero m] [NeZero m'] (hm : m < m') (hm' : 3 ≤ m')
    (hv : IsEmbedded (cyclicNext (Fin k) m) v) (hR : ∀ i, IsPlaces m m' (R i))
    (hRC : HasCorners v R) :
    ∀ (D : ℕ) (P : Fin k → ℤ → ℝ), (∀ i, IsPlaces m m' (P i)) → HasCorners v P →
      (∀ i j, R i j ≤ P i j) → descent m' P R ≤ D →
      SlidesWithin (cyclicNext (Fin k) m') (3 * D) (poly v P) (poly v R) := by
  intro D
  induction D using Nat.strong_induction_on with
  | _ D ih =>
  intro P hP hC hle hD
  by_cases hall : P = R
  · subst hall
    exact (SlidesWithin.refl _ _).mono (Nat.zero_le _)
  obtain ⟨i, j₁, hne⟩ : ∃ i j, P i j ≠ R i j := by
    by_contra h
    push Not at h
    exact hall (funext fun i => funext (h i))
  have finish : ∀ Q, (∀ l, IsPlaces m m' (Q l)) → HasCorners v Q → (∀ l n, R l n ≤ Q l n) →
      descent m' Q R < descent m' P R →
      SlidesWithin (cyclicNext (Fin k) m') 3 (poly v P) (poly v Q) →
      SlidesWithin (cyclicNext (Fin k) m') (3 * D) (poly v P) (poly v R) :=
    fun Q hQ hQC hQR hlt hs =>
      (hs.trans (ih (D - 1) (by omega) Q hQ hQC hQR (by omega))).mono (by omega)
  by_cases hcor : ∃ j, R i j < P i j ∧ IsCorner v i (P i j)
  · -- some corner has to be passed
    obtain ⟨j, hj, hjc, hnext⟩ :
        ∃ j, R i j < P i j ∧ IsCorner v i (P i j) ∧ ¬ IsCorner v i (P i (j + 1)) := by
      by_contra hno
      push Not at hno
      obtain ⟨j, hj, hjc⟩ := hcor
      have hsucc : ∀ N : ℕ, R i (j + N) < P i (j + N) ∧ IsCorner v i (P i (j + N)) := by
        intro N
        induction N with
        | zero => simpa using ⟨hj, hjc⟩
        | succ N ihN =>
          rw [Nat.cast_succ, ← add_assoc]
          have hc' := hno _ ihN.1 ihN.2
          obtain ⟨l, hl⟩ := hRC i _ ihN.2
          have h1 : j + N < l := (hR i).strictMono.lt_iff_lt.1 (hl ▸ ihN.1)
          exact ⟨(((hR i).strictMono.monotone (show j + N + 1 ≤ l by omega)).trans hl.le).trans_lt
            ((hP i).strictMono (lt_add_one _)), hc'⟩
      obtain ⟨l₀, hl₀⟩ := exists_not_isCorner (v := v) (hP i) hm i
      obtain ⟨z, hz⟩ : ∃ z : ℤ, j ≤ l₀ + z * m' := ⟨|j - l₀|, by
        have h1 := le_abs_self (j - l₀)
        have h2 := abs_nonneg (j - l₀)
        have h3 : (1 : ℤ) ≤ m' := by exact_mod_cast NeZero.one_le
        nlinarith⟩
      obtain ⟨-, hc⟩ := hsucc (l₀ + z * m' - j).toNat
      rw [Int.toNat_of_nonneg (by omega), add_sub_cancel, (hP i).add_mul] at hc
      have := hc.add_mul (-z)
      exact hl₀ (by rwa [show P i l₀ + z * m + ((-z : ℤ) : ℝ) * m = P i l₀ by push_cast; ring]
        at this)
    obtain ⟨h, h0, h1, hb, -, hQ, hQC, hs⟩ :=
      slidesWithin_pass hm' hv hP hC hjc hnext (b := R i j) hj
    set Q := update P i (setPlace m m' (setPlace m m' (P i) j (P i j - h)) (j + 1) (P i j))
      with hQdef
    obtain ⟨l, hl⟩ := hRC i _ hjc
    have hlj : j + 1 ≤ l := by
      have := (hR i).strictMono.lt_iff_lt.1 (hl ▸ hj)
      omega
    have hR1 : R i (j + 1) ≤ P i j := hl ▸ (hR i).strictMono.monotone hlj
    have hQR : ∀ l n, R l n ≤ Q l n := fun l n => by
      rcases eq_or_ne l i with rfl | hli
      · rw [hQdef, update_self]
        exact le_setPlace (hR l) (le_setPlace (hR l) (hle l) hb) hR1 n
      · rw [hQdef, update_of_ne hli]; exact hle l n
    have hQP : ∀ l n, Q l n ≤ P l n := fun l n => by
      rcases eq_or_ne l i with rfl | hli
      · rw [hQdef, update_self]
        exact setPlace_le (hP l) (setPlace_le (hP l) (fun _ => le_rfl) (by linarith))
          ((hP l).strictMono (lt_add_one j)).le n
      · rw [hQdef, update_of_ne hli]
    have hQj : Q i j = P i j - h := by
      rw [hQdef, update_self, setPlace_of_not_dvd, setPlace_self]
      intro hd
      have := Int.le_of_dvd one_pos (show (m' : ℤ) ∣ 1 by simpa [sub_add_eq_sub_sub] using hd)
      omega
    refine finish Q hQ hQC hQR (descent_lt hP hQ hR hQP hQR (i := i) (j := j)
      (Or.inr ⟨Int.floor_le_floor (hQR i j), ?_, hj.ne'⟩)) hs
    obtain ⟨c, hc, -⟩ := hjc
    rw [hQj, hc, Int.floor_intCast, Int.floor_lt]
    linarith
  · -- no corner has to be passed: some vertex can go down to its place
    push Not at hcor
    obtain ⟨j, hj, hprev⟩ : ∃ j, R i j < P i j ∧ P i (j - 1) < R i j := by
      by_contra hno
      push Not at hno
      have hpred : ∀ N : ℕ, R i (j₁ - N) < P i (j₁ - N) := by
        intro N
        induction N with
        | zero => simpa using lt_of_le_of_ne (hle i j₁) hne.symm
        | succ N ihN =>
          rw [Nat.cast_succ, ← sub_sub]
          exact lt_of_lt_of_le ((hR i).strictMono (sub_one_lt _)) (hno _ ihN)
      obtain ⟨x, hx⟩ := exists_isCorner hv i
      obtain ⟨l, rfl⟩ := hC i x hx
      obtain ⟨z, hz⟩ : ∃ z : ℤ, l + z * m' ≤ j₁ := ⟨-|j₁ - l|, by
        have h1 := neg_abs_le (j₁ - l)
        have h2 := abs_nonneg (j₁ - l)
        have h3 : (1 : ℤ) ≤ m' := by exact_mod_cast NeZero.one_le
        nlinarith⟩
      have h := hpred (j₁ - (l + z * m')).toNat
      rw [Int.toNat_of_nonneg (by omega), sub_sub_cancel] at h
      refine hcor _ h ?_
      rw [(hP i).add_mul]
      exact hx.add_mul z
    have hnext : R i j < P i (j + 1) := hj.trans ((hP i).strictMono (lt_add_one j))
    set Q := update P i (setPlace m m' (P i) j (R i j)) with hQdef
    have hQ := isPlaces_update (by omega) hP i hprev hnext
    have hQR : ∀ l n, R l n ≤ Q l n := fun l n => by
      rcases eq_or_ne l i with rfl | hli
      · rw [hQdef, update_self]; exact le_setPlace (hR l) (hle l) le_rfl n
      · rw [hQdef, update_of_ne hli]; exact hle l n
    have hQP : ∀ l n, Q l n ≤ P l n := fun l n => by
      rcases eq_or_ne l i with rfl | hli
      · rw [hQdef, update_self]; exact setPlace_le (hP l) (fun _ => le_rfl) hj.le n
      · rw [hQdef, update_of_ne hli]
    refine finish Q hQ (hC.update hP (hcor j hj) _) hQR
      (descent_lt hP hQ hR hQP hQR (i := i) (j := j) (Or.inl ⟨?_, hj.ne'⟩))
      ((SlidesWithin.single
        (slide_setPlace (by omega) hv hP hC (hcor j hj) hprev hnext)).mono (by norm_num))
    rw [hQdef, update_self, setPlace_self]

/-- The pointwise least of two places that contain all corners contains all corners. -/
theorem HasCorners.inf {Q : Fin k → ℤ → ℝ} (hP : ∀ i, IsPlaces m m' (P i))
    (hQ : ∀ i, IsPlaces m m' (Q i)) (hPC : HasCorners v P) (hQC : HasCorners v Q) :
    HasCorners v fun i j => min (P i j) (Q i j) := by
  intro i x hx
  obtain ⟨a, ha⟩ := hPC i x hx
  obtain ⟨b, hb⟩ := hQC i x hx
  rcases le_total a b with h | h
  · exact ⟨b, by
      show min (P i b) (Q i b) = x
      rw [hb]; exact min_eq_right (ha ▸ (hP i).strictMono.monotone h)⟩
  · exact ⟨a, by
      show min (P i a) (Q i a) = x
      rw [ha]; exact min_eq_left (hb ▸ (hQ i).strictMono.monotone h)⟩

/-- The pointwise least of two places are places. -/
theorem IsPlaces.inf {q : ℤ → ℝ} (hp : IsPlaces m m' p) (hq : IsPlaces m m' q) :
    IsPlaces m m' fun j => min (p j) (q j) where
  strictMono _ _ h := min_lt_min (hp.strictMono h) (hq.strictMono h)
  add_period j := by simp only [hp.add_period, hq.add_period, min_add_add_right]

/-- **Polygons with the image of embedded polygons are polygons through places on them.** -/
theorem exists_places_of_isImage [NeZero m] [NeZero m']
    {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)}
    {v' : Fin k × ZMod m' → EuclideanSpace ℝ (Fin 3)} (h : IsImage id v v') :
    ∃ P : Fin k → ℤ → ℝ, (∀ i, IsPlaces m m' (P i)) ∧ HasCorners v P ∧ poly v P = v' := by
  choose φ hφc hφm hφp hφ using h
  refine ⟨fun i j => φ i j, fun i => ⟨fun a b hab => hφm i (Int.cast_lt.2 hab), fun j => ?_⟩,
    ?_, ?_⟩
  · simpa using hφp i j
  · rintro i x ⟨n, rfl, hn⟩
    have hsurj : Surjective (φ i) := by
      have hiter : ∀ z : ℤ, φ i ((z * m' : ℤ) : ℝ) = φ i 0 + z * m := by
        intro z
        have hp : IsPlaces m m' fun j : ℤ => φ i j :=
          ⟨fun a b hab => hφm i (Int.cast_lt.2 hab), fun j => by simpa using hφp i j⟩
        simpa using hp.add_mul 0 z
      intro y
      have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
      have h1 := (le_div_iff₀ hm0).1 (Int.floor_le ((y - φ i 0) / m))
      have h2 := (div_lt_iff₀ hm0).1 (Int.lt_floor_add_one ((y - φ i 0) / m))
      set z := ⌊(y - φ i 0) / m⌋
      obtain ⟨u, -, hu⟩ := intermediate_value_Icc
        (show ((z * m' : ℤ) : ℝ) ≤ (((z + 1) * m' : ℤ) : ℝ) by
          exact_mod_cast (by nlinarith [(Nat.cast_nonneg m' : (0 : ℤ) ≤ m')] :
            z * (m' : ℤ) ≤ (z + 1) * m'))
        (hφc i).continuousOn (show y ∈ Icc _ _ from
          ⟨by rw [hiter]; linarith, by rw [hiter]; push_cast; linarith⟩)
      exact ⟨u, hu⟩
    obtain ⟨u, hu⟩ := hsurj n
    by_cases hint : u = ⌊u⌋
    · exact ⟨⌊u⌋, (congrArg (φ i) hint.symm).trans hu⟩
    exfalso
    set j := ⌊u⌋
    have hju : (j : ℝ) < u := lt_of_le_of_ne (Int.floor_le u) (Ne.symm hint)
    have huj : u < j + 1 := Int.lt_floor_add_one u
    -- a small step on either side inside one edge of both polygons
    have hlow : ∀ᶠ t in nhds u, (n : ℝ) - 1 < φ i t ∧ φ i t < n + 1 ∧ (j : ℝ) < t ∧ t < j + 1 :=
      (((hφc i).tendsto u).eventually (Ioi_mem_nhds (by rw [hu]; linarith))).and
        ((((hφc i).tendsto u).eventually (Iio_mem_nhds (by rw [hu]; linarith))).and
          ((eventually_gt_nhds hju).and (eventually_lt_nhds huj)))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hlow
    have hmem := hball (y := u + δ / 2) (by simp [abs_of_pos hδ]; linarith)
    have hmem' := hball (y := u - δ / 2) (by simp [abs_of_pos hδ]; linarith)
    have hgt : (n : ℝ) < φ i (u + δ / 2) := hu ▸ hφm i (by linarith)
    have hlt : φ i (u - δ / 2) < n := hu ▸ hφm i (by linarith)
    have eR := polyCurve_sub_eq v' i (n := j) (x := u) (y := u + δ / 2) ⟨hju.le, huj.le⟩
      ⟨hmem.2.2.1.le, hmem.2.2.2.le⟩
    have eL := polyCurve_sub_eq v' i (n := j) (x := u - δ / 2) (y := u)
      ⟨hmem'.2.2.1.le, hmem'.2.2.2.le⟩ ⟨hju.le, huj.le⟩
    simp only [hφ, id, hu, add_sub_cancel_left, sub_sub_cancel] at eR eL
    rw [polyCurve_sub_eq v i (n := n) (x := (n : ℝ)) (y := φ i (u + δ / 2))
      ⟨le_rfl, by linarith⟩ ⟨hgt.le, hmem.2.1.le⟩] at eR
    rw [polyCurve_sub_eq v i (n := n - 1) (x := φ i (u - δ / 2)) (y := (n : ℝ))
      ⟨by push_cast; linarith [hmem'.1], by push_cast; linarith⟩
      ⟨by push_cast; linarith, by push_cast; linarith⟩] at eL
    exact hn (Or.inr (Or.inr ⟨(n : ℝ) - φ i (u - δ / 2), φ i (u + δ / 2) - n, by linarith,
      by linarith, eL.trans eR.symm⟩))
  · funext a
    have h1 := hφ a.1 ((a.2.val : ℤ) : ℝ)
    rw [polyCurve, polyPath_intCast] at h1
    simpa [poly] using h1.symm

/-- The descent between places less than two periods apart. -/
theorem descent_le (hPR : ∀ i j, P i j ≤ R i j + 2 * m) :
    descent m' P R ≤ k * m' * (2 * m + 2) := by
  refine (Finset.sum_le_card_nsmul _ _ (2 * m + 2) fun a _ => ?_).trans (by simp)
  have h := Int.floor_le_floor (hPR a.1 (a.2 : ℕ))
  rw [show (2 : ℝ) * m = ((2 * m : ℤ) : ℝ) by push_cast; ring, Int.floor_add_intCast] at h
  split_ifs <;> omega

/-- **Polygons with the same image are joined by few slides**, if they have more vertices than
polygons below. -/
theorem exists_slides_of_isImage [NeZero m] [NeZero m']
    {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)}
    {v₁ v₂ : Fin k × ZMod m' → EuclideanSpace ℝ (Fin 3)} (hm : m < m') (hm' : 3 ≤ m')
    (hv : IsEmbedded (cyclicNext (Fin k) m) v) (h₁ : IsImage id v v₁) (h₂ : IsImage id v v₂) :
    SlidesWithin (cyclicNext (Fin k) m') ((k * m' + 2) ^ 4) v₁ v₂ := by
  obtain ⟨P, hP, hPC, rfl⟩ := exists_places_of_isImage h₁
  obtain ⟨Q₀, hQ₀, hQ₀C, rfl⟩ := exists_places_of_isImage h₂
  have hz : ∀ i, ∃ z : ℤ, Q₀ i 0 + z * m ∈ Ico (P i 0) (P i 0 + m) :=
    fun i => exists_add_mul_mem_Ico _ _
  choose z hz using hz
  set Q := fun i j => Q₀ i j + z i * m with hQdef
  have hQ : ∀ i, IsPlaces m m' (Q i) := fun i =>
    ⟨fun a b h => add_lt_add_left ((hQ₀ i).strictMono h) _, fun j => by
      simp only [hQdef, (hQ₀ i).add_period]; ring⟩
  have hQC : HasCorners v Q := fun i x hx => by
    obtain ⟨l, hl⟩ := hQ₀C i _ (hx.add_mul (-z i))
    exact ⟨l, by simp only [hQdef, hl]; push_cast; ring⟩
  have hpoly : poly (m' := m') v Q = poly v Q₀ :=
    funext fun a => polyCurve_add_mul v a.1 _ (z a.1)
  rw [← hpoly]
  have hnear : ∀ i j, P i j ≤ Q i j + 2 * m ∧ Q i j ≤ P i j + 2 * m := by
    intro i j
    have hm0 : (0 : ℤ) < m' := by exact_mod_cast NeZero.pos m'
    have e : j = j % m' + j / m' * m' := by
      linarith [Int.emod_add_mul_ediv j m', mul_comm (m' : ℤ) (j / m')]
    rw [e, (hP i).add_mul, (hQ i).add_mul]
    have h0 := Int.emod_nonneg j hm0.ne'
    have h1 := Int.emod_lt_of_pos j hm0
    have a1 := (hP i).strictMono.monotone h0
    have a2 := (hP i).strictMono.monotone h1.le
    have b1 := (hQ i).strictMono.monotone h0
    have b2 := (hQ i).strictMono.monotone h1.le
    rw [show (m' : ℤ) = 0 + m' by ring, (hP i).add_period] at a2
    rw [show (m' : ℤ) = 0 + m' by ring, (hQ i).add_period] at b2
    have c1 : P i 0 ≤ Q i 0 ∧ Q i 0 < P i 0 + m := hz i
    simp only [zero_add] at a2 b2
    constructor <;> linarith
  set R := fun i j => min (P i j) (Q i j) with hRdef
  have hR := fun i => (hP i).inf (hQ i)
  have hRC := HasCorners.inf hP hQ hPC hQC
  have s₁ := slidesWithin_descend hm hm' hv hR hRC _ P hP hPC (fun i j => min_le_left _ _)
    (descent_le (P := P) (R := R) fun i j => by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      simp only [hRdef]; rw [← min_add_add_right]
      exact le_min (by linarith) (hnear i j).1)
  have s₂ := slidesWithin_descend hm hm' hv hR hRC _ Q hQ hQC (fun i j => min_le_right _ _)
    (descent_le (P := Q) (R := R) fun i j => by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      simp only [hRdef]; rw [← min_add_add_right]
      exact le_min (hnear i j).2 (by linarith))
  refine (s₁.trans s₂.symm).mono ?_
  calc 3 * (k * m' * (2 * m + 2)) + 3 * (k * m' * (2 * m + 2)) ≤ 12 * (k * m') * m' := by
        nlinarith [Nat.mul_le_mul_left (k * m') hm]
    _ ≤ (k * m' + 2) ^ 4 := by
        rcases k.eq_zero_or_pos with rfl | hk
        · simp
        have h1 : m' ≤ k * m' + 2 := by nlinarith
        have h2 : 12 ≤ (k * m' + 2) ^ 2 := by nlinarith
        calc 12 * (k * m') * m' ≤ (k * m' + 2) ^ 2 * (k * m' + 2) * (k * m' + 2) :=
              Nat.mul_le_mul (Nat.mul_le_mul h2 (by omega)) h1
          _ = (k * m' + 2) ^ 4 := by ring

end LowDimensionalTopology.Tower
