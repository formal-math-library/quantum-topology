/-
The folded closed solid torus as a pillow, for any profile.
-/
import Canon.Lemmas.BranchedCover.ThreeFold.TubeFold
import Mathlib.Topology.Order.IntermediateValue

/-!
# The pillow model of a folded solid torus

For a profile `h`, continuous, positive and strictly increasing on `[0, 1]` with `h 1 = 1`, the map
`(t, a + ib) ↦ (cos 2πt · h (a² + b²), a, b sin 2πt)` folds the closed solid torus `|z| ≤ 1` onto
the pillow `|X|, |A| ≤ 1`, `W² ≤ (1 - X²) (1 - A²)`, with the orbits of the period and the flip as
fibres.  On the boundary it does not depend on `h` and exchanging the two angles exchanges `X`
and `A`; inside, `h` places the two fixed lines at `X = ± h (A²)`.

## Main definitions

* `BranchedCover.pillowMap`, `BranchedCover.pillowSet`, `BranchedCover.IsPillowProfile`.
* `BranchedCover.pillowUnfold h`: the point of `ℝ × ℂ` under a point of the pillow.

## Main results

* `BranchedCover.sameFold_of_pillowMap_eq`, `BranchedCover.exists_pillowMap_eq`.
* `BranchedCover.continuousOn_pillowUnfold`, `BranchedCover.pillowUnfold_pillowMap`.
-/

open Set Function Topology
open scoped ComplexConjugate

noncomputable section

namespace BranchedCover

/-- A profile of a pillow: continuous, positive and strictly increasing on `[0, 1]`, `1` at `1`. -/
structure IsPillowProfile (h : ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn h (Icc 0 1)
  pos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < h s
  strictMonoOn : StrictMonoOn h (Icc 0 1)
  map_one : h 1 = 1

/-- The pillow map of a profile. -/
def pillowMap (h : ℝ → ℝ) (p : ℝ × ℂ) : ℝ × ℝ × ℝ :=
  (Real.cos (2 * Real.pi * p.1) * h (p.2.re ^ 2 + p.2.im ^ 2), p.2.re,
    p.2.im * Real.sin (2 * Real.pi * p.1))

/-- The closed solid torus `|z| ≤ 1`. -/
def closedTube : Set (ℝ × ℂ) := {p | p.2.re ^ 2 + p.2.im ^ 2 ≤ 1}

/-- The pillow. -/
def pillowSet : Set (ℝ × ℝ × ℝ) :=
  {u | u.1 ^ 2 ≤ 1 ∧ u.2.1 ^ 2 ≤ 1 ∧ u.2.2 ^ 2 ≤ (1 - u.1 ^ 2) * (1 - u.2.1 ^ 2)}

variable {h : ℝ → ℝ} {p q : ℝ × ℂ}

/-- A profile is at most one. -/
theorem IsPillowProfile.le_one (hh : IsPillowProfile h) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    h s ≤ (1 : ℝ) :=
  (hh.strictMonoOn.monotoneOn hs (right_mem_Icc.2 (zero_le_one' ℝ)) hs.2).trans_eq hh.map_one

/-- The squared length of a point of the closed solid torus is in `[0, 1]`. -/
theorem sq_mem_Icc (hp : p ∈ closedTube) : p.2.re ^ 2 + p.2.im ^ 2 ∈ Icc (0 : ℝ) 1 :=
  ⟨by positivity, hp⟩

/-- The pillow map has the orbits as fibres. -/
theorem sameFold_of_pillowMap_eq (hh : IsPillowProfile h) (hp : p ∈ closedTube)
    (hq : q ∈ closedTube) (he : pillowMap h p = pillowMap h q) : SameFold p q := by
  wlog hle : p.2.re ^ 2 + p.2.im ^ 2 ≤ q.2.re ^ 2 + q.2.im ^ 2 generalizing p q with H
  · have hle' : q.2.re ^ 2 + q.2.im ^ 2 ≤ p.2.re ^ 2 + p.2.im ^ 2 := (not_le.1 hle).le
    rcases H hq hp he.symm hle' with ⟨hz, k, hk⟩ | ⟨hz, k, hk⟩
    · exact .inl ⟨hz.symm, -k, by push_cast; linarith⟩
    · exact .inr ⟨by rw [hz, Complex.conj_conj], k, by linarith⟩
  simp only [pillowMap, Prod.mk.injEq] at he
  obtain ⟨hX, hA, hW⟩ := he
  have hb2 : p.2.im ^ 2 ≤ q.2.im ^ 2 := by rw [hA] at hle; linarith
  have hPos := hh.pos _ (sq_mem_Icc hp)
  have hQos := hh.pos _ (sq_mem_Icc hq)
  have htp := Real.cos_sq_add_sin_sq (2 * Real.pi * p.1)
  have htq := Real.cos_sq_add_sin_sq (2 * Real.pi * q.1)
  have heq : p.2.im ^ 2 = q.2.im ^ 2 := by
    by_contra hne
    have hlt : p.2.im ^ 2 < q.2.im ^ 2 := lt_of_le_of_ne hb2 hne
    have hh' : h (p.2.re ^ 2 + p.2.im ^ 2) < h (q.2.re ^ 2 + q.2.im ^ 2) :=
      hh.strictMonoOn (sq_mem_Icc hp) (sq_mem_Icc hq) (by rw [hA]; linarith)
    set cp := Real.cos (2 * Real.pi * p.1)
    set sp := Real.sin (2 * Real.pi * p.1)
    set cq := Real.cos (2 * Real.pi * q.1)
    set sq := Real.sin (2 * Real.pi * q.1)
    have hWsq : p.2.im ^ 2 * sp ^ 2 = q.2.im ^ 2 * sq ^ 2 := by rw [← mul_pow, ← mul_pow, hW]
    have hXsq : cp ^ 2 * h (p.2.re ^ 2 + p.2.im ^ 2) ^ 2 =
        cq ^ 2 * h (q.2.re ^ 2 + q.2.im ^ 2) ^ 2 := by rw [← mul_pow, ← mul_pow, hX]
    have h2 : h (p.2.re ^ 2 + p.2.im ^ 2) ^ 2 < h (q.2.re ^ 2 + q.2.im ^ 2) ^ 2 :=
      pow_lt_pow_left₀ hh' hPos.le two_ne_zero
    have hc : cq ^ 2 ≤ cp ^ 2 := by nlinarith [sq_nonneg cq, sq_nonneg cp]
    have hs : sp ^ 2 ≤ sq ^ 2 := by linarith
    rcases (sq_nonneg sq).eq_or_lt with h0 | h0
    · have : cq ^ 2 = 1 := by linarith
      nlinarith
    · nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg p.2.im)]
  have hcos : Real.cos (2 * Real.pi * p.1) = Real.cos (2 * Real.pi * q.1) := by
    rw [hA, heq] at hX
    exact mul_right_cancel₀ (hh.pos _ (sq_mem_Icc hq)).ne' hX
  obtain ⟨k, hk⟩ := Real.cos_eq_cos_iff.1 hcos
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  rcases hk with hk | hk
  · have hsin : Real.sin (2 * Real.pi * q.1) = Real.sin (2 * Real.pi * p.1) := by
      rw [hk, add_comm, show 2 * (k : ℝ) * Real.pi = k * (2 * Real.pi) by ring,
        Real.sin_add_int_mul_two_pi]
    have hk' : q.1 = p.1 + k := mul_left_cancel₀ h2pi.ne' (by linear_combination hk)
    rcases eq_or_ne (Real.sin (2 * Real.pi * p.1)) 0 with h0 | h0
    · obtain ⟨j, hj⟩ := Real.sin_eq_zero_iff.1 h0
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 heq with hb | hb
      · exact .inl ⟨Complex.ext hA.symm hb.symm, k, hk'⟩
      · refine .inr ⟨Complex.ext (by simp [hA]) (by simp [hb]), j + k, ?_⟩
        have : 2 * p.1 = j := mul_left_cancel₀ Real.pi_ne_zero (by linear_combination -hj)
        push_cast
        linarith
    · rw [hsin] at hW
      exact .inl ⟨Complex.ext hA.symm (mul_right_cancel₀ h0 hW).symm, k, hk'⟩
  · have hsin : Real.sin (2 * Real.pi * q.1) = -Real.sin (2 * Real.pi * p.1) := by
      rw [hk, show 2 * (k : ℝ) * Real.pi - 2 * Real.pi * p.1 =
        -(2 * Real.pi * p.1) + k * (2 * Real.pi) by ring, Real.sin_add_int_mul_two_pi, Real.sin_neg]
    have hk' : q.1 = -p.1 + k := mul_left_cancel₀ h2pi.ne' (by linear_combination hk)
    rcases eq_or_ne (Real.sin (2 * Real.pi * p.1)) 0 with h0 | h0
    · obtain ⟨j, hj⟩ := Real.sin_eq_zero_iff.1 h0
      have h2 : 2 * p.1 = j := mul_left_cancel₀ Real.pi_ne_zero (by linear_combination -hj)
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 heq with hb | hb
      · refine .inl ⟨Complex.ext hA.symm hb.symm, k - j, ?_⟩
        push_cast
        linarith
      · exact .inr ⟨Complex.ext (by simp [hA]) (by simp [hb]), k, hk'⟩
    · rw [hsin] at hW
      have : q.2.im = -p.2.im := mul_right_cancel₀ h0 (by linear_combination hW)
      exact .inr ⟨Complex.ext (by simp [hA]) (by simp [this]), k, hk'⟩

/-- Points in one orbit have one image. -/
theorem pillowMap_eq_of_sameFold (h : ℝ → ℝ) (hs : SameFold p q) :
    pillowMap h p = pillowMap h q := by
  rcases hs with ⟨hz, k, hk⟩ | ⟨hz, k, hk⟩
  · rw [pillowMap, pillowMap, hz, hk, show 2 * Real.pi * (p.1 + k) =
      2 * Real.pi * p.1 + k * (2 * Real.pi) by ring, Real.cos_add_int_mul_two_pi,
      Real.sin_add_int_mul_two_pi]
  · rw [pillowMap, pillowMap, hz, hk, show 2 * Real.pi * (-p.1 + k) =
      -(2 * Real.pi * p.1) + k * (2 * Real.pi) by ring, Real.cos_add_int_mul_two_pi,
      Real.sin_add_int_mul_two_pi, Real.cos_neg, Real.sin_neg]
    simp

/-- The pillow map takes the closed solid torus into the pillow. -/
theorem pillowMap_mem (hh : IsPillowProfile h) (hp : p ∈ closedTube) :
    pillowMap h p ∈ pillowSet := by
  have hc := Real.cos_sq_add_sin_sq (2 * Real.pi * p.1)
  have hs := sq_nonneg (Real.sin (2 * Real.pi * p.1))
  have h1 := hh.le_one (sq_mem_Icc hp)
  have h0 := hh.pos _ (sq_mem_Icc hp)
  have hp' : p.2.re ^ 2 + p.2.im ^ 2 ≤ 1 := hp
  have hh2 : h (p.2.re ^ 2 + p.2.im ^ 2) ^ 2 ≤ 1 := pow_le_one₀ h0.le h1
  have hc1 : Real.cos (2 * Real.pi * p.1) ^ 2 ≤ 1 := by linarith
  have hX : (Real.cos (2 * Real.pi * p.1) * h (p.2.re ^ 2 + p.2.im ^ 2)) ^ 2 ≤
      Real.cos (2 * Real.pi * p.1) ^ 2 := by
    rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg _) hh2
  refine ⟨hX.trans hc1, by show p.2.re ^ 2 ≤ 1; nlinarith [sq_nonneg p.2.im], ?_⟩
  show (p.2.im * Real.sin (2 * Real.pi * p.1)) ^ 2 ≤
    (1 - (Real.cos (2 * Real.pi * p.1) * h (p.2.re ^ 2 + p.2.im ^ 2)) ^ 2) * (1 - p.2.re ^ 2)
  rw [mul_pow _ (Real.sin _)]
  calc p.2.im ^ 2 * Real.sin (2 * Real.pi * p.1) ^ 2
      ≤ (1 - p.2.re ^ 2) * Real.sin (2 * Real.pi * p.1) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) hs
    _ ≤ (1 - p.2.re ^ 2) * (1 - (Real.cos (2 * Real.pi * p.1) *
          h (p.2.re ^ 2 + p.2.im ^ 2)) ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by nlinarith [sq_nonneg p.2.im])
    _ = _ := mul_comm _ _

/-- An angle with given cosine and sine, counted in turns. -/
theorem exists_turn_cos_sin {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ t : ℝ, Real.cos (2 * Real.pi * t) = x ∧ Real.sin (2 * Real.pi * t) = y := by
  set w : ℂ := ⟨x, y⟩
  have hw : ‖w‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]; simp [w, h]
  have hw0 : w ≠ 0 := fun e => by simp [e] at hw
  refine ⟨Complex.arg w / (2 * Real.pi), ?_, ?_⟩
  · rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Complex.cos_arg hw0, hw, div_one]
  · rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Complex.sin_arg, hw, div_one]

/-- The pillow map is onto the pillow. -/
theorem exists_pillowMap_eq (hh : IsPillowProfile h) {u : ℝ × ℝ × ℝ} (hu : u ∈ pillowSet) :
    ∃ p ∈ closedTube, pillowMap h p = u := by
  obtain ⟨X, A, W⟩ := u
  obtain ⟨hX, hA, hW⟩ := hu
  change X ^ 2 ≤ 1 at hX
  change A ^ 2 ≤ 1 at hA
  change W ^ 2 ≤ (1 - X ^ 2) * (1 - A ^ 2) at hW
  have key : ∀ s ∈ Icc (A ^ 2) 1, X ^ 2 * (s - A ^ 2) + W ^ 2 * h s ^ 2 = h s ^ 2 * (s - A ^ 2) →
      (s = A ^ 2 → X ^ 2 ≤ h s ^ 2) → ∃ p ∈ closedTube, pillowMap h p = (X, A, W) := by
    intro s hs hzero hedge
    have hhs := hh.pos s ⟨(sq_nonneg A).trans hs.1, hs.2⟩
    rcases hs.1.eq_or_lt with he | he
    · have hW0 : W = 0 := by
        have : W ^ 2 * h s ^ 2 = 0 := by rw [← he] at hzero ⊢; linarith
        simpa [hhs.ne'] using this
      have hcl : (X / h s) ^ 2 ≤ 1 := by
        rw [div_pow, div_le_one (pow_pos hhs 2)]; exact hedge he.symm
      obtain ⟨t, ht, -⟩ := exists_turn_cos_sin (x := X / h s) (y := Real.sqrt (1 - (X / h s) ^ 2))
        (by rw [Real.sq_sqrt (by linarith)]; ring)
      refine ⟨(t, ⟨A, 0⟩), by show A ^ 2 + (0 : ℝ) ^ 2 ≤ 1; simpa using hA, ?_⟩
      simp only [pillowMap, ht]
      rw [show A ^ 2 + (0 : ℝ) ^ 2 = s by simpa using he, hW0]
      simp [div_mul_cancel₀ _ hhs.ne']
    · set b := Real.sqrt (s - A ^ 2)
      have hb : 0 < b := Real.sqrt_pos.2 (by linarith)
      have hb2 : b ^ 2 = s - A ^ 2 := Real.sq_sqrt (by linarith)
      obtain ⟨t, ht, ht'⟩ := exists_turn_cos_sin (x := X / h s) (y := W / b) (by
        rw [div_pow, div_pow, hb2]
        have : (0 : ℝ) < s - A ^ 2 := by linarith
        field_simp
        linarith)
      refine ⟨(t, ⟨A, b⟩), by show A ^ 2 + b ^ 2 ≤ 1; rw [hb2]; linarith [hs.2], ?_⟩
      simp only [pillowMap, ht, ht']
      rw [show A ^ 2 + b ^ 2 = s by rw [hb2]; ring, div_mul_cancel₀ _ hhs.ne',
        mul_div_cancel₀ _ hb.ne']
  have hsub : Icc (A ^ 2) 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc (sq_nonneg A) le_rfl
  have hcont : ContinuousOn h (Icc (A ^ 2) 1) := hh.continuousOn.mono hsub
  by_cases hW0 : W = 0
  · by_cases hXh : X ^ 2 ≤ h (A ^ 2) ^ 2
    · exact key (A ^ 2) (left_mem_Icc.2 hA) (by simp [hW0]) fun _ => hXh
    · have h1 := hh.pos (A ^ 2) ⟨sq_nonneg A, hA⟩
      have hb : |X| ∈ Icc (h (A ^ 2)) (h 1) :=
        ⟨by rw [← abs_of_pos h1]; exact (sq_lt_sq.1 (not_le.1 hXh)).le,
          by rw [hh.map_one]; exact abs_le_one_iff_mul_self_le_one.2 (by rwa [← sq])⟩
      obtain ⟨s, hs, hhs⟩ := intermediate_value_Icc hA hcont hb
      exact key s hs (by rw [hhs, sq_abs, hW0]; ring) fun e => by rw [hhs, sq_abs]
  · set g : ℝ → ℝ := fun s => X ^ 2 * (s - A ^ 2) + W ^ 2 * h s ^ 2 - h s ^ 2 * (s - A ^ 2)
    have hg : ContinuousOn g (Icc (A ^ 2) 1) := by fun_prop
    have h0 : (0 : ℝ) ∈ Icc (g 1) (g (A ^ 2)) := by
      refine ⟨?_, ?_⟩
      · simp only [g, hh.map_one]; nlinarith
      · simp only [g, sub_self, mul_zero, zero_add, sub_zero]; positivity
    obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc' hA hg h0
    exact key s hs (by simp only [g] at hgs; linarith) fun e => by
      exfalso
      simp only [g, e, sub_self, mul_zero, zero_add, sub_zero] at hgs
      exact hW0 (by simpa [(hh.pos _ ⟨sq_nonneg A, hA⟩).ne'] using hgs)

/-- The point of `ℝ × ℂ` under a point of the pillow: the folding of a point over it. -/
def pillowUnfold (h : ℝ → ℝ) (u : ℝ × ℝ × ℝ) : ℝ × ℂ :=
  tubeFold (invFunOn (pillowMap h) closedTube u)

/-- The unfolding undoes the pillow map. -/
theorem pillowUnfold_pillowMap (hh : IsPillowProfile h) (hp : p ∈ closedTube) :
    pillowUnfold h (pillowMap h p) = tubeFold p := by
  have hex : ∃ q ∈ closedTube, pillowMap h q = pillowMap h p := ⟨p, hp, rfl⟩
  exact tubeFold_eq_iff.2
    (sameFold_of_pillowMap_eq hh (invFunOn_mem hex) hp (invFunOn_eq hex))

/-- A period brings a point of the closed solid torus into `[0, 1] × ℂ`. -/
theorem exists_sameFold_fst_mem (hp : p ∈ closedTube) :
    ∃ q ∈ closedTube, q.1 ∈ Icc (0 : ℝ) 1 ∧ SameFold q p :=
  ⟨(Int.fract p.1, p.2), hp, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    .inl ⟨rfl, ⌊p.1⌋, (Int.fract_add_floor p.1).symm⟩⟩

/-- One period of the closed solid torus is compact. -/
theorem isCompact_period : IsCompact (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1) :=
  isCompact_Icc.prod (isCompact_closedBall _ _)

/-- Membership of the closed solid torus through the norm. -/
theorem mem_closedTube_iff_norm : p ∈ closedTube ↔ ‖p.2‖ ≤ 1 := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_le_one]
  rfl

/-- The pillow map is continuous on the closed solid torus. -/
theorem continuousOn_pillowMap (hh : IsPillowProfile h) :
    ContinuousOn (pillowMap h) closedTube := by
  have h1 : ContinuousOn (fun p : ℝ × ℂ => h (p.2.re ^ 2 + p.2.im ^ 2)) closedTube :=
    hh.continuousOn.comp (by fun_prop) fun p hp => sq_mem_Icc hp
  have h2 : Continuous fun p : ℝ × ℂ => Real.cos (2 * Real.pi * p.1) := by fun_prop
  have h3 : Continuous fun p : ℝ × ℂ =>
      (p.2.re, p.2.im * Real.sin (2 * Real.pi * p.1)) := by fun_prop
  exact (h2.continuousOn.mul h1).prodMk h3.continuousOn

/-- The unfolding is continuous on the pillow. -/
theorem continuousOn_pillowUnfold (hh : IsPillowProfile h) :
    ContinuousOn (pillowUnfold h) pillowSet := by
  set S := Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1
  have hS : S ⊆ closedTube := fun p hp =>
    mem_closedTube_iff_norm.2 (by simpa [Metric.mem_closedBall] using hp.2)
  have hc : CompactSpace S := isCompact_iff_compactSpace.1 isCompact_period
  let π : S → pillowSet := fun p => ⟨pillowMap h p, pillowMap_mem hh (hS p.2)⟩
  have hπ : Continuous π :=
    ((continuousOn_pillowMap hh).mono hS).domRestrict.subtype_mk _
  have hsurj : Surjective π := fun ⟨u, hu⟩ => by
    obtain ⟨p, hp, rfl⟩ := exists_pillowMap_eq hh hu
    obtain ⟨q, hq, hq1, hsf⟩ := exists_sameFold_fst_mem hp
    exact ⟨⟨q, hq1, by simpa [Metric.mem_closedBall] using mem_closedTube_iff_norm.1 hq⟩,
      Subtype.ext (pillowMap_eq_of_sameFold h hsf)⟩
  have hq := hπ.isClosedMap.isQuotientMap hπ hsurj
  rw [continuousOn_iff_continuous_domRestrict, hq.continuous_iff]
  exact (continuous_tubeFold.comp continuous_subtype_val).congr fun p =>
    (pillowUnfold_pillowMap hh (hS p.2)).symm

end BranchedCover
