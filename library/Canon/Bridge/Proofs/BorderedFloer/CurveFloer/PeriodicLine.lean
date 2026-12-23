/-
The crossings of a periodic transverse line with the axis form a periodic walk.
-/
import Canon.Bridge.Proofs.BorderedFloer.CurveFloer.LineWalk
import Canon.Bridge.Proofs.BorderedFloer.CurveFloer.WalkMeander
import Canon.Lemmas.BorderedFloer.CurveFloer.PeriodicWalk

/-!
# Periodic lines and periodic walks

A transverse line that a shift of its parameter translates along the axis, and that meets the axis,
has its crossings numbered by the integers in the order of the line, with the steps from even
numbers above the axis.  Measured by the translation their places form a periodic walk.

## Main definitions

* `BorderedFloer.CurveFloer.IsLineEnumeration`: such a numbering of all crossings.

## Main results

* `BorderedFloer.CurveFloer.exists_lineEnumeration`: it exists.
* `BorderedFloer.CurveFloer.IsLineEnumeration.isPeriodicWalk`: the periodic walk.
* `BorderedFloer.CurveFloer.IsLineEnumeration.isCrossingWalk`,
  `BorderedFloer.CurveFloer.IsLineEnumeration.isCrossingWalk_backwards`: its finite parts.
-/

open Complex Set Filter
open scoped Topology

noncomputable section

namespace BorderedFloer.CurveFloer

/-- Between two consecutive zeros that are simple a function has the sign of the slope at the
first, and the slope at the second has the opposite sign. -/
theorem slopes_of_consecutive_zeros {h h' : ℝ → ℝ} (hh : ∀ t, HasDerivAt h (h' t) t)
    (hsimple : ∀ t, h t = 0 → h' t ≠ 0) {a b : ℝ} (hab : a < b) (ha : h a = 0) (hb : h b = 0)
    (hno : ∀ t ∈ Ioo a b, h t ≠ 0) :
    h' a * h' b < 0 ∧ ∀ t ∈ Ioo a b, 0 < h' a * h t := by
  have hc : Continuous h := continuous_iff_continuousAt.2 fun t => (hh t).continuousAt
  have hsign : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, 0 < h s * h t := fun s hs t ht => by
    by_contra hle
    rcases mul_nonpos_iff.1 (not_lt.1 hle) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · obtain ⟨c, hc', hc0⟩ :=
        isPreconnected_Ioo.intermediate_value ht hs hc.continuousOn ⟨h₂, h₁⟩
      exact hno c hc' hc0
    · obtain ⟨c, hc', hc0⟩ :=
        isPreconnected_Ioo.intermediate_value hs ht hc.continuousOn ⟨h₁, h₂⟩
      exact hno c hc' hc0
  obtain ⟨p, hp, hps⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT hab)
    ((eventually_pos_of_simple_zero (hh a) ha (hsimple a ha)).filter_mono
      (nhdsWithin_mono a fun x hx => (ne_of_gt hx : x ≠ a)))).exists
  obtain ⟨q, hq, hqs⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT hab)
    ((eventually_pos_of_simple_zero (hh b) hb (hsimple b hb)).filter_mono
      (nhdsWithin_mono b fun x hx => (ne_of_lt hx : x ≠ b)))).exists
  have h₁ : 0 < h' a * h p := by
    by_contra hle
    nlinarith [hp.1, mul_nonneg (sub_nonneg.2 hp.1.le) (neg_nonneg.2 (not_lt.1 hle))]
  have h₂ : h' b * h q < 0 := by
    by_contra hle
    nlinarith [hq.2, mul_nonneg (sub_nonneg.2 hq.2.le) (not_lt.1 hle)]
  have key : ∀ t ∈ Ioo a b, 0 < h' a * h t := fun t ht => by
    by_contra hle
    nlinarith [mul_pos h₁ (hsign p hp t ht), mul_nonneg (neg_nonneg.2 (not_lt.1 hle))
      (mul_self_nonneg (h p))]
  refine ⟨?_, key⟩
  by_contra hle
  nlinarith [mul_pos (key q hq) (neg_pos.2 h₂), mul_nonneg (not_lt.1 hle) (mul_self_nonneg (h q))]

/-- `T` numbers all crossings of `ℓ` with the axis in the order of the line, `2 p` to a period `n`,
the steps from even numbers above the axis and the others below. -/
structure IsLineEnumeration (ℓ : ℝ → ℂ) (n : ℝ) (T : ℤ → ℝ) (p : ℕ) : Prop where
  /-- A period is not empty. -/
  pos : 0 < p
  /-- The numbering follows the line. -/
  strictMono : StrictMono T
  /-- All crossings are numbered, and nothing else. -/
  range_eq : range T = {τ | (ℓ τ).im = 0}
  /-- A period of the line is `2 p` numbers. -/
  add_period : ∀ k, T (k + 2 * p) = T k + n
  /-- The steps from even numbers are above the axis, the others below. -/
  arc_side : ∀ k, ∀ τ ∈ Ioo (T k) (T (k + 1)), if Even k then 0 < (ℓ τ).im else (ℓ τ).im < 0

variable {ℓ : ℝ → ℂ} {n a : ℝ}

/-- A periodic transverse line that meets the axis has its crossings numbered. -/
theorem exists_lineEnumeration (hℓ : IsTransverseLine ℓ) (hn : 0 < n)
    (hper : ∀ t, ℓ (t + n) = ℓ t + a) {t₀ : ℝ} (h₀ : (ℓ t₀).im = 0) :
    ∃ (T : ℤ → ℝ) (p : ℕ), IsLineEnumeration ℓ n T p := by
  set h : ℝ → ℝ := fun t => (ℓ t).im with hdef
  set d : ℝ → ℝ := fun t => (deriv ℓ t).im
  have hh : ∀ t, HasDerivAt h (d t) t := fun t => Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
    (hℓ.contDiff.differentiable (by simp) t).hasDerivAt
  have hhn : ∀ t, h (t + n) = h t := fun t => by simp [hdef, hper]
  have hdn : ∀ t, d (t + n) = d t := fun t =>
    ((hh (t + n)).comp_add_const t n).unique ((hh t).congr_of_eventuallyEq (.of_forall hhn))
  -- one period
  set l : ℝ → ℝ × ℝ := fun t => equivRealProdCLM (ℓ t)
  have hl : ∀ t, HasDerivAt l (equivRealProdCLM (deriv ℓ t)) t := fun t =>
    equivRealProdCLM.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hℓ.contDiff.differentiable (by simp) t).hasDerivAt
  obtain ⟨m, u, side, hm, hu₀, hum, himg, hW⟩ := exists_isCrossingWalk (l := l)
    (fun t => (hl t).differentiableAt)
    (fun t ht => by rw [(hl t).deriv]; simpa using hℓ.transverse t (by simpa [l] using ht))
    (a := t₀) (b := t₀ + n) (by linarith) (by simpa [l] using h₀)
    (by simpa [l] using (hhn t₀).trans h₀)
  have hmono : StrictMonoOn u (Icc 0 m) := hW.monotone_times.resolve_right fun hanti => by
    have := hanti ⟨le_rfl, hm.le⟩ ⟨hm.le, le_rfl⟩ hm
    rw [hu₀, hum] at this
    linarith
  have hzero : ∀ k ≤ m, h (u k) = 0 := fun k hk => by
    simpa [l, hdef] using (himg.subset (mem_image_of_mem u hk)).2
  -- all periods
  set T₀ : ℤ → ℝ := fun k => u (k % m).toNat + (k / m : ℤ) * n
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hT₀ : ∀ (q : ℤ) (r : ℕ), r < m → T₀ (r + q * m) = u r + q * n := fun q r hr => by
    have h₁ : ((r : ℤ) + q * m) % m = r := by
      rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hr)]
    have h₂ : ((r : ℤ) + q * m) / m = q := by
      rw [Int.add_mul_ediv_right _ _ hm'.ne', Int.ediv_eq_zero_of_lt (by positivity)
        (by exact_mod_cast hr), zero_add]
    simp only [T₀, h₁, h₂, Int.toNat_natCast]
  have hrep : ∀ k : ℤ, ∃ (q : ℤ) (r : ℕ), r < m ∧ k = r + q * m := fun k =>
    ⟨k / m, (k % m).toNat, by have := Int.emod_lt_of_pos k hm'; omega, by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg k hm'.ne'), mul_comm, Int.emod_add_mul_ediv]⟩
  have hTn : ∀ k, T₀ (k + m) = T₀ k + n := fun k => by
    obtain ⟨q, r, hr, rfl⟩ := hrep k
    rw [show (r : ℤ) + q * m + m = r + (q + 1) * m by ring, hT₀ _ r hr, hT₀ _ r hr]
    push_cast
    ring
  have hTs : StrictMono T₀ := strictMono_int_of_lt_succ fun k => by
    obtain ⟨q, r, hr, rfl⟩ := hrep k
    rw [hT₀ q r hr]
    rcases (show r + 1 ≤ m from hr).eq_or_lt with e | e
    · rw [show (r : ℤ) + q * m + 1 = ((0 : ℕ) : ℤ) + (q + 1) * m by
        rw [← e]; push_cast; ring, hT₀ _ 0 hm, hu₀]
      have := hmono ⟨Nat.zero_le r, hr.le⟩ ⟨Nat.zero_le (r + 1), hr⟩ r.lt_succ_self
      rw [e, hum] at this
      push_cast
      linarith
    · rw [show (r : ℤ) + q * m + 1 = ((r + 1 : ℕ) : ℤ) + q * m by push_cast; ring, hT₀ _ _ e]
      have := hmono ⟨Nat.zero_le r, hr.le⟩ ⟨Nat.zero_le (r + 1), hr⟩ r.lt_succ_self
      linarith
  have hshift : ∀ (q : ℤ) t, h (t + q * n) = h t := fun q t => by
    induction q with
    | zero => simp
    | succ q ih => push_cast; rw [add_mul, one_mul, ← add_assoc, hhn]; exact_mod_cast ih
    | pred q ih =>
      rw [← hhn]
      push_cast at ih ⊢
      rw [← ih]
      congr 1
      ring
  have hrange : range T₀ = {τ | h τ = 0} := by
    refine Subset.antisymm ?_ fun τ hτ => ?_
    · rintro _ ⟨k, rfl⟩
      obtain ⟨q, r, hr, rfl⟩ := hrep k
      show h (T₀ _) = 0
      rw [hT₀ q r hr, hshift, hzero r hr.le]
    · set q := ⌊(τ - t₀) / n⌋
      have h₁ : (q : ℝ) * n ≤ τ - t₀ := (le_div_iff₀ hn).1 (Int.floor_le _)
      have h₂ : τ - t₀ < (q + 1) * n := (div_lt_iff₀ hn).1 (Int.lt_floor_add_one _)
      obtain ⟨r, hr : r ≤ m, hrτ⟩ := himg.superset (show τ - q * n ∈ _ from
        ⟨by rw [uIcc_of_le (by linarith)]; constructor <;> linarith, by
          show (l (τ - q * n)).2 = 0
          have := hshift q (τ - q * n)
          rw [sub_add_cancel, show h τ = 0 from hτ] at this
          simpa [l, hdef] using this.symm⟩)
      have hlt : r < m := hr.lt_of_ne fun e => by rw [e, hum] at hrτ; linarith
      exact ⟨r + q * m, by rw [hT₀ q r hlt, hrτ]; ring⟩
  -- the slopes alternate, so a period has evenly many steps
  have hTzero : ∀ k, h (T₀ k) = 0 := fun k => hrange.subset (mem_range_self k)
  have hstep : ∀ k, d (T₀ k) * d (T₀ (k + 1)) < 0 ∧
      ∀ t ∈ Ioo (T₀ k) (T₀ (k + 1)), 0 < d (T₀ k) * h t := fun k =>
    slopes_of_consecutive_zeros hh hℓ.transverse (hTs (lt_add_one k)) (hTzero k) (hTzero _)
      fun t ht h0 => by
        obtain ⟨j, rfl⟩ := hrange.superset h0
        have := hTs.lt_iff_lt.1 ht.1
        have := hTs.lt_iff_lt.1 ht.2
        omega
  have hsign : ∀ k j : ℕ, 0 < (-1 : ℝ) ^ j * (d (T₀ k) * d (T₀ (k + j : ℕ))) := fun k j => by
    induction j with
    | zero => simpa using mul_self_pos.2 (hℓ.transverse _ (hTzero k))
    | succ j ih =>
      have h₁ := (hstep (k + j : ℕ)).1
      rw [show ((k + (j + 1) : ℕ) : ℤ) = ((k + j : ℕ) : ℤ) + 1 by push_cast; ring, pow_succ]
      by_contra hle
      nlinarith [mul_pos ih (neg_pos.2 h₁), mul_nonneg (neg_nonneg.2 (not_lt.1 hle))
        (mul_self_nonneg (d (T₀ (k + j : ℕ))))]
  obtain ⟨p, hp⟩ : Even m := by
    by_contra hodd
    have := hsign 0 m
    rw [Nat.not_even_iff_odd] at hodd
    rw [hodd.neg_one_pow, Nat.cast_zero, show ((0 + m : ℕ) : ℤ) = 0 + (m : ℤ) by push_cast; ring,
      hTn, hdn] at this
    nlinarith [mul_self_nonneg (d (T₀ 0))]
  -- start with a step above
  obtain ⟨c, hc⟩ : ∃ c : ℤ, 0 < d (T₀ c) := by
    by_contra! hneg
    nlinarith [(hstep 0).1, hneg 0, hneg (0 + 1)]
  refine ⟨fun k => T₀ (k + c), p, by omega, fun i j hij => hTs (by linarith), ?_, fun k => ?_,
    fun k τ hτ => ?_⟩
  · rw [← hrange]
    exact (Equiv.addRight c).surjective.range_comp T₀
  · rw [show k + 2 * (p : ℤ) + c = k + c + (m : ℤ) by rw [hp]; push_cast; ring, hTn]
  · have halt : ∀ k : ℤ, (0 < d (T₀ (k + c)) ↔ Even k) := fun k => by
      induction k with
      | zero => simp [hc]
      | succ i ih =>
        have := (hstep (i + c)).1
        rw [show ((i : ℤ) + 1 + c) = i + c + 1 by ring, Int.even_add_one, ← ih]
        constructor
        · intro hpos hpos'
          nlinarith
        · intro hneg
          by_contra hle
          nlinarith [hℓ.transverse _ (hTzero ((i : ℤ) + c))]
      | pred i ih =>
        have := (hstep (-(i : ℤ) - 1 + c)).1
        rw [show -(i : ℤ) - 1 + c + 1 = -i + c by ring] at this
        rw [show Even (-(i : ℤ) - 1) ↔ ¬Even (-(i : ℤ)) by simp only [Int.even_iff]; omega, ← ih]
        constructor
        · intro hpos hpos'
          nlinarith
        · intro hneg
          by_contra hle
          nlinarith
    have h₁ := (hstep (k + c)).2 τ (by rwa [show k + c + 1 = k + 1 + c by ring])
    have h₂ := halt k
    split_ifs with hk
    · exact (pos_iff_pos_of_mul_pos h₁).1 (h₂.2 hk)
    · have hle := not_lt.1 fun hpos => hk (h₂.1 hpos)
      exact neg_of_mul_pos_right h₁ hle

namespace IsLineEnumeration

variable {T : ℤ → ℝ} {p : ℕ}

/-- A crossing is on the axis. -/
theorem im_eq (hT : IsLineEnumeration ℓ n T p) (k : ℤ) : (ℓ (T k)).im = 0 :=
  hT.range_eq.subset (mem_range_self k)

/-- The crossings from a number onwards form a walk. -/
theorem isCrossingWalk (hT : IsLineEnumeration ℓ n T p) (c : ℤ) (j : ℕ) :
    IsCrossingWalk ℓ (fun k : ℕ => T (c + k)) (fun k => decide (Even (c + k))) 0 j where
  im_eq k _ := hT.im_eq _
  monotone_times := .inl fun a _ b _ hab => hT.strictMono (by simpa using hab)
  arc_side k _ _ τ hτ := by
    have hlt : T (c + k) < T (c + (k + 1 : ℕ)) := hT.strictMono (by push_cast; linarith)
    rw [uIoo_of_lt hlt, show c + ((k + 1 : ℕ) : ℤ) = c + k + 1 by push_cast; ring] at hτ
    simpa using hT.arc_side _ τ hτ
  side_succ k _ _ := by
    rw [← decide_not]
    exact decide_eq_decide.2 (by push_cast; simp only [Int.even_iff]; omega)

/-- The crossings from a number backwards form a walk. -/
theorem isCrossingWalk_backwards (hT : IsLineEnumeration ℓ n T p) (c : ℤ) (j : ℕ) :
    IsCrossingWalk ℓ (fun k : ℕ => T (c - k)) (fun k => decide (Even (c - k - 1))) 0 j where
  im_eq k _ := hT.im_eq _
  monotone_times := .inr fun a _ b _ hab => hT.strictMono (by simpa using hab)
  arc_side k _ _ τ hτ := by
    have hlt : T (c - (k + 1 : ℕ)) < T (c - k) := hT.strictMono (by push_cast; linarith)
    rw [uIoo_of_gt hlt, show c - ((k + 1 : ℕ) : ℤ) = c - k - 1 by push_cast; ring] at hτ
    simpa using hT.arc_side (c - k - 1) τ (by rwa [sub_add_cancel])
  side_succ k _ _ := by
    rw [← decide_not]
    exact decide_eq_decide.2 (by push_cast; simp only [Int.even_iff]; omega)

/-- Measured by the translation, the places of the crossings form a periodic walk. -/
theorem isPeriodicWalk (hT : IsLineEnumeration ℓ n T p) (hℓ : IsTransverseLine ℓ)
    (hper : ∀ t, ℓ (t + n) = ℓ t + a) (ha : a ≠ 0) :
    IsPeriodicWalk (fun k => (ℓ (T k)).re / a) p where
  pos := hT.pos
  add_period k := by
    rw [hT.add_period, hper, add_re, ofReal_re, add_div, div_self ha]
  injective i j h := hT.strictMono.injective (hℓ.injective (Complex.ext
    ((div_left_inj' ha).1 h) (by rw [hT.im_eq, hT.im_eq])))
  noncrossing x y hxy he := by
    have hscale : ∀ u v z : ℝ, (z / a ∈ uIoo (u / a) (v / a) ↔ (u < z ∧ z < v) ∨ (v < z ∧ z < u)) :=
      fun u v z => by
        rcases lt_or_gt_of_ne ha with h | h <;> rcases le_total u v with e | e
        · rw [uIoo_of_ge (div_le_div_of_nonpos_of_le h.le e), mem_Ioo, div_lt_div_right_of_neg h,
            div_lt_div_right_of_neg h]
          constructor
          · exact fun hz => .inl ⟨hz.2, hz.1⟩
          · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) <;> constructor <;> linarith
        · rw [uIoo_of_le (div_le_div_of_nonpos_of_le h.le e), mem_Ioo, div_lt_div_right_of_neg h,
            div_lt_div_right_of_neg h]
          constructor
          · exact fun hz => .inr ⟨hz.2, hz.1⟩
          · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) <;> constructor <;> linarith
        · rw [uIoo_of_le (div_le_div_of_nonneg_right e h.le), mem_Ioo,
            div_lt_div_iff_of_pos_right h, div_lt_div_iff_of_pos_right h]
          constructor
          · exact fun hz => .inl hz
          · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) <;> constructor <;> linarith
        · rw [uIoo_of_ge (div_le_div_of_nonneg_right e h.le), mem_Ioo,
            div_lt_div_iff_of_pos_right h, div_lt_div_iff_of_pos_right h]
          constructor
          · exact fun hz => .inr hz
          · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) <;> constructor <;> linarith
    set c := min x y
    set x' := (x - c).toNat with hx'
    set y' := (y - c).toNat with hy'
    have ex : c + (x' : ℤ) = x := by omega
    have ey : c + (y' : ℤ) = y := by omega
    have hM := (hT.isCrossingWalk c (x' + y' + 1)).isMeanderWalk hℓ
    have he' : Even (x' + y') := by
      rw [Int.even_iff] at he
      rw [Nat.even_iff]
      omega
    have := hM.noncrossing x' y' (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega)
      (fun e => hxy (by omega)) he'
    simp only [InGap, Nat.cast_add, Nat.cast_one, ← add_assoc, ex, ey] at this
    rw [hscale, hscale]
    exact this

end IsLineEnumeration

end BorderedFloer.CurveFloer
