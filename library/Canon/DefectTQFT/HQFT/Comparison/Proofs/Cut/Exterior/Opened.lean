/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Exterior.Strip

/-!
# The drawn book opened along coupons and arcs

The drawn book is cut along the rectangles of the coupons at the time `0` and moved off the
chamfered boxes there, and the collapsed hole lines of the arcs are opened to their round tubes.
What it covers is the drawn book off the thin set; two points have one image only by the seam off
the rectangles and by the collapse of the hole lines, one for each arc.

## Main definitions

* `FieldTheoryResults.CutExterior.Layout.bookDomain`: the page at the times of one turn.
* `FieldTheoryResults.CutExterior.Layout.opened`: the opened book.
* `FieldTheoryResults.CutExterior.SamePoint`: one point of the drawn book.

## Main results

* `FieldTheoryResults.CutExterior.Layout.continuousOn_opened`: it is continuous.
* `FieldTheoryResults.CutExterior.Layout.opened_notMem_thinSet`, `exists_samePoint_opened`: its image.
* `FieldTheoryResults.CutExterior.Layout.samePoint_opened_iff`: its fibres.
-/

open Set Complex
open DefectTQFT.SurgeryHQFT.OpenBook (norm_add_nine_lt_of_safe)

noncomputable section

namespace FieldTheoryResults.CutExterior

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- Two pairs that are one point of the drawn book. -/
def SamePoint (x y : ℂ × ℝ) : Prop :=
  x.1 = y.1 ∧ ∃ j : ℤ, y.2 = x.2 + j

theorem norm_add_nine_lt_of_near_strandAt (w : List (Fin (n - 1) × Bool)) {q : ℂ} {k : Fin n}
    {T : ℝ} (h : ‖q - strandAt w k T‖ ≤ 1 / 4) : ‖q + 9‖ < n + 9 := by
  have h₁ := abs_le.1 ((Complex.abs_re_le_norm _).trans h)
  have h₂ := abs_le.1 ((Complex.abs_im_le_norm _).trans h)
  have h₃ := strandAt_re_mem w k T
  have h₄ := abs_le.1 (abs_im_strandAt_le w k T)
  simp only [Complex.sub_re, Complex.sub_im] at h₁ h₂
  exact norm_add_nine_lt_of_safe (by linarith) (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩)

theorem eq_of_near_strandAt (w : List (Fin (n - 1) × Bool)) {q : ℂ} {k k' : Fin n} {T : ℝ}
    (h : ‖q - strandAt w k T‖ < 1 / 2) (h' : ‖q - strandAt w k' T‖ ≤ 1 / 2) : k = k' := by
  by_contra hk
  have h₁ := one_le_norm_strandAt_sub w hk T
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (strandAt w k T) q (strandAt w k' T)
  rw [norm_sub_rev (strandAt w k T) q] at h₂
  linarith

/-- The moved time keeps the strands where they are. -/
theorem strandAt_shiftTime (w : List (Fin (n - 1) × Bool)) (k : Fin n) {R : ℝ}
    (hR : R ∈ Icc (0 : ℝ) 1) {r : ℕ} (hr : 0 < r) {T : ℝ} (hT : T ∈ Icc (0 : ℝ) r) :
    strandAt w k (shiftTime R r T) = strandAt w k T := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hm := (strictMono_shiftTime hR hr').monotone
  rcases le_total T (1 / 4) with h | h
  · have h₁ := hm hT.1
    have h₂ := hm h
    rw [shiftTime_zero hr'] at h₁
    rw [shiftTime_mid le_rfl (by linarith)] at h₂
    rw [strandAt_of_still w k (j := 0), strandAt_of_still w k (j := 0)] <;>
      simp only [Int.cast_zero, sub_zero] <;> rw [abs_le] <;> constructor <;>
        linarith [hT.1, hR.1]
  rcases le_total T ((r : ℝ) - 1 / 4) with h' | h'
  · rw [shiftTime_mid h h']
  · have h₁ := hm hT.2
    have h₂ := hm h'
    rw [shiftTime_end hr'] at h₁
    rw [shiftTime_mid (by linarith) le_rfl] at h₂
    rw [strandAt_of_still w k (j := r), strandAt_of_still w k (j := r)] <;>
      simp only [Int.cast_natCast] <;> rw [abs_le] <;> constructor <;> linarith [hT.2, hR.1]

namespace Layout

variable (L : Layout w)

theorem openRect_subset_rect (c : Fin L.coupons) : L.openRect c ⊆ L.rect c := fun _ h =>
  ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2⟩

theorem mem_rect {c : Fin L.coupons} {q : ℂ} : q ∈ L.rect c ↔
    (L.first c : ℝ) - 3 / 8 ≤ q.re ∧ q.re ≤ (L.first c : ℝ) + L.size c - 5 / 8 ∧
      -(1 / 8) ≤ q.im ∧ q.im ≤ 1 / 8 := by
  simp [rect, Complex.mem_reProdIm, and_assoc]

theorem mem_openRect {c : Fin L.coupons} {q : ℂ} : q ∈ L.openRect c ↔
    (L.first c : ℝ) - 3 / 8 < q.re ∧ q.re < (L.first c : ℝ) + L.size c - 5 / 8 ∧
      -(1 / 8) < q.im ∧ q.im < 1 / 8 := by
  simp [openRect, Complex.mem_reProdIm, and_assoc]

theorem rect_unique {c c' : Fin L.coupons} {q : ℂ} (h : q ∈ L.rect c) (h' : q ∈ L.rect c') :
    c = c' := by
  by_contra hne
  obtain ⟨a₁, a₂, -⟩ := L.mem_rect.1 h
  obtain ⟨b₁, b₂, -⟩ := L.mem_rect.1 h'
  rcases L.apart c c' hne with e | e
  · have : (L.first c : ℝ) + L.size c ≤ L.first c' := by exact_mod_cast e
    linarith
  · have : (L.first c' : ℝ) + L.size c' ≤ L.first c := by exact_mod_cast e
    linarith

theorem ramp_nonneg (c : Fin L.coupons) (q : ℂ) : 0 ≤ L.ramp c q :=
  le_max_left _ _

theorem ramp_le_one (c : Fin L.coupons) (q : ℂ) : L.ramp c q ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem ramp_pos_iff (c : Fin L.coupons) (q : ℂ) : 0 < L.ramp c q ↔ q ∈ L.openRect c := by
  rw [ramp, lt_max_iff, L.mem_openRect]
  simp only [lt_irrefl, false_or, lt_min_iff, zero_lt_one, true_and,
    mul_pos_iff_of_pos_left (show (0 : ℝ) < 32 by norm_num)]
  constructor
  · rintro ⟨⟨a, b⟩, d, e⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨a, b, d, e⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The height of all chamfered boxes over a point. -/
def totalRamp (q : ℂ) : ℝ :=
  ∑ c, L.ramp c q

theorem totalRamp_eq {c : Fin L.coupons} {q : ℂ} (h : q ∈ L.rect c) :
    L.totalRamp q = L.ramp c q :=
  Finset.sum_eq_single c (fun c' _ hc' => le_antisymm (not_lt.1 fun hlt =>
    hc' (L.rect_unique (L.openRect_subset_rect c' ((L.ramp_pos_iff c' q).1 hlt)) h))
      (L.ramp_nonneg c' q)) fun hc => absurd (Finset.mem_univ c) hc

theorem totalRamp_eq_zero {q : ℂ} (h : ∀ c, q ∉ L.openRect c) : L.totalRamp q = 0 :=
  Finset.sum_eq_zero fun c _ => le_antisymm (not_lt.1 fun hlt => h c ((L.ramp_pos_iff c q).1 hlt))
    (L.ramp_nonneg c q)

theorem totalRamp_pos_iff (q : ℂ) : 0 < L.totalRamp q ↔ ∃ c, q ∈ L.openRect c := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    exact h.ne' (L.totalRamp_eq_zero hne)
  · rintro ⟨c, hc⟩
    rw [L.totalRamp_eq (L.openRect_subset_rect c hc)]
    exact (L.ramp_pos_iff c q).2 hc

theorem totalRamp_mem (q : ℂ) : L.totalRamp q ∈ Icc (0 : ℝ) 1 := by
  by_cases h : ∃ c, q ∈ L.openRect c
  · obtain ⟨c, hc⟩ := h
    rw [L.totalRamp_eq (L.openRect_subset_rect c hc)]
    exact ⟨L.ramp_nonneg c q, L.ramp_le_one c q⟩
  · push Not at h
    rw [L.totalRamp_eq_zero h]
    exact ⟨le_rfl, zero_le_one⟩

theorem continuous_totalRamp : Continuous L.totalRamp := by
  unfold totalRamp ramp
  fun_prop

/-- Near the slot of an input lies the plateau of its coupon. -/
theorem plateau {q : ℂ} {a : L.Arc} (h : ‖q - (L.slot a).val‖ ≤ 1 / 16) :
    q ∈ L.openRect a.1 ∧ L.totalRamp q = 1 := by
  have h₁ := abs_le.1 ((Complex.abs_re_le_norm _).trans h)
  have h₂ := abs_le.1 ((Complex.abs_im_le_norm _).trans h)
  simp only [Complex.sub_re, Complex.sub_im, Complex.natCast_re, Complex.natCast_im,
    sub_zero] at h₁ h₂
  have h₃ : ((L.slot a).val : ℝ) = L.first a.1 + (a.2 : ℕ) := by
    simp only [slot, Nat.cast_add]
  have h₄ : ((a.2 : ℕ) : ℝ) + 1 ≤ L.size a.1 := by exact_mod_cast a.2.isLt
  have h₅ : (0 : ℝ) ≤ (a.2 : ℕ) := by positivity
  have hmem : q ∈ L.openRect a.1 :=
    L.mem_openRect.2 ⟨by linarith, by linarith, by linarith, by linarith⟩
  refine ⟨hmem, ?_⟩
  rw [L.totalRamp_eq (L.openRect_subset_rect _ hmem), ramp, min_eq_left, max_eq_right zero_le_one]
  have : (1 / 32 : ℝ) ≤ min (min (q.re - ((L.first a.1 : ℝ) - 3 / 8))
      ((L.first a.1 : ℝ) + L.size a.1 - 5 / 8 - q.re)) (min (1 / 8 - q.im) (1 / 8 + q.im)) :=
    le_min (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith))
  linarith

/-- Near another slot there is no rectangle. -/
theorem notMem_rect_of_near {q : ℂ} {k : Fin n} (h : ‖q - k.val‖ ≤ 1 / 16)
    (hk : ∀ a, L.slot a ≠ k) (c : Fin L.coupons) : q ∉ L.rect c := by
  intro hq
  have h₁ := abs_le.1 ((Complex.abs_re_le_norm _).trans h)
  simp only [Complex.sub_re, Complex.natCast_re] at h₁
  obtain ⟨a₁, a₂, -⟩ := L.mem_rect.1 hq
  have e₁ : L.first c ≤ k.val := by
    by_contra hlt
    have : (k.val : ℝ) + 1 ≤ L.first c := by exact_mod_cast not_le.1 hlt
    linarith
  have e₂ : k.val < L.first c + L.size c := by
    by_contra hle
    have : (L.first c : ℝ) + L.size c ≤ k.val := by exact_mod_cast not_lt.1 hle
    linarith
  exact hk ⟨c, ⟨k.val - L.first c, by omega⟩⟩ (Fin.ext (by simp only [slot]; omega))

/-! ### The holes of the arcs -/

/-- A turn of an arc. -/
abbrev Leg : Type :=
  (a : L.Arc) × Fin (L.turns a)

/-- The offset of a point from a turn of an arc. -/
def holeAt (p : L.Leg) (x : ℂ × ℝ) : ℂ :=
  x.1 - strandAt w (L.slot p.1) (x.2 + (p.2 : ℕ))

theorem holeAt_eq (p : L.Leg) (x : ℂ × ℝ) : L.holeAt p x =
    x.1 - strandAt w ((Braid.strandPerm w ^ (p.2 : ℕ)) (L.slot p.1)) x.2 := by
  rw [holeAt, ← Int.cast_natCast, strandAt_add_int, zpow_natCast]

theorem exists_leg {k : Fin n} (hk : k ∈ L.arcSlots) (x : ℂ × ℝ) :
    ∃ p : L.Leg, L.holeAt p x = x.1 - strandAt w k x.2 := by
  obtain ⟨a, i, hi, rfl⟩ := hk
  exact ⟨⟨a, ⟨i, hi⟩⟩, L.holeAt_eq _ _⟩

theorem leg_mem_arcSlots (p : L.Leg) :
    (Braid.strandPerm w ^ (p.2 : ℕ)) (L.slot p.1) ∈ L.arcSlots :=
  ⟨p.1, p.2, p.2.isLt, rfl⟩

theorem leg_eq_of_near {p p' : L.Leg} {x : ℂ × ℝ} (h : ‖L.holeAt p x‖ < 1 / 2)
    (h' : ‖L.holeAt p' x‖ ≤ 1 / 2) : p = p' := by
  rw [holeAt_eq] at h h'
  obtain ⟨a, i⟩ := p
  obtain ⟨a', i'⟩ := p'
  obtain ⟨rfl, e⟩ := L.chain_unique i.isLt i'.isLt (eq_of_near_strandAt w h h')
  exact Sigma.ext rfl (heq_of_eq (Fin.ext e))

/-- The page at the times of one turn, with discs left out about all strands. -/
def bookDomain (w : List (Fin (n - 1) × Bool)) : Set (ℂ × ℝ) :=
  {x | x.2 ∈ Icc (0 : ℝ) 1 ∧ ‖x.1 + 9‖ ≤ n + 9 ∧ ∀ k, 1 / 20 ≤ ‖x.1 - strandAt w k x.2‖}

theorem le_norm_holeAt (p : L.Leg) {x : ℂ × ℝ} (hx : x ∈ bookDomain w) :
    1 / 20 ≤ ‖L.holeAt p x‖ := by
  rw [holeAt_eq]
  exact hx.2.2 _

theorem leg_time_mem (p : L.Leg) {x : ℂ × ℝ} (hx : x ∈ bookDomain w) :
    x.2 + (p.2 : ℕ) ∈ Icc (0 : ℝ) (L.turns p.1) := by
  have : ((p.2 : ℕ) : ℝ) + 1 ≤ L.turns p.1 := by exact_mod_cast p.2.isLt
  constructor <;> linarith [hx.1.1, hx.1.2, (Nat.cast_nonneg (p.2 : ℕ) : (0 : ℝ) ≤ (p.2 : ℕ))]

/-! ### The opening -/

/-- The abscissa of a point in the strip of a turn. -/
def stripS (p : L.Leg) (x : ℂ × ℝ) : ℝ :=
  ‖L.holeAt p x‖ - 1 / 20

/-- The ordinate of a point in the strip of a turn. -/
def stripY (p : L.Leg) (x : ℂ × ℝ) : ℝ :=
  L.stripS p x * (2 * (x.2 + (p.2 : ℕ)) / L.turns p.1 - 1)

/-- The time along the arc of an opened point. -/
def legTime (p : L.Leg) (x : ℂ × ℝ) : ℝ :=
  mixTime (L.turns p.1) (openU (L.stripS p x) (L.stripY p x) / stripWidth)
    (openV (L.stripS p x) (L.stripY p x))

/-- An opened point of a strip. -/
def legPoint (p : L.Leg) (x : ℂ × ℝ) : ℂ × ℝ :=
  (strandAt w (L.slot p.1) (L.legTime p x) +
      ((1 / 20 + openU (L.stripS p x) (L.stripY p x)) / ‖L.holeAt p x‖) • L.holeAt p x,
    L.legTime p x - (p.2 : ℕ))

open scoped Classical in
/-- **The opened book.** -/
def opened (x : ℂ × ℝ) : ℂ × ℝ :=
  if h : ∃ p : L.Leg, ‖L.holeAt p x‖ ≤ 1 / 16 then L.legPoint h.choose x
  else (x.1, shiftTime (L.totalRamp x.1) 1 x.2)

theorem opened_of_near {p : L.Leg} {x : ℂ × ℝ} (h : ‖L.holeAt p x‖ ≤ 1 / 16) :
    L.opened x = L.legPoint p x := by
  have h' : ∃ p : L.Leg, ‖L.holeAt p x‖ ≤ 1 / 16 := ⟨p, h⟩
  rw [opened, dif_pos h', L.leg_eq_of_near (p := h'.choose) (p' := p)
    (h'.choose_spec.trans_lt (by norm_num)) (h.trans (by norm_num))]

theorem opened_of_far {x : ℂ × ℝ} (h : ∀ p : L.Leg, 1 / 16 < ‖L.holeAt p x‖) :
    L.opened x = (x.1, shiftTime (L.totalRamp x.1) 1 x.2) :=
  dif_neg fun ⟨p, hp⟩ => (h p).not_ge hp

/-- The strip of a turn in the triangle, and its opened point in the rectangle. -/
theorem strip_facts {p : L.Leg} {x : ℂ × ℝ} (hx : x ∈ bookDomain w)
    (h : ‖L.holeAt p x‖ ≤ 1 / 16) :
    |L.stripY p x| ≤ L.stripS p x ∧ L.stripS p x ≤ stripWidth ∧
      openU (L.stripS p x) (L.stripY p x) / stripWidth ∈ Icc (0 : ℝ) 1 ∧
      L.legTime p x ∈ Icc (1 / 8 : ℝ) ((L.turns p.1 : ℝ) - 1 / 8) ∧
      L.holeAt p x ≠ 0 ∧
      ‖(L.legPoint p x).1 - strandAt w (L.slot p.1) (L.legTime p x)‖ =
        1 / 20 + openU (L.stripS p x) (L.stripY p x) := by
  have h₀ := L.le_norm_holeAt p hx
  have hT := L.leg_time_mem p hx
  have hr : (0 : ℝ) < L.turns p.1 := by exact_mod_cast L.turns_pos p.1
  have hs : L.stripS p x ≤ stripWidth := by
    rw [stripS, stripWidth]
    linarith
  have hs₀ : 0 ≤ L.stripS p x := sub_nonneg.2 h₀
  have hy : |L.stripY p x| ≤ L.stripS p x := by
    rw [stripY, abs_mul, abs_of_nonneg hs₀]
    refine mul_le_of_le_one_right hs₀ (abs_le.2 ⟨?_, ?_⟩)
    · linarith [div_nonneg (show (0 : ℝ) ≤ 2 * (x.2 + (p.2 : ℕ)) by linarith [hT.1]) hr.le]
    · linarith
          [(div_le_iff₀ hr).2 (show 2 * (x.2 + (p.2 : ℕ)) ≤ 2 * L.turns p.1 by linarith [hT.2])]
  obtain ⟨hu, hv, -⟩ := close_open hy hs
  have hw : (0 : ℝ) < stripWidth := by norm_num [stripWidth]
  have hμ : openU (L.stripS p x) (L.stripY p x) / stripWidth ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hu.1 hw.le, (div_le_one hw).2 hu.2⟩
  refine ⟨hy, hs, hμ, mixTime_mem (L.turns_pos _) hμ hv, norm_pos_iff.1 (by linarith), ?_⟩
  rw [legPoint, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (by linarith [hu.1]) (norm_nonneg _)),
    div_mul_cancel₀ _ (by linarith)]

/-- At the far side of a strip the opened point is the moved one. -/
theorem legPoint_of_eq {p : L.Leg} {x : ℂ × ℝ} (hx : x ∈ bookDomain w)
    (h : ‖L.holeAt p x‖ = 1 / 16) :
    L.legPoint p x = (x.1, shiftTime (L.totalRamp x.1) 1 x.2) := by
  have hr : (0 : ℝ) < L.turns p.1 := by exact_mod_cast L.turns_pos p.1
  have hT := L.leg_time_mem p hx
  have hs : L.stripS p x = stripWidth := by rw [stripS, h, stripWidth]; norm_num
  obtain ⟨hu, hv⟩ := open_width (L.stripY p x)
  have hw : stripWidth ≠ 0 := by norm_num [stripWidth]
  have hlt : L.legTime p x = shiftTime 1 (L.turns p.1) (x.2 + (p.2 : ℕ)) := by
    rw [legTime, hs, hu, hv, div_self hw, mixTime, sub_self, zero_mul, zero_add, one_mul,
      stripY, hs, mul_div_cancel_left₀ _ hw]
    congr 1
    field_simp
    ring
  have hfirst : ∀ T, |T| ≤ 1 / 4 → x.2 = T → ∀ j : ℕ, (p.2 : ℕ) = j →
      ‖x.1 - (((Braid.strandPerm w ^ j) (L.slot p.1) : ℕ) : ℂ)‖ = 1 / 16 := by
    intro T hT' e j hj
    have := h
    rw [holeAt_eq, e, hj, strandAt_of_still w _ (j := 0) (by simpa using hT')] at this
    simpa using this
  have hA : ease (x.2 + (p.2 : ℕ)) = L.totalRamp x.1 * ease x.2 := by
    rcases le_total (1 / 4) x.2 with ht | ht
    · rw [ease_of_ge ht, ease_of_ge (by linarith [(Nat.cast_nonneg (p.2 : ℕ) :
        (0 : ℝ) ≤ (p.2 : ℕ))]), mul_zero]
    have hn := hfirst x.2 (by rw [abs_of_nonneg hx.1.1]; exact ht) rfl (p.2 : ℕ) rfl
    rcases Nat.eq_zero_or_pos (p.2 : ℕ) with hi | hi
    · rw [hi, pow_zero, Equiv.Perm.one_apply] at hn
      rw [hi, (L.plateau hn.le).2, Nat.cast_zero, add_zero, one_mul]
    · have h1 : (1 : ℝ) ≤ (p.2 : ℕ) := by exact_mod_cast hi
      rw [ease_of_ge (by linarith [hx.1.1]), L.totalRamp_eq_zero fun c hc =>
        L.notMem_rect_of_near hn.le (fun a => (L.slot_between p.1 hi p.2.isLt a).symm) c
          (L.openRect_subset_rect c hc), zero_mul]
  have hB : ease ((L.turns p.1 : ℝ) - (x.2 + (p.2 : ℕ))) =
      L.totalRamp x.1 * ease (1 - x.2) := by
    have hle : ((p.2 : ℕ) : ℝ) + 1 ≤ L.turns p.1 := by exact_mod_cast p.2.isLt
    rcases le_total x.2 (3 / 4) with ht | ht
    · rw [ease_of_ge (by linarith), ease_of_ge (by linarith), mul_zero]
    have hn : ‖x.1 - (((Braid.strandPerm w ^ ((p.2 : ℕ) + 1)) (L.slot p.1) : ℕ) : ℂ)‖ =
        1 / 16 := by
      have := h
      rw [holeAt_eq, strandAt_of_still w _ (j := 1)
        (by rw [abs_le]; push_cast; constructor <;> linarith [hx.1.2]), zpow_one,
        ← Equiv.Perm.mul_apply, ← pow_succ'] at this
      exact this
    rcases (Nat.succ_le_of_lt p.2.isLt).eq_or_lt with hi | hi
    · rw [show (p.2 : ℕ) + 1 = L.turns p.1 from hi, L.slot_turns] at hn
      have hi' : ((p.2 : ℕ) : ℝ) + 1 = L.turns p.1 := by exact_mod_cast hi
      rw [(L.plateau hn.le).2, one_mul]
      congr 1
      linarith
    · have h2 : ((p.2 : ℕ) : ℝ) + 2 ≤ L.turns p.1 := by exact_mod_cast hi
      rw [ease_of_ge (show 1 / 4 ≤ (L.turns p.1 : ℝ) - (x.2 + (p.2 : ℕ)) by linarith [hx.1.2]),
        L.totalRamp_eq_zero fun c hc => L.notMem_rect_of_near hn.le
          (fun a => (L.slot_between p.1 (Nat.succ_pos _) hi a).symm) c
          (L.openRect_subset_rect c hc), zero_mul]
  refine Prod.ext ?_ ?_
  · show strandAt w _ (L.legTime p x) + _ = _
    rw [hlt, strandAt_shiftTime w _ ⟨zero_le_one, le_rfl⟩ (L.turns_pos _) hT, hs, hu, h,
      stripWidth]
    norm_num [holeAt]
  · show L.legTime p x - _ = _
    rw [hlt]
    simp only [shiftTime, hA, hB]
    ring

/-- **The opening is continuous.** -/
theorem continuousOn_opened : ContinuousOn L.opened (bookDomain w) := by
  have hh : ∀ p : L.Leg, Continuous fun x => L.holeAt p x := fun p =>
    continuous_fst.sub ((continuous_strandAt w _).comp (by fun_prop))
  set C : Option L.Leg → Set (ℂ × ℝ) := fun o => o.elim
    (bookDomain w ∩ {x | ∀ p : L.Leg, 1 / 16 ≤ ‖L.holeAt p x‖})
    fun p => bookDomain w ∩ {x | ‖L.holeAt p x‖ ≤ 1 / 16} with hC
  have hcov : bookDomain w = ⋃ o, C o := by
    ext x
    simp only [mem_iUnion, Option.exists, hC, Option.elim_none, Option.elim_some, mem_inter_iff,
      mem_ofPred_eq]
    refine ⟨fun hx => ?_, fun hx => hx.elim (fun h => h.1) fun ⟨p, h⟩ => h.1⟩
    by_cases h : ∀ p : L.Leg, 1 / 16 ≤ ‖L.holeAt p x‖
    · exact Or.inl ⟨hx, h⟩
    · push Not at h
      obtain ⟨p, hp⟩ := h
      exact Or.inr ⟨p, hx, hp.le⟩
  have hdom : IsClosed (bookDomain w) := by
    refine (isClosed_Icc.preimage continuous_snd).inter
      ((isClosed_le (f := fun x : ℂ × ℝ => ‖x.1 + 9‖) (by fun_prop) continuous_const).inter ?_)
    show IsClosed {x : ℂ × ℝ | ∀ k, 1 / 20 ≤ ‖x.1 - strandAt w k x.2‖}
    rw [ofPred_forall]
    exact isClosed_iInter fun k => isClosed_le continuous_const
      (continuous_fst.sub ((continuous_strandAt w k).comp continuous_snd)).norm
  rw [hcov]
  refine (locallyFinite_of_finite C).continuousOn_iUnion (fun o => ?_) fun o => ?_
  · cases o with
    | none =>
      refine hdom.inter ?_
      rw [ofPred_forall]
      exact isClosed_iInter fun p => isClosed_le continuous_const (hh p).norm
    | some p => exact hdom.inter (isClosed_le (hh p).norm continuous_const)
  cases o with
  | none =>
    refine (continuous_fst.prodMk (continuous_shiftTime.comp
      ((L.continuous_totalRamp.comp continuous_fst).prodMk
        ((continuous_const (y := (1 : ℝ))).prodMk continuous_snd)))).continuousOn.congr
      fun x hx => ?_
    by_cases h : ∀ p : L.Leg, 1 / 16 < ‖L.holeAt p x‖
    · exact L.opened_of_far h
    · push Not at h
      obtain ⟨p, hp⟩ := h
      exact (L.opened_of_near hp).trans (L.legPoint_of_eq hx.1 (le_antisymm hp (hx.2 p)))
  | some p =>
    refine ContinuousOn.congr ?_ fun x hx => L.opened_of_near (p := p) hx.2
    have hS : Continuous (L.stripS p) := (hh p).norm.sub continuous_const
    have hSY : Continuous fun x => (L.stripS p x, L.stripY p x) :=
      hS.prodMk (hS.mul (by fun_prop))
    have hU := continuous_openU.comp hSY
    have hTime : Continuous (L.legTime p) :=
      (continuous_mixTime (L.turns p.1)).comp
        ((hU.div_const _).prodMk (continuous_openV.comp hSY))
    refine (((continuous_strandAt w _).comp hTime).continuousOn.add
      (ContinuousOn.smul (f := fun x => (1 / 20 + openU (L.stripS p x) (L.stripY p x)) /
        ‖L.holeAt p x‖) ?_ (hh p).continuousOn)).prodMk (hTime.sub continuous_const).continuousOn
    exact (continuous_const.add hU).continuousOn.div (hh p).norm.continuousOn fun x hx => by
      linarith [L.le_norm_holeAt p hx.1]

/-! ### The image -/

/-- A strand near an opened point. -/
theorem legPoint_near {p : L.Leg} {x : ℂ × ℝ} (hx : x ∈ bookDomain w)
    (h : ‖L.holeAt p x‖ ≤ 1 / 16) :
    ‖(L.legPoint p x).1 - strandAt w ((Braid.strandPerm w ^ (p.2 : ℕ)) (L.slot p.1))
      (L.legPoint p x).2‖ = 1 / 20 + openU (L.stripS p x) (L.stripY p x) := by
  rw [← zpow_natCast, ← strandAt_add_int, show (L.legPoint p x).2 + ((p.2 : ℕ) : ℤ) =
    L.legTime p x by simp [legPoint]]
  exact (L.strip_facts hx h).2.2.2.2.2

/-- **The opened book avoids the discs about the link.** -/
theorem opened_mem_linkPage {x : ℂ × ℝ} (hx : x ∈ bookDomain w) : L.opened x ∈ L.linkPage := by
  by_cases hp : ∃ p : L.Leg, ‖L.holeAt p x‖ ≤ 1 / 16
  · obtain ⟨p, hp⟩ := hp
    rw [L.opened_of_near hp]
    have e := L.legPoint_near hx hp
    obtain ⟨hy, hs, -⟩ := L.strip_facts hx hp
    obtain ⟨⟨-, hu⟩, -⟩ := close_open hy hs
    rw [stripWidth] at hu
    refine ⟨(norm_add_nine_lt_of_near_strandAt w (by rw [e]; linarith)).le, fun k hk => ?_⟩
    by_contra hlt
    exact hk (eq_of_near_strandAt w (lt_trans (not_le.1 hlt) (by norm_num))
      (by rw [e]; linarith) ▸ L.leg_mem_arcSlots p)
  · push Not at hp
    rw [L.opened_of_far hp]
    refine ⟨hx.2.1, fun k _ => ?_⟩
    show 1 / 20 ≤ ‖x.1 - strandAt w k (shiftTime (L.totalRamp x.1) 1 x.2)‖
    have := strandAt_shiftTime w k (L.totalRamp_mem x.1) (r := 1) Nat.one_pos
      (T := x.2) (by simpa using hx.1)
    rw [Nat.cast_one] at this
    rw [this]
    exact hx.2.2 k

/-- **Inside, the opened book avoids the thin set.** -/
theorem opened_notMem_thinSet {x : ℂ × ℝ} (hx : x ∈ bookDomain w) (ht : x.2 ∈ Ioo (0 : ℝ) 1)
    (hin : ∀ k ∈ L.arcSlots, 1 / 20 < ‖x.1 - strandAt w k x.2‖) : L.opened x ∉ L.thinSet := by
  by_cases hp : ∃ p : L.Leg, ‖L.holeAt p x‖ ≤ 1 / 16
  · obtain ⟨p, hp⟩ := hp
    rw [L.opened_of_near hp]
    have e := L.legPoint_near hx hp
    obtain ⟨-, hs, -⟩ := L.strip_facts hx hp
    have hs₀ : 0 < L.stripS p x := by
      rw [stripS, sub_pos, holeAt_eq]
      exact hin _ (L.leg_mem_arcSlots p)
    have hr : (0 : ℝ) < L.turns p.1 := by exact_mod_cast L.turns_pos p.1
    have hle : ((p.2 : ℕ) : ℝ) + 1 ≤ L.turns p.1 := by exact_mod_cast p.2.isLt
    have h0 : (0 : ℝ) ≤ (p.2 : ℕ) := by positivity
    have hy : |L.stripY p x| < L.stripS p x := by
      rw [stripY, abs_mul, abs_of_pos hs₀]
      refine mul_lt_of_lt_one_right hs₀ (abs_lt.2 ⟨?_, ?_⟩)
      · linarith [div_pos (show (0 : ℝ) < 2 * (x.2 + (p.2 : ℕ)) by linarith [ht.1]) hr]
      · linarith [(div_lt_iff₀ hr).2
          (show 2 * (x.2 + (p.2 : ℕ)) < 2 * L.turns p.1 by linarith [ht.2])]
    obtain ⟨hu, hv⟩ := open_pos hy hs
    obtain ⟨⟨-, huw⟩, -⟩ := close_open hy.le hs
    rw [stripWidth] at huw
    have hT := mixTime_mem_Ioo (L.turns_pos p.1) (L.strip_facts hx hp).2.2.1 hv
    rintro (⟨c, hc, hT'⟩ | ⟨k, hk, hnear⟩)
    · obtain ⟨j, hj⟩ := timeDist_le_iff.1 hT'
      have hj' : |(L.legPoint p x).2 - j| ≤ 1 / 4 := by
        linarith [L.ramp_le_one c (L.legPoint p x).1]
      rw [strandAt_of_still w _ hj', ← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add] at e
      by_cases hcs : ∃ a, L.slot a = (Braid.strandPerm w ^ (j + (p.2 : ℕ))) (L.slot p.1)
      swap
      · push Not at hcs
        exact L.notMem_rect_of_near (by rw [e]; linarith) hcs c hc
      obtain ⟨a, ha⟩ := hcs
      have hb : |(L.legPoint p x).2 - j| ≤ 1 / 8 := by
        linarith [L.ramp_le_one c (L.legPoint p x).1]
      obtain ⟨hb₁, hb₂⟩ := abs_le.1 hb
      have e2 : (L.legPoint p x).2 = L.legTime p x - (p.2 : ℕ) := rfl
      rw [e2] at hb₁ hb₂
      have hT₁ : (1 / 8 : ℝ) < L.legTime p x := hT.1
      have hT₂ : L.legTime p x < (L.turns p.1 : ℝ) - 1 / 8 := hT.2
      have hj₀ : (0 : ℤ) < j + (p.2 : ℕ) := by
        exact_mod_cast show (0 : ℝ) < (j : ℝ) + (p.2 : ℕ) by linarith
      have hj₁ : j + (p.2 : ℕ) < (L.turns p.1 : ℤ) := by
        exact_mod_cast show (j : ℝ) + (p.2 : ℕ) < (L.turns p.1 : ℝ) by linarith
      obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le hj₀.le
      rw [hi, zpow_natCast] at ha
      exact L.slot_between p.1 (by omega) (by omega) a ha.symm
    · obtain rfl := eq_of_near_strandAt w (hnear.trans_lt (by norm_num))
        (show ‖_ - strandAt w ((Braid.strandPerm w ^ (p.2 : ℕ)) (L.slot p.1))
          (L.legPoint p x).2‖ ≤ 1 / 2 by rw [e]; linarith)
      linarith
  · push Not at hp
    rw [L.opened_of_far hp]
    rintro (⟨c, hc, hT'⟩ | ⟨k, hk, hnear⟩)
    · rw [← L.totalRamp_eq hc] at hT'
      obtain ⟨j, hj⟩ := timeDist_le_iff.1 hT'
      have hm := strictMono_shiftTime (L.totalRamp_mem x.1) le_rfl
      have h₁ := hm ht.1
      have h₂ := hm ht.2
      rw [shiftTime_zero le_rfl] at h₁
      rw [shiftTime_end le_rfl] at h₂
      obtain ⟨hj₁, hj₂⟩ := abs_le.1 hj
      rcases le_or_gt j 0 with hj' | hj'
      · have : (j : ℝ) ≤ 0 := by exact_mod_cast hj'
        linarith
      · have : (1 : ℝ) ≤ j := by exact_mod_cast hj'
        linarith
    · obtain ⟨p, e⟩ := L.exists_leg hk x
      have h1 := hp p
      rw [e] at h1
      have h2 := strandAt_shiftTime w k (L.totalRamp_mem x.1) (r := 1) Nat.one_pos
        (T := x.2) (by simpa using hx.1)
      rw [Nat.cast_one] at h2
      change ‖x.1 - strandAt w k (shiftTime (L.totalRamp x.1) 1 x.2)‖ ≤ 1 / 20 at hnear
      rw [h2] at hnear
      linarith

/-- Off the thin set, the time along an arc near it keeps away from the ends of the arc. -/
theorem arcTime_mem_of_notMem_thinSet {q : ℂ} {T : ℝ} {k : Fin n} (hz' : (q, T) ∉ L.thinSet)
    (hnear : ‖q - strandAt w k T‖ ≤ 1 / 16) {a : L.Arc} {i : ℕ} (hi : i < L.turns a)
    (e : (Braid.strandPerm w ^ i) (L.slot a) = (Braid.strandPerm w ^ ⌊T⌋) k) :
    strandAt w (L.slot a) (Int.fract T + i) = strandAt w k T ∧
      Int.fract T + (i : ℝ) ∈ Icc (1 / 8 : ℝ) ((L.turns a : ℝ) - 1 / 8) := by
  set T₁ := Int.fract T + (i : ℝ) with hT₁
  have hs : strandAt w (L.slot a) T₁ = strandAt w k T := by
    rw [hT₁, ← Int.cast_natCast, strandAt_add_int, zpow_natCast, e, ← strandAt_add_int,
      Int.fract_add_floor]
  have hi' : (i : ℝ) + 1 ≤ L.turns a := by exact_mod_cast hi
  have hroof : ∀ j : ℤ, |T₁ - j| < 1 / 8 → ∀ b, (Braid.strandPerm w ^ j) (L.slot a) = L.slot b →
      False := by
    intro j hj b hb
    have hst : ‖q - (L.slot b).val‖ ≤ 1 / 16 := by
      rw [← hb, ← strandAt_of_still w (L.slot a) (T := T₁) (by linarith), hs]
      exact hnear
    obtain ⟨hq, hR⟩ := L.plateau hst
    refine hz' (Or.inl ⟨b.1, L.openRect_subset_rect _ hq, ?_⟩)
    rw [← L.totalRamp_eq (L.openRect_subset_rect _ hq), hR, mul_one]
    refine timeDist_le_iff.2 ⟨⌊T⌋ + j - i, ?_⟩
    rw [show T - ((⌊T⌋ + j - i : ℤ) : ℝ) = T₁ - j by
      rw [hT₁, ← Int.self_sub_floor]; push_cast; ring]
    exact hj.le
  have h₀ := Int.fract_nonneg T
  have h₁ := Int.fract_lt_one T
  have h₂ : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  refine ⟨hs, ?_, ?_⟩
  · by_contra hlt
    refine hroof 0 ?_ a (by simp)
    rw [Int.cast_zero, sub_zero, abs_of_nonneg (by positivity)]
    exact not_le.1 hlt
  · by_contra hlt
    refine hroof (L.turns a) ?_ (L.next a) (by rw [zpow_natCast]; exact L.slot_turns a)
    rw [Int.cast_natCast, abs_lt]
    constructor <;> linarith [not_le.1 hlt]

/-- The strips of the turns of an arc open onto its tube between the two ends. -/
theorem exists_legPoint_eq {a : L.Arc} {T₁ : ℝ}
    (hT₁ : T₁ ∈ Icc (1 / 8 : ℝ) ((L.turns a : ℝ) - 1 / 8)) {o : ℂ} (ho : 1 / 20 < ‖o‖)
    (ho' : ‖o‖ ≤ 1 / 16) : ∃ i : Fin (L.turns a), ∃ x ∈ bookDomain w,
      ‖L.holeAt ⟨a, i⟩ x‖ ≤ 1 / 16 ∧
        L.legPoint ⟨a, i⟩ x = (strandAt w (L.slot a) T₁ + o, T₁ - (i : ℕ)) := by
  set r := L.turns a
  have hr : 0 < r := L.turns_pos a
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hw : (0 : ℝ) < stripWidth := by norm_num [stripWidth]
  set u := ‖o‖ - 1 / 20 with hu_def
  have hu : u ∈ Icc 0 stripWidth := by
    rw [stripWidth]
    constructor <;> rw [hu_def] <;> linarith
  obtain ⟨v, hv, hmix⟩ := exists_mixTime_eq hr (u / stripWidth) hT₁
  obtain ⟨hY, hS, eU, eV⟩ := open_close hu hv
  set s := closeS u v with hs_def
  have hs₀ : 0 < s := lt_min (by nlinarith [abs_nonneg v]) (by linarith [hu.1])
  set T' := (r : ℝ) * (closeY u v / s + 1) / 2 with hT'
  have hYs : |closeY u v / s| ≤ 1 := by
    rw [abs_div, abs_of_pos hs₀, div_le_one hs₀]
    exact hY
  obtain ⟨hY₁, hY₂⟩ := abs_le.1 hYs
  have hT'mem : T' ∈ Icc (0 : ℝ) r := by constructor <;> rw [hT'] <;> nlinarith
  obtain ⟨i', hi'', ht'⟩ : ∃ i' : ℕ, i' < r ∧ T' - i' ∈ Icc (0 : ℝ) 1 := by
    rcases hT'mem.2.lt_or_eq with h | h
    · refine ⟨⌊T'⌋₊, Nat.floor_lt hT'mem.1 |>.2 h, ?_⟩
      constructor <;> linarith [Nat.floor_le hT'mem.1, Nat.lt_floor_add_one T']
    · refine ⟨r - 1, by omega, ?_⟩
      rw [Nat.cast_sub hr, h]
      constructor <;> norm_num
  set p : L.Leg := ⟨a, ⟨i', hi''⟩⟩
  have ho0 : 0 < ‖o‖ := lt_trans (by norm_num) ho
  set x : ℂ × ℝ := (strandAt w (L.slot a) T' + ((1 / 20 + s) / ‖o‖) • o, T' - i') with hx_def
  have hhole : L.holeAt p x = ((1 / 20 + s) / ‖o‖) • o := by
    show _ + _ - strandAt w (L.slot a) (T' - (i' : ℝ) + (i' : ℕ)) = _
    rw [sub_add_cancel, add_sub_cancel_left]
  have hnorm : ‖L.holeAt p x‖ = 1 / 20 + s := by
    rw [hhole, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) ho0.le),
      div_mul_cancel₀ _ ho0.ne']
  have hnearx : ‖L.holeAt p x‖ ≤ 1 / 16 := by
    rw [hnorm]
    rw [stripWidth] at hS
    linarith
  have hxdom : x ∈ bookDomain w := by
    have e' := L.holeAt_eq p x
    refine ⟨ht', (norm_add_nine_lt_of_near_strandAt w
      (k := (Braid.strandPerm w ^ i') (L.slot a)) (T := x.2) ?_).le, fun k' => ?_⟩
    · rw [← e']
      linarith
    · by_contra hlt
      obtain rfl := eq_of_near_strandAt w (lt_trans (not_le.1 hlt) (by norm_num))
        (show ‖_ - strandAt w ((Braid.strandPerm w ^ (p.2 : ℕ)) (L.slot p.1)) x.2‖ ≤ 1 / 2 by
          rw [← e']; linarith)
      rw [← e', hnorm] at hlt
      linarith
  have hS' : L.stripS p x = s := by rw [stripS, hnorm]; ring
  have hY' : L.stripY p x = closeY u v := by
    show L.stripS p x * (2 * (T' - (i' : ℝ) + (i' : ℕ)) / (r : ℝ) - 1) = _
    rw [hS', sub_add_cancel, hT']
    field_simp
    ring
  have hlt : L.legTime p x = T₁ := by rw [legTime, hS', hY', eU, eV]; exact hmix
  refine ⟨⟨i', hi''⟩, x, hxdom, hnearx, Prod.ext ?_ ?_⟩
  · show strandAt w (L.slot a) (L.legTime p x) + _ = _
    rw [hlt, hS', hY', eU, hhole, smul_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (by linarith) ho0.le), div_mul_cancel₀ _ ho0.ne', hu_def,
      add_sub_cancel, div_mul_div_cancel₀ (by linarith), div_self ho0.ne', one_smul]
  · show L.legTime p x - (i' : ℝ) = _
    rw [hlt]

/-- Near the arcs the opened book covers the drawn book off the thin set. -/
theorem exists_samePoint_opened_of_near {q : ℂ} {T : ℝ} (hz' : (q, T) ∉ L.thinSet) {k : Fin n}
    (hk : k ∈ L.arcSlots) (hnear : ‖q - strandAt w k T‖ ≤ 1 / 16) :
    ∃ x ∈ bookDomain w, SamePoint (L.opened x) (q, T) := by
  have hfar : 1 / 20 < ‖q - strandAt w k T‖ := by
    by_contra hle
    exact hz' (Or.inr ⟨k, hk, not_lt.1 hle⟩)
  obtain ⟨a, i, hi, e⟩ := (L.zpow_mem_arcSlots_iff ⌊T⌋ k).2 hk
  obtain ⟨hs, hrange⟩ := L.arcTime_mem_of_notMem_thinSet hz' hnear hi e
  obtain ⟨i', x, hx, hn, hp⟩ := L.exists_legPoint_eq hrange hfar hnear
  refine ⟨x, hx, ?_⟩
  rw [L.opened_of_near hn, hp, hs, add_sub_cancel]
  refine ⟨rfl, ⌊T⌋ + (i' : ℕ) - i, ?_⟩
  push_cast
  rw [← Int.self_sub_floor]
  ring

/-- Away from the arcs the opened book covers the drawn book off the thin set. -/
theorem exists_samePoint_opened_of_far {q : ℂ} {T : ℝ} (hz : (q, T) ∈ L.linkPage)
    (hz' : (q, T) ∉ L.thinSet) (hnear : ∀ k ∈ L.arcSlots, 1 / 16 < ‖q - strandAt w k T‖) :
    ∃ x ∈ bookDomain w, SamePoint (L.opened x) (q, T) := by
  set R := L.totalRamp q
  have hR := L.totalRamp_mem q
  set T₀ := Int.fract T
  have h₀ := Int.fract_nonneg T
  have h₁ := Int.fract_lt_one T
  have hrange : T₀ ∈ Icc (R / 8) (1 - R / 8) := by
    by_cases hc : ∃ c, q ∈ L.openRect c
    swap
    · push Not at hc
      rw [show R = 0 from L.totalRamp_eq_zero hc]
      constructor <;> linarith
    obtain ⟨c, hc⟩ := hc
    have hc' := L.openRect_subset_rect c hc
    have hroof : ∀ j : ℤ, R / 8 < |T - j| := fun j => by
      by_contra hle
      refine hz' (Or.inl ⟨c, hc', timeDist_le_iff.2 ⟨j, ?_⟩⟩)
      rw [← L.totalRamp_eq hc']
      show |T - j| ≤ 1 / 8 * R
      linarith [not_lt.1 hle]
    constructor
    · have := hroof ⌊T⌋
      rw [Int.self_sub_floor, abs_of_nonneg h₀] at this
      exact this.le
    · have := hroof (⌊T⌋ + 1)
      push_cast at this
      rw [← sub_sub, Int.self_sub_floor, abs_of_nonpos (by linarith)] at this
      linarith
  obtain ⟨t, ht, et⟩ := intermediate_value_Icc (zero_le_one (α := ℝ))
    (continuous_shiftTime.comp
        (by fun_prop : Continuous fun t : ℝ => (R, (1 : ℝ), t))).continuousOn
    (show T₀ ∈ Icc (shiftTime R 1 0) (shiftTime R 1 1) by
      rwa [shiftTime_zero le_rfl, shiftTime_end le_rfl])
  have hst : ∀ k, ‖q - strandAt w k t‖ =
      ‖q - strandAt w ((Braid.strandPerm w ^ (-⌊T⌋)) k) T‖ := fun k => by
    have h2 := strandAt_shiftTime w k hR (r := 1) Nat.one_pos (T := t) (by simpa using ht)
    rw [Nat.cast_one] at h2
    rw [← h2, show shiftTime R 1 t = T₀ from et, ← strandAt_add_int]
    congr 3
    push_cast
    rw [← sub_eq_add_neg, Int.self_sub_floor]
  set x : ℂ × ℝ := (q, t)
  have hdist : ∀ k, 1 / 20 ≤ ‖q - strandAt w k t‖ := fun k => by
    rw [hst]
    by_cases hk : (Braid.strandPerm w ^ (-⌊T⌋)) k ∈ L.arcSlots
    · linarith [hnear _ hk]
    · exact hz.2 _ hk
  have hxdom : x ∈ bookDomain w := ⟨ht, hz.1, hdist⟩
  refine ⟨x, hxdom, ?_⟩
  rw [L.opened_of_far fun p => ?_]
  · exact ⟨rfl, ⌊T⌋, by
      show T = shiftTime R 1 t + _
      rw [show shiftTime R 1 t = T₀ from et, Int.fract_add_floor]⟩
  · rw [holeAt_eq, hst]
    exact hnear _ ((L.zpow_mem_arcSlots_iff _ _).2 (L.leg_mem_arcSlots p))

/-- **The opened book covers the drawn book off the thin set.** -/
theorem exists_samePoint_opened {z : ℂ × ℝ} (hz : z ∈ L.linkPage) (hz' : z ∉ L.thinSet) :
    ∃ x ∈ bookDomain w, SamePoint (L.opened x) z := by
  by_cases h : ∃ k ∈ L.arcSlots, ‖z.1 - strandAt w k z.2‖ ≤ 1 / 16
  · obtain ⟨k, hk, hn⟩ := h
    exact L.exists_samePoint_opened_of_near hz' hk hn
  · push Not at h
    exact L.exists_samePoint_opened_of_far hz hz' h

/-! ### The fibres -/

/-- The opened points at the two ends of a seam off the rectangles are one point. -/
theorem samePoint_opened_seam {q : ℂ} (hq : ∀ c, q ∉ L.openRect c) :
    SamePoint (L.opened (q, 0)) (L.opened (q, 1)) := by
  have hst : ∀ k, strandAt w k 1 = strandAt w (Braid.strandPerm w k) 0 := fun k => by
    rw [← strandAt_add_one, zero_add]
  by_cases hp : ∃ p : L.Leg, ‖L.holeAt p (q, 0)‖ ≤ 1 / 16
  · obtain ⟨⟨a, ⟨i, hi⟩⟩, hp⟩ := hp
    rcases Nat.eq_zero_or_pos i with rfl | hi₀
    · have := hp
      rw [holeAt_eq, pow_zero, Equiv.Perm.one_apply,
        strandAt_of_still w _ (j := 0) (by norm_num)] at this
      exact absurd (L.plateau (by simpa using this)).1 (hq a.1)
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi₀
    set p : L.Leg := ⟨a, ⟨i + 1, hi⟩⟩
    set p' : L.Leg := ⟨a, ⟨i, by omega⟩⟩
    have e : L.holeAt p' (q, 1) = L.holeAt p (q, 0) := by
      simp only [holeAt, p, p', Nat.cast_add, Nat.cast_one]
      congr 2
      ring
    have es : L.stripS p' (q, 1) = L.stripS p (q, 0) := by rw [stripS, stripS, e]
    have ey : L.stripY p' (q, 1) = L.stripY p (q, 0) := by
      simp only [stripY, es, p, p', Nat.cast_add, Nat.cast_one]
      ring
    rw [L.opened_of_near hp, L.opened_of_near (p := p') (e ▸ hp)]
    refine ⟨?_, 1, ?_⟩
    · simp only [legPoint, legTime, es, ey, e]
      rfl
    · simp only [legPoint, legTime, es, ey]
      show _ - ((i : ℕ) : ℝ) = _ - (((i + 1 : ℕ)) : ℝ) + _
      push_cast
      ring
  · push Not at hp
    rw [L.opened_of_far hp, L.opened_of_far fun p => ?_]
    · simp only [L.totalRamp_eq_zero hq, shiftTime_of_zero]
      exact ⟨rfl, 1, by norm_num⟩
    · obtain ⟨p', e⟩ := L.exists_leg ((L.strandPerm_mem_arcSlots_iff _).2 (L.leg_mem_arcSlots p))
        (q, 0)
      rw [holeAt_eq, hst]
      exact e ▸ hp p'

/-- Two points of one hole line of an arc open to one point. -/
theorem samePoint_opened_hole {a : L.Arc} {i i' : Fin (L.turns a)} {x y : ℂ × ℝ}
    (hx : ‖L.holeAt ⟨a, i⟩ x‖ = 1 / 20) (e : L.holeAt ⟨a, i⟩ x = L.holeAt ⟨a, i'⟩ y) :
    SamePoint (L.opened x) (L.opened y) := by
  rw [L.opened_of_near (p := ⟨a, i⟩) (by rw [hx]; norm_num),
    L.opened_of_near (p := ⟨a, i'⟩) (by rw [← e, hx]; norm_num)]
  refine ⟨?_, (i : ℤ) - (i' : ℤ), ?_⟩ <;>
    simp only [legPoint, legTime, stripY, stripS, ← e, hx, sub_self, zero_mul]
  push_cast
  ring

/-- An opened point is away from the arcs if its point was. -/
theorem norm_opened_sub_of_far {z : ℂ × ℝ} (hz : z ∈ bookDomain w)
    (hp : ∀ p : L.Leg, 1 / 16 < ‖L.holeAt p z‖) {k : Fin n} (hk : k ∈ L.arcSlots) :
    1 / 16 < ‖(L.opened z).1 - strandAt w k (L.opened z).2‖ := by
  obtain ⟨p, e⟩ := L.exists_leg hk z
  have h2 := strandAt_shiftTime w k (L.totalRamp_mem z.1) (r := 1) Nat.one_pos
    (T := z.2) (by simpa using hz.1)
  rw [Nat.cast_one] at h2
  rw [L.opened_of_far hp]
  show 1 / 16 < ‖z.1 - strandAt w k (shiftTime (L.totalRamp z.1) 1 z.2)‖
  rw [h2, ← e]
  exact hp p

/-- An opened point of a strip is near an arc. -/
theorem exists_norm_opened_sub_le {z : ℂ × ℝ} (hz : z ∈ bookDomain w) {p : L.Leg}
    (hp : ‖L.holeAt p z‖ ≤ 1 / 16) :
    ∃ k ∈ L.arcSlots, ‖(L.opened z).1 - strandAt w k (L.opened z).2‖ ≤ 1 / 16 := by
  refine ⟨_, L.leg_mem_arcSlots p, ?_⟩
  obtain ⟨hy', hs', -⟩ := L.strip_facts hz hp
  obtain ⟨⟨-, hu⟩, -⟩ := close_open hy' hs'
  rw [L.opened_of_near hp, L.legPoint_near hz hp]
  rw [stripWidth] at hu
  linarith

/-- Two turns with one opened point are turns of one arc, at one time along it. -/
theorem arc_eq_of_samePoint_legPoint {a a' : L.Arc} {i : Fin (L.turns a)} {i' : Fin (L.turns a')}
    {x y : ℂ × ℝ} (hx : x ∈ bookDomain w) (hy : y ∈ bookDomain w)
    (hp : ‖L.holeAt ⟨a, i⟩ x‖ ≤ 1 / 16) (hp' : ‖L.holeAt ⟨a', i'⟩ y‖ ≤ 1 / 16)
    (e₁ : (L.legPoint ⟨a, i⟩ x).1 = (L.legPoint ⟨a', i'⟩ y).1) {j : ℤ}
    (d : (L.legPoint ⟨a', i'⟩ y).2 = (L.legPoint ⟨a, i⟩ x).2 + j) :
    a = a' ∧ L.legTime ⟨a', i'⟩ y = L.legTime ⟨a, i⟩ x := by
  have nx := L.legPoint_near hx hp
  have ny := L.legPoint_near hy hp'
  obtain ⟨hyx, hsx, -, hTx, -, -⟩ := L.strip_facts hx hp
  obtain ⟨hyy, hsy, -, hTy, -, -⟩ := L.strip_facts hy hp'
  obtain ⟨⟨-, hux⟩, -⟩ := close_open hyx hsx
  obtain ⟨⟨-, huy⟩, -⟩ := close_open hyy hsy
  rw [stripWidth] at hux huy
  rw [← e₁, d, strandAt_add_int, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add] at ny
  have hk := eq_of_near_strandAt w (by rw [nx]; linarith) (by rw [ny]; linarith)
  rw [← zpow_natCast] at hk
  have hd : L.legTime ⟨a', i'⟩ y - (i' : ℕ) = L.legTime ⟨a, i⟩ x - (i : ℕ) + j := d
  have hr₁ := hTx.1
  have hr₂ := hTx.2
  have hr₃ := hTy.1
  have hr₄ := hTy.2
  have hz : (Braid.strandPerm w ^ (j + (i' : ℕ) - (i : ℕ))) (L.slot a') = L.slot a := by
    refine (Braid.strandPerm w ^ ((i : ℕ) : ℤ)).injective ?_
    rw [← Equiv.Perm.mul_apply, ← zpow_add, add_sub_cancel]
    exact hk.symm
  have hlo : -(L.turns a : ℤ) < j + (i' : ℕ) - (i : ℕ) := by
    exact_mod_cast show -(L.turns a : ℝ) < (j : ℝ) + (i' : ℕ) - (i : ℕ) by linarith
  have hhi : j + (i' : ℕ) - (i : ℕ) < (L.turns a' : ℤ) := by
    exact_mod_cast show (j : ℝ) + (i' : ℕ) - (i : ℕ) < (L.turns a' : ℝ) by linarith
  obtain ⟨he, hd0⟩ : a = a' ∧ j + (i' : ℕ) - (i : ℕ) = 0 := by
    obtain ⟨d', hd'⟩ | ⟨d', hd'⟩ : (∃ d' : ℕ, j + (i' : ℕ) - (i : ℕ) = d') ∨
        ∃ d' : ℕ, j + (i' : ℕ) - (i : ℕ) = -(d' : ℤ) := by
      rcases le_total 0 (j + (i' : ℕ) - (i : ℕ) : ℤ) with h | h
      · exact Or.inl ⟨_, (Int.toNat_of_nonneg h).symm⟩
      · exact Or.inr ⟨_, by rw [Int.toNat_of_nonneg (neg_nonneg.2 h), neg_neg]⟩
    · rw [hd', zpow_natCast] at hz
      obtain ⟨e', h0⟩ := L.chain_unique (a := a') (i := d') (a' := a) (i' := 0) (by omega)
        (L.turns_pos a) (by simpa using hz)
      exact ⟨e'.symm, by omega⟩
    · have hz' : (Braid.strandPerm w ^ d') (L.slot a) = L.slot a' := by
        rw [← hz, hd', ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add, add_neg_cancel,
          zpow_zero, Equiv.Perm.one_apply]
      obtain ⟨e', h0⟩ := L.chain_unique (a := a) (i := d') (a' := a') (i' := 0) (by omega)
        (L.turns_pos a') (by simpa using hz')
      exact ⟨e', by omega⟩
  refine ⟨he, ?_⟩
  have : (j : ℝ) + (i' : ℕ) - (i : ℕ) = 0 := by exact_mod_cast hd0
  linarith

/-- Two turns of one arc with one opened point at one time have one offset from it. -/
theorem holeAt_eq_of_samePoint_legPoint {a : L.Arc} {i i' : Fin (L.turns a)} {x y : ℂ × ℝ}
    (hx : x ∈ bookDomain w) (hy : y ∈ bookDomain w) (hp : ‖L.holeAt ⟨a, i⟩ x‖ ≤ 1 / 16)
    (hp' : ‖L.holeAt ⟨a, i'⟩ y‖ ≤ 1 / 16)
    (e₁ : (L.legPoint ⟨a, i⟩ x).1 = (L.legPoint ⟨a, i'⟩ y).1)
    (hTT : L.legTime ⟨a, i'⟩ y = L.legTime ⟨a, i⟩ x) :
    L.holeAt ⟨a, i⟩ x = L.holeAt ⟨a, i'⟩ y ∧ L.stripY ⟨a, i'⟩ y = L.stripY ⟨a, i⟩ x := by
  obtain ⟨hyx, hsx, hμ, -, hox, ex⟩ := L.strip_facts hx hp
  obtain ⟨hyy, hsy, -, -, -, ey⟩ := L.strip_facts hy hp'
  obtain ⟨⟨hux₀, -⟩, -, csx, cyx⟩ := close_open hyx hsx
  obtain ⟨-, -, csy, cyy⟩ := close_open hyy hsy
  have hoff : (L.legPoint ⟨a, i'⟩ y).1 - strandAt w (L.slot a) (L.legTime ⟨a, i'⟩ y) =
      (L.legPoint ⟨a, i⟩ x).1 - strandAt w (L.slot a) (L.legTime ⟨a, i⟩ x) := by
    rw [hTT, e₁]
  have hU : openU (L.stripS ⟨a, i'⟩ y) (L.stripY ⟨a, i'⟩ y) =
      openU (L.stripS ⟨a, i⟩ x) (L.stripY ⟨a, i⟩ x) := by
    have := ey
    rw [hoff, ex] at this
    linarith
  have hV : openV (L.stripS ⟨a, i'⟩ y) (L.stripY ⟨a, i'⟩ y) =
      openV (L.stripS ⟨a, i⟩ x) (L.stripY ⟨a, i⟩ x) := by
    refine (strictMono_mixTime (L.turns_pos a) hμ).injective ?_
    have := hTT
    rw [legTime, legTime, hU] at this
    exact this
  have hS : L.stripS ⟨a, i'⟩ y = L.stripS ⟨a, i⟩ x := by rw [← csx, ← csy, hU, hV]
  have hY : L.stripY ⟨a, i'⟩ y = L.stripY ⟨a, i⟩ x := by rw [← cyx, ← cyy, hU, hV]
  have hn : ‖L.holeAt ⟨a, i'⟩ y‖ = ‖L.holeAt ⟨a, i⟩ x‖ := by
    simp only [stripS] at hS
    linarith
  have ho : L.holeAt ⟨a, i⟩ x = L.holeAt ⟨a, i'⟩ y := by
    have hc : ((1 / 20 + openU (L.stripS ⟨a, i⟩ x) (L.stripY ⟨a, i⟩ x)) /
        ‖L.holeAt ⟨a, i⟩ x‖) ≠ 0 :=
      (div_pos (by linarith) (norm_pos_iff.2 hox)).ne'
    refine smul_right_injective ℂ hc ?_
    simpa only [legPoint, add_sub_cancel_left, hU, hn] using hoff.symm
  exact ⟨ho, hY⟩

/-- Two points of one strip with one offset from the arc are one point or the ends of a seam,
unless they are on a hole line. -/
theorem eq_or_seam_of_holeAt_eq {a : L.Arc} {i i' : Fin (L.turns a)} {x y : ℂ × ℝ}
    (hx : x ∈ bookDomain w) (hy : y ∈ bookDomain w) (hp : ‖L.holeAt ⟨a, i⟩ x‖ ≤ 1 / 16)
    (hs0 : 1 / 20 < ‖L.holeAt ⟨a, i⟩ x‖) (ho : L.holeAt ⟨a, i⟩ x = L.holeAt ⟨a, i'⟩ y)
    (hY : L.stripY ⟨a, i'⟩ y = L.stripY ⟨a, i⟩ x) :
    x = y ∨ (x.1 = y.1 ∧ (∀ c, x.1 ∉ L.openRect c) ∧
      ((x.2 = 0 ∧ y.2 = 1) ∨ (x.2 = 1 ∧ y.2 = 0))) := by
  have hp' : ‖L.holeAt ⟨a, i'⟩ y‖ ≤ 1 / 16 := ho ▸ hp
  have hS : L.stripS ⟨a, i'⟩ y = L.stripS ⟨a, i⟩ x := by simp only [stripS, ho]
  have hT : x.2 + (i : ℕ) = y.2 + (i' : ℕ) := by
    have := hY
    simp only [stripY, hS] at this
    have hs1 : L.stripS ⟨a, i⟩ x ≠ 0 := by simp only [stripS]; linarith
    have := mul_left_cancel₀ hs1 this
    have hr : (L.turns a : ℝ) ≠ 0 := by exact_mod_cast (L.turns_pos a).ne'
    field_simp at this
    linarith
  have hq : x.1 = y.1 := by
    have := ho
    simp only [holeAt, hT] at this
    exact sub_left_inj.1 this
  rcases lt_trichotomy (i : ℕ) (i' : ℕ) with hii | hii | hii
  · have : ((i : ℕ) : ℝ) + 1 ≤ (i' : ℕ) := by exact_mod_cast hii
    have hx2 : x.2 = 1 := by linarith [hx.1.2, hy.1.1]
    have hy2 : y.2 = 0 := by linarith [hx.1.2, hy.1.1]
    refine Or.inr (⟨hq, fun c hc => ?_, Or.inr ⟨hx2, hy2⟩⟩)
    have hn' := hp'
    rw [holeAt_eq, hy2, strandAt_of_still w _ (j := 0) (by norm_num), ← hq] at hn'
    exact L.notMem_rect_of_near (by simpa using hn')
      (fun b => (L.slot_between a (by omega) i'.isLt b).symm) c (L.openRect_subset_rect c hc)
  · exact Or.inl (Prod.ext hq (by rw [hii] at hT; linarith))
  · have : ((i' : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast hii
    have hx2 : x.2 = 0 := by linarith [hx.1.1, hy.1.2]
    have hy2 : y.2 = 1 := by linarith [hx.1.1, hy.1.2]
    refine Or.inr (⟨hq, fun c hc => ?_, Or.inl ⟨hx2, hy2⟩⟩)
    have hn' := hp
    rw [holeAt_eq, hx2, strandAt_of_still w _ (j := 0) (by norm_num)] at hn'
    exact L.notMem_rect_of_near (by simpa using hn')
      (fun b => (L.slot_between a (by omega) i.isLt b).symm) c (L.openRect_subset_rect c hc)

/-- Two points away from the arcs with one opened point are one point or the ends of a seam. -/
theorem eq_or_seam_of_far {x y : ℂ × ℝ} (hx : x ∈ bookDomain w) (hy : y ∈ bookDomain w)
    (e₁ : x.1 = y.1) {j : ℤ}
    (e₂ : shiftTime (L.totalRamp x.1) 1 y.2 = shiftTime (L.totalRamp x.1) 1 x.2 + j) :
    x = y ∨ (x.1 = y.1 ∧ (∀ c, x.1 ∉ L.openRect c) ∧
      ((x.2 = 0 ∧ y.2 = 1) ∨ (x.2 = 1 ∧ y.2 = 0))) := by
  set R := L.totalRamp x.1
  have hR := L.totalRamp_mem x.1
  have hm := strictMono_shiftTime hR le_rfl
  have b₁ := hm.monotone hx.1.1
  have b₂ := hm.monotone hx.1.2
  have b₃ := hm.monotone hy.1.1
  have b₄ := hm.monotone hy.1.2
  have z0 := shiftTime_zero (R := R) (r := (1 : ℝ)) le_rfl
  have z1 := shiftTime_end (R := R) (r := (1 : ℝ)) le_rfl
  rw [z0] at b₁ b₃
  rw [z1] at b₂ b₄
  have hjlo : (-1 : ℤ) ≤ j := by exact_mod_cast show (-1 : ℝ) ≤ j by linarith [hR.1]
  have hjhi : j ≤ (1 : ℤ) := by exact_mod_cast show (j : ℝ) ≤ 1 by linarith [hR.1]
  have off : R = 0 → ∀ c, x.1 ∉ L.openRect c := fun h c hc =>
    ((L.totalRamp_pos_iff x.1).2 ⟨c, hc⟩).ne' h
  obtain rfl | rfl | rfl : j = -1 ∨ j = 0 ∨ j = 1 := by omega
  · push_cast at e₂
    refine Or.inr (⟨e₁, off (by linarith [hR.1]), Or.inr ⟨?_, ?_⟩⟩)
    · exact hm.injective (by rw [z1]; linarith [hR.1])
    · exact hm.injective (by rw [z0]; linarith [hR.1])
  · exact Or.inl (Prod.ext e₁ (hm.injective (by push_cast at e₂; linarith)).symm)
  · push_cast at e₂
    refine Or.inr (⟨e₁, off (by linarith [hR.1]), Or.inl ⟨?_, ?_⟩⟩)
    · exact hm.injective (by rw [z0]; linarith [hR.1])
    · exact hm.injective (by rw [z1]; linarith [hR.1])

/-- **The fibres of the opened book**: the seam off the rectangles and the hole lines. -/
theorem samePoint_opened_iff {x y : ℂ × ℝ} (hx : x ∈ bookDomain w) (hy : y ∈ bookDomain w) :
    SamePoint (L.opened x) (L.opened y) ↔ x = y ∨
      (x.1 = y.1 ∧ (∀ c, x.1 ∉ L.openRect c) ∧
        ((x.2 = 0 ∧ y.2 = 1) ∨ (x.2 = 1 ∧ y.2 = 0))) ∨
      ∃ a, ∃ i i' : Fin (L.turns a), ‖L.holeAt ⟨a, i⟩ x‖ = 1 / 20 ∧
        L.holeAt ⟨a, i⟩ x = L.holeAt ⟨a, i'⟩ y := by
  constructor
  swap
  · rintro (rfl | ⟨e, hq, h⟩ | ⟨a, i, i', h, e⟩)
    · exact ⟨rfl, 0, by simp⟩
    · obtain ⟨q, t⟩ := x
      obtain ⟨q', t'⟩ := y
      dsimp only at e hq h
      subst e
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact L.samePoint_opened_seam hq
      · obtain ⟨e₁, j, e₂⟩ := L.samePoint_opened_seam hq
        exact ⟨e₁.symm, -j, by push_cast; linarith⟩
    · exact L.samePoint_opened_hole h e
  rintro ⟨e₁, j, e₂⟩
  by_cases hpx : ∃ p : L.Leg, ‖L.holeAt p x‖ ≤ 1 / 16 <;>
    by_cases hpy : ∃ p : L.Leg, ‖L.holeAt p y‖ ≤ 1 / 16
  · obtain ⟨⟨a, i⟩, hp⟩ := hpx
    obtain ⟨⟨a', i'⟩, hp'⟩ := hpy
    rw [L.opened_of_near hp, L.opened_of_near hp'] at e₁ e₂
    obtain ⟨rfl, hTT⟩ := L.arc_eq_of_samePoint_legPoint hx hy hp hp' e₁ e₂
    obtain ⟨ho, hY⟩ := L.holeAt_eq_of_samePoint_legPoint hx hy hp hp' e₁ hTT
    rcases (L.le_norm_holeAt ⟨a, i⟩ hx).lt_or_eq with hs0 | hs0
    · exact (L.eq_or_seam_of_holeAt_eq hx hy hp hs0 ho hY).imp_right Or.inl
    · exact Or.inr (Or.inr ⟨a, i, i', hs0.symm, ho⟩)
  · push Not at hpy
    obtain ⟨p, hp⟩ := hpx
    obtain ⟨k, hk, hkn⟩ := L.exists_norm_opened_sub_le hx hp
    have := L.norm_opened_sub_of_far hy hpy ((L.zpow_mem_arcSlots_iff (-j) k).2 hk)
    rw [← e₁, e₂, strandAt_add_int, ← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel,
      zpow_zero, Equiv.Perm.one_apply] at this
    linarith
  · push Not at hpx
    obtain ⟨p, hp⟩ := hpy
    obtain ⟨k, hk, hkn⟩ := L.exists_norm_opened_sub_le hy hp
    have := L.norm_opened_sub_of_far hx hpx ((L.zpow_mem_arcSlots_iff j k).2 hk)
    rw [← e₁, e₂, strandAt_add_int] at hkn
    linarith
  · push Not at hpx hpy
    rw [L.opened_of_far hpx, L.opened_of_far hpy] at e₁ e₂
    dsimp only at e₁ e₂
    rw [← e₁] at e₂
    exact (L.eq_or_seam_of_far hx hy e₁ e₂).imp_right Or.inl

end Layout

end FieldTheoryResults.CutExterior

end
