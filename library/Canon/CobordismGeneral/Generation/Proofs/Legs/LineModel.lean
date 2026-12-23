import Canon.CobordismGeneral.Generation.Proofs.Data.BirthRowBound
import Canon.CobordismGeneral.Generation.Proofs.Data.BirthSegments
import Canon.CobordismGeneral.Generation.Proofs.Legs.StraightModel
import Canon.CobordismGeneral.Generation.Proofs.Legs.StraightRetarget

/-!
# Models of births with constant data along the axis

When the data of a birth are constant along the axis the times are linear rows and, as last time, a
fold of the time before the last plus a form, in coordinates in which zero is a point of the axis.
Such data give a profile model as soon as the times without a row avoid their intervals at zero,
the rows along the axis avoid theirs, and over the intervals of a row the last time is below the
window at the points where the form is paired to rows.  The last condition is kept when the
intervals of the rows are stretched, and holds for every shape once they are stretched far
enough against the depths of the rows.

## Main definitions

* `CobordismGeneral.Generation.lineBound`: how far a stretched interval must reach.
* `CobordismGeneral.Generation.IsBirthLine`: the conditions.

## Main results

* `CobordismGeneral.Generation.IsBirthLine.isProfileModel`: they give profile models.
* `CobordismGeneral.Generation.IsBirthLine.stretch`: stretched intervals keep them.
* `CobordismGeneral.Generation.IsBirthLine.of_reach`: far enough they hold for every shape.
* `CobordismGeneral.Generation.IsBirthLine.isStraightBirth`: those of standard data are straight.
-/

open Set Matrix Function Canon Canon.Bordism CobordismLow CobordismLow.Sites

noncomputable section

namespace CobordismGeneral.Generation

variable {P : Type} [TopologicalSpace P] {j p m : ℕ} {k : Fin (j + 2) → ℕ}

/-- The data of a birth with constant data along the axis: intervals and fold, with the two times
of the fold, and rows, form and labels with the framing. -/
structure IsBirthLine (B : C(P, FramingSpace (p + 1) (j + 2))) (T : Rows P (j + 1))
    (H : Forms P (j + 1)) (L : P → Fin (j + 2) → Coord (j + 2))
    (D : MovingGrid P k) (μ : ℝ × P → ℝ) (l r : C(P, ℝ)) : Prop where
  /-- The last two directions cut a straight fold. -/
  fold : IsStraightFold (lastTwoGrid D) μ l r
  /-- The data have the shape of an axis of a birth. -/
  shape : ∀ s, IsAxisShape (B s) (T s) (H s) (L s)
  /-- The times without a row are zero. -/
  rows_untimed : ∀ e : Fin (j + 1), (e : ℕ) + (p + 1) < j + 1 → ∀ s v, T s v e = 0
  /-- Zero is in the span of the time before the last. -/
  origin : ∀ s, 0 ∈ Icc (D.lo (Fin.last j).castSucc 0 s)
    (D.hi (Fin.last j).castSucc (Fin.last _) s)
  /-- Zero is in the span of a lower direction. -/
  centre : ∀ e : Fin (j + 1), (e : ℕ) < j → ∀ s,
    0 ∈ Ioo (D.lo e.castSucc 0 s) (D.hi e.castSucc (Fin.last _) s)
  /-- A lower direction without a row has no interval at zero. -/
  untimed : ∀ e : Fin (j + 1), (e : ℕ) + (p + 1) < j + 1 → ∀ i s,
    0 ∉ Icc (D.lo e.castSucc i s) (D.hi e.castSucc i s)
  /-- Along the axis the rows meet no interval. -/
  avoid : ∀ e : Fin (j + 1), (e : ℕ) < j → j + 1 ≤ (e : ℕ) + (p + 1) → ∀ i s,
    ∀ X ∈ Icc (D.lo (Fin.last j).castSucc 0 s) (D.hi (Fin.last j).castSucc (Fin.last _) s),
      X * rowTilt (B s) (T s) e ∉ Icc (D.lo e.castSucc i s) (D.hi e.castSucc i s)
  /-- Over the intervals of a row, where the form is paired to rows the last time is below the
  window. -/
  row : ∀ e : Fin (j + 1), (e : ℕ) < j → j + 1 ≤ (e : ℕ) + (p + 1) → ∀ i s,
    ∀ X ∈ Ioo (D.lo (Fin.last j).castSucc 0 s) (D.hi (Fin.last j).castSucc (Fin.last _) s),
    ∀ u, T s u (Fin.last j) = 0 →
      (∀ v, (∀ e', e ≤ e' → T s v e' = 0) → H s u v = 0) →
      T s u e + X * rowTilt (B s) (T s) e ∈ Icc (D.lo e.castSucc i s) (D.hi e.castSucc i s) →
        μ (X, s) + H s u u ≤ D.lo (Fin.last (j + 1)) 0 s

/-- The scale of the stretched lower directions, one in the last two. -/
def lowerScale (c : C(P, ℝ)) (e : Fin (j + 2)) : C(P, ℝ) :=
  if (e : ℕ) < j then c else ContinuousMap.const P 1

/-- Factors of at least one are positive. -/
theorem lowerScale_pos {c : C(P, ℝ)} (hc : ∀ s, 1 ≤ c s) (e : Fin (j + 2)) (s : P) :
    0 < lowerScale c e s := by
  unfold lowerScale
  split_ifs
  · exact one_pos.trans_le (hc s)
  · exact one_pos

/-- The intervals with the lower directions stretched from zero. -/
abbrev stretchGrid (D : MovingGrid P k) {c : C(P, ℝ)} (hc : ∀ s, 1 ≤ c s) : MovingGrid P k :=
  scaleGrid D (lowerScale c) (lowerScale_pos hc)

/-- The last two directions are not stretched. -/
theorem lastTwoGrid_stretchGrid (D : MovingGrid P k) {c : C(P, ℝ)} (hc : ∀ s, 1 ≤ c s) :
    lastTwoGrid (stretchGrid D hc) = lastTwoGrid D := by
  have e : ∀ r s, lowerScale c (lastDirections j r) s = 1 := fun r s ↦ by
    rw [lowerScale, if_neg (by fin_cases r <;> simp [lastDirections])]
    rfl
  refine MovingGrid.ext_ends (funext₂ fun r i ↦ ContinuousMap.ext fun s ↦ ?_)
    (funext₂ fun r i ↦ ContinuousMap.ext fun s ↦ ?_)
  · exact (congrArg (· * _) (e r s)).trans (one_mul _)
  · exact (congrArg (· * _) (e r s)).trans (one_mul _)

/-- How far from zero the intervals of a row must be for the data to give a model: past the row
along the axis over the span, and by the depth against the values above the window. -/
def lineBound (B : C(P, FramingSpace (p + 1) (j + 2))) (T : Rows P (j + 1)) (H : Forms P (j + 1))
    (D : MovingGrid P k) (μ : ℝ × P → ℝ) (e : Fin (j + 1)) (s : P) : ℝ :=
  |rowTilt (B s) (T s) e| * max |D.lo (Fin.last j).castSucc 0 s|
      |D.hi (Fin.last j).castSucc (Fin.last _) s| +
    √(max 1 (rowDepth (B s) (T s) (H s) e) * max 0 (valueExcess (lastTwoGrid D) μ s)) + 1

/-- For `c ≥ 1`, when no multiple of `a` by a number in `[0, 1]` is `y`, a point of the segment
from `a` to `c * y` is `y`. -/
theorem exists_mem_Icc_mul_sub_add_eq {c y a : ℝ} (hc : 1 ≤ c)
    (hout : ∀ θ ∈ Icc (0 : ℝ) 1, θ * a ≠ y) :
    ∃ θ ∈ Icc (0 : ℝ) 1, θ * (c * y - a) + a = y := by
  suffices (0 < y - a ∧ y - a ≤ c * y - a) ∨ (y - a < 0 ∧ c * y - a ≤ y - a) by
    rcases this with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
    · refine ⟨(y - a) / (c * y - a), ⟨div_nonneg h₀.le (h₀.le.trans h₁),
        div_le_one_of_le₀ h₁ (h₀.le.trans h₁)⟩, ?_⟩
      rw [div_mul_cancel₀ _ (h₀.trans_le h₁).ne', sub_add_cancel]
    · refine ⟨(y - a) / (c * y - a), ⟨div_nonneg_of_nonpos h₀.le (h₁.trans h₀.le),
        (div_le_one_of_neg (h₁.trans_lt h₀)).2 h₁⟩, ?_⟩
      rw [div_mul_cancel₀ _ (h₁.trans_lt h₀).ne, sub_add_cancel]
  have h0 : y ≠ 0 := fun e₀ ↦ hout 0 ⟨le_rfl, zero_le_one⟩ (by rw [zero_mul, e₀])
  by_cases hbtw : (0 ≤ y ∧ y ≤ a) ∨ (a ≤ y ∧ y ≤ 0)
  · refine absurd (?_ : y / a * a = y) (hout _ ?_)
    · refine div_mul_cancel₀ _ fun e₀ ↦ h0 ?_
      rcases hbtw with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> linarith
    · rcases hbtw with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact ⟨div_nonneg h₁ (h₁.trans h₂), div_le_one_of_le₀ h₂ (h₁.trans h₂)⟩
      · exact ⟨div_nonneg_of_nonpos h₂ (h₁.trans h₂), div_le_one_of_ge h₁ (h₁.trans h₂)⟩
  · rw [not_or, not_and, not_and, not_le, not_le] at hbtw
    rcases lt_or_gt_of_ne h0 with hy0 | hy0
    · have : y < a := lt_of_not_ge fun hle ↦ (hbtw.2 hle).not_ge hy0.le
      exact Or.inr ⟨by linarith, by nlinarith⟩
    · exact Or.inl ⟨sub_pos.2 (hbtw.1 hy0.le), by nlinarith⟩

namespace IsBirthLine

variable {B : C(P, FramingSpace (p + 1) (j + 2))} {T : Rows P (j + 1)} {H : Forms P (j + 1)}
  {L : P → Fin (j + 2) → Coord (j + 2)} {D : MovingGrid P k} {μ : ℝ × P → ℝ}
  {l r : C(P, ℝ)}

section Model

variable (h : IsBirthLine B T H L D μ l r) {q : Coord (j + 2) × P}
include h

/-- The unit vector of the axis at a parameter, for the time before the last. -/
theorem rows_axis (s : P) : T s (((B s).1 (Fin.last p) ⬝ᵥ (B s).1 (Fin.last p))⁻¹ •
    (B s).1 (Fin.last p)) (Fin.last j) = 1 := by
  rw [map_smul, Pi.smul_apply, (h.shape s).rows_last_framing, smul_eq_mul,
    inv_mul_cancel₀ (dotProduct_self_framing_pos (B s) (Fin.last p)).ne']

/-- A point splits into a point of the axis and one across it, to which the form pairs alike. -/
theorem exists_split (u : Coord (j + 2)) (s : P) :
    ∃ u₀, T s u₀ (Fin.last j) = 0 ∧ (∀ v, H s u v = H s u₀ v) ∧ H s u u = H s u₀ u₀ ∧
      ∀ e, T s u e = T s u₀ e + T s u (Fin.last j) * rowTilt (B s) (T s) e := by
  set b := (B s).1 (Fin.last p)
  set a := ((b ⬝ᵥ b)⁻¹ • b) with ha
  have hk : ∀ v, H s a v = 0 := fun v ↦ by simp [ha, b, (h.shape s).ker v]
  have hk' : ∀ v, H s v a = 0 := fun v ↦ ((h.shape s).symm v a).trans (hk v)
  refine ⟨u - T s u (Fin.last j) • a, ?_, fun v ↦ ?_, ?_, fun e ↦ ?_⟩
  · rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, ha, h.rows_axis, smul_eq_mul, mul_one,
      sub_self]
  · simp [hk]
  · simp [hk, hk']
  · simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ha, rowTilt, b]
    ring

/-- Where a vector killed by the rows from a direction on cannot move the last time, the form
pairs to rows. -/
theorem pairing_of_stuck {e : Fin (j + 1)}
    (hstuck : ∀ v, (∀ e' : Fin (j + 1), e ≤ e' → T q.2 v e' = 0) →
      profileDeriv T (foldProfile j μ) H q v (Fin.last (j + 1)) = 0)
    (v : Coord (j + 2)) (hv : ∀ e' : Fin (j + 1), e ≤ e' → T q.2 v e' = 0) : H q.2 q.1 v = 0 := by
  have e₀ := hstuck v hv
  rw [profileDeriv_last, fibreDeriv_foldProfile h.fold.smooth, hv _ (Fin.le_last e), zero_mul,
    zero_add, (h.shape q.2).symm v q.1, ← two_mul] at e₀
  exact (mul_eq_zero.1 e₀).resolve_left two_ne_zero

/-- Where the form pairs a point to nothing off the time before the last, it lies on the axis. -/
theorem eq_fold_of_pairing (hp : ∀ v, T q.2 v (Fin.last j) = 0 → H q.2 q.1 v = 0) :
    (∀ v, H q.2 q.1 v = 0) ∧ profileTimes T (foldProfile j μ) H q (Fin.last (j + 1)) =
      μ (T q.2 q.1 (Fin.last j), q.2) := by
  have hall : ∀ v, H q.2 q.1 v = 0 := fun v ↦ by
    obtain ⟨v₀, hv₀, hv, -, -⟩ := h.exists_split v q.2
    rw [(h.shape q.2).symm, hv, ← (h.shape q.2).symm]
    exact hp v₀ hv₀
  exact ⟨hall, by simp [profileTimes_last, foldProfile, hall]⟩

/-- **The data give profile models.** -/
theorem isProfileModel {F : Coord (j + 2) × P → Fin (j + 2) → Coord (j + 2)} (hF : Continuous F)
    (hF' : ∀ q, LinearIndependent ℝ (F q)) (o : Option (Fin m)) :
    IsProfileModel D T (foldProfile j μ) H F o where
  smooth := isSmoothAlongFibres_foldProfile h.fold.smooth
  nondeg s u hT hH := (h.shape s).eq_zero_of_rows hT hH
  continuousOn_frame := hF.continuousOn
  frame_indep q _ := hF' q
  regular _ q hq e i hi w := by
    have hX := hq (Fin.last j).castSucc
    rw [profileTimes_castSucc] at hX
    have hlast := hq (Fin.last (j + 1))
    cases e using Fin.lastCases with
    | last =>
      by_cases hmove : ∃ v, profileDeriv T (foldProfile j μ) H q v (Fin.last (j + 1)) ≠ 0
      · exact exists_profileDeriv_eq_last hmove.choose_spec w
      push Not at hmove
      obtain ⟨hall, hval⟩ := h.eq_fold_of_pairing (q := q) fun v hv ↦
        h.pairing_of_stuck (e := Fin.last j) (fun v _ ↦ hmove v) v
          fun e' he' ↦ by rw [Fin.last_le_iff.1 he']; exact hv
      have hd := hmove (((B q.2).1 (Fin.last p) ⬝ᵥ (B q.2).1 (Fin.last p))⁻¹ •
        (B q.2).1 (Fin.last p))
      rw [profileDeriv_last, fibreDeriv_foldProfile h.fold.smooth, h.rows_axis, one_mul,
        (h.shape q.2).symm _ q.1, hall, add_zero, add_zero] at hd
      rw [hval] at hi hlast
      have hI : T q.2 q.1 (Fin.last j) ∈ Ioo (l q.2) (r q.2) := h.fold.mem_Ioo_of_mem_span
        (fun e ↦ by fin_cases e; exacts [hX, hlast])
      exact absurd hd (h.fold.rise q.2 _ (Ioo_subset_Icc_self hI) i hi).ne'
    | cast e =>
      rw [profileTimes_castSucc] at hi
      have hte : j + 1 ≤ (e : ℕ) + (p + 1) := le_of_not_gt fun hlt ↦
        h.untimed e hlt i q.2 (h.rows_untimed e hlt q.2 q.1 ▸ hi)
      by_cases hmove : ∃ v, (∀ e' : Fin (j + 1), e ≤ e' → T q.2 v e' = 0) ∧
          profileDeriv T (foldProfile j μ) H q v (Fin.last (j + 1)) ≠ 0
      · obtain ⟨v, hv₀, hv⟩ := hmove
        refine exists_profileDeriv_eq (fun w' ↦ ?_)
          (fun e' he' ↦ hv₀ e' (Fin.castSucc_le_castSucc_iff.1 he')) hv w
        obtain ⟨v', hv'⟩ := (h.shape q.2).exists_timed_eq
          (fun e he v ↦ h.rows_untimed e he q.2 v) w'
        exact ⟨v', fun e' he' ↦ hv' e' (hte.trans (Nat.add_le_add_right
          (Fin.le_def.1 (Fin.castSucc_le_castSucc_iff.1 he')) _))⟩
      push Not at hmove
      have hpair : ∀ v, (∀ e' : Fin (j + 1), e ≤ e' → T q.2 v e' = 0) → H q.2 q.1 v = 0 :=
        h.pairing_of_stuck fun v hv ↦ hmove v hv
      rcases (Nat.le_of_lt_succ e.isLt).lt_or_eq with hej | hej
      · obtain ⟨u₀, hu₀, hv, huu, hrow⟩ := h.exists_split q.1 q.2
        rw [hrow] at hi
        have hle := h.row e hej hte i q.2 _ hX u₀ hu₀
          (fun v hTv ↦ hv v ▸ hpair v hTv) hi
        rw [profileTimes_last, foldProfile, huu] at hlast
        exact absurd hlast.1 hle.not_gt
      · obtain rfl : e = Fin.last j := Fin.ext hej
        obtain ⟨-, hval⟩ := h.eq_fold_of_pairing (q := q) fun v hv ↦ hpair v
          fun e' he' ↦ by rw [Fin.last_le_iff.1 he']; exact hv
        rw [hval] at hlast
        have hI : T q.2 q.1 (Fin.last j) ∈ Ioo (l q.2) (r q.2) := h.fold.mem_Ioo_of_mem_span
          (fun e ↦ by fin_cases e; exacts [hX, hlast])
        rcases h.fold.first q.2 i with hle | hle
        · exact absurd (hi.2.trans hle) hI.1.not_ge
        · exact absurd (hle.trans hi.1) hI.2.not_ge

end Model

/-- **Stretched intervals keep the conditions.** -/
theorem stretch (h : IsBirthLine B T H L D μ l r) {c : C(P, ℝ)} (hc : ∀ s, 1 ≤ c s) :
    IsBirthLine B T H L (stretchGrid D hc) μ l r := by
  have hlast : ∀ s i,
      (stretchGrid D hc).lo (Fin.last j).castSucc i s = D.lo (Fin.last j).castSucc i s ∧
        (stretchGrid D hc).hi (Fin.last j).castSucc i s = D.hi (Fin.last j).castSucc i s :=
    fun s i ↦ by simp [lowerScale]
  have hlo : ∀ s i, (stretchGrid D hc).lo (Fin.last (j + 1)) i s = D.lo (Fin.last (j + 1)) i s :=
    fun s i ↦ by simp [lowerScale]
  have hlow : ∀ e : Fin (j + 1), (e : ℕ) < j → ∀ i s,
      (stretchGrid D hc).lo e.castSucc i s = c s * D.lo e.castSucc i s ∧
        (stretchGrid D hc).hi e.castSucc i s = c s * D.hi e.castSucc i s := fun e he i s ↦ by
    simp [lowerScale, he]
  have hdiv : ∀ (s : P) {a b t : ℝ}, t ∈ Icc (c s * a) (c s * b) → t / c s ∈ Icc a b :=
    fun s a b t ht ↦ by
      have hpos : 0 < c s := one_pos.trans_le (hc s)
      exact ⟨by rw [le_div_iff₀ hpos, mul_comm]; exact ht.1,
        by rw [div_le_iff₀ hpos, mul_comm]; exact ht.2⟩
  have hsegment : ∀ (s : P) {X θ : ℝ}, θ ∈ Icc (0 : ℝ) 1 →
      X ∈ Icc (D.lo (Fin.last j).castSucc 0 s) (D.hi (Fin.last j).castSucc (Fin.last _) s) →
      θ * X ∈ Icc (D.lo (Fin.last j).castSucc 0 s) (D.hi (Fin.last j).castSucc (Fin.last _) s) :=
    fun s X θ hθ hX ↦ by
      simpa using (convex_Icc _ _) (h.origin s) hX (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 θ)
  refine
    { fold := (lastTwoGrid_stretchGrid D hc).symm ▸ h.fold
      shape := h.shape
      rows_untimed := h.rows_untimed
      origin := fun s ↦ ?_
      centre := fun e he s ↦ ?_
      untimed := fun e he i s hs ↦ ?_
      avoid := fun e he he' i s X hX hs ↦ ?_
      row := fun e he he' i s X hX u hu hflat hs ↦ ?_ }
  · rw [(hlast s 0).1, (hlast s _).2]
    exact h.origin s
  · rw [(hlow e he 0 s).1, (hlow e he _ s).2]
    exact ⟨mul_neg_of_pos_of_neg (one_pos.trans_le (hc s)) (h.centre e he s).1,
      mul_pos (one_pos.trans_le (hc s)) (h.centre e he s).2⟩
  · rw [(hlow e (by omega) i s).1, (hlow e (by omega) i s).2] at hs
    exact h.untimed e he i s (by simpa using hdiv s hs)
  · rw [(hlow e he i s).1, (hlow e he i s).2] at hs
    rw [(hlast s 0).1, (hlast s _).2] at hX
    refine h.avoid e he he' i s ((c s)⁻¹ * X) (hsegment s ?_ hX) ?_
    · exact ⟨inv_nonneg.2 (zero_le_one.trans (hc s)), inv_le_one_of_one_le₀ (hc s)⟩
    · simpa [div_eq_inv_mul, mul_assoc] using hdiv s hs
  · rw [(hlow e he i s).1, (hlow e he i s).2] at hs
    rw [(hlast s 0).1, (hlast s _).2] at hX
    rw [hlo]
    set τ := rowTilt (B s) (T s) e
    set t := T s u e + X * τ with ht
    set y := t / c s with hy
    have hyI : y ∈ Icc (D.lo e.castSucc i s) (D.hi e.castSucc i s) := hdiv s hs
    -- the row along the axis from the centre to the point misses the interval
    have hout : ∀ θ ∈ Icc (0 : ℝ) 1, θ * (X * τ) ≠ y := fun θ hθ e₀ ↦
      h.avoid e he he' i s _ (hsegment s hθ (Ioo_subset_Icc_self hX))
        (by rw [mul_assoc, e₀]; exact hyI)
    have hty : t = c s * y := by
      rw [hy, mul_div_cancel₀ _ (one_pos.trans_le (hc s)).ne']
    obtain ⟨θ, hθ, hθ'⟩ : ∃ θ ∈ Icc (0 : ℝ) 1, θ * T s u e + X * τ = y := by
      rw [show T s u e = c s * y - X * τ by rw [← hty, ht]; ring]
      exact exists_mem_Icc_mul_sub_add_eq (hc s) hout
    have hθu : ∀ v, (∀ e', e ≤ e' → T s v e' = 0) → H s (θ • u) v = 0 := fun v hv ↦ by
      simp [hflat v hv]
    have hle := h.row e he he' i s X hX (θ • u) (by simp [hu]) hθu
      (by rw [map_smul, Pi.smul_apply, smul_eq_mul, hθ']; exact hyI)
    have hneg : H s u u ≤ 0 := by
      rcases eq_or_ne u 0 with e₀ | e₀
      · simp [e₀]
      · exact ((h.shape s).neg_of_dual (fun e he v ↦ h.rows_untimed e he s v) hu
          (fun v hv ↦ hflat v fun e' _ ↦ by rw [hv, Pi.zero_apply]) e₀).le
    simp only [map_smul, _root_.smul_apply, smul_eq_mul] at hle
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hθ.2) (add_nonneg zero_le_one hθ.1))
      (neg_nonneg.2 hneg)]

/-- **Far enough every shape gives a model.** -/
theorem of_reach (hfold : IsStraightFold (lastTwoGrid D) μ l r)
    (hshape : ∀ s, IsAxisShape (B s) (T s) (H s) (L s))
    (h0 : ∀ e : Fin (j + 1), (e : ℕ) + (p + 1) < j + 1 → ∀ s v, T s v e = 0)
    (horigin : ∀ s, 0 ∈ Icc (D.lo (Fin.last j).castSucc 0 s)
      (D.hi (Fin.last j).castSucc (Fin.last _) s))
    (hcentre : ∀ e : Fin (j + 1), (e : ℕ) < j → ∀ s,
      0 ∈ Ioo (D.lo e.castSucc 0 s) (D.hi e.castSucc (Fin.last _) s))
    (huntimed : ∀ e : Fin (j + 1), (e : ℕ) + (p + 1) < j + 1 → ∀ i s,
      0 ∉ Icc (D.lo e.castSucc i s) (D.hi e.castSucc i s))
    (hreach : ∀ e : Fin (j + 1), (e : ℕ) < j → j + 1 ≤ (e : ℕ) + (p + 1) → ∀ i s,
      ∀ t ∈ Icc (D.lo e.castSucc i s) (D.hi e.castSucc i s), lineBound B T H D μ e s ≤ |t|) :
    IsBirthLine B T H L D μ l r := by
  have haxis : ∀ (e : Fin (j + 1)) (s : P) {X : ℝ}, X ∈ Icc (D.lo (Fin.last j).castSucc 0 s)
      (D.hi (Fin.last j).castSucc (Fin.last _) s) →
      |X * rowTilt (B s) (T s) e| ≤ |rowTilt (B s) (T s) e| *
        max |D.lo (Fin.last j).castSucc 0 s| |D.hi (Fin.last j).castSucc (Fin.last _) s| :=
    fun e s X hX ↦ by
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (abs_le_max_abs_abs hX.1 hX.2) (abs_nonneg _)
  refine ⟨hfold, hshape, h0, horigin, hcentre, huntimed, fun e he he' i s X hX hs ↦ ?_,
    fun e he he' i s X hX u hu hflat hs ↦ ?_⟩
  · have := hreach e he he' i s _ hs
    simp only [lineBound] at this
    linarith [haxis e s hX, Real.sqrt_nonneg (max 1 (rowDepth (B s) (T s) (H s) e) *
      max 0 (valueExcess (lastTwoGrid D) μ s))]
  · set S := √(max 1 (rowDepth (B s) (T s) (H s) e) * max 0 (valueExcess (lastTwoGrid D) μ s))
      with hS
    have hb := hreach e he he' i s _ hs
    simp only [lineBound, ← hS] at hb
    have hu₁ : S + 1 ≤ |T s u e| := by
      linarith [haxis e s (Ioo_subset_Icc_self hX), abs_add_le (T s u e)
        (X * rowTilt (B s) (T s) e)]
    have hflat' : ∀ v, T s v = 0 → H s u v = 0 := fun v hv ↦
      hflat v fun e' _ ↦ by rw [hv, Pi.zero_apply]
    have hsq := (hshape s).sq_row_le (fun e he v ↦ h0 e he s v) hu hflat' e
    have hdep := (hshape s).rowDepth_nonneg (fun e he v ↦ h0 e he s v) e
    have hex : μ (X, s) - D.lo (Fin.last (j + 1)) 0 s ≤
        max 0 (valueExcess (lastTwoGrid D) μ s) :=
      le_max_of_le_right (le_valueExcess (lastTwoGrid D)
        (continuousOn_univ.1 hfold.smooth.continuousOn) (Ioo_subset_Icc_self hX))
    have hS0 : 0 ≤ S := Real.sqrt_nonneg _
    have hS2 : S ^ 2 = max 1 (rowDepth (B s) (T s) (H s) e) *
        max 0 (valueExcess (lastTwoGrid D) μ s) :=
      Real.sq_sqrt (mul_nonneg (zero_le_one.trans (le_max_left _ _)) (le_max_left _ _))
    have hbig : rowDepth (B s) (T s) (H s) e * max 0 (valueExcess (lastTwoGrid D) μ s) <
        rowDepth (B s) (T s) (H s) e * -H s u u := by
      refine lt_of_lt_of_le ?_ hsq
      rw [← sq_abs]
      nlinarith [mul_le_mul_of_nonneg_right (le_max_right 1 (rowDepth (B s) (T s) (H s) e))
        (le_max_left 0 (valueExcess (lastTwoGrid D) μ s))]
    linarith [lt_of_mul_lt_mul_left hbig hdep]

/-- **Standard data far enough are straight.** -/
theorem isStraightBirth {B : C(P, FramingSpace (p + 1) (j + 2))}
    (h : IsBirthLine B (timedRows B) (modelForm B p) L D μ l r)
    (hreach : ∀ e : Fin (j + 1), (e : ℕ) < j → j + 1 ≤ (e : ℕ) + (p + 1) → ∀ i s,
      ∀ t ∈ Icc (D.lo e.castSucc i s) (D.hi e.castSucc i s),
        lineBound B (timedRows B) (modelForm B p) D μ e s ≤ |t|) :
    IsStraightBirth (p + 1) D μ l r where
  fold := h.fold
  centre e he s := h.centre ⟨e, by omega⟩ he s
  untimed e he i s := h.untimed ⟨e, by omega⟩ (by simpa using he) i s
  row e he he' i s t ht X hX := by
    have hb := hreach ⟨e, by omega⟩ he (by simpa using he') i s t ht
    simp only [lineBound] at hb
    set a := max 1 (rowDepth (B s) (timedRows B s) (modelForm B p s) ⟨e, by omega⟩)
    set x := max 0 (valueExcess (lastTwoGrid D) μ s)
    have hS : √(a * x) ≤ |t| := le_trans (le_trans (le_add_of_nonneg_left
      (mul_nonneg (abs_nonneg _) (le_trans (abs_nonneg _) (le_max_left _ _))))
      (le_add_of_nonneg_right zero_le_one)) hb
    have hax : x ≤ a * x := le_mul_of_one_le_left (le_max_left _ _) (le_max_left _ _)
    have ht2 : a * x ≤ t ^ 2 := by
      rw [← sq_abs]
      exact (Real.sqrt_le_left (abs_nonneg t)).1 hS
    have hex : μ (X, s) - (lastTwoGrid D).lo 1 0 s ≤ x :=
      le_max_of_le_right (le_valueExcess (lastTwoGrid D)
        (continuousOn_univ.1 h.fold.smooth.continuousOn) (Ioo_subset_Icc_self hX))
    linarith

end IsBirthLine

end CobordismGeneral.Generation
