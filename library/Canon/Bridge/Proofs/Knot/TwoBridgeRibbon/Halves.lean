import Canon.Bridge.Proofs.Knot.BridgePlat.Position
import Canon.Bridge.Proofs.Knot.Link
import Canon.Bridge.Proofs.Knot.TwoBridgeRibbon.Shadow
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Traced

/-!
# The turned knot along its two halves

A knot of period one that follows the two halves of the turned arc has its double points only at
the special times, and it runs through no double point along the steps between the levels of the
braid, round the maxima, through the two ends on the line of height `0` and up to the middles of the
minima.

## Main definitions

* `Canon.TwoBridgeRibbon.halfParam`: the parameter of a time on a half.
* `Canon.TwoBridgeRibbon.IsTurnedKnot`: a knot that follows the halves.

## Main results

* `Canon.TwoBridgeRibbon.IsTurnedKnot.isSpecial_of_isCrossed`: its double points.
-/

noncomputable section

open Real Set
open scoped Topology ContDiff Manifold

namespace Canon.TwoBridgeRibbon

open BraidWord SurgeryDiagram BridgePlat

variable {w : BraidWord 6} {j : Fin 6 → Fin 6} {b₁ b₃ e : Bool} {t u : ℝ} {K : Knot}

/-- The parameter of a time on the half `e`. -/
def halfParam (w : BraidWord 6) (e : Bool) (t : ℝ) : ℝ :=
  handed e * (t / (2 * totalTime (depthLength w)))

/-- The parameter of a time along the braid on a run in one half plane. -/
def runParam (w : BraidWord 6) (σ : Bool) (i : Fin 6) (u : ℝ) : ℝ :=
  halfParam w (σ == runSide i) (runTime (depthLength w) i u)

/-- The knot follows the two halves of the turned arc. -/
def IsTurnedKnot (w : BraidWord 6) (j : Fin 6 → Fin 6) (b₁ b₃ : Bool) (K : Knot) : Prop :=
  ∀ (e : Bool), ∀ t ∈ Icc 0 (totalTime (depthLength w)),
    K.curve (halfParam w e t) = halfPoint w j b₁ b₃ (handed e) t

/-- The whole time is positive. -/
theorem totalTime_pos (w : BraidWord 6) : 0 < totalTime (depthLength w) := by
  have := depthLength_nonneg w
  unfold totalTime
  linarith

/-- There is a ribbon knot that follows the halves. -/
theorem exists_isTurnedKnot (ho : IsPathOrder w j) (b₁ b₃ : Bool) :
    ∃ K : _root_.Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      _root_.Knot.IsRibbonKnot K.toSphere ∧ IsTurnedKnot w j b₁ b₃ K.toPeriodOneKnot := by
  obtain ⟨K, hR, hK⟩ := exists_ribbonKnot ho b₁ b₃
  refine ⟨K, hR, fun e t ht => ?_⟩
  have hN := totalTime_pos w
  have hs : π * t / totalTime (depthLength w) ∈ Icc 0 π :=
    ⟨div_nonneg (mul_nonneg pi_pos.le ht.1) hN.le,
      (div_le_iff₀ hN).2 (mul_le_mul_of_nonneg_left ht.2 pi_pos.le)⟩
  obtain ⟨h₁, h₂⟩ := hK _ hs
  have ht' : timeRate (depthLength w) * (π * t / totalTime (depthLength w)) = t := by
    rw [timeRate]
    field_simp
  rw [ht'] at h₁ h₂
  rw [_root_.Knot.Link.toPeriodOneKnot_curve]
  cases e
  · rw [show 2 * π * halfParam w false t = -(π * t / totalTime (depthLength w)) by
      simp [halfParam, handed]; field_simp, h₂]
    rfl
  · rw [show 2 * π * halfParam w true t = π * t / totalTime (depthLength w) by
      simp [halfParam, handed]; field_simp, h₁]
    rfl

/-- Every parameter is that of a time on a half, up to a period. -/
theorem exists_halfParam (w : BraidWord 6) (s : ℝ) :
    ∃ (e : Bool), ∃ t ∈ Icc 0 (totalTime (depthLength w)), ∃ z : ℤ, s = halfParam w e t + z := by
  have hN := totalTime_pos w
  have hf := Int.fract_add_floor s
  rcases le_or_gt (Int.fract s) (1 / 2) with h | h
  · refine ⟨true, 2 * totalTime (depthLength w) * Int.fract s,
      ⟨mul_nonneg (by linarith) (Int.fract_nonneg s), by nlinarith⟩, ⌊s⌋, ?_⟩
    simp only [halfParam, handed, if_true]
    field_simp
    linarith
  · refine ⟨false, 2 * totalTime (depthLength w) * (1 - Int.fract s),
      ⟨mul_nonneg (by linarith) (by linarith [Int.fract_lt_one s]), by nlinarith⟩, ⌊s⌋ + 1, ?_⟩
    simp [halfParam, handed]
    field_simp
    linarith

/-- The special times are away from the two ends. -/
theorem IsSpecial.mem_Ioo (h : IsSpecial w j t) :
    t ∈ Ioo 2 (totalTime (depthLength w) - 2) := by
  have hD := depthLength_nonneg w
  rcases h with ⟨i, hi, rfl⟩ | ⟨k, i, rfl, -⟩
  · fin_cases i <;> simp [parity_simps] at hi <;>
      simp [turnTime, totalTime] <;> constructor <;> linarith
  · obtain ⟨h₀, h₁⟩ := letter_mem k
    have h₂ : (k : ℝ) + 1 / 2 < depthLength w := by
      have : ((k : ℕ) : ℝ) + 1 ≤ depthLength w := by unfold depthLength; exact_mod_cast k.2
      linarith
    have h₃ : (0 : ℝ) < (k : ℝ) + 1 / 2 := by positivity
    fin_cases i <;> simp [runTime, totalTime, parity_simps] at h₁ h₂ h₃ ⊢ <;>
      constructor <;> linarith

/-- The times of a run within the levels are on the arc. -/
theorem runTime_mem (w : BraidWord 6) (i : Fin 6) (hu : u ∈ Icc 0 (depthLength w)) :
    runTime (depthLength w) i u ∈ Icc 0 (totalTime (depthLength w)) := by
  have hD := depthLength_nonneg w
  obtain ⟨h₀, h₁⟩ := hu
  fin_cases i <;> simp [runTime, totalTime, parity_simps] <;> constructor <;> linarith

/-- Upwards along a run in either half plane. -/
theorem handed_runUp (i : Fin 6) : handed (runUp i) = runSign i * handed (runSide i) := by
  fin_cases i <;> simp [runUp, runSide, runSign, handed, parity_simps] <;> norm_num

namespace IsTurnedKnot

variable (hK : IsTurnedKnot w j b₁ b₃ K)
include hK

/-- The shadow of the knot on a half. -/
theorem shadowAt_halfParam (ht : t ∈ Icc 0 (totalTime (depthLength w))) :
    shadowAt K (halfParam w e t) = halfShadow w j b₁ b₃ e t := by
  simp [shadowAt, hK e t ht, halfPoint, halfShadow]

/-- The point of a run within the levels. -/
theorem curve_runParam (σ : Bool) (i : Fin 6) (hu : u ∈ Icc 0 (depthLength w)) :
    K.curve (runParam w σ i u) = sheetPoint w σ (j i) u := by
  rw [runParam, hK _ _ (runTime_mem w i hu), halfPoint_runTime i hu]
  congr 1
  cases σ <;> cases runSide i <;> rfl

/-- Double points are at special times. -/
theorem isSpecial_of_isCrossed (ho : IsPathOrder w j)
    (ht : t ∈ Icc 0 (totalTime (depthLength w))) (h : IsCrossed K (halfParam w e t)) :
    IsSpecial w j t := by
  obtain ⟨s, hne, hs⟩ := h
  obtain ⟨e', t', ht', z, rfl⟩ := exists_halfParam w s
  rw [shadowAt_add_int, hK.shadowAt_halfParam ht, hK.shadowAt_halfParam ht'] at hs
  refine isSpecial_of_halfShadow_eq ho ht ht' hs.symm ?_
  rintro ⟨rfl, hcase⟩
  have hN := totalTime_pos w
  rcases hcase with rfl | rfl | rfl
  · exact hne ⟨-z, by push_cast; ring⟩
  · exact hne ⟨-z, by simp [halfParam]⟩
  · cases e <;> cases e'
    · exact hne ⟨-z, by push_cast; ring⟩
    · exact hne ⟨-z - 1, by simp [halfParam, handed]; field_simp; ring⟩
    · exact hne ⟨-z + 1, by simp [halfParam, handed]; field_simp; ring⟩
    · exact hne ⟨-z, by push_cast; ring⟩

/-- A point at a time that is not special is simple. -/
theorem isSimplePoint (ho : IsPathOrder w j) (ht : t ∈ Icc 0 (totalTime (depthLength w)))
    (h : ¬ IsSpecial w j t) : K.1.IsSimplePoint (K.curve (halfParam w e t)) := by
  intro i v hv hd
  rw [isDoublePoint_iff] at hd
  rw [eq_component i] at hv
  obtain ⟨-, k, hk⟩ := K.1.eq_imp _ (component K) _ (halfParam w e t) hv
  exact h (hK.isSpecial_of_isCrossed ho ht (by rw [hk, isCrossed_add_int]; exact hd))

/-- The knot runs along a half through no special time. -/
theorem dirLeads_times (ho : IsPathOrder w j) {t' : ℝ}
    (ht : t ∈ Icc 0 (totalTime (depthLength w))) (ht' : t' ∈ Icc 0 (totalTime (depthLength w)))
    (hlt : t < t') (h : ∀ s ∈ Ioo t t', ¬ IsSpecial w j s) :
    K.1.DirLeads e (K.curve (halfParam w e t)) (K.curve (halfParam w e t')) := by
  have hN : 0 < 2 * totalTime (depthLength w) := by linarith [totalTime_pos w]
  have hdiv : t / (2 * totalTime (depthLength w)) < t' / (2 * totalTime (depthLength w)) :=
    div_lt_div_of_pos_right hlt hN
  have key : ∀ s, s / (2 * totalTime (depthLength w)) ∈
      Ioo (t / (2 * totalTime (depthLength w))) (t' / (2 * totalTime (depthLength w))) →
      s ∈ Ioo t t' := fun s hs =>
    ⟨(div_lt_div_iff_of_pos_right hN).1 hs.1, (div_lt_div_iff_of_pos_right hN).1 hs.2⟩
  have free : ∀ v : ℝ, (∃ s ∈ Ioo t t', v = halfParam w e s) →
      ¬ K.1.IsDoublePoint (component K, v) := by
    rintro v ⟨s, hs, rfl⟩ hd
    exact h s hs (hK.isSpecial_of_isCrossed ho ⟨ht.1.trans hs.1.le, hs.2.le.trans ht'.2⟩
      ((isDoublePoint_iff _ _).1 hd))
  cases e
  · refine ⟨component K, halfParam w false t', halfParam w false t,
      by simp [halfParam, handed]; exact hdiv, rfl, rfl, fun v hv => free v
        ⟨-v * (2 * totalTime (depthLength w)), key _ ?_,
          by simp only [halfParam]; rw [mul_div_cancel_right₀ _ hN.ne']; simp [handed]⟩⟩
    rw [mul_div_cancel_right₀ _ hN.ne']
    simp [halfParam, handed] at hv
    constructor <;> linarith [hv.1, hv.2]
  · refine ⟨component K, halfParam w true t, halfParam w true t',
      by simpa [halfParam, handed] using hdiv, rfl, rfl, fun v hv => free v
        ⟨v * (2 * totalTime (depthLength w)), key _ ?_,
          by simp only [halfParam]; rw [mul_div_cancel_right₀ _ hN.ne']; simp [handed]⟩⟩
    rw [mul_div_cancel_right₀ _ hN.ne']
    simpa [halfParam, handed] using hv

/-- The point of a strand at a level is simple. -/
theorem isSimplePoint_level (ho : IsPathOrder w j) (σ : Bool) (p : Fin 6) {k : ℕ}
    (hk : k ≤ w.length) : K.1.IsSimplePoint (sheetPoint w σ p k) := by
  obtain ⟨i, rfl⟩ := ho.bijective.2 p
  have hu : (k : ℝ) ∈ Icc 0 (depthLength w) :=
    ⟨by positivity, by unfold depthLength; exact_mod_cast hk⟩
  rw [← hK.curve_runParam σ i hu]
  refine hK.isSimplePoint ho (runTime_mem w i hu) fun hs => ?_
  obtain ⟨l, hl, -⟩ := hs.of_runTime hu
  have : 2 * k = 2 * (l : ℕ) + 1 := by exact_mod_cast (by linarith : (2 : ℝ) * k = 2 * (l : ℕ) + 1)
  omega

/-- Along a run within a layer, away from the middle of its letter, the knot meets nothing. -/
theorem dirLeads_step (ho : IsPathOrder w j) (σ : Bool) (i : Fin 6) (k : Fin w.length)
    {u' : ℝ} (hlt : u < u') (h₀ : (k : ℝ) ≤ u) (h₁ : u' ≤ (k : ℝ) + 1)
    (h : (k : ℝ) + 1 / 2 ∈ Ioo u u' → ¬ (placeBefore w k (j i) = BraidGroup.left (w.get k).1 ∨
      placeBefore w k (j i) = BraidGroup.right (w.get k).1)) :
    K.1.DirLeads (σ == runUp i) (sheetPoint w σ (j i) u') (sheetPoint w σ (j i) u) := by
  have hk : ((k : ℕ) : ℝ) + 1 ≤ depthLength w := by unfold depthLength; exact_mod_cast k.2
  have hk₀ : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
  have hu : u ∈ Icc 0 (depthLength w) := ⟨by linarith, by linarith⟩
  have hu' : u' ∈ Icc 0 (depthLength w) := ⟨by linarith, by linarith⟩
  have free : ∀ x ∈ Ioo u u', ¬ IsSpecial w j (runTime (depthLength w) i x) := fun x hx hs => by
    obtain ⟨l, hl, hlr⟩ := hs.of_runTime ⟨hu.1.trans hx.1.le, hx.2.le.trans hu'.2⟩
    obtain rfl : l = k := by
      have a : ((l : ℕ) : ℝ) < (k : ℕ) + 1 := by linarith [hx.2]
      have b : ((k : ℕ) : ℝ) < (l : ℕ) + 1 := by linarith [hx.1]
      have a' : (l : ℕ) < (k : ℕ) + 1 := by exact_mod_cast a
      have b' : (k : ℕ) < (l : ℕ) + 1 := by exact_mod_cast b
      exact Fin.ext (by omega)
    exact h (hl ▸ hx) hlr
  rw [← hK.curve_runParam σ i hu, ← hK.curve_runParam σ i hu']
  by_cases he : Even (i : ℕ)
  · rw [show (σ == runUp i) = (σ == runSide i) by simp [runUp, he]]
    refine hK.dirLeads_times ho (runTime_mem w i hu') (runTime_mem w i hu)
      (by simp [runTime, he]; linarith) fun s hs => ?_
    simp [runTime, he] at hs
    have := free ((i : ℕ) * (depthLength w + 1) + 2 + depthLength w - s)
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
    convert this using 2
    simp [runTime, he]
    ring
  · rw [show (σ == runUp i) = !(σ == runSide i) by
      cases σ <;> cases hs : runSide i <;> simp [runUp, he, hs]]
    refine (hK.dirLeads_times ho (runTime_mem w i hu) (runTime_mem w i hu')
      (by simp [runTime, he]; linarith) fun s hs => ?_).symm
    simp [runTime, he] at hs
    have := free (s - ((i : ℕ) * (depthLength w + 1) + 2))
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    convert this using 2
    simp [runTime, he]

/-- Round a maximum the knot meets nothing. -/
theorem dirLeads_top (ho : IsPathOrder w j) (σ : Bool) {i : Fin 5} (hi : Even (i : ℕ)) :
    K.1.DirLeads (σ == runUp i.castSucc) (sheetPoint w σ (j i.castSucc) 0)
      (sheetPoint w σ (j i.succ) 0) := by
  have hu : (0 : ℝ) ∈ Icc 0 (depthLength w) := ⟨le_rfl, depthLength_nonneg w⟩
  have hs : runSide i.succ = runSide i.castSucc := by
    fin_cases i <;> simp [parity_simps] at hi <;> rfl
  have e₁ : runTime (depthLength w) (i.castSucc : Fin 6) 0 = turnTime (depthLength w) i := by
    simp [runTime, turnTime, hi]; ring
  have e₂ : runTime (depthLength w) (i.succ : Fin 6) 0 = turnTime (depthLength w) i + 1 := by
    simp [runTime, turnTime, hi, parity_simps]; ring
  rw [← hK.curve_runParam σ _ hu, ← hK.curve_runParam σ _ hu,
    show (σ == runUp i.castSucc) = (σ == runSide i.castSucc) by simp [runUp, hi], runParam,
    runParam, hs]
  refine hK.dirLeads_times ho (runTime_mem w _ hu) (runTime_mem w _ hu)
    (by rw [e₁, e₂]; linarith) fun s hs' hsp => ?_
  rw [e₁, e₂] at hs'
  have hl := low_or_high (w := w) (i := i) (t := s) ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
  rw [if_pos hi] at hl
  have hD := depthLength_nonneg w
  rcases hsp.braidTime with hb | ⟨k, hb⟩
  · linarith
  · linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

/-- Through the two ends on the line of height `0` the knot meets nothing. -/
theorem dirLeads_ends (ho : IsPathOrder w j) :
    K.1.DirLeads (runUp 0) (sheetPoint w false (j 0) (depthLength w))
        (sheetPoint w true (j 0) (depthLength w)) ∧
      K.1.DirLeads (runUp 5) (sheetPoint w false (j 5) (depthLength w))
        (sheetPoint w true (j 5) (depthLength w)) := by
  have hD := depthLength_nonneg w
  have hN := totalTime_pos w
  have hu : depthLength w ∈ Icc 0 (depthLength w) := ⟨hD, le_rfl⟩
  have free : ∀ (v : ℝ), (∃ (e : Bool) (s : ℝ) (z : ℤ), (s ∈ Icc 0 2 ∨
      s ∈ Icc (totalTime (depthLength w) - 2) (totalTime (depthLength w))) ∧
      v = halfParam w e s + z) → ¬ K.1.IsDoublePoint (component K, v) := by
    rintro v ⟨e, s, z, hs, rfl⟩ hd
    rw [isDoublePoint_iff, isCrossed_add_int] at hd
    have hm : s ∈ Icc 0 (totalTime (depthLength w)) := by
      unfold totalTime at hs ⊢
      rcases hs with h | h <;> constructor <;> linarith [h.1, h.2]
    obtain ⟨a, b⟩ := (hK.isSpecial_of_isCrossed ho hm hd).mem_Ioo
    rcases hs with h | h <;> linarith [h.1, h.2]
  have r₀ : runTime (depthLength w) ((0 : Fin 6) : ℕ) (depthLength w) = 2 := by simp [runTime]
  have r₅ : runTime (depthLength w) ((5 : Fin 6) : ℕ) (depthLength w) =
      totalTime (depthLength w) - 2 := by
    simp [runTime, totalTime, parity_simps]; ring
  simp only [← hK.curve_runParam _ _ hu, runParam, r₀, r₅]
  constructor
  · refine ⟨component K, halfParam w false 2, halfParam w true 2, ?_, rfl, rfl, fun v hv => ?_⟩
    · simp [halfParam, handed]
      linarith [show 0 < 2 / (2 * totalTime (depthLength w)) by positivity]
    refine free v ?_
    simp [halfParam, handed] at hv
    obtain ⟨a, b⟩ := hv
    rcases le_total 0 v with h | h
    · refine ⟨true, 2 * totalTime (depthLength w) * v, 0, .inl ⟨by positivity, ?_⟩,
        by simp [halfParam, handed]; field_simp⟩
      rw [lt_div_iff₀ (by positivity)] at b
      linarith
    · refine ⟨false, 2 * totalTime (depthLength w) * -v, 0, .inl ⟨by nlinarith, ?_⟩,
        by simp [halfParam, handed]; field_simp⟩
      rw [neg_lt, lt_div_iff₀ (by positivity)] at a
      linarith
  · refine ⟨component K, halfParam w true (totalTime (depthLength w) - 2),
      halfParam w false (totalTime (depthLength w) - 2) + ((1 : ℤ) : ℝ), ?_, rfl,
      K.1.curve_add_int _ _ 1, fun v hv => free v ?_⟩
    · simp [halfParam, handed]
      have : (totalTime (depthLength w) - 2) / (2 * totalTime (depthLength w)) < 1 / 2 := by
        rw [div_lt_iff₀ (by positivity)]; linarith
      linarith
    simp [halfParam, handed] at hv
    obtain ⟨a, b⟩ := hv
    rw [div_lt_iff₀ (by positivity)] at a
    have b' : totalTime (depthLength w) - 2 < (1 - v) * (2 * totalTime (depthLength w)) := by
      rw [← div_lt_iff₀ (by positivity)]; linarith
    rcases le_total v (1 / 2) with h | h
    · exact ⟨true, 2 * totalTime (depthLength w) * v, 0, .inr ⟨by linarith, by nlinarith⟩,
        by simp [halfParam, handed]; field_simp⟩
    · exact ⟨false, 2 * totalTime (depthLength w) * (1 - v), 1, .inr ⟨by linarith, by nlinarith⟩,
        by simp [halfParam, handed]; field_simp; ring⟩

/-- From a minimum's strands to its middle the knot meets nothing. -/
theorem dirLeads_middle (ho : IsPathOrder w j) (e : Bool) {i : Fin 5} (hi : ¬ Even (i : ℕ)) :
    K.1.DirLeads e (sheetPoint w (e == runSide i.castSucc) (j i.castSucc) (depthLength w))
        (K.curve (halfParam w e (turnTime (depthLength w) i + 1 / 2))) ∧
      K.1.DirLeads e (K.curve (halfParam w e (turnTime (depthLength w) i + 1 / 2)))
        (sheetPoint w (e == runSide i.succ) (j i.succ) (depthLength w)) := by
  have hD := depthLength_nonneg w
  have hu : depthLength w ∈ Icc 0 (depthLength w) := ⟨hD, le_rfl⟩
  have e₁ : runTime (depthLength w) (i.castSucc : Fin 6) (depthLength w) =
      turnTime (depthLength w) i := by
    simp [runTime, turnTime, hi]; ring
  have e₂ : runTime (depthLength w) (i.succ : Fin 6) (depthLength w) =
      turnTime (depthLength w) i + 1 := by
    simp [runTime, turnTime, hi, parity_simps]; ring
  have hbool : ∀ a b : Bool, ((a == b) == b) = a := by decide
  have free : ∀ s, s - turnTime (depthLength w) i ∈ Ioo 0 1 → s ≠ turnTime (depthLength w) i + 1 / 2 →
      ¬ IsSpecial w j s := fun s hs hne hsp => by
    have hl := low_or_high (w := w) hs
    rw [if_neg hi] at hl
    rcases hsp with ⟨l, hl', rfl⟩ | ⟨k, r, rfl, -⟩
    · fin_cases i <;> fin_cases l <;> simp [parity_simps] at hi hl' <;>
        first
          | exact hne rfl
          | (obtain ⟨a, b⟩ := hs; simp [turnTime] at a b; linarith)
    · rw [(runTime_spec w r (letter_mem k)).2] at hl
      linarith [(letter_mem k).2]
  have hmid : turnTime (depthLength w) i + 1 / 2 ∈ Icc 0 (totalTime (depthLength w)) := by
    have := runTime_mem w i.castSucc hu
    have := runTime_mem w i.succ hu
    rw [e₁] at *
    rw [e₂] at *
    simp only [mem_Icc] at *
    constructor <;> linarith
  rw [← hK.curve_runParam _ _ hu, ← hK.curve_runParam _ _ hu, runParam, runParam, hbool, hbool,
    e₁, e₂]
  have m₁ := runTime_mem w i.castSucc hu
  have m₂ := runTime_mem w i.succ hu
  rw [e₁] at m₁
  rw [e₂] at m₂
  exact ⟨hK.dirLeads_times ho m₁ hmid (by linarith) fun s hs =>
      free s ⟨by linarith [hs.1], by linarith [hs.2]⟩ hs.2.ne,
    hK.dirLeads_times ho hmid m₂ (by linarith) fun s hs =>
      free s ⟨by linarith [hs.1], by linarith [hs.2]⟩ hs.1.ne'⟩

/-- The velocity of the shadow at a time on a half. -/
theorem deriv_shadowAt_halfParam (ht : t ∈ Icc 0 (totalTime (depthLength w))) {v : ℝ × ℝ}
    (hv : HasDerivAt (halfShadow w j b₁ b₃ e) v t) :
    deriv (shadowAt K) (halfParam w e t) = (handed e * (2 * totalTime (depthLength w))) • v := by
  have hN := totalTime_pos w
  set c := handed e / (2 * totalTime (depthLength w))
  have hp : HasDerivAt (halfParam w e) c t := by
    refine (((hasDerivAt_id t).div_const _).const_mul (handed e)).congr_deriv ?_
    simp [c]; ring
  have hd : HasDerivAt (shadowAt K) (deriv (shadowAt K) (halfParam w e t)) (halfParam w e t) :=
    ((((K.contDiff_curve_apply 0).differentiable (by simp)) _).prodMk
      (((K.contDiff_curve_apply 1).differentiable (by simp)) _)).hasDerivAt
  have h₁ : HasDerivWithinAt (fun s => shadowAt K (halfParam w e s))
      (c • deriv (shadowAt K) (halfParam w e t)) (Icc 0 (totalTime (depthLength w))) t :=
    (hd.scomp t hp).hasDerivWithinAt
  have h₂ : HasDerivWithinAt (fun s => shadowAt K (halfParam w e s)) v
      (Icc 0 (totalTime (depthLength w))) t :=
    hv.hasDerivWithinAt.congr (fun s hs => hK.shadowAt_halfParam hs) (hK.shadowAt_halfParam ht)
  have hc : handed e * (2 * totalTime (depthLength w)) * c = 1 := by
    simp only [c]
    cases e <;> simp [handed] <;> field_simp
  rw [← (uniqueDiffOn_Icc hN t ht).eq_deriv _ h₁ h₂, smul_smul, hc, one_smul]

/-- The shadow is immersed. -/
theorem deriv_shadow_ne_zero (ho : IsPathOrder w j) (i : Fin K.1.numComponents) (s : ℝ) :
    deriv (K.1.shadow i) s ≠ 0 := by
  obtain ⟨e, t, ht, z, rfl⟩ := exists_halfParam w s
  rw [eq_component i, K.1.deriv_shadow_add_int, shadow_component]
  obtain ⟨v, hv, hd⟩ := exists_hasDerivAt_halfShadow (b₁ := b₁) (b₃ := b₃) ho e ht
  rw [hK.deriv_shadowAt_halfParam ht hd]
  refine smul_ne_zero (mul_ne_zero ?_ (by linarith [totalTime_pos w])) hv
  cases e <;> simp [handed]

/-- The velocity of the shadow in the middle of a letter. -/
theorem deriv_shadowAt_letter (σ : Bool) (i : Fin 6) (k : Fin w.length) :
    deriv (shadowAt K) (runParam w σ i ((k : ℝ) + 1 / 2)) =
      (2 * totalTime (depthLength w) * handed (runUp i)) •
        (-handed σ * ((((Equiv.swap (BraidGroup.left (w.get k).1) (BraidGroup.right (w.get k).1)
          (placeBefore w k (j i)) : Fin 6) : ℕ) : ℝ) - ((placeBefore w k (j i) : ℕ) : ℝ)),
          (1 : ℝ)) := by
  rw [runParam, hK.deriv_shadowAt_halfParam (runTime_mem w i (letter_mem k))
    (hasDerivAt_halfShadow_letter k i), handed_runUp, handed_beq,
    show ((σ == runSide i) == runSide i) = σ by cases σ <;> cases runSide i <;> rfl]
  cases σ <;> cases runSide i <;> simp [handed, Prod.smul_mk] <;> ring

end IsTurnedKnot

end Canon.TwoBridgeRibbon

end
