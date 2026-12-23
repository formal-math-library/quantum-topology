/-
The planar pieces of a fold with a cell stacked on the seam of its target.
-/
import Canon.Lemmas.BordismPresentation.Model.Fold.Planar
import Canon.Lemmas.BordismPresentation.Model.Fold.Profile
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The planar pieces of a stacked fold

When a cell is stacked on a fold along the seam of its target, the fold and the two cylinders
over the halves of the target are read as three bands of one square over every line of a collar.
At the incoming end the bands are arranged so that the three arms become the quarters of the
composite.  At the seam the band of the fold is the triangle over the point `(1 / 4, 0)`, whose
right leg starts along the bottom edge, where the source of the stacked cell is inserted; a
profile records how far the unitor squeezes the collar to make this room.

## Main definitions

* `BordismPresentation.Fold.SqueezeProfile`: the profiles.
* `stackLeftIn`, `stackFoldIn`, `stackRightIn`: the bands at the incoming end.
* `stackLeftOut`, `stackFoldOut`, `stackRightOut`: the bands at the seam.

## Main results

* the coincidences of the bands (`stackFoldOut_eq_iff`, `stackLeftOut_eq_fold_iff`, …), their
  points on the bottom edge and their covering of the square.
-/

open Set

noncomputable section

namespace BordismPresentation.Fold

/-- A profile, as a change of the coordinate of a collar of height one. -/
structure SqueezeProfile where
  /-- The change of coordinate. -/
  toFun : ℝ → ℝ
  /-- It is a profile. -/
  isProfile : IsProfile toFun

namespace SqueezeProfile

variable (T : SqueezeProfile) {t t' : ℝ}

/-- A profile is injective on the segment. -/
theorem eq_iff (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1) :
    T.toFun t = T.toFun t' ↔ t = t' :=
  T.isProfile.strictMonoOn.injOn.eq_iff ht ht'

/-- Only the height zero goes to the height zero. -/
theorem eq_zero_iff (ht : t ∈ Icc (0 : ℝ) 1) : T.toFun t = 0 ↔ t = 0 := by
  rw [← T.eq_iff ht ⟨le_rfl, zero_le_one⟩, T.isProfile.map_zero]

/-- Only the height one goes to the height one. -/
theorem eq_one_iff (ht : t ∈ Icc (0 : ℝ) 1) : T.toFun t = 1 ↔ t = 1 :=
  ⟨T.isProfile.eq_one ht, fun h => h ▸ T.isProfile.map_one⟩

end SqueezeProfile

/-- The arms of the fold inside those of the composite. -/
def stackArm (s : ℝ) : ℝ := max (1 / 8 + s / 2) (min s (3 / 8 + s / 2))

/-- The band of the left cylinder at the incoming end. -/
def stackLeftIn (p : ℝ × ℝ) : ℝ × ℝ := ((1 - p.1) * (1 + p.2) / 8, p.2)

/-- The band of the fold at the incoming end. -/
def stackFoldIn (p : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - p.2) * stackArm p.1 + p.2 * (1 / 4 + p.1 / 2), p.2)

/-- The band of the right cylinder at the incoming end. -/
def stackRightIn (p : ℝ × ℝ) : ℝ × ℝ := (1 - (1 - p.1) * (1 + p.2) / 8, p.2)

/-- The band of the left cylinder at the seam. -/
def stackLeftOut (T : SqueezeProfile) (p : ℝ × ℝ) : ℝ × ℝ := ((1 - p.1) / 4, T.toFun p.2)

/-- The band of the right cylinder at the seam. -/
def stackRightOut (p : ℝ × ℝ) : ℝ × ℝ := ((3 + p.1) / 4, p.2)

/-- The band of the fold at the seam. -/
def stackFoldOut (T : SqueezeProfile) (p : ℝ × ℝ) : ℝ × ℝ :=
  (1 / 4 + p.1 * min (T.toFun p.2) (1 / 2),
    T.toFun p.2 - p.1 * min (T.toFun p.2) (1 - T.toFun p.2))

@[fun_prop]
theorem continuous_stackLeftIn : Continuous stackLeftIn := by unfold stackLeftIn; fun_prop

@[fun_prop]
theorem continuous_stackFoldIn : Continuous stackFoldIn := by
  unfold stackFoldIn stackArm; fun_prop

@[fun_prop]
theorem continuous_stackRightIn : Continuous stackRightIn := by unfold stackRightIn; fun_prop

@[fun_prop]
theorem continuous_stackLeftOut (T : SqueezeProfile) : Continuous (stackLeftOut T) := by
  have := T.isProfile.continuous
  unfold stackLeftOut; fun_prop

@[fun_prop]
theorem continuous_stackRightOut : Continuous stackRightOut := by unfold stackRightOut; fun_prop

@[fun_prop]
theorem continuous_stackFoldOut (T : SqueezeProfile) : Continuous (stackFoldOut T) := by
  have := T.isProfile.continuous
  unfold stackFoldOut; fun_prop

/-- The arms are increasing. -/
theorem strictMono_stackArm : StrictMono stackArm := fun a b h => by
  unfold stackArm
  rcases max_cases (1 / 8 + a / 2) (min a (3 / 8 + a / 2)) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
  · exact lt_max_of_lt_left (by linarith)
  · exact lt_max_of_lt_right (lt_min (lt_of_le_of_lt (min_le_left _ _) h)
      (lt_of_le_of_lt (min_le_right _ _) (by linarith)))

/-- The first quarter of the fold goes to the second eighth. -/
theorem stackArm_of_le {s : ℝ} (h : s ≤ 1 / 4) : stackArm s = 1 / 8 + s / 2 :=
  max_eq_left ((min_le_left _ _).trans (by linarith))

/-- The middle half of the fold stays. -/
theorem stackArm_of_mem {s : ℝ} (h : 1 / 4 ≤ s) (h' : s ≤ 3 / 4) : stackArm s = s := by
  rw [stackArm, min_eq_left (by linarith), max_eq_right (by linarith)]

/-- The last quarter of the fold goes to the seventh eighth. -/
theorem stackArm_of_ge {s : ℝ} (h : 3 / 4 ≤ s) : stackArm s = 3 / 8 + s / 2 := by
  rw [stackArm, min_eq_right (by linarith), max_eq_right (by linarith)]

/-- The arms of the fold lie between the first and the last eighth. -/
theorem stackArm_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : stackArm s ∈ Icc (1 / 8 : ℝ) (7 / 8) := by
  have h0 := strictMono_stackArm.monotone hs.1
  have h1 := strictMono_stackArm.monotone hs.2
  rw [stackArm_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)] at h0
  rw [stackArm_of_ge (by norm_num : (3 / 4 : ℝ) ≤ 1)] at h1
  constructor <;> linarith

/-- The band of the fold at the incoming end is increasing along every level. -/
theorem strictMono_stackFoldIn {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    StrictMono fun s => (stackFoldIn (s, t)).1 := fun a b h => by
  simp only [stackFoldIn]
  have := strictMono_stackArm h
  rcases ht.2.eq_or_lt with h1 | h1
  · subst h1
    linarith
  · nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 this), mul_nonneg ht.1 (sub_nonneg.2 h.le)]

variable {T : SqueezeProfile} {p q : ℝ × ℝ}

/-- The bands stay in the square. -/
theorem stackIn_mem (hp : p ∈ unitSquare) :
    stackLeftIn p ∈ unitSquare ∧ stackFoldIn p ∈ unitSquare ∧ stackRightIn p ∈ unitSquare := by
  obtain ⟨⟨a, b⟩, c, d⟩ := hp
  obtain ⟨e, f⟩ := stackArm_mem ⟨a, b⟩
  have : (1 - p.1) * (1 + p.2) ≤ 2 := by nlinarith
  have : 0 ≤ (1 - p.1) * (1 + p.2) := mul_nonneg (by linarith) (by linarith)
  refine ⟨⟨⟨?_, ?_⟩, c, d⟩, ⟨⟨?_, ?_⟩, c, d⟩, ⟨?_, ?_⟩, c, d⟩ <;>
    simp only [stackLeftIn, stackFoldIn, stackRightIn] <;>
    first | linarith | nlinarith

/-- The band of the fold at the seam in the two triangles. -/
theorem stackFoldOut_cases (hp : p.2 ∈ Icc (0 : ℝ) 1) :
    (T.toFun p.2 ≤ 1 / 2 ∧
        stackFoldOut T p = (1 / 4 + p.1 * T.toFun p.2, T.toFun p.2 * (1 - p.1))) ∨
      (1 / 2 ≤ T.toFun p.2 ∧
        stackFoldOut T p = (1 / 4 + p.1 / 2, T.toFun p.2 - p.1 * (1 - T.toFun p.2))) := by
  obtain ⟨a, b⟩ := T.isProfile.mem hp
  rcases le_total (T.toFun p.2) (1 / 2) with h | h
  · refine .inl ⟨h, Prod.ext ?_ ?_⟩
    · simp only [stackFoldOut, min_eq_left h]
    · simp only [stackFoldOut, min_eq_left (by linarith : T.toFun p.2 ≤ 1 - T.toFun p.2)]
      ring
  · refine .inr ⟨h, Prod.ext ?_ ?_⟩
    · simp only [stackFoldOut, min_eq_right h]
      ring
    · simp only [stackFoldOut, min_eq_right (by linarith : 1 - T.toFun p.2 ≤ T.toFun p.2)]

/-- The bands at the seam stay in the square. -/
theorem stackOut_mem (hp : p ∈ unitSquare) :
    stackLeftOut T p ∈ unitSquare ∧ stackFoldOut T p ∈ unitSquare ∧
      stackRightOut p ∈ unitSquare := by
  obtain ⟨⟨a, b⟩, hc⟩ := hp
  obtain ⟨c, d⟩ := hc
  obtain ⟨e, f⟩ := T.isProfile.mem (x := p.2) ⟨c, d⟩
  refine ⟨⟨⟨by simp only [stackLeftOut]; linarith, by simp only [stackLeftOut]; linarith⟩, e, f⟩,
    ?_, ⟨by simp only [stackRightOut]; linarith, by simp only [stackRightOut]; linarith⟩, c, d⟩
  rcases stackFoldOut_cases (T := T) (p := p) ⟨c, d⟩ with ⟨h, hv⟩ | ⟨h, hv⟩ <;> rw [hv] <;>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> nlinarith

/-- Only the edge of height one reaches the height one. -/
theorem stackFoldOut_snd_eq_one (hp : p ∈ unitSquare) (h : (stackFoldOut T p).2 = 1) : p.2 = 1 := by
  obtain ⟨e, f⟩ := T.isProfile.mem hp.2
  refine (T.eq_one_iff hp.2).1 (le_antisymm f ?_)
  have : 0 ≤ p.1 * min (T.toFun p.2) (1 - T.toFun p.2) :=
    mul_nonneg hp.1.1 (le_min e (by linarith))
  simp only [stackFoldOut] at h
  linarith

/-- Equal points of the left band at the incoming end are equal. -/
theorem stackLeftIn_eq_iff (hp : p ∈ unitSquare) :
    stackLeftIn p = stackLeftIn q ↔ p = q := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  simp only [stackLeftIn, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [← h2] at h1
  refine Prod.ext ?_ h2
  have hne : (1 + p.2) ≠ 0 := by linarith [hp.2.1]
  have := mul_right_cancel₀ hne (show (1 - p.1) * (1 + p.2) = (1 - q.1) * (1 + p.2) by linarith)
  linarith

/-- Equal points of the right band at the incoming end are equal. -/
theorem stackRightIn_eq_iff (hp : p ∈ unitSquare) :
    stackRightIn p = stackRightIn q ↔ p = q := by
  rw [← stackLeftIn_eq_iff hp]
  simp only [stackRightIn, stackLeftIn, Prod.mk.injEq]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, h2⟩

/-- Equal points of the band of the fold at the incoming end are equal. -/
theorem stackFoldIn_eq_iff (hp : p ∈ unitSquare) :
    stackFoldIn p = stackFoldIn q ↔ p = q := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  simp only [stackFoldIn, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [← h2] at h1
  exact Prod.ext ((strictMono_stackFoldIn hp.2).injective h1) h2

/-- The left band and the band of the fold meet at the incoming end only along their lower
edges. -/
theorem stackLeftIn_eq_fold_iff (hp : p ∈ unitSquare) (hq : q ∈ unitSquare) :
    stackLeftIn p = stackFoldIn q ↔ p.1 = 0 ∧ q.1 = 0 ∧ p.2 = q.2 := by
  obtain ⟨⟨a, b⟩, c, d⟩ := hp
  obtain ⟨e, f⟩ := stackArm_mem hq.1
  have ha : stackArm 0 = 1 / 8 := by rw [stackArm_of_le (by norm_num)]; norm_num
  simp only [stackLeftIn, stackFoldIn, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    rw [← h2] at h1
    have hq0 : q.1 = 0 := by
      refine le_antisymm (not_lt.1 fun hlt => ?_) hq.1.1
      have : (1 - p.2) * stackArm 0 + p.2 * (1 / 4 + 0 / 2) <
          (1 - p.2) * stackArm q.1 + p.2 * (1 / 4 + q.1 / 2) :=
        strictMono_stackFoldIn ⟨c, d⟩ hlt
      rw [ha] at this
      nlinarith [mul_nonneg a (by linarith : 0 ≤ 1 + p.2)]
    rw [hq0, ha] at h1
    refine ⟨?_, hq0, h2⟩
    rcases mul_eq_zero.1 (show p.1 * (1 + p.2) = 0 by linarith) with h | h
    · exact h
    · linarith
  · rintro ⟨h1, h2, h3⟩
    rw [h1, h2, ha, h3]
    exact ⟨by ring, rfl⟩

/-- The band of the fold and the right band meet at the incoming end only along the upper edge of
the one and the lower of the other. -/
theorem stackFoldIn_eq_right_iff (hp : p ∈ unitSquare) (hq : q ∈ unitSquare) :
    stackFoldIn p = stackRightIn q ↔ p.1 = 1 ∧ q.1 = 0 ∧ p.2 = q.2 := by
  obtain ⟨⟨a, b⟩, c, d⟩ := hp
  obtain ⟨⟨a', b'⟩, -, -⟩ := hq
  obtain ⟨e, f⟩ := stackArm_mem (s := p.1) ⟨a, b⟩
  have ha : stackArm 1 = 7 / 8 := by rw [stackArm_of_ge (by norm_num)]; norm_num
  simp only [stackRightIn, stackFoldIn, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    rw [← h2] at h1
    have hp1 : p.1 = 1 := by
      refine le_antisymm b (not_lt.1 fun hlt => ?_)
      have : (1 - p.2) * stackArm p.1 + p.2 * (1 / 4 + p.1 / 2) <
          (1 - p.2) * stackArm 1 + p.2 * (1 / 4 + 1 / 2) :=
        strictMono_stackFoldIn ⟨c, d⟩ hlt
      rw [ha] at this
      nlinarith [mul_nonneg a' (by linarith : 0 ≤ 1 + p.2)]
    rw [hp1, ha] at h1
    refine ⟨hp1, ?_, h2⟩
    rcases mul_eq_zero.1 (show q.1 * (1 + p.2) = 0 by linarith) with h | h
    · exact h
    · linarith
  · rintro ⟨h1, h2, h3⟩
    rw [h1, h2, ha, h3]
    exact ⟨by ring, rfl⟩

/-- The two cylinders do not meet at the incoming end. -/
theorem stackLeftIn_ne_right (hp : p ∈ unitSquare) (hq : q ∈ unitSquare) :
    stackLeftIn p ≠ stackRightIn q := fun h => by
  simp only [stackLeftIn, stackRightIn, Prod.mk.injEq] at h
  nlinarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2, hq.1.1, hq.1.2, hq.2.1, hq.2.2]

/-- The bands at the incoming end cover the square. -/
theorem exists_stackIn_eq (hp : p ∈ unitSquare) :
    (∃ q ∈ unitSquare, stackLeftIn q = p) ∨ (∃ q ∈ unitSquare, stackFoldIn q = p) ∨
      ∃ q ∈ unitSquare, stackRightIn q = p := by
  obtain ⟨⟨a, b⟩, c, d⟩ := hp
  rcases le_total p.1 ((1 + p.2) / 8) with h | h
  · refine .inl ⟨(1 - p.1 * (8 / (1 + p.2)), p.2), ⟨⟨?_, ?_⟩, c, d⟩, Prod.ext ?_ rfl⟩
    · have h1 : p.1 * (8 / (1 + p.2)) ≤ (1 + p.2) / 8 * (8 / (1 + p.2)) :=
        mul_le_mul_of_nonneg_right h (div_nonneg (by norm_num) (by linarith))
      have h2 : (1 + p.2) / 8 * (8 / (1 + p.2)) = 1 := by field_simp
      simp only
      linarith
    · have : 0 ≤ p.1 * (8 / (1 + p.2)) := mul_nonneg a (div_nonneg (by norm_num) (by linarith))
      simp only
      linarith
    · simp only [stackLeftIn]
      field_simp
      ring
  rcases le_total p.1 (1 - (1 + p.2) / 8) with h' | h'
  · let f := fun s => (stackFoldIn (s, p.2)).1
    have hf : Continuous f := by
      exact continuous_fst.comp (continuous_stackFoldIn.comp
        (continuous_id.prodMk continuous_const))
    have h0 : f 0 = (1 + p.2) / 8 := by
      simp only [f, stackFoldIn, stackArm_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      ring
    have h1 : f 1 = 1 - (1 + p.2) / 8 := by
      simp only [f, stackFoldIn, stackArm_of_ge (by norm_num : (3 / 4 : ℝ) ≤ 1)]
      ring
    obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc zero_le_one hf.continuousOn
      (show p.1 ∈ Icc (f 0) (f 1) by rw [h0, h1]; exact ⟨h, h'⟩)
    exact .inr (.inl ⟨(s, p.2), ⟨hs, c, d⟩, Prod.ext hfs rfl⟩)
  · refine .inr (.inr ⟨(1 - (1 - p.1) * (8 / (1 + p.2)), p.2), ⟨⟨?_, ?_⟩, c, d⟩, Prod.ext ?_ rfl⟩)
    · have h1 : (1 - p.1) * (8 / (1 + p.2)) ≤ (1 + p.2) / 8 * (8 / (1 + p.2)) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (by norm_num) (by linarith))
      have h2 : (1 + p.2) / 8 * (8 / (1 + p.2)) = 1 := by field_simp
      simp only
      linarith
    · have : 0 ≤ (1 - p.1) * (8 / (1 + p.2)) :=
        mul_nonneg (by linarith) (div_nonneg (by norm_num) (by linarith))
      simp only
      linarith
    · simp only [stackRightIn]
      field_simp
      ring

/-- Equal points of the left band at the seam are equal. -/
theorem stackLeftOut_eq_iff (hp : p ∈ unitSquare) (hq : q ∈ unitSquare) :
    stackLeftOut T p = stackLeftOut T q ↔ p = q := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  simp only [stackLeftOut, Prod.mk.injEq, T.eq_iff hp.2 hq.2] at h
  exact Prod.ext (by linarith [h.1]) h.2

/-- Equal points of the right band at the seam are equal. -/
theorem stackRightOut_eq_iff : stackRightOut p = stackRightOut q ↔ p = q := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  simp only [stackRightOut, Prod.mk.injEq] at h
  exact Prod.ext (by linarith [h.1]) h.2

/-- The band of the fold at the seam collapses exactly its edge of height zero. -/
theorem stackFoldOut_eq_iff (hp : p ∈ unitSquare) (hq : q ∈ unitSquare) :
    stackFoldOut T p = stackFoldOut T q ↔ p = q ∨ p.2 = 0 ∧ q.2 = 0 := by
  constructor
  · intro h
    obtain ⟨e, f⟩ := T.isProfile.mem hp.2
    obtain ⟨e', f'⟩ := T.isProfile.mem hq.2
    have key : T.toFun p.2 = T.toFun q.2 ∧ (p.1 = q.1 ∨ T.toFun p.2 = 0) := by
      rcases stackFoldOut_cases (T := T) hp.2 with ⟨hh, hv⟩ | ⟨hh, hv⟩ <;>
        rcases stackFoldOut_cases (T := T) hq.2 with ⟨hh', hv'⟩ | ⟨hh', hv'⟩ <;>
        rw [hv, hv', Prod.mk.injEq] at h <;> obtain ⟨h1, h2⟩ := h
      · have ht : T.toFun p.2 = T.toFun q.2 := by linarith
        refine ⟨ht, ?_⟩
        by_cases h0 : T.toFun p.2 = 0
        · exact .inr h0
        · exact .inl (mul_right_cancel₀ h0 (by rw [← ht] at h1; linarith))
      · have ht : T.toFun p.2 = T.toFun q.2 := by nlinarith [hq.1.1]
        refine ⟨ht, .inl (mul_right_cancel₀ (show T.toFun p.2 ≠ 0 by linarith) ?_)⟩
        rw [show T.toFun p.2 = 1 / 2 by linarith] at h1 ⊢
        linarith
      · have ht : T.toFun p.2 = T.toFun q.2 := by nlinarith [hp.1.1]
        refine ⟨ht, .inl (mul_right_cancel₀ (show T.toFun p.2 ≠ 0 by linarith) ?_)⟩
        rw [show T.toFun q.2 = 1 / 2 by linarith] at h1
        rw [show T.toFun p.2 = 1 / 2 by linarith]
        linarith
      · have hs : p.1 = q.1 := by linarith
        refine ⟨?_, .inl hs⟩
        rw [← hs] at h2
        have : (T.toFun p.2 - T.toFun q.2) * (1 + p.1) = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · linarith
        · linarith [hp.1.1]
    obtain ⟨ht, hs⟩ := key
    rcases hs with hs | h0
    · exact .inl (Prod.ext hs ((T.eq_iff hp.2 hq.2).1 ht))
    · exact .inr ⟨(T.eq_zero_iff hp.2).1 h0, (T.eq_zero_iff hq.2).1 (ht ▸ h0)⟩
  · rintro (rfl | ⟨h, h'⟩)
    · rfl
    · simp [stackFoldOut, h, h', T.isProfile.map_zero]

/-- The left band and the band of the fold meet at the seam only along their common edge, or at
the pinched point. -/
theorem stackLeftOut_eq_fold_iff (hp : p ∈ unitSquare) (hq : q ∈ unitSquare) :
    stackLeftOut T p = stackFoldOut T q ↔
      p.1 = 0 ∧ p.2 = q.2 ∧ (q.1 = 0 ∨ q.2 = 0) := by
  obtain ⟨e, f⟩ := T.isProfile.mem hq.2
  constructor
  · intro h
    rcases stackFoldOut_cases (T := T) hq.2 with ⟨hh, hv⟩ | ⟨hh, hv⟩ <;>
      rw [hv, stackLeftOut, Prod.mk.injEq] at h <;> obtain ⟨h1, h2⟩ := h
    · have hm : 0 ≤ q.1 * T.toFun q.2 := mul_nonneg hq.1.1 e
      have h0 : q.1 * T.toFun q.2 = 0 := by linarith [hp.1.1]
      refine ⟨by linarith, (T.eq_iff hp.2 hq.2).1 (by linarith), ?_⟩
      exact (mul_eq_zero.1 h0).imp id (T.eq_zero_iff hq.2).1
    · have h0 : q.1 = 0 := by linarith [hp.1.1, hq.1.1]
      rw [h0] at h1 h2
      exact ⟨by linarith, (T.eq_iff hp.2 hq.2).1 (by linarith), .inl h0⟩
  · rintro ⟨h1, h2, h | h⟩ <;> simp [stackLeftOut, stackFoldOut, h1, h2, h, T.isProfile.map_zero]

/-- The band of the fold and the right band meet at the seam only along the upper leg of the
fold. -/
theorem stackFoldOut_eq_right_iff (hp : p ∈ unitSquare) (hq : q ∈ unitSquare) :
    stackFoldOut T p = stackRightOut q ↔
      p.1 = 1 ∧ q.1 = 0 ∧ 2 * T.toFun p.2 = 1 + q.2 := by
  obtain ⟨e, f⟩ := T.isProfile.mem hp.2
  constructor
  · intro h
    rcases stackFoldOut_cases (T := T) hp.2 with ⟨hh, hv⟩ | ⟨hh, hv⟩ <;>
      rw [hv, stackRightOut, Prod.mk.injEq] at h <;> obtain ⟨h1, h2⟩ := h
    · have hp1 : p.1 = 1 := by
        nlinarith [hp.1.2, hq.1.1, mul_nonneg hp.1.1 (sub_nonneg.2 hh)]
      rw [hp1] at h1 h2
      exact ⟨hp1, by linarith [hq.1.1], by linarith [hq.1.1]⟩
    · have hp1 : p.1 = 1 := by linarith [hp.1.2, hq.1.1]
      rw [hp1] at h1 h2
      exact ⟨hp1, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    have hh : 1 / 2 ≤ T.toFun p.2 := by linarith [hq.2.1]
    simp only [stackFoldOut, stackRightOut, h1, h2, Prod.mk.injEq, min_eq_right hh,
      min_eq_right (by linarith : 1 - T.toFun p.2 ≤ T.toFun p.2)]
    constructor <;> linarith

/-- The two cylinders do not meet at the seam. -/
theorem stackLeftOut_ne_right (hp : p ∈ unitSquare) (hq : q ∈ unitSquare) :
    stackLeftOut T p ≠ stackRightOut q := fun h => by
  simp only [stackLeftOut, stackRightOut, Prod.mk.injEq] at h
  linarith [h.1, hp.1.1, hq.1.1]

/-- The points of the band of the fold on the bottom edge: the pinched edge, and the first part
of the upper leg, where the stacked cell is inserted. -/
theorem stackFoldOut_snd_eq_zero_iff (hp : p ∈ unitSquare) :
    (stackFoldOut T p).2 = 0 ↔ p.2 = 0 ∨ p.1 = 1 ∧ T.toFun p.2 ≤ 1 / 2 := by
  obtain ⟨e, f⟩ := T.isProfile.mem hp.2
  constructor
  · intro h
    rcases stackFoldOut_cases (T := T) hp.2 with ⟨hh, hv⟩ | ⟨hh, hv⟩ <;> rw [hv] at h
    · rcases mul_eq_zero.1 h with h | h
      · exact .inl ((T.eq_zero_iff hp.2).1 h)
      · exact .inr ⟨by linarith, hh⟩
    · simp only at h
      have hp1 : p.1 = 1 := by nlinarith [hp.1.2, mul_nonneg hp.1.1 (sub_nonneg.2 hh)]
      exact .inr ⟨hp1, by rw [hp1] at h; linarith⟩
  · rintro (h | ⟨h, h'⟩)
    · simp [stackFoldOut, h, T.isProfile.map_zero]
    · simp [stackFoldOut, h, min_eq_left (by linarith : T.toFun p.2 ≤ 1 - T.toFun p.2)]

/-- The bands at the seam cover the square. -/
theorem exists_stackOut_eq (hp : p ∈ unitSquare) :
    (∃ q ∈ unitSquare, stackLeftOut T q = p) ∨ (∃ q ∈ unitSquare, stackFoldOut T q = p) ∨
      ∃ q ∈ unitSquare, stackRightOut q = p := by
  obtain ⟨⟨a, b⟩, c, d⟩ := hp
  rcases le_total p.1 (1 / 4) with h | h
  · obtain ⟨r, hr, hT⟩ := T.isProfile.exists_eq (y := p.2) ⟨c, d⟩
    refine .inl ⟨(1 - 4 * p.1, r), ⟨⟨by simp only; linarith, by simp only; linarith⟩, hr⟩,
      Prod.ext ?_ hT⟩
    simp only [stackLeftOut]
    ring
  rcases le_total p.1 (3 / 4) with h' | h'
  · rcases le_total (p.1 - 1 / 4 + p.2) (1 / 2) with k | k
    · obtain ⟨r, hr, hT⟩ :=
        T.isProfile.exists_eq (y := p.1 - 1 / 4 + p.2) ⟨by linarith, by linarith⟩
      by_cases h0 : p.1 - 1 / 4 + p.2 = 0
      · refine .inr (.inl ⟨(0, r), ⟨⟨le_rfl, zero_le_one⟩, hr⟩, Prod.ext ?_ ?_⟩) <;>
          simp only [stackFoldOut, zero_mul, hT] <;> linarith
      have hpos : 0 < p.1 - 1 / 4 + p.2 := lt_of_le_of_ne (by linarith) (Ne.symm h0)
      refine .inr (.inl ⟨((p.1 - 1 / 4) / (p.1 - 1 / 4 + p.2), r),
        ⟨⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).2 (by linarith)⟩, hr⟩, ?_⟩)
      have e1 : (p.1 - 1 / 4) / (p.1 - 1 / 4 + p.2) * (p.1 - 1 / 4 + p.2) = p.1 - 1 / 4 :=
        div_mul_cancel₀ _ h0
      refine Prod.ext ?_ ?_ <;>
        simp only [stackFoldOut, hT, min_eq_left k, min_eq_left (by linarith :
          p.1 - 1 / 4 + p.2 ≤ 1 - (p.1 - 1 / 4 + p.2)), e1] <;> ring
    · have hpos : 0 < 1 + 2 * (p.1 - 1 / 4) := by linarith
      let z := (p.2 + 2 * (p.1 - 1 / 4)) / (1 + 2 * (p.1 - 1 / 4))
      have hz : z ∈ Icc (1 / 2 : ℝ) 1 :=
        ⟨(le_div_iff₀ hpos).2 (by linarith), (div_le_one hpos).2 (by linarith)⟩
      have hzm : z * (1 + 2 * (p.1 - 1 / 4)) = p.2 + 2 * (p.1 - 1 / 4) :=
        div_mul_cancel₀ _ hpos.ne'
      obtain ⟨r, hr, hT⟩ := T.isProfile.exists_eq (y := z) ⟨by linarith [hz.1], hz.2⟩
      refine .inr (.inl ⟨(2 * (p.1 - 1 / 4), r),
        ⟨⟨by simp only; linarith, by simp only; linarith⟩, hr⟩, Prod.ext ?_ ?_⟩) <;>
        simp only [stackFoldOut, hT, min_eq_right hz.1,
          min_eq_right (by linarith [hz.1] : 1 - z ≤ z)] <;> linarith
  · refine .inr (.inr ⟨(4 * p.1 - 3, p.2),
      ⟨⟨by simp only; linarith, by simp only; linarith⟩, c, d⟩, Prod.ext ?_ rfl⟩)
    simp only [stackRightOut]
    ring

end BordismPresentation.Fold
