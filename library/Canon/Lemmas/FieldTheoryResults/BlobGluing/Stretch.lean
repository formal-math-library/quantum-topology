/-
Increasing homeomorphisms of intervals that fix a middle interval.
-/
import Canon.Lemmas.ChainFactorization.Gluing.LowerMaps

/-!
# Stretching the ends of an interval

An increasing homeomorphism between two intervals that fixes a common middle interval and is
linear on either side of it, and the homeomorphisms that it induces on the lower parts of a
collared gluing.

## Main definitions

* `FieldTheoryResults.BlobGluing.stretch`: the homeomorphism.
-/

open Set BlobComplex

noncomputable section

namespace FieldTheoryResults.BlobGluing

/-- The map that fixes the reals between `u` and `v` and has slopes `p` below and `q` above. -/
def bendReal (u v p q x : ℝ) : ℝ :=
  max (min x v) u + p * min (x - u) 0 + q * max (x - v) 0

theorem bendReal_of_mem {u v p q x : ℝ} (h : u ≤ x) (h' : x ≤ v) : bendReal u v p q x = x := by
  simp [bendReal, h, h']

theorem bendReal_of_le {u v p q x : ℝ} (huv : u ≤ v) (h : x ≤ u) :
    bendReal u v p q x = u + p * (x - u) := by
  simp [bendReal, h, h.trans huv]

theorem bendReal_of_ge {u v p q x : ℝ} (huv : u ≤ v) (h : v ≤ x) :
    bendReal u v p q x = v + q * (x - v) := by
  simp [bendReal, h, huv, huv.trans h]

theorem strictMono_bendReal {u v p q : ℝ} (huv : u ≤ v) (hp : 0 < p) (hq : 0 < q) :
    StrictMono (bendReal u v p q) := by
  intro x y hxy
  rcases le_total x u with h₁ | h₁ <;> rcases le_total y u with h₂ | h₂
  · rw [bendReal_of_le huv h₁, bendReal_of_le huv h₂]; nlinarith
  · rw [bendReal_of_le huv h₁]
    rcases le_total y v with h₃ | h₃
    · rw [bendReal_of_mem h₂ h₃]; rcases h₁.eq_or_lt with rfl | h <;> nlinarith
    · rw [bendReal_of_ge huv h₃]
      rcases h₁.eq_or_lt with rfl | h
      · rcases h₃.eq_or_lt with rfl | h' <;> nlinarith
      · nlinarith
  · linarith
  · rcases le_total x v with h₃ | h₃ <;> rcases le_total y v with h₄ | h₄
    · rw [bendReal_of_mem h₁ h₃, bendReal_of_mem h₂ h₄]; exact hxy
    · rw [bendReal_of_mem h₁ h₃, bendReal_of_ge huv h₄]
      rcases h₄.eq_or_lt with rfl | h <;> nlinarith
    · linarith
    · rw [bendReal_of_ge huv h₃, bendReal_of_ge huv h₄]; nlinarith

theorem bendReal_bendReal {u v p q : ℝ} (huv : u ≤ v) (hp : 0 < p) (hq : 0 < q) (x : ℝ) :
    bendReal u v p⁻¹ q⁻¹ (bendReal u v p q x) = x := by
  rcases le_total x u with h | h
  · rw [bendReal_of_le huv h, bendReal_of_le huv (by nlinarith)]
    field_simp
    ring
  · rcases le_total x v with h' | h'
    · rw [bendReal_of_mem h h', bendReal_of_mem h h']
    · rw [bendReal_of_ge huv h', bendReal_of_ge huv (by nlinarith)]
      field_simp
      ring

variable {a b a' b' u v : ℝ}

theorem bendReal_maps (ha : a < u) (ha' : a' < u) (huv : u ≤ v) (hb : v < b) (hb' : v < b')
    (x : Icc a b) :
    bendReal u v ((u - a') / (u - a)) ((b' - v) / (b - v)) x ∈ Icc a' b' := by
  have hp : 0 < (u - a') / (u - a) := div_pos (sub_pos.2 ha') (sub_pos.2 ha)
  have hq : 0 < (b' - v) / (b - v) := div_pos (sub_pos.2 hb') (sub_pos.2 hb)
  have hm := (strictMono_bendReal huv hp hq).monotone
  refine ⟨?_, ?_⟩
  · refine le_trans (le_of_eq ?_) (hm x.2.1)
    rw [bendReal_of_le huv ha.le]
    field_simp [(sub_pos.2 ha).ne']
    ring
  · refine le_trans (hm x.2.2) (le_of_eq ?_)
    rw [bendReal_of_ge huv hb.le]
    field_simp [(sub_pos.2 hb).ne']
    ring

/-- The increasing homeomorphism `[a, b] ≃ [a', b']` that is the identity between `u` and `v`
and linear on either side. -/
def stretch (ha : a < u) (ha' : a' < u) (huv : u ≤ v) (hb : v < b) (hb' : v < b') :
    Icc a b ≃o Icc a' b' where
  toFun x := ⟨_, bendReal_maps ha ha' huv hb hb' x⟩
  invFun y := ⟨_, bendReal_maps ha' ha huv hb' hb y⟩
  left_inv x := Subtype.ext (by
    show bendReal u v ((u - a) / (u - a')) ((b - v) / (b' - v)) _ = _
    rw [← inv_div (u - a') (u - a), ← inv_div (b' - v) (b - v)]
    exact bendReal_bendReal huv (div_pos (sub_pos.2 ha') (sub_pos.2 ha))
      (div_pos (sub_pos.2 hb') (sub_pos.2 hb)) x)
  right_inv y := Subtype.ext (by
    show bendReal u v ((u - a') / (u - a)) ((b' - v) / (b - v)) _ = _
    rw [← inv_div (u - a) (u - a'), ← inv_div (b - v) (b' - v)]
    exact bendReal_bendReal huv (div_pos (sub_pos.2 ha) (sub_pos.2 ha'))
      (div_pos (sub_pos.2 hb) (sub_pos.2 hb')) y)
  map_rel_iff' := (strictMono_bendReal huv (div_pos (sub_pos.2 ha') (sub_pos.2 ha))
    (div_pos (sub_pos.2 hb') (sub_pos.2 hb))).le_iff_le

theorem stretch_apply_of_mem (ha : a < u) (ha' : a' < u) (huv : u ≤ v) (hb : v < b)
    (hb' : v < b') (x : Icc a b) (h : u ≤ (x : ℝ)) (h' : (x : ℝ) ≤ v) :
    (stretch ha ha' huv hb hb' x : ℝ) = x :=
  bendReal_of_mem h h'

/-- Below the middle interval a stretch with a fixed lower end is the identity. -/
theorem stretch_apply_of_le {t : ℝ} (ha : a < u) (huv : u ≤ v) (hb : v < b) (hb' : v < t)
    (x : Icc a b) (h' : (x : ℝ) ≤ v) : (stretch ha ha huv hb hb' x : ℝ) = x := by
  rcases le_total u (x : ℝ) with h | h
  · exact stretch_apply_of_mem ha ha huv hb hb' x h h'
  · show bendReal u v _ _ _ = _
    rw [bendReal_of_le huv h, div_self (sub_pos.2 ha).ne']
    ring

/-- A stretch keeps the points below the middle interval below it. -/
theorem stretch_le (ha : a < u) (ha' : a' < u) (huv : u ≤ v) (hb : v < b) (hb' : v < b')
    (x : Icc a b) (h : (x : ℝ) ≤ u) : (stretch ha ha' huv hb hb' x : ℝ) ≤ u :=
  le_of_le_of_eq ((stretch ha ha' huv hb hb').monotone (show x ≤ ⟨u, ha.le, huv.trans hb.le⟩ from h))
    (stretch_apply_of_mem ha ha' huv hb hb' _ le_rfl huv)

/-- A stretch keeps the points above the middle interval above it. -/
theorem le_stretch (ha : a < u) (ha' : a' < u) (huv : u ≤ v) (hb : v < b) (hb' : v < b')
    (x : Icc a b) (h : v ≤ (x : ℝ)) : v ≤ (stretch ha ha' huv hb hb' x : ℝ) :=
  le_of_eq_of_le (stretch_apply_of_mem ha ha' huv hb hb' ⟨v, ha.le.trans huv, hb.le⟩ huv le_rfl).symm
    ((stretch ha ha' huv hb hb').monotone (show (⟨v, ha.le.trans huv, hb.le⟩ : Icc a b) ≤ x from h))

end FieldTheoryResults.BlobGluing

end
