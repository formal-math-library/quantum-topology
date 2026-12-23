/-
Links of vertices with a planar star, in the order of the angle.
-/
import Canon.Lemmas.DefectTQFT.Gray.Realise.CyclicOrder
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.Normed.Module.Basic

/-!
# The link of a vertex in a plane

When the open star of a vertex of a decorated surface is mapped onto a neighbourhood of the
origin of the plane, linearly on each simplex, injectively and keeping orientations, the link of
the vertex is a circle whose vertices follow each other counterclockwise. The direction of a
vector is measured by its angle on the square with the corners on the axes, a number in `[0, 4)`.

## Main definitions and results

* `DefectTQFT.planeCross`, `DefectTQFT.squareAngle`.
* `DefectTQFT.planeCross_pos_iff`: counterclockwise order by the angle.
* `DefectTQFT.StratifiedComplex.IsPlanarStar`.
* `DefectTQFT.StratifiedComplex.IsPlanarStar.exists_cyclicOrder`.
-/

open Set Filter Topology

noncomputable section

universe u

namespace DefectTQFT

/-- The cross product of two vectors in the plane. -/
def planeCross (u w : ℝ × ℝ) : ℝ :=
  u.1 * w.2 - u.2 * w.1

/-- The angle of a vector on the square with the corners on the axes. -/
def squareAngle (u : ℝ × ℝ) : ℝ :=
  if 0 ≤ u.2 then 1 - u.1 / (|u.1| + |u.2|) else 3 + u.1 / (|u.1| + |u.2|)

/-- The vector of unit size at an angle. -/
def squareDir (t : ℝ) : ℝ × ℝ :=
  if t ≤ 2 then (1 - t, 1 - |1 - t|) else (t - 3, |t - 3| - 1)

theorem abs_add_abs_pos {u : ℝ × ℝ} (hu : u ≠ 0) : 0 < |u.1| + |u.2| := by
  rcases eq_or_ne u.1 0 with h | h
  · have : u.2 ≠ 0 := fun h' => hu (Prod.ext h h')
    positivity
  · positivity

theorem squareAngle_mem {u : ℝ × ℝ} (hu : u ≠ 0) : squareAngle u ∈ Ico (0 : ℝ) 4 := by
  have hr := abs_add_abs_pos hu
  have h1 : u.1 / (|u.1| + |u.2|) ≤ 1 :=
    (div_le_one hr).2 (by linarith [le_abs_self u.1, abs_nonneg u.2])
  have h2 : -1 ≤ u.1 / (|u.1| + |u.2|) :=
    (le_div_iff₀ hr).2 (by linarith [neg_abs_le u.1, abs_nonneg u.2])
  unfold squareAngle
  split_ifs with h
  · exact ⟨by linarith, by linarith⟩
  · refine ⟨by linarith, ?_⟩
    have : u.1 / (|u.1| + |u.2|) < 1 := (div_lt_one hr).2 (by
      linarith [le_abs_self u.1, abs_pos.2 (not_le.1 h).ne])
    linarith

theorem squareAngle_squareDir {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 4) :
    squareDir t ≠ 0 ∧ squareAngle (squareDir t) = t := by
  obtain ⟨h0, h4⟩ := ht
  unfold squareDir
  split_ifs with h
  · have ha : |1 - t| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    refine ⟨fun e => ?_, ?_⟩
    · have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only [Prod.fst_zero, Prod.snd_zero] at e1 e2
      rw [e1, abs_zero] at e2
      linarith
    · simp only [squareAngle]
      rw [if_pos (by linarith), abs_of_nonneg (show (0 : ℝ) ≤ 1 - |1 - t| by linarith),
        add_sub_cancel, div_one]
      ring
  · have ha : |t - 3| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
    refine ⟨fun e => ?_, ?_⟩
    · have e2 := congrArg Prod.snd e
      simp only [Prod.snd_zero] at e2
      linarith
    · simp only [squareAngle]
      rw [if_neg (by linarith), abs_of_neg (show |t - 3| - 1 < 0 by linarith),
        show |t - 3| + -(|t - 3| - 1) = 1 by ring, div_one]
      ring

/-- The sign of the cross product of two directions in the upper half plane, or of one in the
upper and one in the lower, in terms of their first coordinates. -/
theorem unitCross_pos_iff {α β : ℝ} (hα : |α| ≤ 1) (hβ : |β| ≤ 1) :
    (0 < α * (1 - |β|) - β * (1 - |α|) ↔ β < α ∧ α - β < 2) ∧
      (|β| < 1 → (0 < α * (|β| - 1) - β * (1 - |α|) ↔ α + β < 0)) := by
  rcases abs_cases α with ⟨e, he⟩ | ⟨e, he⟩ <;> rcases abs_cases β with ⟨f, hf⟩ | ⟨f, hf⟩ <;>
    rw [e] at hα ⊢ <;> rw [f] at hβ ⊢ <;>
    refine ⟨⟨fun h => ⟨?_, ?_⟩, fun h => ?_⟩, fun hb => ⟨fun h => ?_, fun h => ?_⟩⟩ <;>
    first
      | nlinarith
      | (rcases hα.eq_or_lt with h' | h' <;> nlinarith)

/-- The second vector lies counterclockwise from the first by less than a half turn exactly when
the cross product is positive. -/
theorem planeCross_pos_iff {u w : ℝ × ℝ} (hu : u ≠ 0) (hw : w ≠ 0) :
    0 < planeCross u w ↔ (squareAngle u < squareAngle w ∧ squareAngle w < squareAngle u + 2) ∨
      squareAngle w + 2 < squareAngle u := by
  -- a vector is its size times the unit vector at its angle
  have key : ∀ x : ℝ × ℝ, x ≠ 0 → ∃ r α : ℝ, 0 < r ∧ |α| ≤ 1 ∧
      (0 ≤ x.2 → squareAngle x = 1 - α ∧ x = (r * α, r * (1 - |α|))) ∧
      (x.2 < 0 → |α| < 1 ∧ squareAngle x = 3 + α ∧ x = (r * α, r * (|α| - 1))) := by
    intro x hx
    have hr := abs_add_abs_pos hx
    have h1 : x.1 = (|x.1| + |x.2|) * (x.1 / (|x.1| + |x.2|)) := (mul_div_cancel₀ _ hr.ne').symm
    have h2 : (|x.1| + |x.2|) * |x.1 / (|x.1| + |x.2|)| = |x.1| := by
      rw [abs_div, abs_of_pos hr, mul_div_cancel₀ _ hr.ne']
    refine ⟨|x.1| + |x.2|, x.1 / (|x.1| + |x.2|), hr, ?_, fun h => ⟨?_, ?_⟩,
      fun h => ⟨?_, ?_, ?_⟩⟩
    · rw [abs_div, abs_of_pos hr, div_le_one hr]
      linarith [abs_nonneg x.2]
    · simp [squareAngle, h]
    · refine Prod.ext h1 ?_
      simp only [mul_sub, mul_one, h2]
      linarith [abs_of_nonneg h]
    · rw [abs_div, abs_of_pos hr, div_lt_one hr]
      linarith [abs_pos.2 h.ne]
    · simp [squareAngle, not_le.2 h]
    · refine Prod.ext h1 ?_
      simp only [mul_sub, mul_one, h2]
      linarith [abs_of_neg h]
  obtain ⟨r, α, hr, hα, hu1, hu2⟩ := key u hu
  obtain ⟨s, β, hs, hβ, hw1, hw2⟩ := key w hw
  have hrs := mul_pos hr hs
  have cross : ∀ A B : ℝ, planeCross (r * α, r * A) (s * β, s * B) =
      r * s * (α * B - β * A) := fun A B => by
    simp only [planeCross]
    ring
  obtain ⟨hα0, hα1⟩ := abs_le.1 hα
  obtain ⟨hβ0, hβ1⟩ := abs_le.1 hβ
  rcases le_or_gt 0 u.2 with hb | hb <;> rcases le_or_gt 0 w.2 with hb' | hb'
  · obtain ⟨eu, eu'⟩ := hu1 hb
    obtain ⟨ew, ew'⟩ := hw1 hb'
    rw [eu, ew, eu', ew', cross, mul_pos_iff_of_pos_left hrs, (unitCross_pos_iff hα hβ).1]
    constructor
    · exact fun h => .inl ⟨by linarith [h.1], by linarith [h.2]⟩
    · rintro (⟨h, h'⟩ | h) <;> constructor <;> linarith
  · obtain ⟨eu, eu'⟩ := hu1 hb
    obtain ⟨hβ', ew, ew'⟩ := hw2 hb'
    obtain ⟨hβ2, hβ3⟩ := abs_lt.1 hβ'
    rw [eu, ew, eu', ew', cross, mul_pos_iff_of_pos_left hrs, (unitCross_pos_iff hα hβ).2 hβ']
    constructor
    · exact fun h => .inl ⟨by linarith, by linarith⟩
    · rintro (⟨h, h'⟩ | h) <;> linarith
  · obtain ⟨hα', eu, eu'⟩ := hu2 hb
    obtain ⟨hα2, hα3⟩ := abs_lt.1 hα'
    obtain ⟨ew, ew'⟩ := hw1 hb'
    rw [eu, ew, eu', ew', cross, mul_pos_iff_of_pos_left hrs]
    have h2 := (unitCross_pos_iff (α := -β) (β := -α) (by rwa [abs_neg]) (by rwa [abs_neg])).2
      (by rwa [abs_neg])
    rw [abs_neg, abs_neg] at h2
    rw [show α * (1 - |β|) - β * (|α| - 1) = -β * (|α| - 1) - -α * (1 - |β|) by ring, h2]
    constructor
    · exact fun h => .inr (by linarith)
    · rintro (⟨h, h'⟩ | h) <;> linarith
  · obtain ⟨hα', eu, eu'⟩ := hu2 hb
    obtain ⟨hα2, hα3⟩ := abs_lt.1 hα'
    obtain ⟨hβ', ew, ew'⟩ := hw2 hb'
    obtain ⟨hβ2, hβ3⟩ := abs_lt.1 hβ'
    rw [eu, ew, eu', ew', cross, mul_pos_iff_of_pos_left hrs,
      show α * (|β| - 1) - β * (|α| - 1) = β * (1 - |α|) - α * (1 - |β|) by ring,
      (unitCross_pos_iff hβ hα).1]
    constructor
    · exact fun h => .inl ⟨by linarith [h.1], by linarith [h.2]⟩
    · rintro (⟨h, h'⟩ | h) <;> constructor <;> linarith

/-- The cross product changes sign when the vectors are exchanged. -/
theorem planeCross_swap (u w : ℝ × ℝ) : planeCross w u = -planeCross u w := by
  simp only [planeCross]
  ring

/-- Three directions in this cyclic order. -/
def IsBetween (a z b : ℝ) : Prop :=
  (a < z ∧ z < b) ∨ (z < b ∧ b < a) ∨ (b < a ∧ a < z)

/-- Vectors with the same angle point the same way. -/
theorem exists_smul_of_squareAngle_eq {u w : ℝ × ℝ} (hu : u ≠ 0) (hw : w ≠ 0)
    (h : squareAngle u = squareAngle w) : ∃ r : ℝ, 0 < r ∧ u = r • w := by
  have hr := abs_add_abs_pos hu
  have hs := abs_add_abs_pos hw
  have h1 : ¬0 < planeCross u w := fun h' => by
    rcases (planeCross_pos_iff hu hw).1 h' with ⟨h2, -⟩ | h2 <;> linarith
  have h2 : ¬0 < planeCross w u := fun h' => by
    rcases (planeCross_pos_iff hw hu).1 h' with ⟨h2, -⟩ | h2 <;> linarith
  rw [planeCross_swap] at h2
  have h0 : u.1 * w.2 = u.2 * w.1 := by
    simp only [planeCross] at h1 h2
    linarith
  have hsame : 0 ≤ u.2 ↔ 0 ≤ w.2 := by
    unfold squareAngle at h
    have ha : |u.1 / (|u.1| + |u.2|)| ≤ 1 := by
      rw [abs_div, abs_of_pos hr, div_le_one hr]; linarith [abs_nonneg u.2]
    have hb : |w.1 / (|w.1| + |w.2|)| ≤ 1 := by
      rw [abs_div, abs_of_pos hs, div_le_one hs]; linarith [abs_nonneg w.2]
    have ha' : u.2 < 0 → -1 < u.1 / (|u.1| + |u.2|) := fun hn => by
      rw [lt_div_iff₀ hr]; linarith [neg_abs_le u.1, abs_pos.2 hn.ne]
    have hb' : w.2 < 0 → -1 < w.1 / (|w.1| + |w.2|) := fun hn => by
      rw [lt_div_iff₀ hs]; linarith [neg_abs_le w.1, abs_pos.2 hn.ne]
    rw [abs_le] at ha hb
    split_ifs at h with h3 h4 h4
    · exact iff_of_true h3 h4
    · linarith [hb' (not_le.1 h4)]
    · linarith [ha' (not_le.1 h3)]
    · exact iff_of_false h3 h4
  have hα : u.1 / (|u.1| + |u.2|) = w.1 / (|w.1| + |w.2|) := by
    unfold squareAngle at h
    by_cases h3 : 0 ≤ u.2
    · rw [if_pos h3, if_pos (hsame.1 h3)] at h; linarith
    · rw [if_neg h3, if_neg (mt hsame.2 h3)] at h; linarith
  refine ⟨(|u.1| + |u.2|) / (|w.1| + |w.2|), div_pos hr hs, ?_⟩
  rw [div_eq_div_iff hr.ne' hs.ne'] at hα
  refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · rw [div_mul_eq_mul_div, eq_div_iff hs.ne']
    linarith
  · rw [div_mul_eq_mul_div, eq_div_iff hs.ne']
    rcases eq_or_ne w.1 0 with h5 | h5
    · have hu1 : u.1 = 0 := by
        rw [h5] at hα
        simpa [h5] using (mul_eq_zero.1 (hα.trans (zero_mul _))).resolve_right (h5 ▸ hs.ne')
      rw [hu1, h5, abs_zero, zero_add, zero_add]
      by_cases h3 : 0 ≤ u.2
      · rw [abs_of_nonneg h3, abs_of_nonneg (hsame.1 h3)]
      · rw [abs_of_neg (not_le.1 h3), abs_of_neg (not_le.1 (mt hsame.2 h3))]
        ring
    · refine mul_left_cancel₀ h5 ?_
      linear_combination (-(|w.1| + |w.2|)) * h0 + w.2 * hα

/-- Inside an angle of less than a half turn means between the two sides. -/
theorem isBetween_iff {u z w : ℝ × ℝ} (hu : u ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0)
    (h : 0 < planeCross u w) : IsBetween (squareAngle u) (squareAngle z) (squareAngle w) ↔
      0 < planeCross u z ∧ 0 < planeCross z w := by
  obtain ⟨u0, u4⟩ := squareAngle_mem hu
  obtain ⟨z0, z4⟩ := squareAngle_mem hz
  obtain ⟨w0, w4⟩ := squareAngle_mem hw
  rw [planeCross_pos_iff hu hw] at h
  rw [planeCross_pos_iff hu hz, planeCross_pos_iff hz hw, IsBetween]
  constructor
  · intro hb
    rcases h with ⟨h, h'⟩ | h <;> rcases hb with ⟨b, b'⟩ | ⟨b, b'⟩ | ⟨b, b'⟩ <;>
      first
        | (exfalso; linarith)
        | exact ⟨.inl ⟨by linarith, by linarith⟩, .inl ⟨by linarith, by linarith⟩⟩
        | exact ⟨.inr (by linarith), .inl ⟨by linarith, by linarith⟩⟩
        | exact ⟨.inl ⟨by linarith, by linarith⟩, .inr (by linarith)⟩
  · rintro ⟨⟨a, a'⟩ | a, ⟨b, b'⟩ | b⟩ <;> rcases h with ⟨h, h'⟩ | h <;>
      first
        | (exfalso; linarith)
        | exact .inl ⟨by linarith, by linarith⟩
        | exact .inr (.inl ⟨by linarith, by linarith⟩)
        | exact .inr (.inr ⟨by linarith, by linarith⟩)

namespace StratifiedComplex

/-- The sign of moving one vertex behind two others. -/
theorem shuffleSign_pair_singleton {a b v : ℕ} (hab : a ≠ b) :
    shuffleSign {a, b} {v} = (if v < a then -1 else 1) * if v < b then -1 else 1 := by
  have hne : (a, v) ≠ (b, v) := fun h => hab (congrArg Prod.fst h)
  simp only [shuffleSign, Finset.product_singleton, Finset.map_insert, Finset.map_singleton]
  split_ifs with h₁ h₂ h₂ <;>
    simp [Finset.filter_insert, Finset.filter_singleton, h₁, h₂, hab]

variable {L : Fin 4 → Type u} {P : StratifiedComplex L 1} {v : ℕ} {e : ℕ → ℝ × ℝ}

/-- The open star of the vertex `v` is carried by `e`, linearly on each simplex, injectively onto
a neighbourhood of the origin, positive triangles to counterclockwise ones. -/
structure IsPlanarStar (P : StratifiedComplex L 1) (v : ℕ) (e : ℕ → ℝ × ℝ) : Prop where
  apex : e v = 0
  injOn : InjOn (evalAt P e) {x | 0 < x.1 v}
  eventually_mem : ∀ᶠ u in 𝓝 (0 : ℝ × ℝ), ∃ x : P.Space, 0 < x.1 v ∧ evalAt P e x = u
  orient_pos : ∀ a b c, a < b → b < c → ({a, b, c} : Finset ℕ) ∈ P.faces →
    v ∈ ({a, b, c} : Finset ℕ) →
    0 < ((P.orient {a, b, c} : ℤ) : ℝ) * planeCross (e b - e a) (e c - e a)

namespace IsPlanarStar

variable (h : IsPlanarStar P v e)
include h

/-- A combination of the directions of a simplex at the vertex, scaled down, is a point of its
open star. -/
theorem exists_point {s : Finset ℕ} (hs : insert v s ∈ P.faces) (hv : v ∉ s) {w : ℕ → ℝ}
    (hw : ∀ a ∈ s, 0 ≤ w a) {r : ℝ} (hr : 0 ≤ r) (hr1 : r * ∑ a ∈ s, w a < 1) :
    ∃ x : P.Space, 0 < x.1 v ∧ (∀ a ∈ s, x.1 a = r * w a) ∧
      (∀ a, a ≠ v → a ∉ s → x.1 a = 0) ∧ evalAt P e x = r • ∑ a ∈ s, w a • e a := by
  classical
  let x : ℕ → ℝ := fun a =>
    if a = v then 1 - r * ∑ b ∈ s, w b else if a ∈ s then r * w a else 0
  have hxv : x v = 1 - r * ∑ b ∈ s, w b := if_pos rfl
  have hxs : ∀ a ∈ s, x a = r * w a := fun a ha => by
    simp only [x]
    rw [if_neg fun h' : a = v => hv (h' ▸ ha), if_pos ha]
  have hx0 : ∀ a, a ≠ v → a ∉ s → x a = 0 := fun a h1 h2 => by simp [x, h1, h2]
  have hx : x ∈ P.points := mem_points_of_mem_faces hs
    (fun a => by
      simp only [x]
      split_ifs with h1 h2
      exacts [by linarith, mul_nonneg hr (hw a h2), le_rfl])
    (fun a ha => by
      obtain ⟨h1, h2⟩ := not_or.1 (mt Finset.mem_insert.2 ha)
      exact hx0 a h1 h2)
    (by rw [Finset.sum_insert hv, hxv, Finset.sum_congr rfl hxs, ← Finset.mul_sum]; ring)
  refine ⟨⟨x, hx⟩, by simp only [hxv]; linarith, hxs, hx0, ?_⟩
  rw [evalAt_eq_sum P e ⟨x, hx⟩ (subset_vertexFinset hs) fun a ha => by
    by_contra h'
    obtain ⟨h1, h2⟩ := not_or.1 (mt Finset.mem_insert.2 h')
    exact (Finset.mem_filter.1 ha).2 (hx0 a h1 h2),
    Finset.sum_insert hv, h.apex, smul_zero, zero_add, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  show x a • e a = _
  rw [hxs a ha, mul_smul]

/-- Two cones at the vertex share only what their common edge carries. -/
theorem weights_eq {s t : Finset ℕ} (hs : insert v s ∈ P.faces) (ht : insert v t ∈ P.faces)
    (hvs : v ∉ s) (hvt : v ∉ t) {α β : ℕ → ℝ} (hα : ∀ a ∈ s, 0 ≤ α a) (hβ : ∀ a ∈ t, 0 ≤ β a)
    (he : ∑ a ∈ s, α a • e a = ∑ a ∈ t, β a • e a) (a : ℕ) :
    (if a ∈ s then α a else 0) = if a ∈ t then β a else 0 := by
  have hS := Finset.sum_nonneg hα
  have hT := Finset.sum_nonneg hβ
  set r := (∑ b ∈ s, α b + ∑ b ∈ t, β b + 1)⁻¹
  have hr : 0 < r := inv_pos.2 (by linarith)
  have hlt : ∀ S : ℝ, 0 ≤ S → S < ∑ b ∈ s, α b + ∑ b ∈ t, β b + 1 → r * S < 1 := fun S h0 h1 =>
    lt_of_lt_of_eq (mul_lt_mul_of_pos_left h1 hr) (inv_mul_cancel₀ (by linarith))
  obtain ⟨x, hxv, hxs, hx0, hxe⟩ := h.exists_point hs hvs hα hr.le (hlt _ hS (by linarith))
  obtain ⟨y, hyv, hyt, hy0, hye⟩ := h.exists_point ht hvt hβ hr.le (hlt _ hT (by linarith))
  have hxy : x = y := h.injOn hxv hyv (by rw [hxe, hye, he])
  rcases eq_or_ne a v with rfl | hav
  · rw [if_neg hvs, if_neg hvt]
  have key : x.1 a = y.1 a := by rw [hxy]
  refine mul_left_cancel₀ hr.ne' ?_
  by_cases h1 : a ∈ s <;> by_cases h2 : a ∈ t <;> simp only [h1, h2, if_true, if_false, mul_zero]
  · rw [← hxs a h1, ← hyt a h2, key]
  · rw [← hxs a h1, key, hy0 a hav h2]
  · rw [← hyt a h2, ← key, hx0 a hav h1]

/-- The edges at the vertex point somewhere. -/
theorem ne_zero {w : ℕ} (hw : w ∈ (P.link v).vertices) : e w ≠ 0 := fun h0 => by
  obtain ⟨hne, hf⟩ := mem_vertices_link.1 hw
  have := h.weights_eq (s := {w}) (t := ∅) (α := fun _ => 1) (β := fun _ => 0) hf
    (show ({v} : Finset ℕ) ∈ P.faces from mem_vertices_of_mem hf (Finset.mem_insert_self v {w}))
    (by simpa using hne)
    (by simp) (by simp) (by simp) (by simp [h0]) w
  simp at this

/-- The edges at the vertex of a triangle at it point in independent directions. -/
theorem cross_ne_zero {a b : ℕ} (hab : a ≠ b) (hva : v ≠ a) (hvb : v ≠ b)
    (hf : ({v, a, b} : Finset ℕ) ∈ P.faces) : planeCross (e a) (e b) ≠ 0 := by
  intro h0
  have ha : a ∈ (P.link v).vertices :=
    mem_vertices_link.2 ⟨hva, mem_faces.2 (P.isSome_of_subset hf
    (by simp [Finset.insert_subset_iff]) (by simp))⟩
  have hb : b ∈ (P.link v).vertices :=
    mem_vertices_link.2 ⟨hvb, mem_faces.2 (P.isSome_of_subset hf
    (by simp [Finset.insert_subset_iff]) (by simp))⟩
  set A := e a
  set B := e b
  have hA : A ≠ 0 := h.ne_zero ha
  have hB : B ≠ 0 := h.ne_zero hb
  simp only [planeCross] at h0
  obtain ⟨r, hr⟩ : ∃ r : ℝ, B = r • A := by
    by_cases h1 : A.1 = 0
    · have h2 : A.2 ≠ 0 := fun h2 => hA (Prod.ext h1 h2)
      refine ⟨B.2 / A.2, Prod.ext ?_ ?_⟩ <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      · rw [h1, mul_zero]
        rw [h1, zero_mul, zero_sub, neg_eq_zero] at h0
        exact (mul_eq_zero.1 h0).resolve_left h2
      · field_simp
    · refine ⟨B.1 / A.1, Prod.ext ?_ ?_⟩ <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      · field_simp
      · field_simp
        linarith
  have hr0 : r ≠ 0 := fun h' => hB (by rw [hr, h', zero_smul])
  have hfa : insert v ({a} : Finset ℕ) ∈ P.faces := (mem_vertices_link.1 ha).2
  have hfb : insert v ({b} : Finset ℕ) ∈ P.faces := (mem_vertices_link.1 hb).2
  rcases hr0.lt_or_gt with hneg | hpos
  · have := h.weights_eq (s := {a, b}) (t := ∅) (α := fun n => if n = a then -r else 1)
      (β := fun _ => 0) hf (P.isSome_of_subset hf (by simp) (by simp))
      (by simp [hva, hvb]) (by simp)
      (fun n hn => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hn
        rcases hn with rfl | rfl <;> simp [hab.symm, hneg.le])
      (by simp) (by
        rw [Finset.sum_pair hab, Finset.sum_empty, if_pos rfl, if_neg hab.symm, one_smul,
          show e b = r • A from hr, neg_smul, neg_add_cancel]) a
    simp [hr0] at this
  · have := h.weights_eq (s := {b}) (t := {a}) (α := fun _ => 1) (β := fun _ => r) hfb hfa
      (by simp [hvb]) (by simp [hva]) (by simp) (fun _ _ => hpos.le)
      (by simpa using hr) b
    simp [hab.symm] at this

/-- No edge at the vertex points strictly inside a triangle at it. -/
theorem not_mem_angle {a b c : ℕ} (hab : a ≠ b) (hva : v ≠ a) (hvb : v ≠ b)
    (hf : ({v, a, b} : Finset ℕ) ∈ P.faces) (hc : c ∈ (P.link v).vertices)
    (hpos : 0 < planeCross (e a) (e b)) :
    ¬(0 < planeCross (e a) (e c) ∧ 0 < planeCross (e c) (e b)) := by
  rintro ⟨h1, h2⟩
  obtain ⟨hne, hfc⟩ := mem_vertices_link.1 hc
  have hca : c ≠ a := fun h' => by simp [h', planeCross, mul_comm] at h1
  have hcb : c ≠ b := fun h' => by simp [h', planeCross, mul_comm] at h2
  set α := planeCross (e c) (e b) / planeCross (e a) (e b)
  set β := planeCross (e a) (e c) / planeCross (e a) (e b)
  have he : α • e a + β • e b = e c := by
    have := hpos.ne'
    refine Prod.ext ?_ ?_ <;>
      simp only [α, β, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff this] <;>
      simp only [planeCross] <;> ring
  have := h.weights_eq (s := {c}) (t := {a, b}) (α := fun _ => 1)
    (β := fun n => if n = a then α else β) hfc hf (by simp [hne]) (by simp [hva, hvb])
    (by simp) (fun n _ => by
      show 0 ≤ if n = a then α else β
      split_ifs
      exacts [(div_pos h2 hpos).le, (div_pos h1 hpos).le])
    (by rw [Finset.sum_singleton, one_smul, Finset.sum_pair hab, if_pos rfl, if_neg hab.symm, he]) c
  simp [hca, hcb] at this

/-- Every direction lies on an edge at the vertex or strictly inside a triangle at it. -/
theorem exists_angle {u : ℝ × ℝ} (hu : u ≠ 0)
    (huv : ∀ a ∈ (P.link v).vertices, squareAngle (e a) ≠ squareAngle u) :
    ∃ a b, a ∈ (P.link v).vertices ∧ b ∈ (P.link v).vertices ∧ ({v, a, b} : Finset ℕ) ∈ P.faces ∧
      a ≠ b ∧ 0 < planeCross (e a) (e b) ∧ 0 < planeCross (e a) u ∧ 0 < planeCross u (e b) := by
  obtain ⟨r, hr, hmem⟩ : ∃ r : ℝ, 0 < r ∧ ∃ x : P.Space, 0 < x.1 v ∧ evalAt P e x = r • u := by
    have hlim : Tendsto (fun r : ℝ => r • u) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℝ u)).mono_left
        nhdsWithin_le_nhds
    obtain ⟨r, hr, hr'⟩ := ((hlim.eventually h.eventually_mem).and self_mem_nhdsWithin).exists
    exact ⟨r, hr', hr⟩
  obtain ⟨x, hxv, hxe⟩ := hmem
  set s := (P.support x.1).erase v
  have hvs : v ∈ P.support x.1 := (ne_zero_iff_mem_support x v).1 hxv.ne'
  have hins : insert v s = P.support x.1 := Finset.insert_erase hvs
  have hvns : v ∉ s := Finset.notMem_erase _ _
  have hcard : s.card ≤ 2 := by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 x.2.2.2.1
    have h1 := P.card_le hy
    have h2 := y.1.is_le
    rw [← hins, Finset.card_insert_of_notMem hvns] at h1
    change (y.1 : ℕ) ≤ 3 at h2
    omega
  have hsum : ∑ a ∈ s, x.1 a • e a = r • u := by
    rw [← hxe, evalAt_eq_sum P e x (s := P.support x.1) (Finset.filter_subset _ _) subset_rfl,
      ← hins, Finset.sum_insert hvns, h.apex, smul_zero, zero_add]
  have hpos : ∀ a ∈ s, 0 < x.1 a := fun a ha =>
    (x.2.1 a).lt_of_ne' ((ne_zero_iff_mem_support x a).2 (Finset.mem_of_mem_erase ha))
  have hlink : ∀ a ∈ s, a ∈ (P.link v).vertices := fun a ha =>
    mem_vertices_link.2
      ⟨(Finset.ne_of_mem_erase ha).symm, mem_faces.2 (P.isSome_of_subset x.2.2.2.1
      (Finset.insert_subset hvs (Finset.singleton_subset_iff.2 (Finset.mem_of_mem_erase ha)))
      (by simp))⟩
  rcases (by omega : s.card = 0 ∨ s.card = 1 ∨ s.card = 2) with hc | hc | hc
  · rw [Finset.card_eq_zero.1 hc, Finset.sum_empty] at hsum
    exact absurd ((smul_eq_zero.1 hsum.symm).resolve_left hr.ne') hu
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hc
    rw [ha, Finset.sum_singleton] at hsum
    have ha' : a ∈ s := by simp [ha]
    refine absurd ?_ (huv a (hlink a ha'))
    have hxa := hpos a ha'
    have key : ∀ {q : ℝ} {w : ℝ × ℝ}, 0 < q → squareAngle (q • w) = squareAngle w :=
      fun {q w} hq => by
        simp only [squareAngle, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul,
          abs_of_pos hq, ← mul_add, mul_div_mul_left _ _ hq.ne', mul_nonneg_iff_of_pos_left hq]
    rw [← key (w := e a) hxa, hsum, key hr]
  · obtain ⟨a, b, hab, hs2⟩ := Finset.card_eq_two.1 hc
    wlog hgen : 0 < planeCross (e a) (e b) generalizing a b
    · refine this b a hab.symm (hs2.trans (Finset.pair_comm a b)) ?_
      have hne := h.cross_ne_zero hab ((Finset.ne_of_mem_erase (by simp [hs2] : a ∈ s)).symm)
        ((Finset.ne_of_mem_erase (by simp [hs2] : b ∈ s)).symm)
        (by rw [← hs2, hins]; exact x.2.2.2.1)
      rw [planeCross_swap]
      exact neg_pos.2 ((not_lt.1 hgen).lt_of_ne hne)
    have ha' : a ∈ s := by simp [hs2]
    have hb' : b ∈ s := by simp [hs2]
    rw [hs2, Finset.sum_pair hab] at hsum
    refine ⟨a, b, hlink a ha', hlink b hb', by rw [← hs2, hins]; exact x.2.2.2.1, hab, hgen, ?_, ?_⟩
    · refine pos_of_mul_pos_right (a := r) ?_ hr.le
      calc (0 : ℝ) < x.1 b * planeCross (e a) (e b) := mul_pos (hpos b hb') hgen
        _ = planeCross (e a) (r • u) := by rw [← hsum]; simp [planeCross]; ring
        _ = r * planeCross (e a) u := by simp [planeCross]; ring
    · refine pos_of_mul_pos_right (a := r) ?_ hr.le
      calc (0 : ℝ) < x.1 a * planeCross (e a) (e b) := mul_pos (hpos a ha') hgen
        _ = planeCross (r • u) (e b) := by rw [← hsum]; simp [planeCross]; ring
        _ = r * planeCross u (e b) := by simp [planeCross]; ring

/-- The sign of a triangle at the vertex in the link. -/
theorem orient_link {a b : ℕ} (hva : v ≠ a) (hvb : v ≠ b) (hab : a < b)
    (hf : ({v, a, b} : Finset ℕ) ∈ P.faces) :
    0 < (((P.link v).orient {a, b} : ℤ) : ℝ) * planeCross (e a) (e b) := by
  have hv : v ∉ ({a, b} : Finset ℕ) := by simp [hva, hvb]
  have htop : ∃ x, (P.link v).label {a, b} = some x ∧ ({a, b} : Finset ℕ).card + 2 = x.1 + 1 := by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hf
    refine ⟨x, ?_, ?_⟩
    · simpa [link, hva, hvb, ← Finset.nonempty_iff_ne_empty] using hx
    · have h1 := P.card_le hx
      have h2 := x.1.is_le
      rw [Finset.card_insert_of_notMem hv, Finset.card_pair hab.ne] at h1
      rw [Finset.card_pair hab.ne]
      omega
  have hor : (P.link v).orient {a, b} = P.orient {v, a, b} * shuffleSign {a, b} {v} := by
    simp only [link] at htop ⊢
    rw [topOrient, if_pos htop]
  rw [hor, shuffleSign_pair_singleton hab.ne]
  rcases hva.lt_or_gt with h1 | h1
  · have := h.orient_pos v a b h1 hab hf (by simp)
    simp only [h.apex, sub_zero] at this
    rw [if_pos h1, if_pos (h1.trans hab)]
    simpa using this
  · rcases hvb.lt_or_gt with h2 | h2
    · have hset : ({v, a, b} : Finset ℕ) = {a, v, b} := Finset.insert_comm v a {b}
      have := h.orient_pos a v b h1 h2 (hset ▸ hf) (by simp)
      rw [h.apex, zero_sub] at this
      rw [if_neg h1.not_gt, if_pos h2, hset]
      calc (0 : ℝ) < _ := this
        _ = _ := by simp [planeCross]; ring
    · have hset : ({v, a, b} : Finset ℕ) = {a, b, v} := by
        ext; simp; tauto
      have := h.orient_pos a b v hab h2 (hset ▸ hf) (by simp)
      rw [h.apex, zero_sub] at this
      rw [if_neg h1.not_gt, if_neg h2.not_gt, hset]
      calc (0 : ℝ) < _ := this
        _ = _ := by simp [planeCross]; ring

/-- The link of a vertex with a planar star is a circle whose vertices follow each other
counterclockwise. -/
theorem exists_cyclicOrder : ∃ C : CyclicOrder (P.link v),
    StrictMonoOn (fun i => squareAngle (e (C.vertex i))) (Iio C.size) := by
  classical
  set W := (P.link v).vertexFinset
  have hW : ∀ {a}, a ∈ W ↔ a ∈ (P.link v).vertices := fun {a} =>
    Set.Finite.mem_toFinset _
  have hinj : ∀ a ∈ W, ∀ b ∈ W, squareAngle (e a) = squareAngle (e b) → a = b := by
    intro a ha b hb hab
    by_contra hne
    obtain ⟨hva, hfa⟩ := mem_vertices_link.1 (hW.1 ha)
    obtain ⟨hvb, hfb⟩ := mem_vertices_link.1 (hW.1 hb)
    obtain ⟨r, hr, he⟩ :=
      exists_smul_of_squareAngle_eq (h.ne_zero (hW.1 ha)) (h.ne_zero (hW.1 hb)) hab
    have := h.weights_eq (s := {a}) (t := {b}) (α := fun _ => 1) (β := fun _ => r) hfa hfb
      (by simp [hva]) (by simp [hvb]) (by simp) (fun _ _ => hr.le) (by simpa using he) a
    simp [hne] at this
  -- some direction avoids all edges
  obtain ⟨t₀, ht₀, ht₀'⟩ := (Ico_infinite (show (0 : ℝ) < 4 by norm_num)).exists_notMem_finset
    (W.image fun a => squareAngle (e a))
  obtain ⟨a₀, b₀, ha₀, hb₀, -, hab₀, -⟩ := h.exists_angle (squareAngle_squareDir ht₀).1
    fun a ha e' => ht₀' (Finset.mem_image.2 ⟨a, hW.2 ha, by rw [e', (squareAngle_squareDir ht₀).2]⟩)
  set Θ := W.image fun a => squareAngle (e a)
  set N := Θ.card
  have hNW : N = W.card := Finset.card_image_of_injOn fun a ha b hb => hinj a ha b hb
  have hN2 : 2 ≤ N := by
    rw [hNW]
    exact Finset.one_lt_card.2 ⟨a₀, hW.2 ha₀, b₀, hW.2 hb₀, hab₀⟩
  set θ := Θ.orderEmbOfFin (k := N) rfl
  have hpre : ∀ i : Fin N, ∃ a ∈ W, squareAngle (e a) = θ i := fun i =>
    Finset.mem_image.1 (Finset.orderEmbOfFin_mem Θ rfl i)
  choose f hfW hfθ using hpre
  let vtx : ℕ → ℕ := fun i => f ⟨i % N, Nat.mod_lt _ (by omega)⟩
  have hvtx : ∀ i, vtx i ∈ (P.link v).vertices := fun i => hW.1 (hfW _)
  have hper : Function.Periodic vtx N := fun i => by simp [vtx]
  have hmono : StrictMonoOn (fun i => squareAngle (e (vtx i))) (Iio N) := fun i hi j hj hij => by
    simp only [vtx, hfθ]
    refine θ.strictMono ?_
    simpa only [Fin.mk_lt_mk, Nat.mod_eq_of_lt (show i < N from hi),
      Nat.mod_eq_of_lt (show j < N from hj)] using hij
  have hsurj : ∀ a ∈ (P.link v).vertices, ∃ i < N, vtx i = a := fun a ha => by
    obtain ⟨i, hi⟩ : squareAngle (e a) ∈ Set.range θ := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_image_of_mem _ (hW.2 ha)
    exact ⟨i, i.2, hinj _ (hW.2 (hvtx _)) _ (hW.2 ha) (by
      simp only [vtx, hfθ, ← hi, Nat.mod_eq_of_lt i.2])⟩
  set φ : ℕ → ℝ := fun i => squareAngle (e (vtx i)) with hφ
  have hφ4 : ∀ i, φ i ∈ Ico (0 : ℝ) 4 := fun i => squareAngle_mem (h.ne_zero (hvtx i))
  -- edges join consecutive vertices
  have hedge : ∀ i < N, ∀ j < N, ({v, vtx i, vtx j} : Finset ℕ) ∈ P.faces → vtx i ≠ vtx j →
      0 < planeCross (e (vtx i)) (e (vtx j)) → j = (i + 1) % N := by
    intro i hi j hj hf hne hpos
    by_contra hcon
    obtain ⟨hvi, -⟩ := mem_vertices_link.1 (hvtx i)
    obtain ⟨hvj, -⟩ := mem_vertices_link.1 (hvtx j)
    refine h.not_mem_angle hne hvi hvj hf (hvtx ((i + 1) % N)) hpos
      ((isBetween_iff (h.ne_zero (hvtx _)) (h.ne_zero (hvtx _)) (h.ne_zero (hvtx _)) hpos).1 ?_)
    have hij : i ≠ j := fun h' => hne (by rw [h'])
    have hk : (i + 1) % N < N := Nat.mod_lt _ (by omega)
    rcases lt_or_ge (i + 1) N with h1 | h1
    · rw [Nat.mod_eq_of_lt h1] at hcon hk ⊢
      rcases lt_or_gt_of_ne hij with h2 | h2
      · exact .inl ⟨hmono hi hk (Nat.lt_succ_self i), hmono hk hj (by omega)⟩
      · exact .inr (.inr ⟨hmono hj hi h2, hmono hi hk (Nat.lt_succ_self i)⟩)
    · rw [show i + 1 = N by omega, Nat.mod_self] at hcon hk ⊢
      exact .inr (.inl ⟨hmono hk hj (by omega), hmono hj hi (by omega)⟩)
  -- consecutive vertices span triangles
  have hgap : ∀ i < N, ({v, vtx i, vtx (i + 1)} : Finset ℕ) ∈ P.faces ∧
      vtx i ≠ vtx (i + 1) ∧ 0 < planeCross (e (vtx i)) (e (vtx (i + 1))) := by
    intro i hi
    set k := (i + 1) % N with hk'
    have hk : k < N := Nat.mod_lt _ (by omega)
    have hik : i ≠ k := by
      rw [hk']
      rcases lt_or_ge (i + 1) N with h1 | h1
      · rw [Nat.mod_eq_of_lt h1]; omega
      · rw [show i + 1 = N by omega, Nat.mod_self]; omega
    rw [show vtx (i + 1) = vtx k by simp [vtx, hk']]
    -- a direction between the two
    obtain ⟨t, ht, hbet, hav⟩ : ∃ t ∈ Ico (0 : ℝ) 4, IsBetween (φ i) t (φ k) ∧
        ∀ j < N, φ j ≠ t ∧ ¬IsBetween (φ i) (φ j) (φ k) := by
      rcases lt_or_ge (i + 1) N with h1 | h1
      · have hk1 : k = i + 1 := by rw [hk', Nat.mod_eq_of_lt h1]
        have hlt : φ i < φ k := hmono hi hk (by omega)
        have key : ∀ j < N, φ j ≤ φ i ∨ φ k ≤ φ j := fun j hj => by
          rcases Nat.lt_or_ge i j with h2 | h2
          · exact .inr (hmono.monotoneOn hk hj (by omega))
          · exact .inl (hmono.monotoneOn hj hi h2)
        refine ⟨(φ i + φ k) / 2, ⟨by linarith [(hφ4 i).1, (hφ4 k).1],
          by linarith [(hφ4 i).2, (hφ4 k).2]⟩, .inl ⟨by linarith, by linarith⟩,
          fun j hj => ⟨fun e' => ?_, ?_⟩⟩
        · rcases key j hj with h2 | h2 <;> linarith
        · rintro (⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩) <;> rcases key j hj with h2 | h2 <;> linarith
      · have hk1 : k = 0 := by rw [hk', show i + 1 = N by omega, Nat.mod_self]
        have hlt : φ k < φ i := hmono hk hi (by omega)
        have key : ∀ j < N, φ k ≤ φ j ∧ φ j ≤ φ i := fun j hj =>
          ⟨hmono.monotoneOn hk hj (by omega), hmono.monotoneOn hj hi (by omega)⟩
        refine ⟨(φ i + 4) / 2, ⟨by linarith [(hφ4 i).1], by linarith [(hφ4 i).2]⟩,
          .inr (.inr ⟨hlt, by linarith [(hφ4 i).2]⟩), fun j hj => ⟨fun e' => ?_, ?_⟩⟩
        · linarith [(key j hj).2, (hφ4 i).2]
        · rintro (⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩) <;> linarith [(key j hj).1, (key j hj).2]
    obtain ⟨hu, hut⟩ := squareAngle_squareDir ht
    obtain ⟨a, b, ha, hb, hf, hab, hpos, hau, hub⟩ := h.exists_angle hu fun a ha e' => by
      obtain ⟨j, hj, rfl⟩ := hsurj a ha
      exact (hav j hj).1 (e'.trans hut)
    obtain ⟨p, hp, rfl⟩ := hsurj a ha
    obtain ⟨q, hq, rfl⟩ := hsurj b hb
    have hqp := hedge p hp q hq hf hab hpos
    have hbt := (isBetween_iff (h.ne_zero ha) hu (h.ne_zero hb) hpos).2 ⟨hau, hub⟩
    rw [hut] at hbt
    suffices hpi : p = i by
      rw [hqp, hpi] at hf hab hpos
      exact ⟨hf, hab, hpos⟩
    -- only one pair of consecutive vertices has `t` between
    by_contra hpi
    subst hqp
    change IsBetween (φ p) t (φ ((p + 1) % N)) at hbt
    rcases lt_or_ge (i + 1) N with h1 | h1 <;> rcases lt_or_ge (p + 1) N with h2 | h2
    · rw [hk', Nat.mod_eq_of_lt h1] at hbet
      rw [Nat.mod_eq_of_lt h2] at hbt
      rcases lt_or_gt_of_ne hpi with h3 | h3
      · have := hmono.monotoneOn h2 hi (by omega)
        have := hmono hi h1 (Nat.lt_succ_self i)
        have := hmono hp h2 (Nat.lt_succ_self p)
        rcases hbet with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
          rcases hbt with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> linarith
      · have := hmono.monotoneOn h1 hp (by omega)
        have := hmono hi h1 (Nat.lt_succ_self i)
        have := hmono hp h2 (Nat.lt_succ_self p)
        rcases hbet with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
          rcases hbt with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> linarith
    · rw [hk', Nat.mod_eq_of_lt h1] at hbet
      rw [show p + 1 = N by omega, Nat.mod_self] at hbt
      have := hmono.monotoneOn h1 hp (by omega)
      have := hmono.monotoneOn (show 0 ∈ Iio N from Set.mem_Iio.2 (by omega)) hi (by omega)
      have := hmono hi h1 (Nat.lt_succ_self i)
      rcases hbet with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
        rcases hbt with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> linarith
    · rw [hk', show i + 1 = N by omega, Nat.mod_self] at hbet
      rw [Nat.mod_eq_of_lt h2] at hbt
      have := hmono.monotoneOn h2 hi (by omega)
      have := hmono.monotoneOn (show 0 ∈ Iio N from Set.mem_Iio.2 (by omega)) hp (by omega)
      have := hmono hp h2 (Nat.lt_succ_self p)
      rcases hbet with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
        rcases hbt with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> linarith
    · omega
  have hN3 : 3 ≤ N := by
    by_contra h3
    have h2 : N = 2 := by omega
    have h0 := (hgap 0 (by omega)).2.2
    have h1 := (hgap 1 (by omega)).2.2
    rw [show vtx 2 = vtx 0 by simpa [h2] using hper 0, planeCross_swap] at h1
    rw [zero_add] at h0
    linarith
  refine ⟨⟨N, vtx, hN3, hper, fun i hi j hj he => hmono.injOn hi hj (congrArg (squareAngle ∘ e) he),
    fun s => ⟨fun hs => ?_, ?_⟩, fun i => ?_⟩, hmono⟩
  · obtain ⟨hvs, hne, hf⟩ := mem_faces_link.1 hs
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hf
    have hcx := P.card_le hx
    have hxl := x.1.is_le
    rw [Finset.card_insert_of_notMem hvs] at hcx
    have hmem : ∀ a ∈ s, a ∈ (P.link v).vertices := fun a ha =>
      mem_vertices_of_mem (mem_faces.2 hs) ha
    rcases (by have := Finset.card_pos.2 hne; omega : s.card = 1 ∨ s.card = 2) with hc | hc
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hc
      obtain ⟨i, hi, rfl⟩ := hsurj a (hmem a (Finset.mem_singleton_self a))
      exact ⟨i, hi, .inl rfl⟩
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hc
      obtain ⟨i, hi, rfl⟩ := hsurj a (hmem a (by simp))
      obtain ⟨j, hj, rfl⟩ := hsurj b (hmem b (by simp))
      obtain ⟨hvi, -⟩ := mem_vertices_link.1 (hvtx i)
      obtain ⟨hvj, -⟩ := mem_vertices_link.1 (hvtx j)
      rcases (h.cross_ne_zero hab hvi hvj hf).lt_or_gt with hneg | hpos
      · refine ⟨j, hj, .inr ?_⟩
        have := hedge j hj i hi (Finset.pair_comm (vtx i) (vtx j) ▸ hf) hab.symm
          (by rw [planeCross_swap]; linarith)
        rw [Finset.pair_comm, this]
        simp [vtx]
      · refine ⟨i, hi, .inr ?_⟩
        rw [hedge i hi j hj hf hab hpos]
        simp [vtx]
  · rintro ⟨i, hi, rfl | rfl⟩
    · exact hvtx i
    · obtain ⟨hvi, -⟩ := mem_vertices_link.1 (hvtx i)
      obtain ⟨hvj, -⟩ := mem_vertices_link.1 (hvtx (i + 1))
      exact mem_faces.1 (mem_faces_link.2 ⟨by simp [hvi, hvj], by simp, (hgap i hi).1⟩)
  · have hi : i % N < N := Nat.mod_lt _ (by omega)
    obtain ⟨hf, hne, hpos⟩ := hgap (i % N) hi
    obtain ⟨hvi, -⟩ := mem_vertices_link.1 (hvtx (i % N))
    obtain ⟨hvj, -⟩ := mem_vertices_link.1 (hvtx (i % N + 1))
    rw [show vtx i = vtx (i % N) by simp [vtx],
      show vtx (i + 1) = vtx (i % N + 1) by simp [vtx, Nat.mod_add_mod]]
    rcases hne.lt_or_gt with hlt | hlt
    · rw [if_pos hlt]
      have := h.orient_link hvi hvj hlt hf
      rcases Int.units_eq_one_or ((P.link v).orient {vtx (i % N), vtx (i % N + 1)}) with ho | ho
      · exact ho
      · rw [ho] at this; push_cast at this; linarith
    · rw [if_neg hlt.not_gt]
      have hset : ({vtx (i % N), vtx (i % N + 1)} : Finset ℕ) = {vtx (i % N + 1), vtx (i % N)} :=
        Finset.pair_comm _ _
      have := h.orient_link hvj hvi hlt (hset ▸ hf)
      rw [← hset, planeCross_swap] at this
      rcases Int.units_eq_one_or ((P.link v).orient {vtx (i % N), vtx (i % N + 1)}) with ho | ho
      · rw [ho] at this; push_cast at this; linarith
      · exact ho

end IsPlanarStar

end StratifiedComplex

end DefectTQFT

end
