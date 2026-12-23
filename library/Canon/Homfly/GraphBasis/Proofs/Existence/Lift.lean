/-
The planar core lifted to the spine in space.
-/
import Canon.Homfly.GraphBasis.Proofs.Existence.PlaneCore
import Mathlib.Topology.UrysohnsLemma

/-!
# The lift of the planar core

Over the vertices of the marks the arches leave the middle plane upwards, over the holes they and
the domes lie on one plane through the line of the vertices, of slope `tilt`.  A map of space
that moves every point along its vertical line, and fixes the surface of the handlebody, carries
the planar core to this lift.

## Main definitions

* `SkeinStructure.GraphBasis.height`: the height of the lift over a point of the plane.
* `SkeinStructure.GraphBasis.lift`: the vertical map.
* `SkeinStructure.GraphBasis.railPoint`, `vaultPoint`: the points of the lifted arches and domes.
* `SkeinStructure.GraphBasis.feet`: the points of the plane below the marks.
* `SkeinStructure.GraphBasis.liftedCore`: the lifted core with the segments up to the marks.

## Main results

* `SkeinStructure.GraphBasis.lift_mem_liftedCore_iff`.
-/

open Set
open scoped ContDiff

noncomputable section

namespace SkeinStructure.GraphBasis

variable (G n : ℕ)

/-- The slope in space of the plane of the arches and domes over the holes. -/
def tilt : ℝ := sheetHeight G / 20

/-- The plane over the holes rises. -/
theorem tilt_pos : 0 < tilt G := div_pos (sheetHeight_pos G) (by norm_num)

/-- The height of the lifted core over a point of the plane, before cutting off. -/
def height (q : ℝ × ℝ) : ℝ :=
  slope G * rise G n q.1 * (1 - blend q.1) + tilt G * (q.2 + 3 / 2) * blend q.1

/-- The height is continuous. -/
theorem continuous_height : Continuous (height G n) := by
  have h1 : Continuous fun q : ℝ × ℝ => rise G n q.1 := (continuous_rise G n).comp continuous_fst
  have h2 : Continuous fun q : ℝ × ℝ => blend q.1 :=
    contDiff_blend.continuous.comp continuous_fst
  exact ((continuous_const.mul h1).mul (continuous_const.sub h2)).add
    ((continuous_const.mul (continuous_snd.add continuous_const)).mul h2)

/-- The point of space of an arch with the height `r` over the abscissa `a`. -/
def railPoint (a r : ℝ) : ℝ × ℝ × ℝ :=
  (a, -(3 / 2) + slope G * r * blend a,
    slope G * r * (1 - blend a) + tilt G * (slope G * r * blend a) * blend a)

/-- The point of space of the dome over the hole `j` over the abscissa `a`. -/
def vaultPoint (j : ℕ) (a : ℝ) : ℝ × ℝ × ℝ := (a, vault j a, tilt G * dome j a)

/-- The point of an arch lies over the rail at the height of the lifted core. -/
theorem railPoint_rise (a : ℝ) :
    railPoint G a (rise G n a) = (a, rail G n a, height G n (a, rail G n a)) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only [railPoint, height, rail]
  ring

/-- The point of a dome lies over its shadow at the height of the lifted core. -/
theorem vaultPoint_eq {j : ℕ} {a : ℝ} (ha : |a - centre j| ≤ 7 / 5) :
    vaultPoint G j a = (a, vault j a, height G n (a, vault j a)) := by
  rw [abs_le] at ha
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only [vaultPoint, height, vault]
  rw [blend_of_ge (by linarith [three_le_centre j])]
  ring

/-- On the core the height is at most a third of the half height of the handlebody. -/
theorem abs_height_le {q : ℝ × ℝ} (hq : q ∈ core G n) :
    |height G n q| ≤ sheetHeight G / 3 := by
  have hH := sheetHeight_pos G
  have ht := tilt_pos G
  rcases hq with ⟨-, hy⟩ | ⟨j, -, hj, hy⟩
  · obtain ⟨hr0, hr⟩ := rise_mem G n q.1
    obtain ⟨hb0, hb⟩ := blend_mem q.1
    have hs := slope_pos G
    have hs' : slope G ≤ sheetHeight G / 4 := min_le_right _ _
    have hs'' := slope_le G
    have e : height G n q = slope G * rise G n q.1 *
        ((1 - blend q.1) + tilt G * blend q.1 * blend q.1) := by
      simp only [height, hy, rail]; ring
    have hb2 : blend q.1 * blend q.1 ≤ 1 := mul_le_one₀ hb hb0 hb
    have h0 : 0 ≤ (1 - blend q.1) + tilt G * blend q.1 * blend q.1 := by
      have : 0 ≤ tilt G * blend q.1 * blend q.1 := by positivity
      linarith
    rw [e, abs_of_nonneg (mul_nonneg (mul_nonneg hs.le hr0) h0)]
    calc slope G * rise G n q.1 * ((1 - blend q.1) + tilt G * blend q.1 * blend q.1)
        ≤ slope G * (7 / 50) * (1 + tilt G) := by
          refine mul_le_mul (by gcongr) ?_ h0 (by positivity)
          have : tilt G * (blend q.1 * blend q.1) ≤ tilt G * 1 := by gcongr
          linarith
      _ ≤ _ := by
          have : slope G * tilt G ≤ 1 / 4 * tilt G := by gcongr
          simp only [tilt] at this ⊢
          linarith
  · have h0 : 0 ≤ dome j q.1 := by
      refine mul_nonneg (by norm_num) (tent_nonneg ?_)
      rw [abs_div, abs_of_pos (show (0 : ℝ) < 7 / 5 by norm_num), div_le_one (by norm_num)]
      exact hj
    have e : height G n q = tilt G * dome j q.1 := by
      have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (vaultPoint_eq G n hj)
      simp only [vaultPoint] at this
      rw [← hy] at this
      exact this.symm
    rw [e, abs_of_nonneg (mul_nonneg ht.le h0)]
    have : tilt G * dome j q.1 ≤ tilt G * (7 / 2) := by gcongr; exact dome_le j _
    simp only [tilt] at this ⊢
    linarith

/-- A continuous function is `1` on the core and `0` off the flat part. -/
theorem exists_cutoff : ∃ χ : C(ℝ × ℝ, ℝ),
    EqOn χ 0 (Model.flat G)ᶜ ∧ EqOn χ 1 (core G n) ∧ ∀ q, χ q ∈ Icc (0 : ℝ) 1 :=
  exists_continuous_zero_one_of_isClosed (Model.isOpen_flat G).isClosed_compl
    (isCompact_core G n).isClosed
    (Set.disjoint_left.2 fun _ h hc => h (core_subset_flat G n hc))

/-- A function that is `1` on the core and `0` off the flat part. -/
def cutoff : C(ℝ × ℝ, ℝ) := (exists_cutoff G n).choose

/-- The height of the lift: the cut off height. -/
def shift (q : ℝ × ℝ) : ℝ :=
  cutoff G n q * max (-(sheetHeight G / 3)) (min (sheetHeight G / 3) (height G n q))

/-- The cut off height is continuous. -/
theorem continuous_shift : Continuous (shift G n) :=
  (cutoff G n).continuous.mul
    (continuous_const.max (continuous_const.min (continuous_height G n)))

/-- The lift stays well inside the handlebody. -/
theorem abs_shift_le (q : ℝ × ℝ) : |shift G n q| ≤ sheetHeight G / 3 := by
  have hH := sheetHeight_pos G
  obtain ⟨h0, h1⟩ := (exists_cutoff G n).choose_spec.2.2 q
  rw [shift, abs_mul, cutoff, abs_of_nonneg h0]
  refine (mul_le_mul h1 (abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)
    (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- Off the flat part nothing is lifted. -/
theorem shift_of_notMem_flat {q : ℝ × ℝ} (hq : q ∉ Model.flat G) : shift G n q = 0 := by
  rw [shift, show cutoff G n q = 0 from (exists_cutoff G n).choose_spec.1 hq, zero_mul]

/-- On the core the cut off height is the height. -/
theorem shift_of_mem_core {q : ℝ × ℝ} (hq : q ∈ core G n) : shift G n q = height G n q := by
  have h := abs_le.1 (abs_height_le G n hq)
  rw [shift, show cutoff G n q = 1 from (exists_cutoff G n).choose_spec.2.1 hq, one_mul,
    min_eq_right h.2, max_eq_right h.1]

/-- The vertical map that lifts the core. -/
def lift (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2.1,
    p.2.2 + shift G n (p.1, p.2.1) * max 0 (1 - (p.2.2 / sheetHeight G) ^ 2))

/-- The lift is continuous. -/
theorem continuous_lift : Continuous (lift G n) :=
  continuous_fst.prodMk <| continuous_snd.fst.prodMk <| continuous_snd.snd.add <|
    ((continuous_shift G n).comp (continuous_fst.prodMk continuous_snd.fst)).mul
      (continuous_const.max (continuous_const.sub ((continuous_snd.snd.div_const _).pow 2)))

/-- The lift fixes the points outside the open layer. -/
theorem lift_of_le {p : ℝ × ℝ × ℝ} (h : sheetHeight G ≤ |p.2.2|) : lift G n p = p := by
  have : 1 ≤ (p.2.2 / sheetHeight G) ^ 2 := by
    rw [one_le_sq_iff_one_le_abs, abs_div, abs_of_pos (sheetHeight_pos G),
      one_le_div (sheetHeight_pos G)]
    exact h
  rw [lift, max_eq_left (by linarith), mul_zero, add_zero]

/-- Where the cut off height vanishes the lift is the identity. -/
theorem lift_of_shift_eq_zero {p : ℝ × ℝ × ℝ} (h : shift G n (p.1, p.2.1) = 0) :
    lift G n p = p := by
  rw [lift, h, zero_mul, add_zero]

/-- The profile of the vertical motion is Lipschitz. -/
theorem abs_motion_sub_le (x y : ℝ) :
    |max 0 (1 - x ^ 2) - max 0 (1 - y ^ 2)| ≤ 2 * |x - y| := by
  have e : ∀ x : ℝ, max 0 (1 - x ^ 2) = 1 - min 1 |x| ^ 2 := fun x => by
    rcases le_total |x| 1 with h | h
    · rw [min_eq_right h, sq_abs, max_eq_right (sub_nonneg.2 ((sq_le_one_iff_abs_le_one x).2 h))]
    · rw [min_eq_left h, one_pow, sub_self,
        max_eq_left (sub_nonpos.2 ((one_le_sq_iff_one_le_abs x).2 h))]
  have hu : ∀ x : ℝ, min 1 |x| ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨le_min zero_le_one (abs_nonneg x), min_le_left _ _⟩
  have hd : |min 1 |y| - min 1 (|x|)| ≤ |x - y| := by
    rw [abs_sub_comm x y]
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    simpa using abs_abs_sub_abs_le_abs_sub y x
  rw [e, e, sub_sub_sub_cancel_left, sq_sub_sq, abs_mul]
  refine mul_le_mul ?_ hd (abs_nonneg _) zero_le_two
  rw [abs_of_nonneg (add_nonneg (hu y).1 (hu x).1)]
  linarith [(hu x).2, (hu y).2]

/-- On a vertical line the lift is strictly increasing. -/
theorem lift_snd_lt {a y z w : ℝ} (hzw : z < w) :
    (lift G n (a, y, z)).2.2 < (lift G n (a, y, w)).2.2 := by
  have hH := sheetHeight_pos G
  show z + _ < w + _
  have key := abs_motion_sub_le (w / sheetHeight G) (z / sheetHeight G)
  rw [← sub_div, abs_div, abs_of_pos hH, abs_of_pos (sub_pos.2 hzw)] at key
  have h2 : |shift G n (a, y) *
      (max 0 (1 - (w / sheetHeight G) ^ 2) - max 0 (1 - (z / sheetHeight G) ^ 2))| ≤
      2 / 3 * (w - z) := by
    rw [abs_mul]
    refine (mul_le_mul (abs_shift_le G n (a, y)) key (abs_nonneg _) (by linarith)).trans_eq ?_
    field_simp
  linarith [(abs_le.1 h2).1]

/-- The lift is injective. -/
theorem injective_lift : Function.Injective (lift G n) := by
  rintro ⟨a, y, z⟩ ⟨a', y', z'⟩ h
  obtain rfl : a = a' := congrArg Prod.fst h
  obtain rfl : y = y' := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  have hz := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  rcases lt_trichotomy z z' with hlt | rfl | hlt
  · exact absurd hz (lift_snd_lt G n hlt).ne
  · rfl
  · exact absurd hz (lift_snd_lt G n hlt).ne'

/-- The points of space of the handlebody over the region. -/
theorem mem_solid_iff {p : ℝ × ℝ × ℝ} :
    p ∈ Model.solid G ↔ p.2.2 ^ 2 ≤ sheetProfile G (p.1, p.2.1) := by
  show _ ≤ Canon.HandlebodyProfile.rounded G _ ↔ _
  rw [Canon.HandlebodyProfile.rounded, sheetProfile,
    Skein.ofCoords3_apply,
    Canon.HandlebodyProfile.profile_congr (q' := !₂[p.1, p.2.1, 0]) (by simp) (by simp)]
  simp only [Matrix.cons_val]
  exact ⟨fun h => by linarith, fun h => by linarith⟩

/-- The lift maps the handlebody onto itself. -/
theorem lift_mem_solid_iff {p : ℝ × ℝ × ℝ} : lift G n p ∈ Model.solid G ↔ p ∈ Model.solid G := by
  rcases eq_or_ne (shift G n (p.1, p.2.1)) 0 with h | h
  · rw [lift_of_shift_eq_zero G n h]
  have hf : (p.1, p.2.1) ∈ Model.flat G := by_contra fun hn => h (shift_of_notMem_flat G n hn)
  have hH := sheetHeight_pos G
  obtain ⟨a, y, z⟩ := p
  simp only [mem_solid_iff]
  show (lift G n (a, y, z)).2.2 ^ 2 ≤ sheetProfile G (a, y) ↔ z ^ 2 ≤ sheetProfile G (a, y)
  rw [sheetProfile_of_mem_flat G hf, sq_le_sq, sq_le_sq, abs_of_pos hH, abs_le, abs_le]
  have hmono : StrictMono fun z => (lift G n (a, y, z)).2.2 := fun _ _ => lift_snd_lt G n
  have e1 : (lift G n (a, y, -sheetHeight G)).2.2 = -sheetHeight G :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (lift_of_le G n (by rw [abs_neg, abs_of_pos hH]))
  have e2 : (lift G n (a, y, sheetHeight G)).2.2 = sheetHeight G :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (lift_of_le G n (abs_of_pos hH).ge)
  have k1 := hmono.le_iff_le (a := -sheetHeight G) (b := z)
  have k2 := hmono.le_iff_le (a := z) (b := sheetHeight G)
  rw [e1] at k1
  rw [e2] at k2
  exact and_congr k1 k2

/-- The lift is surjective. -/
theorem surjective_lift : Function.Surjective (lift G n) := by
  rintro ⟨a, y, z⟩
  have hH := sheetHeight_pos G
  have hc : Continuous fun w => (lift G n (a, y, w)).2.2 :=
    (continuous_lift G n).snd.snd.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have e : ∀ w, sheetHeight G ≤ |w| → (lift G n (a, y, w)).2.2 = w := fun w hw =>
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (lift_of_le G n hw)
  obtain ⟨w, -, hw⟩ := intermediate_value_Icc
    (show -(|z| + sheetHeight G) ≤ |z| + sheetHeight G by linarith [abs_nonneg z]) hc.continuousOn
    (show z ∈ Icc _ _ by
      rw [e _ (by rw [abs_neg, abs_of_nonneg (by positivity)]; linarith [abs_nonneg z]),
        e _ (by rw [abs_of_nonneg (by positivity)]; linarith [abs_nonneg z])]
      exact ⟨by linarith [neg_abs_le z], by linarith [le_abs_self z]⟩)
  exact ⟨(a, y, w), Prod.ext rfl (Prod.ext rfl hw)⟩

/-- The lift fixes the surface of the handlebody. -/
theorem lift_of_sq_eq {p : ℝ × ℝ × ℝ} (hp : p.2.2 ^ 2 = sheetProfile G (p.1, p.2.1)) :
    lift G n p = p := by
  by_cases hf : (p.1, p.2.1) ∈ Model.flat G
  · refine lift_of_le G n (le_of_eq ?_)
    rw [sheetProfile_of_mem_flat G hf, sq_eq_sq_iff_abs_eq_abs,
      abs_of_pos (sheetHeight_pos G)] at hp
    exact hp.symm
  · exact lift_of_shift_eq_zero G n (shift_of_notMem_flat G n hf)

/-- The point of the plane below the mark `m`. -/
def foot (m : Fin n) : ℝ × ℝ := (node n ((m : ℕ) + 1), -(3 / 2))

/-- The points of the plane below the marks. -/
def feet : Set (ℝ × ℝ) := range (foot n)

/-- The rail passes through the feet of the marks. -/
theorem rail_eq_foot (m : Fin n) :
    (node n ((m : ℕ) + 1), rail G n (node n ((m : ℕ) + 1))) = foot n m := by
  rw [rail_node G n _ (by have := m.2; simp only [lastNode]; omega)]
  rfl

/-- The feet of the marks are on the core. -/
theorem foot_mem_core (m : Fin n) : foot n m ∈ core G n := by
  rw [← rail_eq_foot G n m]
  exact rail_mem_core G n ⟨node_zero_le n _,
    (strictMono_node n).monotone (by have := m.2; simp only [lastNode]; omega)⟩

/-- All feet are on the core. -/
theorem feet_subset_core : feet n ⊆ core G n := range_subset_iff.2 (foot_mem_core G n)

/-- The feet are not lifted. -/
theorem height_foot (m : Fin n) : height G n (foot n m) = 0 := by
  rw [height, foot, rise_node G n _ (by have := m.2; simp only [lastNode]; omega),
    blend_of_le (by linarith [(node_mark_mem n m).2])]
  ring

/-- The lifted core with the segments up to the marks. -/
def liftedCore : Set (ℝ × ℝ × ℝ) :=
  {p | (p.1, p.2.1) ∈ core G n ∧ p.2.2 = height G n (p.1, p.2.1)} ∪
    {p | (p.1, p.2.1) ∈ feet n ∧ p.2.2 ∈ Icc 0 (sheetHeight G)}

/-- The lift of a point of the core. -/
theorem lift_core {q : ℝ × ℝ} (hq : q ∈ core G n) :
    lift G n (q.1, q.2, 0) = (q.1, q.2, height G n q) := by
  simp [lift, shift_of_mem_core G n hq]

/-- The lift fixes the lines over the feet. -/
theorem lift_feet {p : ℝ × ℝ × ℝ} (hq : (p.1, p.2.1) ∈ feet n) : lift G n p = p := by
  refine lift_of_shift_eq_zero G n ?_
  obtain ⟨m, hm⟩ := hq
  rw [← hm, shift_of_mem_core G n (foot_mem_core G n m), height_foot]

/-- The lift carries the core and the segments to their lift. -/
theorem lift_mem_liftedCore_iff {p : ℝ × ℝ × ℝ} :
    lift G n p ∈ liftedCore G n ↔
      ((p.1, p.2.1) ∈ core G n ∧ p.2.2 = 0) ∨
        ((p.1, p.2.1) ∈ feet n ∧ p.2.2 ∈ Icc 0 (sheetHeight G)) := by
  refine or_congr ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, ?_⟩⟩ ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, ?_⟩⟩
  · have e : lift G n p = lift G n (p.1, p.2.1, 0) := by
      rw [lift_core G n (q := (p.1, p.2.1)) h.1]
      exact Prod.ext rfl (Prod.ext rfl h.2)
    exact congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (injective_lift G n e)
  · obtain ⟨hc, hz⟩ := h
    have e : p = (p.1, p.2.1, 0) := Prod.ext rfl (Prod.ext rfl hz)
    exact (congrArg (fun p : ℝ × ℝ × ℝ => (lift G n p).2.2) e).trans
      (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (lift_core G n (q := (p.1, p.2.1)) hc))
  · have := h.2; rwa [lift_feet G n (p := p) h.1] at this
  · have := h.2; rwa [lift_feet G n (p := p) h.1]

end SkeinStructure.GraphBasis

end
