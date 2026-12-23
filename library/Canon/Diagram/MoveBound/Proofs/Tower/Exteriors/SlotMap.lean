/-
A homeomorphism of the sphere that absorbs a rod and the outside of a pyramid into an open set.
-/
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The push through a slot

Space is `(ℝ × ℝ) × ℝ` with the supremum norm.  A rod leads from a square in the plane at height
one to the outside of a pyramid.  Seen through the inversion `x ↦ x / ‖x‖ ^ 2`, the rod together
with the outside of the pyramid is the part between the graph of a continuous function of the
horizontal coordinates and the plane at height one, so one vertical map absorbs it.

## Main definitions

* `LowDimensionalTopology.Tower.Exteriors.pyramidGauge`, `LowDimensionalTopology.Tower.Exteriors.openRod`.
* `LowDimensionalTopology.Tower.Exteriors.slotExterior`: the pyramid without the open rod and an open set.
* `LowDimensionalTopology.Tower.Exteriors.IsSlotted`: an open set meets the slot as a half space and avoids
  the way out.
* `LowDimensionalTopology.Tower.Exteriors.slotPush`: the homeomorphism of the sphere.

## Main results

* `LowDimensionalTopology.Tower.Exteriors.slotPush_mem_iff`: the open set with what is removed goes to the
  open set.
-/

open Set OnePoint

noncomputable section

namespace LowDimensionalTopology.Tower.Exteriors

variable {R : ℝ} {O : Set ((ℝ × ℝ) × ℝ)}

/-- The gauge of a pyramid with base below and apex above the origin. -/
def pyramidGauge (x : (ℝ × ℝ) × ℝ) : ℝ :=
  max (2 * ‖x.1‖ + x.2) (-x.2)

theorem continuous_pyramidGauge : Continuous pyramidGauge := by
  unfold pyramidGauge; fun_prop

theorem norm_le_pyramidGauge (x : (ℝ × ℝ) × ℝ) : ‖x‖ ≤ pyramidGauge x := by
  have := norm_nonneg x.1
  have h₁ := le_max_left (2 * ‖x.1‖ + x.2) (-x.2)
  have h₂ := le_max_right (2 * ‖x.1‖ + x.2) (-x.2)
  exact max_le (show ‖x.1‖ ≤ pyramidGauge x by unfold pyramidGauge; linarith)
    (abs_le.2 ⟨by unfold pyramidGauge; linarith, by unfold pyramidGauge; linarith⟩)

/-- The open rod from the slot upwards. -/
def openRod : Set ((ℝ × ℝ) × ℝ) :=
  {x | 1 ≤ x.2 ∧ ‖x.1‖ < 5 / 4 * x.2 - 1 / 2}

/-- The rod and the outside of the pyramid. -/
def slotRemoved (R : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  openRod ∪ {x | R < pyramidGauge x}

/-- The pyramid without the open rod and the open set. -/
def slotExterior (R : ℝ) (O : Set ((ℝ × ℝ) × ℝ)) : Set ((ℝ × ℝ) × ℝ) :=
  (O ∪ slotRemoved R)ᶜ

/-- An open set is the half space below height one near the slot, its closure avoids the way out,
and it is well inside the pyramid. -/
structure IsSlotted (R : ℝ) (O : Set ((ℝ × ℝ) × ℝ)) : Prop where
  le_radius : 12 ≤ R
  isOpen : IsOpen O
  mem_iff : ∀ x, ‖x‖ ≤ 2 → (x ∈ O ↔ x.2 < 1)
  notMem_way : ∀ x, 2 ≤ ‖x‖ → ‖x.1‖ < 2 * x.2 → x ∉ closure O
  norm_lt : ∀ x ∈ O, ‖x‖ < R / 8

/-- The height of the outside of the pyramid after inversion. -/
def pyramidFloor (R s : ℝ) : ℝ :=
  R * max s R⁻¹ ^ 2 - 2 * max s R⁻¹

/-- The height of the rod after inversion. -/
def rodFloor (s : ℝ) : ℝ :=
  max ((s + s ^ 2 / 2) / (5 / 4)) (5 / 4 - √(25 / 16 - 2 * s))

/-- The lower end of what is removed, after inversion, over the horizontal distance `s`. -/
def slotFloor (R s : ℝ) : ℝ :=
  min 1 (min (pyramidFloor R s) (rodFloor s))

theorem continuous_slotFloor (R : ℝ) : Continuous (slotFloor R) := by
  unfold slotFloor pyramidFloor rodFloor; fun_prop

theorem slotFloor_le_one (R s : ℝ) : slotFloor R s ≤ 1 :=
  min_le_left _ _

theorem neg_inv_le_slotFloor (hR : 12 ≤ R) {s : ℝ} (hs : 0 ≤ s) : -R⁻¹ ≤ slotFloor R s := by
  have h0 : 0 < R⁻¹ := by positivity
  refine le_min (by linarith) (le_min ?_ ?_)
  · have h := sq_nonneg (R * max s R⁻¹ - 1)
    have : 0 ≤ R * (pyramidFloor R s + R⁻¹) := by
      rw [mul_add, mul_inv_cancel₀ (by linarith), pyramidFloor]; nlinarith
    nlinarith
  · exact (by linarith : -R⁻¹ ≤ 0).trans (le_trans (by positivity) (le_max_left _ _))

theorem slotFloor_zero (hR : 12 ≤ R) : slotFloor R 0 < 0 := by
  have h0 : 0 < R⁻¹ := by positivity
  refine lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) ?_
  rw [pyramidFloor, max_eq_right h0.le, sq, ← mul_assoc, mul_inv_cancel₀ (by linarith)]
  linarith

theorem rodFloor_lt_iff {s Z : ℝ} (hZ : Z < 5 / 4) :
    rodFloor s < Z ↔ s + s ^ 2 / 2 < 5 / 4 * Z ∧ s + Z ^ 2 / 2 < 5 / 4 * Z := by
  rw [rodFloor, max_lt_iff, div_lt_iff₀ (by norm_num), sub_lt_comm,
    Real.lt_sqrt (by linarith)]
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> nlinarith

theorem rodFloor_ge {s : ℝ} (hs : 3 / 4 ≤ s) : 1 ≤ rodFloor s := by
  refine le_max_of_le_right ?_
  have : √(25 / 16 - 2 * s) ≤ 1 / 4 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  linarith

theorem pyramidFloor_ge (hR : 12 ≤ R) {s : ℝ} (hs : 1 / 2 ≤ s) : 2 ≤ pyramidFloor R s := by
  rw [pyramidFloor, max_eq_left (show R⁻¹ ≤ s from (inv_anti₀ (show (0 : ℝ) < 2 by norm_num)
    (by linarith : (2 : ℝ) ≤ R)).trans (by linarith))]
  nlinarith

theorem slotFloor_lt_one_iff (hR : 12 ≤ R) {s : ℝ} (hs : 0 ≤ s) :
    slotFloor R s < 1 ↔ s < 3 / 4 := by
  refine ⟨fun h => lt_of_not_ge fun h' => ?_, fun h => ?_⟩
  · exact h.not_ge (le_min le_rfl (le_min (by linarith [pyramidFloor_ge hR (s := s) (by linarith)])
      (rodFloor_ge h')))
  · refine lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) ?_
    exact (rodFloor_lt_iff (by norm_num)).2 ⟨by nlinarith, by linarith⟩

/-- Below height one, what is removed is what lies above the floor after inversion. -/
theorem removed_iff_slotFloor_lt (hR : 12 ≤ R) {s Z : ℝ} (hs : 0 ≤ s) (hne : s ≠ 0 ∨ Z ≠ 0)
    (hZ : Z < 1) :
    (max s |Z| ^ 2 ≤ Z ∧ s < 5 / 4 * Z - max s |Z| ^ 2 / 2) ∨
      R * max s |Z| ^ 2 < max (2 * s + Z) (-Z) ↔ slotFloor R s < Z := by
  have h0 : 0 < R⁻¹ := by positivity
  have hR' : R * R⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  constructor
  · rintro (⟨h1, h2⟩ | h)
    · refine lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) ?_
      have ha := pow_le_pow_left₀ hs (le_max_left s |Z|) 2
      have hb := pow_le_pow_left₀ (abs_nonneg Z) (le_max_right s |Z|) 2
      rw [sq_abs] at hb
      exact (rodFloor_lt_iff (by linarith)).2 ⟨by linarith, by linarith⟩
    · refine lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) ?_
      rcases le_total (-Z) s with hc | hc
      · rw [max_eq_left (show -Z ≤ 2 * s + Z by linarith)] at h
        rcases le_total R⁻¹ s with hd | hd
        · rw [pyramidFloor, max_eq_left hd]
          nlinarith [pow_le_pow_left₀ hs (le_max_left s |Z|) 2]
        · rw [pyramidFloor, max_eq_right hd]
          rcases le_or_gt 0 Z with he | he
          · nlinarith
          · nlinarith [pow_le_pow_left₀ hs (le_max_left s |Z|) 2]
      · have hZ0 : Z ≤ 0 := by linarith
        rw [abs_of_nonpos hZ0, max_eq_right hc] at h
        have hlt : -Z < R⁻¹ := by
          by_contra hcon
          rcases max_cases (2 * s + Z) (-Z) with ⟨he, -⟩ | ⟨he, -⟩ <;> rw [he] at h <;>
            nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 hcon) (show (0 : ℝ) ≤ R by linarith)]
        rw [pyramidFloor, max_eq_right (show s ≤ R⁻¹ by linarith)]
        nlinarith
  · intro h
    rw [slotFloor, min_lt_iff, min_lt_iff] at h
    rcases h with h | h | h
    · linarith
    · rcases le_or_gt |Z| s with hc | hc
      · have hspos : 0 < s := lt_of_le_of_ne hs fun e => by
          rcases hne with he | he
          · exact he e.symm
          · exact he (abs_eq_zero.1 (le_antisymm (e ▸ hc) (abs_nonneg Z)))
        right
        refine lt_of_lt_of_le ?_ (le_max_left _ _)
        rw [max_eq_left hc]
        rcases le_total R⁻¹ s with hd | hd
        · rw [pyramidFloor, max_eq_left hd] at h; linarith
        · have hRs : R * s ≤ 1 := hR' ▸ mul_le_mul_of_nonneg_left hd (by linarith)
          have hZs : Z ≠ -s ∨ R * s < 1 := by
            rcases hd.lt_or_eq with he | he
            · exact Or.inr (hR' ▸ mul_lt_mul_of_pos_left he (by linarith))
            · refine Or.inl fun hc' => ?_
              rw [pyramidFloor, he, max_self, sq, ← mul_assoc, hR', hc', he] at h
              linarith
          have h1 := mul_le_mul_of_nonneg_left hRs hs
          have h2 := (abs_le.1 hc).1
          rcases hZs with he | he
          · have := lt_of_le_of_ne h2 he.symm; nlinarith
          · have := mul_lt_mul_of_pos_left he hspos; nlinarith
      · rcases le_or_gt 0 Z with hd | hd
        · rw [abs_of_nonneg hd] at hc ⊢
          have hsh : s < 1 / 2 := lt_of_not_ge fun he => by linarith [pyramidFloor_ge hR he]
          left
          rw [max_eq_right hc.le]
          exact ⟨by nlinarith, by nlinarith [mul_nonneg (sub_nonneg.2 hc.le) (sub_nonneg.2 hZ.le)]⟩
        · rw [abs_of_neg hd] at hc ⊢
          right
          refine lt_of_lt_of_le ?_ (le_max_right _ _)
          rw [max_eq_right hc.le]
          have : -R⁻¹ ≤ pyramidFloor R s := by
            have h := sq_nonneg (R * max s R⁻¹ - 1)
            have : 0 ≤ R * (pyramidFloor R s + R⁻¹) := by
              rw [mul_add, hR', pyramidFloor]; nlinarith
            nlinarith
          have hlt : R * (-Z) < 1 := by nlinarith
          nlinarith
    · have hs' : s < 3 / 4 := lt_of_not_ge fun he => by linarith [rodFloor_ge he]
      obtain ⟨h1, h2⟩ := (rodFloor_lt_iff (by linarith)).1 h
      have hZ0 : 0 < Z := by nlinarith
      left
      rw [abs_of_pos hZ0]
      rcases le_total s Z with hc | hc
      · rw [max_eq_right hc]; exact ⟨by nlinarith, by linarith⟩
      · rw [max_eq_left hc]; exact ⟨by nlinarith, by linarith⟩

/-- Points pushed by the vertical map are far out, on the way out, or in the slot. -/
theorem pushed_cases (hR : 12 ≤ R) {s Z : ℝ} (hs : 0 ≤ s) (hf : slotFloor R s < 1)
    (hlow : slotFloor R s - R⁻¹ < Z) :
    max s |Z| < 8 / R ∨ s < 2 * Z := by
  by_contra! hcon
  obtain ⟨hn, hs2⟩ := hcon
  have h0 : 0 < R⁻¹ := by positivity
  have hR' : R * R⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have h8 : (8 : ℝ) / R = 8 * R⁻¹ := div_eq_mul_inv _ _
  have hlow' := neg_inv_le_slotFloor hR hs
  have hS : 8 / R ≤ s := by
    rcases le_max_iff.1 hn with h | h
    · exact h
    · rcases abs_cases Z with ⟨he, -⟩ | ⟨he, -⟩ <;> rw [he] at h <;> linarith
  rw [slotFloor, min_eq_right] at hlow
  · rcases min_choice (pyramidFloor R s) (rodFloor s) with he | he <;> rw [he] at hlow
    · rw [pyramidFloor, max_eq_left (by linarith : R⁻¹ ≤ s)] at hlow
      have : 8 ≤ R * s := by rw [div_le_iff₀ (by linarith)] at hS; linarith
      nlinarith
    · have := (div_le_iff₀ (by norm_num : (0:ℝ) < 5 / 4)).1
        (le_max_left ((s + s ^ 2 / 2) / (5 / 4)) (5 / 4 - √(25 / 16 - 2 * s)))
      rw [← rodFloor] at this
      nlinarith
  · by_contra hc
    rw [slotFloor, min_eq_left (le_of_not_ge hc)] at hf
    exact lt_irrefl _ hf

/-- Near the slot, pushed points below height one are above the plane of the slot. -/
theorem pushed_near (hR : 12 ≤ R) {s Z : ℝ} (hs : 0 ≤ s) (hf : slotFloor R s < 1)
    (hlow : slotFloor R s - R⁻¹ < Z) (hZ : Z < 1) (hn : 1 / 2 ≤ max s |Z|) :
    max s |Z| ^ 2 < Z := by
  have h0 : 0 < R⁻¹ := by positivity
  have hinv : R⁻¹ ≤ 1 / 12 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hlow' := neg_inv_le_slotFloor hR hs
  rcases le_or_gt |Z| s with hc | hc
  · rw [max_eq_left hc] at hn ⊢
    have hs' := (slotFloor_lt_one_iff hR hs).1 hf
    have hfl : s ≤ slotFloor R s := by
      refine le_min (by linarith) (le_min (by linarith [pyramidFloor_ge hR hn])
        (le_max_of_le_right ?_))
      have : √(25 / 16 - 2 * s) ≤ 5 / 4 - s := by
        rw [Real.sqrt_le_left (by linarith)]; nlinarith
      linarith
    nlinarith
  · rw [max_eq_right hc.le] at hn ⊢
    rcases abs_cases Z with ⟨he, -⟩ | ⟨he, -⟩ <;> rw [he] at hn ⊢ <;> nlinarith

/-- The vertical map of one column: `f` goes to one. -/
def columnMap (R f Z : ℝ) : ℝ :=
  Z + (1 - f) * max 0 (min ((Z - (f - R⁻¹)) / R⁻¹) ((3 / 2 - Z) / (3 / 2 - f)))

/-- The inverse vertical map of one column. -/
def columnMapInv (R f W : ℝ) : ℝ :=
  W - (1 - f) * max 0 (min ((W - (f - R⁻¹)) / (1 - f + R⁻¹)) ((3 / 2 - W) / (1 / 2)))

theorem columnMapInv_columnMap (hR : 0 < R) {f : ℝ} (hf : f ≤ 1) (Z : ℝ) :
    columnMapInv R f (columnMap R f Z) = Z := by
  have hd : 0 < R⁻¹ := inv_pos.2 hR
  rcases le_or_gt Z (f - R⁻¹) with h | h
  · rw [columnMap, max_eq_left ((min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg
      (by linarith) hd.le)), mul_zero, add_zero, columnMapInv, max_eq_left ((min_le_left _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))), mul_zero, sub_zero]
  rcases le_or_gt Z f with h' | h'
  · have ha : (Z - (f - R⁻¹)) / R⁻¹ ≤ 1 := by rw [div_le_one hd]; linarith
    have hb : 1 ≤ (3 / 2 - Z) / (3 / 2 - f) := by rw [one_le_div (by linarith)]; linarith
    have ha0 : 0 ≤ (Z - (f - R⁻¹)) / R⁻¹ := div_nonneg (by linarith) hd.le
    rw [columnMap, min_eq_left (ha.trans hb), max_eq_right ha0]
    set u := (Z - (f - R⁻¹)) / R⁻¹
    have hu : u * R⁻¹ = Z - (f - R⁻¹) := div_mul_cancel₀ _ hd.ne'
    have h1 : (Z + (1 - f) * u - (f - R⁻¹)) / (1 - f + R⁻¹) = u := by
      rw [div_eq_iff (by linarith)]; linarith
    have h2 : 1 ≤ (3 / 2 - (Z + (1 - f) * u)) / (1 / 2) := by
      rw [one_le_div (by norm_num)]; nlinarith
    rw [columnMapInv, h1, min_eq_left (ha.trans h2), max_eq_right ha0]
    ring
  rcases le_or_gt Z (3 / 2) with h'' | h''
  · have ha : 1 ≤ (Z - (f - R⁻¹)) / R⁻¹ := by rw [one_le_div hd]; linarith
    have hb : (3 / 2 - Z) / (3 / 2 - f) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hb0 : 0 ≤ (3 / 2 - Z) / (3 / 2 - f) := div_nonneg (by linarith) (by linarith)
    rw [columnMap, min_eq_right (hb.trans ha), max_eq_right hb0]
    set u := (3 / 2 - Z) / (3 / 2 - f)
    have hu : u * (3 / 2 - f) = 3 / 2 - Z := div_mul_cancel₀ _ (by linarith)
    have h1 : (3 / 2 - (Z + (1 - f) * u)) / (1 / 2) = u := by
      rw [div_eq_iff (by norm_num)]; linarith
    have h2 : 1 ≤ (Z + (1 - f) * u - (f - R⁻¹)) / (1 - f + R⁻¹) := by
      rw [one_le_div (by linarith)]; nlinarith
    rw [columnMapInv, h1, min_eq_right (hb.trans h2), max_eq_right hb0]
    ring
  · rw [columnMap, max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg
      (by linarith) (by linarith))), mul_zero, add_zero, columnMapInv,
      max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg
      (by linarith) (by norm_num))), mul_zero, sub_zero]

theorem columnMap_columnMapInv (hR : 0 < R) {f : ℝ} (hf : f ≤ 1) (W : ℝ) :
    columnMap R f (columnMapInv R f W) = W := by
  have hd : 0 < R⁻¹ := inv_pos.2 hR
  rcases le_or_gt W (f - R⁻¹) with h | h
  · rw [columnMapInv, max_eq_left ((min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg
      (by linarith) (by linarith))), mul_zero, sub_zero, columnMap, max_eq_left
      ((min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)), mul_zero,
      add_zero]
  rcases le_or_gt W 1 with h' | h'
  · have ha : (W - (f - R⁻¹)) / (1 - f + R⁻¹) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hb : 1 ≤ (3 / 2 - W) / (1 / 2) := by rw [one_le_div (by norm_num)]; linarith
    have ha0 : 0 ≤ (W - (f - R⁻¹)) / (1 - f + R⁻¹) := div_nonneg (by linarith) (by linarith)
    rw [columnMapInv, min_eq_left (ha.trans hb), max_eq_right ha0]
    set u := (W - (f - R⁻¹)) / (1 - f + R⁻¹)
    have hu : u * (1 - f + R⁻¹) = W - (f - R⁻¹) := div_mul_cancel₀ _ (by linarith)
    have h1 : (W - (1 - f) * u - (f - R⁻¹)) / R⁻¹ = u := by rw [div_eq_iff hd.ne']; linarith
    have h2 : 1 ≤ (3 / 2 - (W - (1 - f) * u)) / (3 / 2 - f) := by
      rw [one_le_div (by linarith)]; nlinarith
    rw [columnMap, h1, min_eq_left (ha.trans h2), max_eq_right ha0]
    ring
  rcases le_or_gt W (3 / 2) with h'' | h''
  · have hb : (3 / 2 - W) / (1 / 2) ≤ 1 := by rw [div_le_one (by norm_num)]; linarith
    have ha : 1 ≤ (W - (f - R⁻¹)) / (1 - f + R⁻¹) := by rw [one_le_div (by linarith)]; linarith
    have hb0 : 0 ≤ (3 / 2 - W) / (1 / 2) := div_nonneg (by linarith) (by norm_num)
    rw [columnMapInv, min_eq_right (hb.trans ha), max_eq_right hb0]
    set u := (3 / 2 - W) / (1 / 2) with hu
    have h1 : (3 / 2 - (W - (1 - f) * u)) / (3 / 2 - f) = u := by
      rw [div_eq_iff (by linarith), hu]; ring
    have h2 : 1 ≤ (W - (1 - f) * u - (f - R⁻¹)) / R⁻¹ := by
      rw [one_le_div hd]; nlinarith
    rw [columnMap, h1, min_eq_right (hb.trans h2), max_eq_right hb0]
    ring
  · rw [columnMapInv, max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg
      (by linarith) (by norm_num))), mul_zero, sub_zero, columnMap,
      max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg
      (by linarith) (by linarith))), mul_zero, add_zero]

/-- The pushed part of a column: outside it the column map is the identity. -/
theorem columnMap_eq_self (hR : 0 < R) {f Z : ℝ} (hf : f ≤ 1)
    (h : ¬(f < 1 ∧ f - R⁻¹ < Z ∧ Z < 3 / 2)) : columnMap R f Z = Z := by
  have hd : 0 < R⁻¹ := inv_pos.2 hR
  rw [columnMap, add_eq_left]
  by_cases h1 : f = 1
  · rw [h1, sub_self, zero_mul]
  rw [max_eq_left, mul_zero]
  by_cases h2 : f - R⁻¹ < Z
  · exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg
      (by linarith [le_of_not_gt fun hc => h ⟨lt_of_le_of_ne hf h1, h2, hc⟩]) (by linarith))
  · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)

/-- The column map sends what is above the floor above height one. -/
theorem one_lt_columnMap_iff (hR : 0 < R) {f : ℝ} (hf : f ≤ 1) (Z : ℝ) :
    1 < columnMap R f Z ↔ f < Z := by
  have hd : 0 < R⁻¹ := inv_pos.2 hR
  rw [columnMap]
  constructor <;> intro h
  · by_contra! hc
    have hm : max 0 (min ((Z - (f - R⁻¹)) / R⁻¹) ((3 / 2 - Z) / (3 / 2 - f))) ≤
        max 0 ((Z - (f - R⁻¹)) / R⁻¹) := max_le_max le_rfl (min_le_left _ _)
    have h1 : (Z - (f - R⁻¹)) / R⁻¹ ≤ 1 := by rw [div_le_one hd]; linarith
    nlinarith [max_le (zero_le_one' ℝ) h1]
  · rcases le_or_gt Z (3 / 2) with hZ | hZ
    · have ha : 1 ≤ (Z - (f - R⁻¹)) / R⁻¹ := by rw [one_le_div hd]; linarith
      have hb : (3 / 2 - Z) / (3 / 2 - f) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      rw [min_eq_right (hb.trans ha)]
      have hu : (3 / 2 - Z) / (3 / 2 - f) * (3 / 2 - f) = 3 / 2 - Z :=
        div_mul_cancel₀ _ (by linarith)
      rw [max_eq_right (div_nonneg (by linarith) (by linarith))]
      have hpos : (3 / 2 : ℝ) - f > 0 := by linarith
      have : 0 < (Z + (1 - f) * ((3 / 2 - Z) / (3 / 2 - f)) - 1) * (3 / 2 - f) := by nlinarith
      nlinarith [pos_of_mul_pos_left this hpos.le]
    · nlinarith [le_max_left 0 (min ((Z - (f - R⁻¹)) / R⁻¹) ((3 / 2 - Z) / (3 / 2 - f)))]

/-- The pushed part of space after inversion. -/
def pushedSet (R : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {y | slotFloor R ‖y.1‖ < 1 ∧ slotFloor R ‖y.1‖ - R⁻¹ < y.2 ∧ y.2 < 3 / 2}

/-- The vertical map of space. -/
def slotColumns (R : ℝ) (hR : 0 < R) : ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ) where
  toFun y := (y.1, columnMap R (slotFloor R ‖y.1‖) y.2)
  invFun y := (y.1, columnMapInv R (slotFloor R ‖y.1‖) y.2)
  left_inv y := Prod.ext rfl (columnMapInv_columnMap hR (slotFloor_le_one _ _) _)
  right_inv y := Prod.ext rfl (columnMap_columnMapInv hR (slotFloor_le_one _ _) _)
  continuous_toFun := by
    have hf : Continuous fun y : (ℝ × ℝ) × ℝ => slotFloor R ‖y.1‖ :=
      (continuous_slotFloor R).comp (by fun_prop)
    have hne : ∀ y : (ℝ × ℝ) × ℝ, 3 / 2 - slotFloor R ‖y.1‖ ≠ 0 := fun y => by
      linarith [slotFloor_le_one R ‖y.1‖]
    unfold columnMap
    fun_prop (disch := assumption)
  continuous_invFun := by
    have hf : Continuous fun y : (ℝ × ℝ) × ℝ => slotFloor R ‖y.1‖ :=
      (continuous_slotFloor R).comp (by fun_prop)
    have hne : ∀ y : (ℝ × ℝ) × ℝ, 1 - slotFloor R ‖y.1‖ + R⁻¹ ≠ 0 := fun y => by
      have := inv_pos.2 hR
      linarith [slotFloor_le_one R ‖y.1‖]
    unfold columnMapInv
    fun_prop (disch := assumption)

theorem slotColumns_mem_pushedSet_iff (hR : 0 < R) (y : (ℝ × ℝ) × ℝ) :
    slotColumns R hR y ∈ pushedSet R ↔ y ∈ pushedSet R := by
  have key : ∀ z, z ∉ pushedSet R → slotColumns R hR z = z := fun z hz =>
    Prod.ext rfl (columnMap_eq_self hR (slotFloor_le_one _ _) hz)
  refine ⟨fun h => by_contra fun hy => hy (key y hy ▸ h), fun h => by_contra fun hy => ?_⟩
  exact hy (((slotColumns R hR).injective (key _ hy)).symm ▸ h)

/-- The inversion of the sphere that exchanges the origin and infinity. -/
def sphereInversion : OnePoint ((ℝ × ℝ) × ℝ) → OnePoint ((ℝ × ℝ) × ℝ)
  | ∞ => ↑(0 : (ℝ × ℝ) × ℝ)
  | (x : (ℝ × ℝ) × ℝ) => if x = 0 then ∞ else ↑((‖x‖ ^ 2)⁻¹ • x)

theorem norm_inversion {x : (ℝ × ℝ) × ℝ} (hx : x ≠ 0) : ‖(‖x‖ ^ 2)⁻¹ • x‖ = ‖x‖⁻¹ := by
  have : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp

theorem sphereInversion_coe {x : (ℝ × ℝ) × ℝ} (hx : x ≠ 0) :
    sphereInversion x = ↑((‖x‖ ^ 2)⁻¹ • x) :=
  if_neg hx

theorem sphereInversion_involutive : Function.Involutive sphereInversion := by
  intro p
  induction p using OnePoint.rec with
  | infty => exact if_pos rfl
  | coe x =>
    by_cases hx : x = 0
    · rw [hx, show sphereInversion (↑(0 : (ℝ × ℝ) × ℝ)) = ∞ from if_pos rfl]; rfl
    · have h : 0 < ‖x‖ := norm_pos_iff.2 hx
      have hy : (‖x‖ ^ 2)⁻¹ • x ≠ 0 := smul_ne_zero (by positivity) hx
      rw [sphereInversion_coe hx, sphereInversion_coe hy, norm_inversion hx, smul_smul]
      field_simp
      rw [one_smul]

theorem continuous_sphereInversion : Continuous sphereInversion := by
  rw [OnePoint.continuous_iff, Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
  have hlim : Filter.Tendsto (fun x : (ℝ × ℝ) × ℝ => ‖x‖⁻¹) (Bornology.cobounded _) (nhds 0) :=
    tendsto_norm_cobounded_atTop.inv_tendsto_atTop
  refine ⟨?_, continuous_iff_continuousAt.2 fun x => ?_⟩
  · show Filter.Tendsto _ _ (nhds ((0 : (ℝ × ℝ) × ℝ) : OnePoint ((ℝ × ℝ) × ℝ)))
    refine Filter.Tendsto.congr' ?_ (OnePoint.continuous_coe.continuousAt.tendsto.comp
      (tendsto_zero_iff_norm_tendsto_zero (f := fun x => (‖x‖ ^ 2)⁻¹ • x) |>.2 (hlim.congr' ?_)))
    · filter_upwards [Bornology.isBounded_singleton (x := (0 : (ℝ × ℝ) × ℝ))] with x hx
      exact (sphereInversion_coe hx).symm
    · filter_upwards [Bornology.isBounded_singleton (x := (0 : (ℝ × ℝ) × ℝ))] with x hx
      exact (norm_inversion hx).symm
  · by_cases hx : x = 0
    · subst hx
      show Filter.Tendsto _ _ (nhds (sphereInversion _))
      rw [show sphereInversion (↑(0 : (ℝ × ℝ) × ℝ)) = ∞ from if_pos rfl, ← nhdsNE_sup_pure,
        Filter.tendsto_sup, Filter.tendsto_pure_left]
      refine ⟨?_, fun s hs => by
        rw [show sphereInversion (↑(0 : (ℝ × ℝ) × ℝ)) = ∞ from if_pos rfl]
        exact mem_of_mem_nhds hs⟩
      have hcob : Filter.Tendsto (fun x : (ℝ × ℝ) × ℝ => (‖x‖ ^ 2)⁻¹ • x) (nhdsWithin 0 {0}ᶜ)
          (Bornology.cobounded _) := by
        rw [← tendsto_norm_atTop_iff_cobounded]
        refine (tendsto_norm_nhdsNE_zero.inv_tendsto_nhdsGT_zero).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx using (norm_inversion hx).symm
      rw [Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact] at hcob
      refine (OnePoint.tendsto_coe_infty.comp hcob).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx using (sphereInversion_coe hx).symm
    · have hc : ContinuousAt (fun y : (ℝ × ℝ) × ℝ => (‖y‖ ^ 2)⁻¹ • y) x :=
        ((continuous_norm.pow 2).continuousAt.inv₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hx))).smul
          continuousAt_id
      refine (OnePoint.continuous_coe.continuousAt.comp hc).congr ?_
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy using (sphereInversion_coe hy).symm

/-- The inversion as a homeomorphism. -/
def sphereInversionHomeo : OnePoint ((ℝ × ℝ) × ℝ) ≃ₜ OnePoint ((ℝ × ℝ) × ℝ) where
  toEquiv := sphereInversion_involutive.toPerm
  continuous_toFun := continuous_sphereInversion
  continuous_invFun := continuous_sphereInversion

/-- The homeomorphism of the sphere that absorbs the removed part. -/
def slotPush (R : ℝ) (hR : 0 < R) : OnePoint ((ℝ × ℝ) × ℝ) ≃ₜ OnePoint ((ℝ × ℝ) × ℝ) :=
  sphereInversionHomeo.trans ((slotColumns R hR).onePointCongr.trans sphereInversionHomeo)

/-- What is known of a pushed point below height one. -/
theorem IsSlotted.notMem_closure (hO : IsSlotted R O) {x : (ℝ × ℝ) × ℝ} (hx : x ≠ 0)
    (hy : (‖x‖ ^ 2)⁻¹ • x ∈ pushedSet R) (hZ : ((‖x‖ ^ 2)⁻¹ • x).2 < 1) : x ∉ closure O := by
  obtain ⟨hf, hlow, -⟩ := hy
  set y := (‖x‖ ^ 2)⁻¹ • x with hydef
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hn : max ‖y.1‖ |y.2| = ‖x‖⁻¹ := by
    rw [← Real.norm_eq_abs, ← Prod.norm_def, hydef, norm_inversion hx]
  rcases le_or_gt 2 ‖x‖ with h | h
  · rcases pushed_cases hO.le_radius (norm_nonneg _) hf hlow with h' | h'
    · rw [hn, inv_lt_iff_one_lt_mul₀ hpos, div_mul_eq_mul_div, one_lt_div (by
        linarith [hO.le_radius])] at h'
      exact fun hc => absurd (closure_minimal (fun z hz => (hO.norm_lt z hz).le)
        (isClosed_le continuous_norm continuous_const) hc) (by
          show ¬‖x‖ ≤ R / 8
          linarith)
    · refine hO.notMem_way x h ?_
      rw [hydef, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_of_nonneg (by positivity),
        smul_eq_mul] at h'
      have : 0 < (‖x‖ ^ 2)⁻¹ := by positivity
      nlinarith
  · have h' := pushed_near hO.le_radius (norm_nonneg _) hf hlow hZ (by
      rw [hn, le_inv_comm₀ (by norm_num) hpos]; norm_num; linarith)
    rw [hn, hydef, Prod.smul_snd, smul_eq_mul, inv_pow] at h'
    have hz : 1 < x.2 := by
      have : (0 : ℝ) < (‖x‖ ^ 2)⁻¹ := by positivity
      nlinarith
    intro hc
    obtain ⟨w, ⟨hw1, hw2⟩, hw⟩ := mem_closure_iff.1 hc ({w | ‖w‖ < 2} ∩ {w | 1 < w.2})
      ((isOpen_lt continuous_norm continuous_const).inter
        (isOpen_lt continuous_const continuous_snd)) ⟨h, hz⟩
    exact absurd ((hO.mem_iff w (le_of_lt hw1)).1 hw) (not_lt.2 (le_of_lt hw2))

/-- For a pushed point, belonging to the open set is read off the inverted height. -/
theorem IsSlotted.mem_iff_of_pushed (hO : IsSlotted R O) {x : (ℝ × ℝ) × ℝ} (hx : x ≠ 0)
    (hy : (‖x‖ ^ 2)⁻¹ • x ∈ pushedSet R) : x ∈ O ↔ 1 < ((‖x‖ ^ 2)⁻¹ • x).2 := by
  rcases lt_or_ge ((‖x‖ ^ 2)⁻¹ • x).2 1 with hZ | hZ
  · exact ⟨fun h => absurd (subset_closure h) (hO.notMem_closure hx hy hZ),
      fun h => absurd hZ h.not_gt⟩
  set y := (‖x‖ ^ 2)⁻¹ • x with hydef
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hn : max ‖y.1‖ |y.2| = ‖x‖⁻¹ := by
    rw [← Real.norm_eq_abs, ← Prod.norm_def, hydef, norm_inversion hx]
  have hs := (slotFloor_lt_one_iff hO.le_radius (norm_nonneg y.1)).1 hy.1
  rw [abs_of_nonneg (zero_le_one.trans hZ), max_eq_right (by linarith)] at hn
  rw [hO.mem_iff x (by
    have : 1 ≤ ‖x‖⁻¹ := hn ▸ hZ
    rw [one_le_inv₀ hpos] at this; linarith)]
  have hx2 : x.2 = ‖x‖ := by
    rw [hydef, Prod.smul_snd, smul_eq_mul] at hn
    field_simp at hn
    linarith
  rw [hn, hx2, lt_inv_comm₀ one_pos hpos, inv_one]

theorem slotPush_apply (hR : 0 < R) (p : OnePoint ((ℝ × ℝ) × ℝ)) : slotPush R hR p =
    sphereInversion ((slotColumns R hR).onePointCongr (sphereInversion p)) :=
  rfl

/-- Away from the pushed part the slot push is the identity. -/
theorem slotPush_eq_self (hR : 0 < R) {x : (ℝ × ℝ) × ℝ}
    (hy : x = 0 ∨ (‖x‖ ^ 2)⁻¹ • x ∉ pushedSet R) : slotPush R hR x = x := by
  by_cases hx : x = 0
  · subst hx
    rw [slotPush_apply, show sphereInversion (↑(0 : (ℝ × ℝ) × ℝ)) = ∞ from if_pos rfl]
    rfl
  have hfix : slotColumns R hR ((‖x‖ ^ 2)⁻¹ • x) = (‖x‖ ^ 2)⁻¹ • x :=
    Prod.ext rfl (columnMap_eq_self hR (slotFloor_le_one _ _) (hy.resolve_left hx))
  rw [slotPush_apply, sphereInversion_coe hx]
  show sphereInversion (OnePoint.some (slotColumns R hR ((‖x‖ ^ 2)⁻¹ • x))) = _
  rw [hfix, ← sphereInversion_coe hx]
  exact sphereInversion_involutive _

/-- The inverted point of the image of a pushed point. -/
theorem slotPush_coe (hR : 0 < R) {x : (ℝ × ℝ) × ℝ} (hx : x ≠ 0) :
    slotPush R hR x = sphereInversion ↑(slotColumns R hR ((‖x‖ ^ 2)⁻¹ • x)) := by
  rw [slotPush_apply, sphereInversion_coe hx]
  rfl

/-- The point over a point above height one after inversion lies in the slot. -/
theorem exists_coe_of_one_lt {y : (ℝ × ℝ) × ℝ} (hy : 1 < y.2) :
    ∃ x : (ℝ × ℝ) × ℝ, sphereInversion ↑y = ↑x ∧ x ≠ 0 ∧ (‖x‖ ^ 2)⁻¹ • x = y ∧ ‖x‖ < 1 := by
  have hne : y ≠ 0 := fun h => by rw [h] at hy; exact absurd hy (by norm_num)
  have hpos : 1 < ‖y‖ := lt_of_lt_of_le hy ((le_abs_self _).trans (norm_snd_le y))
  refine ⟨_, sphereInversion_coe hne, smul_ne_zero (inv_ne_zero (by positivity)) hne, ?_, ?_⟩
  · apply OnePoint.coe_injective
    rw [← sphereInversion_coe (smul_ne_zero (inv_ne_zero (by positivity)) hne),
      ← sphereInversion_coe hne]
    exact sphereInversion_involutive _
  · rw [norm_inversion hne]
    exact inv_lt_one_of_one_lt₀ hpos

/-- Pushed points of the removed part are those above the floor. -/
theorem IsSlotted.removed_iff_of_pushed (hO : IsSlotted R O) {x : (ℝ × ℝ) × ℝ} (hx : x ≠ 0)
    (hy : (‖x‖ ^ 2)⁻¹ • x ∈ pushedSet R) :
    x ∈ O ∪ slotRemoved R ↔ slotFloor R ‖((‖x‖ ^ 2)⁻¹ • x).1‖ < ((‖x‖ ^ 2)⁻¹ • x).2 := by
  have hiff := hO.mem_iff_of_pushed hx hy
  set y := (‖x‖ ^ 2)⁻¹ • x with hydef
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hy0 : y ≠ 0 := smul_ne_zero (by positivity) hx
  have hn : max ‖y.1‖ |y.2| = ‖x‖⁻¹ := by
    rw [← Real.norm_eq_abs, ← Prod.norm_def, hydef, norm_inversion hx]
  have hs := (slotFloor_lt_one_iff hO.le_radius (norm_nonneg y.1)).1 hy.1
  have hy1 : ‖y.1‖ = (‖x‖ ^ 2)⁻¹ * ‖x.1‖ := by
    rw [hydef, Prod.smul_fst, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hy2 : y.2 = (‖x‖ ^ 2)⁻¹ * x.2 := rfl
  have hkey : x ∈ slotRemoved R ↔ (max ‖y.1‖ |y.2| ^ 2 ≤ y.2 ∧
      ‖y.1‖ < 5 / 4 * y.2 - max ‖y.1‖ |y.2| ^ 2 / 2) ∨
      R * max ‖y.1‖ |y.2| ^ 2 < max (2 * ‖y.1‖ + y.2) (-y.2) := by
    have hc : (0 : ℝ) < (‖x‖ ^ 2)⁻¹ := by positivity
    have hG : max (2 * ‖y.1‖ + y.2) (-y.2) = (‖x‖ ^ 2)⁻¹ * pyramidGauge x := by
      rw [pyramidGauge, mul_max_of_nonneg _ _ hc.le, hy1, hy2]; ring_nf
    rw [hn, hG, inv_pow, hy1, hy2]
    refine or_congr (and_congr ?_ ?_) ?_
    · exact ⟨fun h => by nlinarith, fun h => by
        nlinarith [le_of_mul_le_mul_left (show (‖x‖ ^ 2)⁻¹ * 1 ≤ _ by simpa using h) hc]⟩
    · refine (mul_lt_mul_iff_right₀ hc).symm.trans ?_
      rw [mul_sub]; ring_nf
    · refine (mul_lt_mul_iff_right₀ hc).symm.trans ?_
      rw [mul_comm]
  rw [mem_union, hiff, hkey]
  rcases lt_trichotomy y.2 1 with hZ | hZ | hZ
  · refine (or_iff_right hZ.not_gt).trans
      (removed_iff_slotFloor_lt hO.le_radius (norm_nonneg _) ?_ hZ)
    by_contra! h
    exact hy0 (Prod.ext (norm_eq_zero.1 h.1) h.2)
  · rw [hZ, abs_one, max_eq_right (show ‖y.1‖ ≤ 1 by linarith)]
    exact iff_of_true (Or.inr (Or.inl ⟨by norm_num, by linarith⟩)) hy.1
  · exact iff_of_true (Or.inl hZ) ((slotFloor_le_one _ _).trans_lt hZ)

/-- Removed points outside the open set are pushed. -/
theorem pushed_of_removed (hR : 12 ≤ R) {x : (ℝ × ℝ) × ℝ} (hx : x ∈ slotRemoved R) :
    x ≠ 0 ∧ (‖x‖ ^ 2)⁻¹ • x ∈ pushedSet R := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    rcases hx with h | h
    · exact absurd h.1 (by norm_num)
    · exact absurd h (by simp [pyramidGauge]; linarith)
  refine ⟨hx0, ?_⟩
  set y := (‖x‖ ^ 2)⁻¹ • x with hydef
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hn : max ‖y.1‖ |y.2| = ‖x‖⁻¹ := by
    rw [← Real.norm_eq_abs, ← Prod.norm_def, hydef, norm_inversion hx0]
  have hy1 : ‖y.1‖ = (‖x‖ ^ 2)⁻¹ * ‖x.1‖ := by
    rw [hydef, Prod.smul_fst, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hy2 : y.2 = (‖x‖ ^ 2)⁻¹ * x.2 := rfl
  have hc : (0 : ℝ) < (‖x‖ ^ 2)⁻¹ := by positivity
  have h0 : 0 < R⁻¹ := by positivity
  have key : (max ‖y.1‖ |y.2| ^ 2 ≤ y.2 ∧
      ‖y.1‖ < 5 / 4 * y.2 - max ‖y.1‖ |y.2| ^ 2 / 2) ∨
      R * max ‖y.1‖ |y.2| ^ 2 < max (2 * ‖y.1‖ + y.2) (-y.2) := by
    rw [hn, inv_pow, hy1, hy2]
    rcases hx with ⟨h1, h2⟩ | h
    · exact Or.inl ⟨le_mul_of_one_le_right hc.le h1, by nlinarith⟩
    · refine Or.inr (lt_of_lt_of_le (mul_lt_mul_of_pos_right h hc) (le_of_eq ?_))
      rw [pyramidGauge, max_mul_of_nonneg _ _ hc.le]
      ring_nf
  have hle : max ‖y.1‖ |y.2| ≤ 1 := by
    rw [hn]
    refine inv_le_one_of_one_le₀ ?_
    rcases hx with h | h
    · exact h.1.trans ((le_abs_self _).trans (norm_snd_le x))
    · by_contra! hlt
      have : pyramidGauge x ≤ 3 := max_le
        (by nlinarith [norm_fst_le x, (le_abs_self x.2).trans (norm_snd_le x)])
        (by nlinarith [(neg_le_abs x.2).trans (norm_snd_le x)])
      exact absurd h (by show ¬R < _; linarith)
  have hy2le : y.2 ≤ 1 := (le_abs_self _).trans ((le_max_right _ _).trans hle)
  rcases hy2le.lt_or_eq with hZ | hZ
  · have hne : ‖y.1‖ ≠ 0 ∨ y.2 ≠ 0 := by
      by_contra! h
      exact smul_ne_zero hc.ne' hx0 (Prod.ext (norm_eq_zero.1 h.1) h.2)
    have := (removed_iff_slotFloor_lt hR (norm_nonneg _) hne hZ).1 key
    exact ⟨this.trans hZ, by linarith, by linarith⟩
  · have hs1 : max ‖y.1‖ |y.2| = 1 :=
      le_antisymm hle (le_max_of_le_right (by rw [hZ, abs_one]))
    rw [hs1, hZ] at key
    rcases key with ⟨-, h⟩ | h
    · have : slotFloor R ‖y.1‖ < 1 :=
        (slotFloor_lt_one_iff hR (norm_nonneg _)).2 (by linarith)
      exact ⟨this, by linarith, by linarith⟩
    · exfalso
      have : ‖y.1‖ ≤ 1 := (le_max_left _ _).trans hle
      rcases max_cases (2 * ‖y.1‖ + (1 : ℝ)) (-1) with ⟨he, -⟩ | ⟨he, -⟩ <;> rw [he] at h <;>
        linarith

/-- **The open set with the removed part and infinity goes onto the open set.** -/
theorem slotPush_mem_iff (hO : IsSlotted R O) (hR : 0 < R) (p : OnePoint ((ℝ × ℝ) × ℝ)) :
    slotPush R hR p ∈ OnePoint.some '' O ↔
      p ∈ OnePoint.some '' (O ∪ slotRemoved R) ∪ {∞} := by
  have hmem : ∀ x, OnePoint.some x ∈ OnePoint.some '' O ↔ x ∈ O := fun x =>
    OnePoint.coe_injective.mem_set_image
  induction p using OnePoint.rec with
  | infty =>
    refine iff_of_true ?_ (Or.inr rfl)
    have h1 : 1 < (slotColumns R hR 0).2 :=
      (one_lt_columnMap_iff hR (slotFloor_le_one _ _) _).2 (by
        simpa using slotFloor_zero hO.le_radius)
    obtain ⟨x, hx, -, -, hn⟩ := exists_coe_of_one_lt h1
    refine ⟨x, (hO.mem_iff x (by linarith)).2 ?_, ?_⟩
    · exact ((le_abs_self _).trans (norm_snd_le x)).trans_lt hn
    · exact hx.symm
  | coe x =>
    rw [union_singleton, mem_insert_iff, or_iff_right (OnePoint.coe_ne_infty x),
      OnePoint.coe_injective.mem_set_image]
    by_cases hy : x ≠ 0 ∧ (‖x‖ ^ 2)⁻¹ • x ∈ pushedSet R
    · obtain ⟨hx0, hy⟩ := hy
      rw [hO.removed_iff_of_pushed hx0 hy, slotPush_coe hR hx0]
      set y := slotColumns R hR ((‖x‖ ^ 2)⁻¹ • x) with hydef
      have hyp : y ∈ pushedSet R := (slotColumns_mem_pushedSet_iff hR _).2 hy
      refine Iff.trans ?_ (one_lt_columnMap_iff hR (slotFloor_le_one _ _) _)
      show _ ↔ 1 < y.2
      by_cases hy0 : y = 0
      · rw [hy0, show sphereInversion ↑(0 : (ℝ × ℝ) × ℝ) = ∞ from if_pos rfl]
        exact iff_of_false OnePoint.infty_notMem_image_coe (by norm_num)
      · rw [sphereInversion_coe hy0, hmem, hO.mem_iff_of_pushed
          (smul_ne_zero (inv_ne_zero (by positivity)) hy0) (by
            rw [norm_inversion hy0, smul_smul]; field_simp; rw [one_smul]; exact hyp)]
        rw [norm_inversion hy0, smul_smul]; field_simp; rw [one_smul]
    · rw [slotPush_eq_self hR (or_iff_not_imp_left.2 fun h h' => hy ⟨h, h'⟩), hmem,
        mem_union, or_iff_left fun h => hy (pushed_of_removed hO.le_radius h)]

/-- A removed point is pushed into the slot. -/
theorem slotPush_removed (hO : IsSlotted R O) (hR : 0 < R) {x : (ℝ × ℝ) × ℝ}
    (hx : x ∈ slotRemoved R) : ∃ y : (ℝ × ℝ) × ℝ, slotPush R hR x = ↑y ∧ ‖y‖ ≤ 1 := by
  obtain ⟨hx0, hy⟩ := pushed_of_removed hO.le_radius hx
  have h := (hO.removed_iff_of_pushed hx0 hy).1 (Or.inr hx)
  obtain ⟨y, hy', -, -, hn⟩ := exists_coe_of_one_lt
    (show 1 < (slotColumns R hR ((‖x‖ ^ 2)⁻¹ • x)).2 from
      (one_lt_columnMap_iff hR (slotFloor_le_one _ _) _).2 h)
  exact ⟨y, (slotPush_coe hR hx0).trans hy', hn.le⟩

/-- On the closure of the open set only points of the slot move. -/
theorem IsSlotted.eq_self_or_norm_le (hO : IsSlotted R O) (hR : 0 < R) {x : (ℝ × ℝ) × ℝ}
    (hx : x ∈ closure O) : slotPush R hR x = x ∨ ‖x‖ ≤ 1 := by
  by_cases h : x = 0 ∨ (‖x‖ ^ 2)⁻¹ • x ∉ pushedSet R
  · exact Or.inl (slotPush_eq_self hR h)
  push Not at h
  refine Or.inr (le_of_not_gt fun hlt => hO.notMem_closure h.1 h.2 ?_ hx)
  refine lt_of_le_of_lt ((le_abs_self _).trans (norm_snd_le ((‖x‖ ^ 2)⁻¹ • x))) ?_
  rw [norm_inversion h.1]
  exact inv_lt_one_of_one_lt₀ hlt

/-- A point of the closure of the open set that is not removed stays. -/
theorem IsSlotted.eq_self_of_mem_exterior (hO : IsSlotted R O) (hR : 0 < R) {x : (ℝ × ℝ) × ℝ}
    (hx : x ∈ closure O) (hx' : x ∈ slotExterior R O) : slotPush R hR x = x := by
  by_contra hne
  have h : x ≠ 0 ∧ (‖x‖ ^ 2)⁻¹ • x ∈ pushedSet R := by
    by_contra h
    exact hne (slotPush_eq_self hR (or_iff_not_imp_left.2 fun h0 h1 => h ⟨h0, h1⟩))
  refine hx' ((hO.removed_iff_of_pushed h.1 h.2).2 ?_)
  rcases lt_or_ge ((‖x‖ ^ 2)⁻¹ • x).2 1 with hZ | hZ
  · exact absurd hx (hO.notMem_closure h.1 h.2 hZ)
  · exact lt_of_lt_of_le h.2.1 hZ

end LowDimensionalTopology.Tower.Exteriors
