/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Spanning.Loops.Cuts
import Canon.Lemmas.RibbonDiagram.CouponDiagram

/-!
# The column over the sector of the loops

Outside the middles of the windows the neighbourhood of the loops lies over the sector, where one
column carries the legs of a coupon to arcs of constant radius and its square onto the square of
the coupon of the loops.

## Main definitions

* `ShortProofs.SurgeryHQFT.legBlend`: the sideways progress of both rows of legs.
* `ShortProofs.SurgeryHQFT.IsPortMap`: maps from the row of the ports to the places of the arcs.
* `ShortProofs.SurgeryHQFT.sectorColumn`: the column.

## Main results

* `ShortProofs.SurgeryHQFT.exists_isChartInto_sectorColumn`: the column is embedded.
* `ShortProofs.SurgeryHQFT.loopNear_cases`: windows and column cover the neighbourhood.
* `ShortProofs.SurgeryHQFT.sectorColumn_square`: the square of the coupon.
-/

open scoped ContDiff Topology
open Set Filter CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning RibbonGraphB
open FieldTheoryResults.SurgeryHQFT SkeinStructure.GraphBasis

noncomputable section

universe v u

namespace ShortProofs.SurgeryHQFT

/-- The sideways progress of the legs of a coupon at the height `t`, on both sides of its
square. -/
def legBlend (t : ℝ) : ℝ :=
  smoothStep (1 / 3) (2 / 3) (3 * t) * (1 - smoothStep (1 / 3) (2 / 3) (3 * t - 2))

/-- The place along a row that the legs carry to `y` at the height `t`. -/
def straightened (q : ℝ × ℝ) : ℝ :=
  (q.1 - legBlend q.2 / 4) / (1 - legBlend q.2 / 2)

/-- An increasing smooth map from the row of the ports `y` to the places on the coupon of the
loops, with some room beyond both ends. -/
structure IsPortMap (g : ℕ) (y : Fin g → ℝ) (τ : ℝ → ℝ) : Prop where
  /-- The map is smooth. -/
  smooth : ContDiff ℝ ∞ τ
  /-- The map increases. -/
  deriv_pos : ∀ u, 0 < deriv τ u
  /-- The room below. -/
  below : τ (-1 / 2) = -1 / (4 * (g : ℝ) - 1)
  /-- The left end. -/
  left : τ 0 = 0
  /-- The ports. -/
  port : ∀ i, τ (y i) = (4 * (i : ℕ) + 3 / 2) / (4 * (g : ℝ) - 1)
  /-- The right end. -/
  right : τ 1 = 1
  /-- The room above. -/
  above : τ (3 / 2) = 1 + 1 / (4 * (g : ℝ) - 1)

/-- An increasing smooth map through the angles of the column over the sector. -/
theorem exists_sectorAngle : ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
    φ (-1) = 1 / 2 * Real.pi ∧ φ (1 / 12) = 5 / 8 * Real.pi ∧ φ (2 / 9) = 43 / 64 * Real.pi ∧
      φ (1 / 3) = 3 / 4 * Real.pi ∧ φ (2 / 3) = 5 / 4 * Real.pi ∧
      φ (7 / 9) = 85 / 64 * Real.pi ∧ φ (11 / 12) = 11 / 8 * Real.pi ∧
        φ 2 = 3 / 2 * Real.pi := by
  have hpi := Real.pi_pos
  obtain ⟨φ, h₁, h₂, h₃, -⟩ := exists_strictMono_through
    ![-1, 1 / 12, 2 / 9, 1 / 3, 2 / 3, 7 / 9, 11 / 12, (2 : ℝ)]
    ![1 / 2 * Real.pi, 5 / 8 * Real.pi, 43 / 64 * Real.pi, 3 / 4 * Real.pi, 5 / 4 * Real.pi,
      85 / 64 * Real.pi, 11 / 8 * Real.pi, 3 / 2 * Real.pi]
    (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> simp <;> norm_num)
    (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> simp <;> linarith) one_pos
  exact ⟨φ, h₁, h₂, h₃ 0, h₃ 1, h₃ 2, h₃ 3, h₃ 4, h₃ 5, h₃ 6, h₃ 7⟩

/-- The angle along the column over the sector. -/
def sectorTurn : ℝ → ℝ :=
  exists_sectorAngle.choose

/-- The radius at a place of the column over the sector. -/
def sectorSpan (g : ℕ) (τ : ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  loopScale g ((4 * (g : ℝ) - 1) * τ (straightened q))

/-- The column over the sector. -/
def sectorColumn (g : ℕ) (τ : ℝ → ℝ) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  polarColumn g (sectorSpan g τ) sectorTurn

/-- The angle along the column is smooth. -/
theorem contDiff_sectorTurn : ContDiff ℝ ∞ sectorTurn :=
  exists_sectorAngle.choose_spec.1

/-- The angle along the column grows. -/
theorem deriv_sectorTurn_pos (t : ℝ) : 0 < deriv sectorTurn t :=
  exists_sectorAngle.choose_spec.2.1 t

/-- The angle along the column is strictly increasing. -/
theorem strictMono_sectorTurn : StrictMono sectorTurn :=
  strictMono_of_deriv_pos deriv_sectorTurn_pos

/-- The angles of the column. -/
theorem sectorTurn_values : sectorTurn (-1) = 1 / 2 * Real.pi ∧
    sectorTurn (1 / 12) = 5 / 8 * Real.pi ∧ sectorTurn (2 / 9) = 43 / 64 * Real.pi ∧
      sectorTurn (1 / 3) = 3 / 4 * Real.pi ∧ sectorTurn (2 / 3) = 5 / 4 * Real.pi ∧
      sectorTurn (7 / 9) = 85 / 64 * Real.pi ∧ sectorTurn (11 / 12) = 11 / 8 * Real.pi ∧
        sectorTurn 2 = 3 / 2 * Real.pi :=
  exists_sectorAngle.choose_spec.2.2

/-- The progress of the legs is smooth. -/
theorem contDiff_legBlend : ContDiff ℝ ∞ legBlend :=
  ((contDiff_smoothStep _ _).comp (contDiff_const.mul contDiff_id)).mul
    (contDiff_const.sub
      ((contDiff_smoothStep _ _).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))

/-- The progress of the legs is between none and all. -/
theorem legBlend_mem (t : ℝ) : legBlend t ∈ Icc (0 : ℝ) 1 := by
  have h₁ := smoothStep_nonneg (1 / 3) (2 / 3) (3 * t)
  have h₂ := smoothStep_le_one (1 / 3) (2 / 3) (3 * t)
  have h₃ := smoothStep_nonneg (1 / 3) (2 / 3) (3 * t - 2)
  have h₄ := smoothStep_le_one (1 / 3) (2 / 3) (3 * t - 2)
  exact ⟨mul_nonneg h₁ (by linarith), mul_le_one₀ h₂ (by linarith) (by linarith)⟩

/-- Near both faces the legs have not moved. -/
theorem legBlend_eq_zero {t : ℝ} (h : t ≤ 1 / 9 ∨ 8 / 9 ≤ t) : legBlend t = 0 := by
  rcases h with h | h
  · rw [legBlend, smoothStep_of_le (by norm_num) (by linarith), zero_mul]
  · rw [legBlend, smoothStep_of_ge (t := 3 * t - 2) (by norm_num) (by linarith), sub_self,
      mul_zero]

/-- Near the square the legs have all moved. -/
theorem legBlend_eq_one {t : ℝ} (h₀ : 2 / 9 ≤ t) (h₁ : t ≤ 7 / 9) : legBlend t = 1 := by
  rw [legBlend, smoothStep_of_ge (by norm_num) (by linarith),
    smoothStep_of_le (t := 3 * t - 2) (by norm_num) (by linarith)]
  norm_num

/-- The two rows of legs follow the progress. -/
theorem legBlend_leg (top : Bool) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 2) :
    legBlend ((if top then 2 / 3 else 0) + s / 3) = RibbonDiagramB.legStep top s := by
  cases top
  · simp only [legBlend, RibbonDiagramB.legStep, Bool.false_eq_true, if_false, zero_add]
    rw [smoothStep_of_le (t := 3 * (s / 3) - 2) (by norm_num) (by linarith [hs.2]),
      mul_div_cancel₀ s (by norm_num : (3 : ℝ) ≠ 0)]
    ring
  · simp only [legBlend, RibbonDiagramB.legStep, if_true]
    rw [smoothStep_of_ge (t := 3 * (2 / 3 + s / 3)) (by norm_num) (by linarith [hs.1]), one_mul,
      show 3 * (2 / 3 + s / 3) - 2 = s by ring]

/-- The straightened place is smooth. -/
theorem contDiff_straightened : ContDiff ℝ ∞ straightened := by
  have h := contDiff_legBlend
  refine (contDiff_fst.sub ((h.comp contDiff_snd).div_const 4)).div
    (contDiff_const.sub ((h.comp contDiff_snd).div_const 2)) fun q => ?_
  have := legBlend_mem q.2
  show (1 : ℝ) - legBlend q.2 / 2 ≠ 0
  exact (by linarith [this.2] : (0 : ℝ) < 1 - legBlend q.2 / 2).ne'

/-- Across the column the straightened place lies in the row with its room. -/
theorem straightened_mem {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    straightened (y, t) ∈ Icc (-1 / 2 : ℝ) (3 / 2) := by
  obtain ⟨h₀, h₁⟩ := legBlend_mem t
  simp only [straightened]
  rw [mem_Icc, le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)]
  constructor <;> nlinarith [hy.1, hy.2]

/-- The point over a place `y` of a leg. -/
theorem straightened_leg (y t : ℝ) : straightened (y + legBlend t * (1 / 4 - y / 2), t) = y := by
  obtain ⟨-, h₁⟩ := legBlend_mem t
  simp only [straightened]
  rw [div_eq_iff (by linarith)]
  ring

variable {g : ℕ} {y : Fin g → ℝ} {τ : ℝ → ℝ}

/-- There are maps from a row of ports to the places of the arcs. -/
theorem exists_isPortMap (hg : 0 < g) (hy : StrictMono y) (hy' : ∀ i, y i ∈ Ioo (0 : ℝ) 1) :
    ∃ τ, IsPortMap g y τ := by
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hw : (0 : ℝ) < 4 * g - 1 := by linarith
  let pick : (Fin g → ℝ) → ℝ → ℝ → ℝ → ℝ → Fin (g + 3 + 1) → ℝ := fun f a b c d j =>
    if (j : ℕ) = 0 then a else if (j : ℕ) = 1 then b else if h : (j : ℕ) - 2 < g then f ⟨j - 2, h⟩
      else if (j : ℕ) = g + 2 then c else d
  have mono : ∀ (f : Fin g → ℝ) (a b c d : ℝ), StrictMono f → a < b → (∀ i, f i ∈ Ioo b c) →
      c < d → StrictMono (pick f a b c d) := fun f a b c d hf hab hf' hcd => by
    have hb₀ := (hf' ⟨0, hg⟩).1
    have hc₀ := (hf' ⟨0, hg⟩).2
    intro i j hij
    have hij' : (i : ℕ) < j := hij
    have hj := j.2
    simp only [pick]
    split_ifs <;> first
      | omega
      | linarith
      | exact hf (Fin.mk_lt_mk.2 (by omega))
      | linarith [(hf' ⟨(i : ℕ) - 2, by omega⟩).2]
      | linarith [(hf' ⟨(j : ℕ) - 2, by omega⟩).1]
  have hb : (0 : ℝ) < 1 / (4 * g - 1) := by positivity
  have hf : StrictMono fun i : Fin g => (4 * (i : ℕ) + 3 / 2) / (4 * (g : ℝ) - 1) :=
    fun i j hij => by
      have : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
      exact (div_lt_div_iff_of_pos_right hw).2 (by linarith)
  have hin : ∀ i : Fin g, (4 * (i : ℕ) + 3 / 2) / (4 * (g : ℝ) - 1) ∈ Ioo (0 : ℝ) 1 := fun i => by
    have : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.2
    exact ⟨by positivity, (div_lt_one hw).2 (by linarith)⟩
  obtain ⟨τ, h₁, h₂, h₃, -⟩ := exists_strictMono_through (pick y (-1 / 2) 0 1 (3 / 2))
    (pick (fun i => (4 * (i : ℕ) + 3 / 2) / (4 * (g : ℝ) - 1)) (-1 / (4 * (g : ℝ) - 1)) 0 1
      (1 + 1 / (4 * (g : ℝ) - 1)))
    (mono y _ _ _ _ hy (by norm_num) hy' (by norm_num))
    (mono _ _ _ _ _ hf (by rw [neg_div]; linarith) hin (by linarith)) one_pos
  refine ⟨τ, h₁, h₂, ?_, ?_, fun i => ?_, ?_, ?_⟩
  · simpa [pick] using h₃ 0
  · simpa [pick] using h₃ ⟨1, by omega⟩
  · have := h₃ ⟨i + 2, by omega⟩
    simpa [pick, i.2] using this
  · have := h₃ ⟨g + 2, by omega⟩
    simpa [pick] using this
  · have := h₃ ⟨g + 3, by omega⟩
    simp only [pick] at this
    rwa [if_neg (by omega), if_neg (by omega), dif_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), dif_neg (by omega), if_neg (by omega)] at this

/-- Past the last step the scale is at the outer radius and a little more. -/
theorem loopScale_above (hg : 0 < g) :
    loopScale g (4 * (g : ℝ)) = outerRadius g + 1 / 20 := by
  obtain ⟨i, rfl⟩ : ∃ i, g = i + 1 := ⟨g - 1, by omega⟩
  rw [loopScale, Finset.sum_congr rfl (fun j hj => Real.smoothTransition.one_of_one_le ?_),
    Finset.sum_const, Finset.card_range, outerRadius]
  · simp
    ring
  · have : j < i := by simpa using hj
    have : (j : ℝ) + 1 ≤ i := by exact_mod_cast this
    push_cast
    linarith

/-- Before the first step the scale is at the inner radius less a little. -/
theorem loopScale_below : loopScale g (-1) = innerRadius - 1 / 20 := by
  rw [loopScale, Finset.sum_congr rfl (fun j _ => Real.smoothTransition.zero_of_nonpos ?_),
    Finset.sum_const, innerRadius]
  · simp
    ring
  · linarith [Nat.cast_nonneg (α := ℝ) j]

/-- The radii of the column over the sector. -/
theorem sectorSpan_mem (hg : 0 < g) (hτ : IsPortMap g y τ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (t : ℝ) :
    sectorSpan g τ (u, t) ∈ Icc (innerRadius - 1 / 20) (outerRadius g + 1 / 20) := by
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  obtain ⟨h₀, h₁⟩ := straightened_mem hu t
  have hm := (strictMono_of_deriv_pos hτ.deriv_pos).monotone
  have e₀ := hm h₀
  have e₁ := hm h₁
  rw [hτ.below, div_le_iff₀ (by linarith)] at e₀
  rw [hτ.above, one_add_div (by linarith), le_div_iff₀ (by linarith)] at e₁
  rw [sectorSpan, ← loopScale_below (g := g), ← loopScale_above hg]
  exact ⟨(strictMono_loopScale g).monotone (by linarith),
    (strictMono_loopScale g).monotone (by linarith)⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Limits.HasZeroMorphisms C]

/-- **The column over the sector is embedded.** -/
theorem exists_isChartInto_sectorColumn (hg : 0 < g) (hτ : IsPortMap g y τ) :
    ∃ U, IsChartInto (drawingSpace (loopModel (C := C) g)) column U (sectorColumn g τ) := by
  obtain ⟨h₁, -, -, -, -, -, -, h₂⟩ := sectorTurn_values
  have hw : (0 : ℝ) < 4 * g - 1 := by
    have : (1 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  refine exists_isChartInto_polarColumn ((contDiff_loopScale g).comp
      (contDiff_const.mul (hτ.smooth.comp contDiff_straightened))) (fun u t => ?_)
    contDiff_sectorTurn deriv_sectorTurn_pos (by rw [h₁, h₂]; linarith [Real.pi_pos])
    fun u hu t ht => ?_
  · have hden : 0 < 1 - legBlend t / 2 := by linarith [(legBlend_mem t).2]
    have hd : HasDerivAt (fun u => sectorSpan g τ (u, t))
        (deriv (loopScale g) ((4 * (g : ℝ) - 1) * τ (straightened (u, t))) *
          ((4 * (g : ℝ) - 1) *
            (deriv τ (straightened (u, t)) * (1 / (1 - legBlend t / 2))))) u := by
      refine HasDerivAt.comp u ((contDiff_loopScale g).differentiable (by simp) _).hasDerivAt
        (HasDerivAt.const_mul _ (HasDerivAt.comp u (hτ.smooth.differentiable (by simp) _).hasDerivAt
          ?_))
      exact ((hasDerivAt_id u).sub_const (legBlend t / 4)).div_const (1 - legBlend t / 2)
    rw [hd.deriv]
    exact mul_pos (deriv_loopScale_pos g _) (mul_pos hw
      (mul_pos (hτ.deriv_pos _) (one_div_pos.2 hden)))
  · obtain ⟨h₀, h₀'⟩ := sectorSpan_mem hg hτ hu t
    have t₁ := strictMono_sectorTurn.monotone ht.1
    have t₂ := strictMono_sectorTurn.monotone ht.2
    rw [h₁] at t₁
    rw [h₂] at t₂
    exact flat_of_sector ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩

/-- The square of the coupon goes onto the square of the coupon of the loops. -/
theorem sectorColumn_square (q : ℝ × ℝ) (hq : q ∈ unitSquare) :
    sectorColumn g τ (RibbonDiagramB.square q) = loopSquare g
      (τ q.1, (sectorTurn (1 / 3 + q.2 / 3) - 3 * Real.pi / 4) / (Real.pi / 2)) := by
  have h : legBlend (1 / 3 + q.2 / 3) = 1 :=
    legBlend_eq_one (by linarith [hq.2.1]) (by linarith [hq.2.2])
  have hpi := Real.pi_pos.ne'
  simp only [sectorColumn, polarColumn, sectorSpan, RibbonDiagramB.square, loopSquare,
    straightened, h]
  congr 1
  refine Prod.ext (by ring) (Prod.ext ?_ ?_)
  · show loopScale g _ = loopScale g _
    congr 3
    field_simp
    ring
  · show _ = _
    field_simp
    ring

/-- **The neighbourhood outside the middles of the windows is over the square of the coupon,
widened by the blend of the legs.** -/
theorem loopNear_cases (hg : 0 < g) (hτ : IsPortMap g y τ) {p : ℝ × ℝ × ℝ} (hp : p ∈ loopNear g) :
    (∃ i < g, p ∈ windowColumn g i '' overSquare midHeights) ∨
      ∃ q : ℝ × ℝ × ℝ, (q.1, q.2.1) ∈ openSquare ∧ q.2.2 ∈ Ioo (2 / 9 : ℝ) (7 / 9) ∧
        sectorColumn g τ q = p := by
  obtain ⟨⟨z, r, φ⟩, ⟨hz, hr⟩, rfl⟩ := hp
  have hH := sheetHeight_pos g
  have hpi := Real.pi_pos
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  simp only [abs_lt] at hz
  set m := toIcoDiv (show (0 : ℝ) < 2 * Real.pi by positivity) (-(11 / 16 * Real.pi)) φ with hm
  have hmem : φ - m • (2 * Real.pi) ∈
      Ico (-(11 / 16 * Real.pi)) (-(11 / 16 * Real.pi) + 2 * Real.pi) :=
    toIcoMod_mem_Ico _ _ _
  set φ' := φ - m • (2 * Real.pi) with hφ'
  have hturn : φ' = φ + (-m : ℤ) * (2 * Real.pi) := by
    rw [hφ', zsmul_eq_mul]
    push_cast
    ring
  have hr₀ : 0 < r := radius_pos (g := g) (p := (z, r, φ)) ⟨abs_lt.2 hz, hr⟩
  have heq : loopPlace g (z, r, φ) = loopPlace g (z, r, φ') :=
    ((loopPlace_eq_iff (p := (z, r, φ')) (q := (z, r, φ)) hr₀ hr₀).2 ⟨rfl, rfl, -m, hturn⟩).symm
  have hmid : φ' ∈ Ioo (11 / 16 * Real.pi) (21 / 16 * Real.pi) →
      r ∈ Ioo (innerRadius - 1 / 20) (outerRadius g + 1 / 20) →
      ∃ q : ℝ × ℝ × ℝ, (q.1, q.2.1) ∈ openSquare ∧ q.2.2 ∈ Ioo (2 / 9 : ℝ) (7 / 9) ∧
        sectorColumn g τ q = loopPlace g (z, r, φ) := by
    intro hφ hrr
    obtain ⟨-, -, v₁, -, -, v₂, -, -⟩ := sectorTurn_values
    have hw₀ : 4 * (g : ℝ) - 1 ≠ 0 := by linarith
    obtain ⟨t, ht, hte⟩ := intermediate_value_Ioo (show (2 / 9 : ℝ) ≤ 7 / 9 by norm_num)
      contDiff_sectorTurn.continuous.continuousOn
      (show φ' ∈ Ioo (sectorTurn (2 / 9)) (sectorTurn (7 / 9)) by
        rw [v₁, v₂]
        constructor <;> linarith [hφ.1, hφ.2])
    have e₀ : loopScale g ((4 * (g : ℝ) - 1) * τ (-1 / 2)) = innerRadius - 1 / 20 := by
      rw [hτ.below, mul_div_cancel₀ _ hw₀, loopScale_below]
    have e₁ : loopScale g ((4 * (g : ℝ) - 1) * τ (3 / 2)) = outerRadius g + 1 / 20 := by
      rw [hτ.above, mul_add, mul_one, mul_div_cancel₀ _ hw₀, sub_add_cancel,
        loopScale_above hg]
    obtain ⟨w, hw, hwe⟩ := intermediate_value_Ioo (show (-1 / 2 : ℝ) ≤ 3 / 2 by norm_num)
      ((contDiff_loopScale g).continuous.comp
        (continuous_const.mul hτ.smooth.continuous)).continuousOn
      (show r ∈ Ioo (loopScale g ((4 * (g : ℝ) - 1) * τ (-1 / 2)))
        (loopScale g ((4 * (g : ℝ) - 1) * τ (3 / 2))) by rwa [e₀, e₁])
    refine ⟨(z / sheetHeight g + 1 / 2, 1 / 4 + w / 2, t), ⟨⟨?_, ?_⟩, ?_, ?_⟩, ht, ?_⟩
    · rw [← sub_lt_iff_lt_add, lt_div_iff₀ hH]
      linarith
    · rw [div_add_div _ _ hH.ne' (by norm_num), div_lt_one (by positivity)]
      linarith
    · linarith [hw.1]
    · linarith [hw.2]
    · rw [heq, sectorColumn, polarColumn]
      simp only [sectorSpan, straightened, legBlend_eq_one ht.1.le ht.2.le, hte]
      simp only [Function.comp_apply, Pi.mul_apply] at hwe
      rw [show (1 / 4 + w / 2 - 1 / 4) / (1 - 1 / 2) = w by ring, hwe,
        show sheetHeight g / 2 * (2 * (z / sheetHeight g + 1 / 2) - 1) = z by field_simp; ring]
  rcases hr with ⟨i, hi, hri⟩ | ⟨hr', hφs⟩
  · rcases le_or_gt φ' (11 / 16 * Real.pi) with hle | hlt
    · obtain ⟨-, v₁, v₂, -⟩ := windowTurn_values
      obtain ⟨t, ht, hte⟩ := intermediate_value_Icc (show (3 / 8 : ℝ) ≤ 5 / 8 by norm_num)
        contDiff_windowTurn.continuous.continuousOn
        (show φ' ∈ Icc (windowTurn (3 / 8)) (windowTurn (5 / 8)) by
          rw [v₁, v₂]
          exact ⟨hmem.1, hle⟩)
      rw [abs_lt] at hri
      refine Or.inl ⟨i, hi, (z / sheetHeight g + 1 / 2, (r - loopRadius i) * 15 + 1 / 2, t),
        ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ht⟩, ?_⟩
      · rw [← sub_le_iff_le_add, le_div_iff₀ hH]
        linarith
      · rw [div_add_div _ _ hH.ne' (by norm_num), div_le_one (by positivity)]
        linarith
      · linarith
      · linarith
      · rw [heq, windowColumn, polarColumn]
        simp only [windowSpan, hte]
        rw [show sheetHeight g / 2 * (2 * (z / sheetHeight g + 1 / 2) - 1) = z by
            field_simp; ring,
          show loopRadius i + ((r - loopRadius i) * 15 + 1 / 2 - 1 / 2) / 15 = r by ring]
    · refine Or.inr (hmid ⟨hlt, by linarith [hmem.2]⟩ ?_)
      have := loopRadius_mem hi
      rw [abs_lt] at hri
      constructor <;> linarith [this.1, this.2]
  · refine Or.inr (hmid ?_ ⟨by linarith [hr'.1], by linarith [hr'.2]⟩)
    have hm0 : (m : ℤ) = 0 := by
      simp only [hturn] at hmem
      push_cast at hmem
      have h₁ : (m : ℝ) < 1 := by nlinarith [hmem.1, hmem.2, hφs.1, hφs.2]
      have h₂ : (-1 : ℝ) < m := by nlinarith [hmem.1, hmem.2, hφs.1, hφs.2]
      have h₁' : m < 1 := by exact_mod_cast h₁
      have h₂' : -1 < m := by exact_mod_cast h₂
      omega
    rw [hturn, hm0]
    constructor <;> push_cast <;> linarith [hφs.1, hφs.2]

end ShortProofs.SurgeryHQFT

end
