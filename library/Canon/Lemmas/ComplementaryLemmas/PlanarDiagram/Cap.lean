/-
The planar diagram of a disc.
-/
import Canon.Geometry.Manifold.Bordism.PlanarDiagram.Framed
import Canon.Lemmas.ComplementaryLemmas.PlanarDiagram.MorseForm
import Canon.Lemmas.Geometry.Manifold.PlanarDiagramExamples

/-!
# The planar diagram of a disc

A disc lies over the square `I²` with one 2D Morse point: its boundary circle lies over the bottom
edge, and its graphic is an arch `y₁ = 1/2 - 8(y₀ - 1/2)²`, two fold arms that meet at the top
`(1/2, 1/2)`.  There are two sheets under the arch and none outside it.

## Main definitions

* `ComplementaryLemmas.Cap.graphic`: the graphic, with the Morse point of index `(-1, -1)` and arms of the
  indices `1` (on the left) and `-1` (on the right).
* `ComplementaryLemmas.Cap.sideEquiv`: the two components of the square without the arch.
* `ComplementaryLemmas.Cap.sheetData2D`: the sheet data, with the square as the one chart.
* `ComplementaryLemmas.Cap.diagram`, `ComplementaryLemmas.Cap.orientedDiagram`: the planar diagram with a given
  chambering graph, and its orientation.

## Main result

* `ComplementaryLemmas.Cap.isBoundaryAdapted`: the diagram is adapted to the boundary of the square.
-/

open Set Filter GenericMap GenericMap.FoldLine
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.Cap

/-! ### The arch -/

/-- The height of the arch over the abscissa `x`. -/
def arch (x : ℝ) : ℝ := 1 / 2 - 8 * (x - 1 / 2) ^ 2

/-- The arch is at most half as high as the square. -/
theorem arch_le (x : ℝ) : arch x ≤ 1 / 2 := by
  unfold arch
  nlinarith [sq_nonneg (x - 1 / 2)]

/-- The height of the arch is smooth. -/
theorem contDiff_arch : ContDiff ℝ ∞ arch := by
  unfold arch
  fun_prop

/-- The derivative of the height of the arch. -/
theorem hasDerivAt_arch (x : ℝ) : HasDerivAt arch (-16 * (x - 1 / 2)) x := by
  have h := ((((hasDerivAt_id x).sub_const (1 / 2)).fun_pow 2).const_mul 8).const_sub (1 / 2)
  refine h.congr_deriv ?_
  simp only [id, Nat.cast_ofNat]
  ring

/-- The sides of an arm of the arch: the right one for `true`, the left one for `false`. -/
def armSide (b : Bool) : Set (Fin 2 → ℝ) := {y | if b then 1 / 2 < y 0 else y 0 < 1 / 2}

/-- The right arm (`true`) and the left arm (`false`) of the arch, without the top. -/
def arm (b : Bool) : Set (Fin 2 → ℝ) := {y | y 1 = arch (y 0)} ∩ armSide b ∩ Icc 0 1

/-- The top of the arch. -/
def top : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- The fold index of an arm: `-1` on the right and `1` on the left. -/
def foldSign (b : Bool) : ℤˣ := if b then -1 else 1

/-- The abscissae of the points of an arm. -/
def armInterval (b : Bool) : Set ℝ := if b then Ioc (1 / 2) (3 / 4) else Ico (1 / 4) (1 / 2)

/-- A point of the plane is in the square if its coordinates are between `0` and `1`. -/
theorem mem_square {y : Fin 2 → ℝ} :
    y ∈ Icc (0 : Fin 2 → ℝ) 1 ↔ (0 ≤ y 0 ∧ y 0 ≤ 1) ∧ 0 ≤ y 1 ∧ y 1 ≤ 1 := by
  rw [mem_Icc, Pi.le_def, Pi.le_def, Fin.forall_fin_two, Fin.forall_fin_two]
  simp only [Pi.zero_apply, Pi.one_apply]
  tauto

/-- An arm is the graph of the height over its abscissae. -/
theorem arm_eq_image (b : Bool) : arm b = (fun t => ![t, arch t]) '' armInterval b := by
  ext y
  constructor
  · rintro ⟨⟨h1, hs⟩, hy⟩
    have hy' := mem_square.1 hy
    have h1' : y 1 = arch (y 0) := h1
    have h2 : 8 * (y 0 - 1 / 2) ^ 2 ≤ 1 / 2 := by
      have h3 := hy'.2.1
      rw [h1'] at h3
      unfold arch at h3
      linarith
    refine ⟨y 0, ?_, ?_⟩
    · cases b
      · have hs' : y 0 < 1 / 2 := hs
        exact ⟨by nlinarith, hs'⟩
      · have hs' : 1 / 2 < y 0 := hs
        exact ⟨hs', by nlinarith⟩
    · ext i
      fin_cases i
      · rfl
      · exact h1'.symm
  · rintro ⟨t, ht, rfl⟩
    have ht' : 1 / 4 ≤ t ∧ t ≤ 3 / 4 := by
      cases b
      · exact ⟨ht.1, ht.2.le.trans (by norm_num)⟩
      · exact ⟨le_trans (by norm_num) ht.1.le, ht.2⟩
    refine ⟨⟨rfl, ?_⟩, mem_square.2 ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
    · cases b
      · exact ht.2
      · exact ht.1
    · show 0 ≤ t
      linarith
    · show t ≤ 1
      linarith
    · show 0 ≤ arch t
      unfold arch
      nlinarith
    · show arch t ≤ 1
      linarith [arch_le t]

/-- An arm is connected. -/
theorem isPreconnected_arm (b : Bool) : IsPreconnected (arm b) := by
  rw [arm_eq_image]
  have hc : Continuous fun t : ℝ => (![t, arch t] : Fin 2 → ℝ) :=
    continuous_pi fun i => by
      fin_cases i
      · exact continuous_id
      · exact contDiff_arch.continuous
  refine IsPreconnected.image ?_ _ hc.continuousOn
  cases b
  · exact isPreconnected_Ico
  · exact isPreconnected_Ioc

/-- The side of an arm is open. -/
theorem isOpen_armSide (b : Bool) : IsOpen (armSide b) := by
  cases b
  · exact isOpen_lt (continuous_apply 0) continuous_const
  · exact isOpen_lt continuous_const (continuous_apply 0)

/-- The arms are disjoint. -/
theorem disjoint_arm {b b' : Bool} (h : b ≠ b') : Disjoint (arm b) (arm b') := by
  refine disjoint_left.2 fun y hy hy' => ?_
  have h1 := hy.1.2
  have h2 := hy'.1.2
  cases b <;> cases b'
  · exact h rfl
  · exact lt_asymm (show y 0 < 1 / 2 from h1) h2
  · exact lt_asymm (show 1 / 2 < y 0 from h1) h2
  · exact h rfl

/-- The top is on no arm. -/
theorem top_notMem_arm (b : Bool) : top ∉ arm b := fun h => by
  have h1 := h.1.2
  cases b
  · exact lt_irrefl (1 / 2 : ℝ) h1
  · exact lt_irrefl (1 / 2 : ℝ) h1

/-- The top is in the square. -/
theorem top_mem : top ∈ Icc (0 : Fin 2 → ℝ) 1 :=
  mem_square.2 ⟨⟨by norm_num [top], by norm_num [top]⟩, by norm_num [top], by norm_num [top]⟩

/-- A point of the arch is on an arm or the top. -/
theorem mem_arm_or_eq_top {y : Fin 2 → ℝ} (h : y 1 = arch (y 0)) (hy : y ∈ Icc (0 : Fin 2 → ℝ) 1) :
    (∃ b, y ∈ arm b) ∨ y = top := by
  rcases lt_trichotomy (y 0) (1 / 2) with h0 | h0 | h0
  · exact Or.inl ⟨false, ⟨h, h0⟩, hy⟩
  · right
    ext i
    fin_cases i
    · exact h0
    · show y 1 = 1 / 2
      rw [h, h0]
      norm_num [arch]
  · exact Or.inl ⟨true, ⟨h, h0⟩, hy⟩

/-- Near its points an arm is a smooth graph over the height. -/
theorem isLocalGraph_arm (b : Bool) (p : Fin 2 → ℝ) (hp : p ∈ arm b) :
    ∃ g : ℝ → ℝ, ContDiffAt ℝ ∞ g (p 1) ∧
      ∃ U ∈ 𝓝 p, arm b ∩ U = {q | q 0 = g (q 1)} ∩ U ∩ Icc 0 1 := by
  have hp1 : p 1 < 1 / 2 := by
    have h1 : p 1 = arch (p 0) := hp.1.1
    have h0 : p 0 ≠ 1 / 2 := by
      have h2 := hp.1.2
      cases b
      · exact ne_of_lt h2
      · exact ne_of_gt h2
    have h3 : 0 < (p 0 - 1 / 2) ^ 2 := by
      have := sub_ne_zero.2 h0
      positivity
    rw [h1]
    unfold arch
    linarith
  let s : ℝ := if b then 1 else -1
  have hs : s ^ 2 = 1 := by cases b <;> norm_num [s]
  refine ⟨fun t => 1 / 2 + s * √((1 / 2 - t) / 8), ?_, {q | q 1 < 1 / 2} ∩ armSide b, ?_, ?_⟩
  · refine contDiffAt_const.add (contDiffAt_const.mul (ContDiffAt.sqrt (by fun_prop) ?_))
    have : 0 < (1 / 2 - p 1) / 8 := by linarith
    exact this.ne'
  · exact ((isOpen_lt (continuous_apply 1) continuous_const).inter (isOpen_armSide b)).mem_nhds
      ⟨hp1, hp.1.2⟩
  · ext q
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      refine ⟨⟨?_, h4⟩, h3⟩
      have h1' : q 1 = arch (q 0) := h1
      have h5 : (1 / 2 - q 1) / 8 = (s * (q 0 - 1 / 2)) ^ 2 := by
        rw [h1', mul_pow, hs]
        unfold arch
        ring
      have h6 : 0 ≤ s * (q 0 - 1 / 2) := by
        cases b
        · have h2' : q 0 < 1 / 2 := h2
          show 0 ≤ -1 * (q 0 - 1 / 2)
          linarith
        · have h2' : 1 / 2 < q 0 := h2
          show 0 ≤ 1 * (q 0 - 1 / 2)
          linarith
      show q 0 = 1 / 2 + s * √((1 / 2 - q 1) / 8)
      rw [h5, Real.sqrt_sq h6]
      linear_combination (-(q 0 - 1 / 2)) * hs
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨⟨?_, h2.2⟩, h3⟩, h2⟩
      have h1' : q 0 = 1 / 2 + s * √((1 / 2 - q 1) / 8) := h1
      have h4 : q 1 < 1 / 2 := h2.1
      have h5 : √((1 / 2 - q 1) / 8) ^ 2 = (1 / 2 - q 1) / 8 := Real.sq_sqrt (by linarith)
      show q 1 = arch (q 0)
      unfold arch
      rw [h1']
      linear_combination (8 * √((1 / 2 - q 1) / 8) ^ 2) * hs + 8 * h5

/-- The closure of an arm adds at most the top. -/
theorem closure_arm_subset (b : Bool) : closure (arm b) ∩ Icc 0 1 ⊆ arm b ∪ {top} := by
  rintro y ⟨hy, hyX⟩
  have hcl : closure (arm b) ⊆ {y | y 1 = arch (y 0)} ∩
      {y | if b then 1 / 2 ≤ y 0 else y 0 ≤ 1 / 2} := by
    refine closure_minimal (fun y hy => ⟨hy.1.1, ?_⟩) (IsClosed.inter ?_ ?_)
    · cases b
      · exact le_of_lt (show y 0 < 1 / 2 from hy.1.2)
      · exact le_of_lt (show 1 / 2 < y 0 from hy.1.2)
    · exact isClosed_eq (continuous_apply 1) (contDiff_arch.continuous.comp (continuous_apply 0))
    · cases b
      · exact isClosed_le (continuous_apply 0) continuous_const
      · exact isClosed_le continuous_const (continuous_apply 0)
  obtain ⟨h1, h2⟩ := hcl hy
  rcases mem_arm_or_eq_top h1 hyX with ⟨b', hb'⟩ | h
  · left
    by_cases hbb : b' = b
    · rwa [← hbb]
    · exfalso
      have h3 := hb'.1.2
      cases b <;> cases b'
      · exact hbb rfl
      · exact absurd (show 1 / 2 < y 0 from h3) (not_lt.2 h2)
      · exact absurd (show y 0 < 1 / 2 from h3) (not_lt.2 h2)
      · exact hbb rfl
  · exact Or.inr h

/-! ### The chart at the top -/

/-- The centre of the chart: the top of the arch. -/
def centre : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]

/-- The scaling of the first two coordinates by `8`. -/
def scale : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearEquiv.piCongrRight fun i => ContinuousLinearEquiv.unitsEquivAut ℝ
    (![Units.mk0 8 (by norm_num), Units.mk0 8 (by norm_num), 1] i : ℝˣ)

/-- The coordinates `(8(y₀ - 1/2), 8(y₁ - 1/2), y₂)` centred at the top of the arch. -/
def chart (y : Fin 3 → ℝ) : Fin 3 → ℝ := scale (y - centre)

/-- The coordinates of a point in the chart. -/
theorem chart_apply (y : Fin 3 → ℝ) : chart y = ![8 * (y 0 - 1 / 2), 8 * (y 1 - 1 / 2), y 2] := by
  ext i
  fin_cases i
  · show (y 0 - 1 / 2) * 8 = 8 * (y 0 - 1 / 2)
    ring
  · show (y 1 - 1 / 2) * 8 = 8 * (y 1 - 1 / 2)
    ring
  · show (y 2 - 0) * 1 = y 2
    ring

/-- The derivative of the chart is the scaling. -/
theorem hasFDerivAt_chart (y : Fin 3 → ℝ) :
    HasFDerivAt chart (scale : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) y :=
  ((scale : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)).hasFDerivAt).comp y ((hasFDerivAt_id y).sub_const centre)

/-- The chart is smooth. -/
theorem contDiff_chart : ContDiff ℝ ∞ chart :=
  scale.contDiff.comp (contDiff_id.sub contDiff_const)

/-- The chart is injective. -/
theorem injective_chart : Function.Injective chart := fun _ _ h =>
  sub_left_injective (scale.injective h)

/-- The chart is a flag chart at the top of the arch. -/
theorem isFlagChartAt_chart : IsFlagChartAt chart centre where
  contDiffOn := ⟨univ, univ_mem, contDiff_chart.contDiffOn⟩
  hasFDerivAt := ⟨scale, hasFDerivAt_chart centre⟩
  comp_two y y' h := by rw [chart_apply, chart_apply]; exact h
  comp_one y y' h _ := by
    rw [chart_apply, chart_apply]
    show 8 * (y 1 - 1 / 2) = 8 * (y' 1 - 1 / 2)
    rw [h]
  pos i := by
    rw [(hasFDerivAt_chart centre).fderiv]
    fin_cases i <;> simp [scale]

/-- The chart is centred at the top of the arch. -/
theorem chart_centre : chart centre = 0 := by
  rw [chart, sub_self, map_zero]

/-- The normal form at the top of the arch. -/
theorem normalForm_top : SingularityType.morse2D.normalForm ((-1, -1) : ℤˣ × ℤˣ) =
    MorseForm.morseF (-1) (-1) := by
  rw [MorseForm.normalForm_morse2D]
  simp

/-- In the chart the graphic of the normal form is the arch. -/
theorem chart_mem_graphic_iff (y : Fin 3 → ℝ) :
    chart y ∈ Manifold.graphic 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (MorseForm.morseF (-1) (-1)) ↔
      y 1 = arch (y 0) := by
  rw [MorseForm.graphic_morseF (by norm_num), chart_apply]
  show 8 * (y 1 - 1 / 2) = -1 * (8 * (y 0 - 1 / 2)) ^ 2 ↔ _
  unfold arch
  constructor <;> intro h <;> linarith

/-- In the chart the fold graphic of index `ε` of the normal form is the arm of index `ε`. -/
theorem chart_mem_foldGraphic_iff (ε : ℤˣ) (y : Fin 3 → ℝ) :
    chart y ∈ foldGraphic (MorseForm.morseF (-1) (-1)) ε ↔
      y 1 = arch (y 0) ∧ 0 < ((ε : ℤ) : ℝ) * (1 / 2 - y 0) := by
  rw [MorseForm.foldGraphic_morseF (by norm_num) (by norm_num), chart_apply]
  show (8 * (y 1 - 1 / 2) = -1 * (8 * (y 0 - 1 / 2)) ^ 2 ∧
    0 < -(((ε : ℤ) : ℝ) * -1 * -1 * (8 * (y 0 - 1 / 2)))) ↔ _
  unfold arch
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-! ### The graphic -/

/-- The arms of index `ε`, cut out by equations. -/
theorem mem_iUnion_arm_iff (ε : ℤˣ) (y : Fin 2 → ℝ) :
    y ∈ (⋃ (b) (_ : foldSign b = ε), arm b) ↔
      (y 1 = arch (y 0) ∧ 0 < ((ε : ℤ) : ℝ) * (1 / 2 - y 0)) ∧ y ∈ Icc (0 : Fin 2 → ℝ) 1 := by
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨b, rfl, ⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, ?_⟩, h3⟩
    cases b
    · have h2' : y 0 < 1 / 2 := h2
      simp only [foldSign, Bool.false_eq_true, if_false, Units.val_one, Int.cast_one]
      linarith
    · have h2' : 1 / 2 < y 0 := h2
      simp only [foldSign, if_true, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      linarith
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rcases Int.units_eq_one_or ε with rfl | rfl
    · refine ⟨false, rfl, ⟨h1, ?_⟩, h3⟩
      simp only [Units.val_one, Int.cast_one] at h2
      show y 0 < 1 / 2
      linarith
    · refine ⟨true, rfl, ⟨h1, ?_⟩, h3⟩
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h2
      show 1 / 2 < y 0
      linarith

/-- The two arms and the top make up the arch. -/
theorem iUnion_arm_union_top :
    (⋃ b, arm b) ∪ {top} = {y | y 1 = arch (y 0)} ∩ Icc (0 : Fin 2 → ℝ) 1 := by
  ext y
  simp only [mem_union, mem_iUnion, mem_singleton_iff]
  constructor
  · rintro (⟨b, hb⟩ | rfl)
    · exact ⟨hb.1.1, hb.2⟩
    · exact ⟨by norm_num [top, arch], top_mem⟩
  · rintro ⟨h1, h2⟩
    exact mem_arm_or_eq_top h1 h2

/-- The graphic of the disc: an arch with one 2D Morse point, its top, of index `(-1, -1)`. -/
def graphic : Graphic2D (Icc (0 : Fin 2 → ℝ) 1) where
  Curve := Bool
  curve := arm
  foldIndex := foldSign
  morse := {top}
  morseIndex := fun _ => ((-1, -1) : ℤˣ × ℤˣ)
  cusp := ∅
  cuspIndex := fun p => (Finset.notMem_empty _ p.2).elim
  subset := by
    rw [Finset.coe_singleton, Finset.coe_empty, union_empty, iUnion_arm_union_top]
    exact inter_subset_right
  isPreconnected := isPreconnected_arm
  isLocalGraph := isLocalGraph_arm
  closure_subset := fun c => by
    rw [Finset.coe_singleton, Finset.coe_empty, union_empty]
    exact closure_arm_subset c
  disjoint := fun c => by
    rw [Finset.coe_singleton, Finset.coe_empty, union_empty]
    exact disjoint_singleton_right.2 (top_notMem_arm c)
  disjoint_morse_cusp := by simp
  transverse := fun c c' h p hp => (disjoint_left.1 (disjoint_arm h) hp.1 hp.2).elim
  no_triple := fun c p _ => by
    have := Fintype.card_le_of_embedding c
    simp at this
  morse_model := fun p => by
    have hp : p.1 = top := Finset.mem_singleton.1 p.2
    have hc : ![p.1 0, p.1 1, 0] = centre := by
      rw [hp]
      rfl
    rw [hc, normalForm_top]
    refine ⟨chart, isFlagChartAt_chart, chart_centre, univ, univ_mem, ?_, fun ε => ?_⟩
    · rw [Finset.coe_singleton, Finset.coe_empty, union_empty, iUnion_arm_union_top]
      ext y
      simp only [inter_univ, mem_inter_iff, mem_preimage, chart_mem_graphic_iff]
      exact ⟨fun h => ⟨h.1.1.1, h.2⟩, fun h => ⟨⟨⟨h.1, h.2.1⟩, mem_univ _⟩, h.2⟩⟩
    · ext y
      simp only [inter_univ, mem_inter_iff, mem_preimage, chart_mem_foldGraphic_iff]
      refine ⟨fun h => ⟨((mem_iUnion_arm_iff ε _).1 h.1.1).1, h.2⟩,
        fun h => ⟨⟨?_, mem_univ _⟩, h.2⟩⟩
      exact (mem_iUnion_arm_iff ε _).2 ⟨h.1, h.2.1⟩
  cusp_model := fun p => (Finset.notMem_empty _ p.2).elim

/-- The locus of the graphic is the arch. -/
theorem graphic_locus : graphic.locus = {y | y 1 = arch (y 0)} ∩ Icc (0 : Fin 2 → ℝ) 1 := by
  rw [← iUnion_arm_union_top]
  show (⋃ b, arm b) ∪ ↑({top} : Finset (Fin 2 → ℝ)) ∪ ↑(∅ : Finset (Fin 2 → ℝ)) = _
  rw [Finset.coe_singleton, Finset.coe_empty, union_empty]

/-- The fold locus of index `ε` is the arm of index `ε`. -/
theorem mem_graphic_foldLocus_iff (ε : ℤˣ) (y : Fin 2 → ℝ) : y ∈ graphic.foldLocus ε ↔
    (y 1 = arch (y 0) ∧ 0 < ((ε : ℤ) : ℝ) * (1 / 2 - y 0)) ∧ y ∈ Icc (0 : Fin 2 → ℝ) 1 :=
  mem_iUnion_arm_iff ε y

/-- The smooth part of an arm is the arm. -/
theorem graphic_smoothFold (c : Bool) : graphic.smoothFold c = arm c := by
  show arm c \ (⋃ (c') (_ : c' ≠ c), arm c') = arm c
  refine sdiff_eq_left.2 ?_
  simp only [disjoint_iUnion_right]
  exact fun c' h => disjoint_arm (Ne.symm h)

/-- The square is a chart of fold type of the graphic. -/
theorem graphic_kindIn : graphic.kindIn (Icc 0 1) = .folds 1 := by
  classical
  unfold Graphic2D.kindIn
  rw [if_neg, if_neg, if_pos]
  · exact ⟨top, top_mem, by rw [graphic_locus]; exact ⟨by norm_num [top, arch], top_mem⟩⟩
  · rintro ⟨c, c', h, y, -, hy⟩
    exact disjoint_left.1 (disjoint_arm h) hy.1 hy.2
  · simp [graphic]

/-! ### The two components of the complement of the arch -/

/-- The part of the square under the arch (`true`) or outside it (`false`). -/
def part (b : Bool) : Set (Fin 2 → ℝ) :=
  Icc 0 1 ∩ if b then {q | q 1 < arch (q 0)} else {q | arch (q 0) < q 1}

/-- The part under the arch is convex. -/
theorem convex_part_true : Convex ℝ (part true) := by
  refine (convex_Icc 0 1).inter fun x hx y hy a b ha hb hab => ?_
  have hx' : x 1 < arch (x 0) := hx
  have hy' : y 1 < arch (y 0) := hy
  show a * x 1 + b * y 1 < arch (a * x 0 + b * y 0)
  have h1 : arch (a * x 0 + b * y 0) =
      a * arch (x 0) + b * arch (y 0) + 8 * (a * b * (x 0 - y 0) ^ 2) := by
    obtain rfl : b = 1 - a := by linarith
    unfold arch
    ring
  have h2 : 0 ≤ a * b * (x 0 - y 0) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  rw [h1]
  rcases ha.eq_or_lt with rfl | ha'
  · obtain rfl : b = 1 := by linarith
    linarith
  · have h3 := mul_lt_mul_of_pos_left hx' ha'
    have h4 := mul_le_mul_of_nonneg_left hy'.le hb
    linarith

/-- The two parts of the square without the arch are connected. -/
theorem isPreconnected_part (b : Bool) : IsPreconnected (part b) := by
  cases b
  · -- go up to the top edge of the square, then along it
    refine isPreconnected_of_forall ![1 / 2, 1] fun y hy => ?_
    have hyX := mem_square.1 hy.1
    have hy' : arch (y 0) < y 1 := hy.2
    refine ⟨segment ℝ ![1 / 2, 1] ![y 0, 1] ∪ segment ℝ ![y 0, 1] y, ?_,
      Or.inl (left_mem_segment ℝ _ _), Or.inr (right_mem_segment ℝ _ _),
      (convex_segment _ _).isPreconnected.union ![y 0, 1] (right_mem_segment ℝ _ _)
        (left_mem_segment ℝ _ _) (convex_segment _ _).isPreconnected⟩
    rintro _ (⟨a, b, ha, hb, hab, rfl⟩ | ⟨a, b, ha, hb, hab, rfl⟩)
    · have h0 : (a • ![1 / 2, 1] + b • ![y 0, 1] : Fin 2 → ℝ) 0 = a * (1 / 2) + b * y 0 := rfl
      have h1 : (a • ![1 / 2, 1] + b • ![y 0, 1] : Fin 2 → ℝ) 1 = 1 :=
        (show _ = a * 1 + b * 1 from rfl).trans (by linarith)
      refine ⟨mem_square.2 ?_, ?_⟩
      · rw [h0, h1]
        refine ⟨⟨by nlinarith, by nlinarith⟩, by norm_num, le_rfl⟩
      · show arch _ < _
        rw [h1]
        linarith [arch_le ((a • ![1 / 2, 1] + b • ![y 0, 1] : Fin 2 → ℝ) 0)]
    · have h0 : (a • ![y 0, 1] + b • y : Fin 2 → ℝ) 0 = y 0 :=
        (show _ = a * y 0 + b * y 0 from rfl).trans (by rw [← add_mul, hab, one_mul])
      have h1 : (a • ![y 0, 1] + b • y : Fin 2 → ℝ) 1 = a * 1 + b * y 1 := rfl
      have h2 : y 1 ≤ a * 1 + b * y 1 := by nlinarith
      refine ⟨mem_square.2 ?_, ?_⟩
      · rw [h0, h1]
        exact ⟨hyX.1, by linarith, by nlinarith⟩
      · show arch _ < _
        rw [h0, h1]
        linarith
  · exact convex_part_true.isPreconnected

/-- The two parts miss the arch. -/
theorem part_subset (b : Bool) : part b ⊆ Icc 0 1 \ graphic.locus := by
  rw [graphic_locus]
  rintro q ⟨hq, hb⟩
  refine ⟨hq, fun hl => ?_⟩
  have h0 : q 1 = arch (q 0) := hl.1
  cases b
  · exact absurd (show arch (q 0) < q 1 from hb) (by rw [h0]; exact lt_irrefl _)
  · exact absurd (show q 1 < arch (q 0) from hb) (by rw [h0]; exact lt_irrefl _)

/-- A point of the square off the arch is not at the height of the arch. -/
theorem height_ne (q : ↥(Icc (0 : Fin 2 → ℝ) 1 \ graphic.locus)) : q.1 1 ≠ arch (q.1 0) := fun h =>
  q.2.2 (graphic_locus.symm.subset ⟨h, q.2.1⟩)

/-- Whether a point of the square off the arch is under it. -/
def isUnder (q : ↥(Icc (0 : Fin 2 → ℝ) 1 \ graphic.locus)) : Bool := decide (q.1 1 < arch (q.1 0))

/-- A point of the square off the arch is in the part that `isUnder` names. -/
theorem mem_part_isUnder (q : ↥(Icc (0 : Fin 2 → ℝ) 1 \ graphic.locus)) :
    q.1 ∈ part (isUnder q) := by
  refine ⟨q.2.1, ?_⟩
  by_cases h : q.1 1 < arch (q.1 0)
  · rw [isUnder, decide_eq_true h]
    exact h
  · rw [isUnder, decide_eq_false h]
    exact lt_of_le_of_ne (not_lt.1 h) (height_ne q).symm

/-- The points of a part are those that `isUnder` puts into it. -/
theorem isUnder_eq_of_mem_part {b : Bool} {q : ↥(Icc (0 : Fin 2 → ℝ) 1 \ graphic.locus)}
    (h : q.1 ∈ part b) : isUnder q = b := by
  cases b
  · exact decide_eq_false (not_lt.2 (le_of_lt (show arch (q.1 0) < q.1 1 from h.2)))
  · exact decide_eq_true (show q.1 1 < arch (q.1 0) from h.2)

/-- Being under the arch is locally constant off the arch. -/
theorem continuous_isUnder : Continuous isUnder := by
  have h0 : Continuous fun q : ↥(Icc (0 : Fin 2 → ℝ) 1 \ graphic.locus) => arch (q.1 0) :=
    contDiff_arch.continuous.comp ((continuous_apply 0).comp continuous_subtype_val)
  have h1 : Continuous fun q : ↥(Icc (0 : Fin 2 → ℝ) 1 \ graphic.locus) => q.1 1 :=
    (continuous_apply 1).comp continuous_subtype_val
  refine (continuous_bool_rng true).2 ⟨?_, ?_⟩
  · have h : isUnder ⁻¹' {true} = {q | q.1 1 ≤ arch (q.1 0)} := by
      ext q
      simp only [isUnder, mem_preimage, mem_singleton_iff, decide_eq_true_eq, mem_ofPred_eq]
      exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (height_ne q)⟩
    rw [h]
    exact isClosed_le h1 h0
  · have h : isUnder ⁻¹' {true} = {q | q.1 1 < arch (q.1 0)} := by
      ext q
      simp [isUnder]
    rw [h]
    exact isOpen_lt h1 h0

/-- The base point `(1/2, 1/4)` of the part under the arch, `(1/2, 1)` of the part outside it. -/
def basePoint (b : Bool) : Fin 2 → ℝ := ![1 / 2, if b then 1 / 4 else 1]

/-- The base points are in their parts. -/
theorem basePoint_mem_part (b : Bool) : basePoint b ∈ part b := by
  cases b
  · refine ⟨mem_square.2 ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;> norm_num [basePoint, arch]
  · refine ⟨mem_square.2 ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;> norm_num [basePoint, arch]

/-- The components of the square without the arch: `true` is the part under the arch, `false` the
part outside it. -/
def sideEquiv : ConnectedComponents ↥(Icc (0 : Fin 2 → ℝ) 1 \ graphic.locus) ≃ (Fin 1 → Bool) where
  toFun := fun C _ => continuous_isUnder.connectedComponentsLift C
  invFun := fun r => .mk ⟨basePoint (r 0), part_subset _ (basePoint_mem_part _)⟩
  left_inv := fun C => by
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe C
    exact mk_eq_mk_of_mem (isPreconnected_part (isUnder q)) (part_subset _)
      (basePoint_mem_part _) (mem_part_isUnder q)
  right_inv := fun r => by
    funext k
    rw [Subsingleton.elim k 0]
    exact isUnder_eq_of_mem_part (basePoint_mem_part (r 0))

/-- The component of a point: whether it is under the arch. -/
theorem sideEquiv_mk (q : ↥(Icc (0 : Fin 2 → ℝ) 1 \ graphic.locus)) :
    sideEquiv (.mk q) = fun _ => decide (q.1 1 < arch (q.1 0)) := rfl

/-- The component on the side `σ` of a point of an arm is the part under the arch exactly when `σ`
is the fold index of the arm. -/
theorem sideEquiv_of_isSideAt {C : ConnectedComponents ↥(Icc (0 : Fin 2 → ℝ) 1 \ graphic.locus)}
    {b : Bool} {p : Fin 2 → ℝ} (hp : p ∈ arm b) {σ : ℤˣ} (hC : IsSideAt C p σ) :
    sideEquiv C = fun _ => decide (σ = foldSign b) := by
  have hp0 : 0 < |p 0 - 1 / 2| := by
    refine abs_pos.2 (sub_ne_zero.2 ?_)
    have h2 := hp.1.2
    cases b
    · exact ne_of_lt h2
    · exact ne_of_gt h2
  obtain ⟨s, ⟨⟨h, rfl⟩, hs⟩, hs'⟩ :=
    ((hC.and self_mem_nhdsWithin).and (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hp0))).exists
  have hs0 : (0 : ℝ) < s := hs
  have hs1 : s < |p 0 - 1 / 2| := hs'
  have hp1 : p 1 = 1 / 2 - 8 * (p 0 - 1 / 2) ^ 2 := hp.1.1
  rw [sideEquiv_mk]
  funext _
  have e0 : (p + (((σ : ℤ) : ℝ) * s) • (Pi.single 0 1 : Fin 2 → ℝ)) 0 =
      p 0 + ((σ : ℤ) : ℝ) * s := by simp
  have e1 : (p + (((σ : ℤ) : ℝ) * s) • (Pi.single 0 1 : Fin 2 → ℝ)) 1 = p 1 := by simp
  refine decide_eq_decide.2 ?_
  show (p + (((σ : ℤ) : ℝ) * s) • (Pi.single 0 1 : Fin 2 → ℝ)) 1 <
    arch ((p + (((σ : ℤ) : ℝ) * s) • (Pi.single 0 1 : Fin 2 → ℝ)) 0) ↔ _
  rw [e0, e1, hp1]
  unfold arch
  have h2 := hp.1.2
  cases b
  · have h2' : p 0 < 1 / 2 := h2
    rw [abs_of_neg (by linarith)] at hs1
    rcases Int.units_eq_one_or σ with rfl | rfl
    · refine iff_of_true ?_ rfl
      simp only [Units.val_one, Int.cast_one, one_mul]
      nlinarith
    · refine iff_of_false ?_ (by decide)
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
      nlinarith
  · have h2' : 1 / 2 < p 0 := h2
    rw [abs_of_pos (by linarith)] at hs1
    rcases Int.units_eq_one_or σ with rfl | rfl
    · refine iff_of_false ?_ (by decide)
      simp only [Units.val_one, Int.cast_one, one_mul]
      nlinarith
    · refine iff_of_true ?_ rfl
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
      nlinarith

/-! ### The sheets -/

/-- The sheet datum of the square as one chart of fold type: two sheets under the arch and none
outside it. -/
def sheetData : SheetData graphic.locus graphic.kindIn (fun _ : Unit => Icc (0 : Fin 2 → ℝ) 1) where
  loc := fun _ => .folds (foldSheets Empty)
  kind_loc := fun _ => graphic_kindIn.symm
  region := fun _ => sideEquiv
  glue := fun _ _ _ => Equiv.refl _
  cocycle := by intros; exact Equiv.ext fun _ => rfl

/-- The arcs of the chart: both arms go to its one wall, with the two sheets under the arch. -/
def arcData : sheetData.ArcData graphic.smoothFold graphic.foldIndex where
  wall := fun _ _ _ => ⟨0, fun _ => false, rfl⟩
  lower_side := fun _ a p hp C hC => by
    have hpl : p ∈ arm a := graphic_smoothFold a ▸ hp.2
    show sideEquiv C = fun _ => false
    rw [sideEquiv_of_isSideAt hpl hC]
    funext _
    refine decide_eq_false ?_
    show ¬ -foldSign a = foldSign a
    cases a <;> decide
  upper_side := fun _ a p hp C hC => by
    have hpl : p ∈ arm a := graphic_smoothFold a ▸ hp.2
    show sideEquiv C = fun k => false || decide (k = 0)
    rw [sideEquiv_of_isSideAt hpl hC]
    funext k
    rw [Subsingleton.elim k 0]
    exact decide_eq_true rfl
  glue_incl := fun _ _ _ _ _ _ _ _ _ _ e e' he he' s => congrFun (isInclAt_unique he he') s
  wall_injOn := fun _ x hx => hx.elim

/-- The prism over the square is a normal-coordinate neighbourhood of the 2D Morse normal form of
index `(-1, -1)`. -/
theorem isModelNbhd :
    IsModelNbhd (prism graphic.locus univ) (fun ε => prism (graphic.foldLocus ε) univ)
      (prism (Icc 0 1) univ) [SingularityType.morse2D.normalForm ((-1, -1) : ℤˣ × ℤˣ)] := by
  refine ⟨centre, ⟨top_mem, mem_univ _⟩, chart, isFlagChartAt_chart, chart_centre,
    contDiff_chart.contDiffOn, injective_chart.injOn, ?_, fun ε => ?_⟩
  · rw [iUnion_mem_singleton, normalForm_top]
    ext z
    constructor
    · rintro ⟨y, ⟨hyL, hyV⟩, rfl⟩
      have h : ![y 0, y 1] ∈ graphic.locus := hyL.1
      rw [graphic_locus] at h
      exact ⟨(chart_mem_graphic_iff y).2 h.1, y, hyV, rfl⟩
    · rintro ⟨hz, y, hyV, rfl⟩
      refine ⟨y, ⟨⟨?_, mem_univ _⟩, hyV⟩, rfl⟩
      rw [graphic_locus]
      exact ⟨(chart_mem_graphic_iff y).1 hz, hyV.1⟩
  · beta_reduce
    rw [iUnion_mem_singleton, normalForm_top]
    ext z
    constructor
    · rintro ⟨y, ⟨hyL, hyV⟩, rfl⟩
      exact ⟨(chart_mem_foldGraphic_iff ε y).2 ((mem_graphic_foldLocus_iff ε _).1 hyL.1).1, y, hyV,
        rfl⟩
    · rintro ⟨hz, y, hyV, rfl⟩
      exact ⟨y, ⟨⟨(mem_graphic_foldLocus_iff ε _).2 ⟨(chart_mem_foldGraphic_iff ε y).1 hz, hyV.1⟩,
        mem_univ _⟩, hyV⟩, rfl⟩

/-- The sheet data of the disc for the cover of the square by itself. -/
def sheetData2D : SheetData2D graphic (fun _ : Unit => Icc (0 : Fin 2 → ℝ) 1) :=
  { toSheetData := sheetData
    isOpen := fun _ => ⟨univ, isOpen_univ, by simp⟩
    iUnion_eq := iUnion_const _
    no_quadruple := by
      intro e; exact absurd (e.injective (Subsingleton.elim (e 0) (e 1))) (by decide)
    triple := fun e => absurd (e.injective (Subsingleton.elim (e 0) (e 1))) (by decide)
    double := fun i j h => absurd (Subsingleton.elim i j) h
    contractible := fun _ => (convex_Icc 0 1).contractibleSpace ⟨_, top_mem⟩
    model := fun _ => ⟨[SingularityType.morse2D.normalForm ((-1, -1) : ℤˣ × ℤˣ)], by
      rw [graphic_kindIn]; exact Or.inr ⟨((-1, -1) : ℤˣ × ℤˣ), rfl⟩, isModelNbhd⟩
    arcs := arcData }

/-! ### The planar diagram and its boundary -/

/-- The planar diagram of the disc with the chambering graph `Γ`. -/
def diagram (Γ : ChamberingGraph graphic) : PlanarDiagram (Icc (0 : Fin 2 → ℝ) 1) where
  graphic := graphic
  chambering := Γ
  ι := Unit
  cover := fun _ => Icc 0 1
  sheetData := sheetData2D
  isConstantOn := by
    have h : Γ.IsSubordinate (fun _ : Unit => Icc (0 : Fin 2 → ℝ) 1) := by
      rintro C ⟨x, -, rfl⟩
      exact ⟨(), (connectedComponentIn_subset _ _).trans sdiff_subset⟩
    exact h.isConstantOn sheetData2D.toSheetData
  isBounded := by
    rw [graphic_locus]
    exact (Metric.isBounded_Icc 0 1).subset inter_subset_right

/-- The foot of an arm: `(3/4, 0)` on the right and `(1/4, 0)` on the left. -/
def foot (b : Bool) : Fin 2 → ℝ := ![if b then 3 / 4 else 1 / 4, 0]

/-- An arm meets the boundary of the square in its foot. -/
theorem arm_inter_frontier (b : Bool) : arm b ∩ frontier (Icc (0 : Fin 2 → ℝ) 1) = {foot b} := by
  ext y
  rw [mem_singleton_iff]
  constructor
  · rintro ⟨hy, hf⟩
    obtain ⟨t, ht, rfl⟩ := (arm_eq_image b).subset hy
    have ht' : 1 / 4 ≤ t ∧ t ≤ 3 / 4 := by
      cases b
      · exact ⟨ht.1, ht.2.le.trans (by norm_num)⟩
      · exact ⟨le_trans (by norm_num) ht.1.le, ht.2⟩
    obtain ⟨-, i, hi⟩ := mem_frontier_square.1 hf
    have h0 : arch t = 0 := by
      fin_cases i
      · have hi' : t = 0 ∨ t = 1 := hi
        rcases hi' with h | h
        · linarith [ht'.1]
        · linarith [ht'.2]
      · have hi' : arch t = 0 ∨ arch t = 1 := hi
        exact hi'.resolve_right fun h => by linarith [arch_le t]
    have h1 : (t - 1 / 4) * (t - 3 / 4) = 0 := by
      unfold arch at h0
      linarith
    have h2 : t = if b then 3 / 4 else 1 / 4 := by
      rcases mul_eq_zero.1 h1 with h | h
      · cases b
        · exact sub_eq_zero.1 h
        · have h3 : 1 / 2 < t := ht.1
          linarith
      · cases b
        · have h3 : t < 1 / 2 := ht.2
          linarith
        · exact sub_eq_zero.1 h
    ext i
    fin_cases i
    · exact h2
    · exact h0
  · rintro rfl
    have hf : foot b ∈ Icc (0 : Fin 2 → ℝ) 1 := by
      cases b
      · refine mem_square.2 ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num [foot]
      · refine mem_square.2 ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num [foot]
    refine ⟨⟨⟨?_, ?_⟩, hf⟩, mem_frontier_square.2 ⟨hf, 1, Or.inl rfl⟩⟩
    · cases b <;> norm_num [foot, arch]
    · cases b
      · show (1 / 4 : ℝ) < 1 / 2
        norm_num
      · show (1 / 2 : ℝ) < 3 / 4
        norm_num

/-- At its foot an arm is not tangent to the boundary of the square. -/
theorem not_tangentConeAt_arm_subset (b : Bool) :
    ¬ tangentConeAt ℝ (arm b) (foot b) ⊆ tangentConeAt ℝ (frontier (Icc (0 : Fin 2 → ℝ) 1))
      (foot b) := by
  intro hsub
  rw [tangentConeAt_frontier_square (by cases b <;> norm_num [foot])
    (by cases b <;> norm_num [foot]) (Or.inl rfl)] at hsub
  -- the arm as a curve over its abscissae
  let x : ℝ := if b then 3 / 4 else 1 / 4
  let x' : ℝ := if b then 5 / 8 else 3 / 8
  have hγ : HasDerivAt (fun t : ℝ => (![t, arch t] : Fin 2 → ℝ)) ![1, -16 * (x - 1 / 2)] x := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact hasDerivAt_id x
    · exact hasDerivAt_arch x
  have hseg : x' - x ∈ tangentConeAt ℝ (armInterval b) x := by
    refine mem_tangentConeAt_of_segment_subset ?_
    cases b
    · have h : OrdConnected (armInterval false) := ordConnected_Ico
      exact h.convex.segment_subset ⟨by norm_num [x], by norm_num [x]⟩
        ⟨by norm_num [x'], by norm_num [x']⟩
    · have h : OrdConnected (armInterval true) := ordConnected_Ioc
      exact h.convex.segment_subset ⟨by norm_num [x], by norm_num [x]⟩
        ⟨by norm_num [x'], by norm_num [x']⟩
  have hfx : (![x, arch x] : Fin 2 → ℝ) = foot b := by
    ext i
    fin_cases i
    · rfl
    · show arch x = 0
      cases b <;> norm_num [x, arch]
  have h1 := hγ.hasFDerivAt.hasFDerivWithinAt (s := armInterval b) |>.mapsTo_tangent_cone hseg
  rw [← arm_eq_image, hfx] at h1
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 (hsub h1)
  have h2 := congrFun ht 1
  cases b <;> norm_num [x, x'] at h2

/-- The graphic of the disc is a graphic relative to the boundary of the square: its arms end at
their feet on the bottom edge, and are not tangent to it. -/
def relativeGraphic : RelativeGraphic2D (Icc (0 : Fin 2 → ℝ) 1)
    (fun ε => {foot (decide (ε = -1))}) :=
  Subtype.mk graphic (by
    have hfold : ∀ ε : ℤˣ, graphic.foldLocus ε = arm (decide (ε = -1)) := fun ε => by
      show (⋃ (b) (_ : foldSign b = ε), arm b) = _
      ext y
      simp only [mem_iUnion, exists_prop]
      constructor
      · rintro ⟨b, rfl, hb⟩
        cases b
        · exact hb
        · exact hb
      · intro h
        refine ⟨_, ?_, h⟩
        rcases Int.units_eq_one_or ε with rfl | rfl <;> rfl
    refine ⟨fun ε => ?_, ?_, fun c p hp => ?_, fun c c' h => ?_, fun ε p hp => ?_⟩
    · rw [hfold, arm_inter_frontier, Finset.coe_singleton]
    · show Disjoint ((({top} : Finset (Fin 2 → ℝ)) : Set (Fin 2 → ℝ)) ∪
        ((∅ : Finset (Fin 2 → ℝ)) : Set (Fin 2 → ℝ))) (frontier (Icc 0 1))
      rw [Finset.coe_singleton, Finset.coe_empty, union_empty, disjoint_singleton_left]
      intro h
      obtain ⟨-, i, hi⟩ := mem_frontier_square.1 h
      fin_cases i <;> norm_num [top] at hi
    · have hp' : p = foot c := (arm_inter_frontier c).subset hp
      rw [hp']
      exact not_tangentConeAt_arm_subset c
    · rw [(disjoint_iff_inter_eq_empty.1 (disjoint_arm h) : graphic.curve c ∩ graphic.curve c' = ∅)]
      exact empty_disjoint _
    · rw [Finset.mem_singleton.1 hp]
      refine ⟨Pi.single 0 1, fun h => ?_, tangentConeAt_frontier_square
        (by by_cases h : ε = -1 <;> norm_num [foot, h])
        (by by_cases h : ε = -1 <;> norm_num [foot, h]) (Or.inl rfl)⟩
      have := congrFun h 0
      simp at this)

/-- The planar diagram of the disc is adapted to the boundary of the square, if its chambering
graph misses the two vertical edges. -/
theorem isBoundaryAdapted {Γ : ChamberingGraph graphic}
    (hΓ : Disjoint (Γ.skeleton 1) {y | y 0 = 0 ∨ y 0 = 1}) : (diagram Γ).IsBoundaryAdapted := by
  refine ⟨⟨_, relativeGraphic, rfl⟩, Disjoint.union_left ?_ hΓ⟩
  refine disjoint_left.2 fun y hy hy' => ?_
  obtain ⟨b, hb⟩ := mem_iUnion.1 hy
  obtain ⟨t, ht, rfl⟩ := (arm_eq_image b).subset hb
  have hy'' : t = 0 ∨ t = 1 := hy'
  cases b
  · have h1 : 1 / 4 ≤ t := ht.1
    have h2 : t < 1 / 2 := ht.2
    rcases hy'' with h | h <;> linarith
  · have h1 : 1 / 2 < t := ht.1
    have h2 : t ≤ 3 / 4 := ht.2
    rcases hy'' with h | h <;> linarith

/-- The oriented planar diagram of the disc: the sheet `true` has the sign `1` and the sheet
`false` the sign `-1`. -/
def orientedDiagram (Γ : ChamberingGraph graphic) :
    OrientedPlanarDiagram (Icc (0 : Fin 2 → ℝ) 1) where
  toPlanarDiagram := diagram Γ
  sign := fun _ _ => Sum.elim Empty.elim fun t => cond t.2 1 (-1)
  sign_glue := fun _ _ _ _ => rfl
  sign_incl := by
    rintro - ⟨k, b, hb⟩ (s | ⟨⟨k', h⟩, t⟩)
    · exact s.elim
    · rfl
  sign_fold := by
    intro _ ⟨k, b, hb⟩ t t' _ _ hne
    rcases t with s | ⟨⟨k₁, h₁⟩, b₁⟩
    · exact s.elim
    rcases t' with s | ⟨⟨k₂, h₂⟩, b₂⟩
    · exact s.elim
    obtain rfl : k₁ = k₂ := Subsingleton.elim _ _
    have hb : b₁ ≠ b₂ := fun hb => hne (by subst hb; rfl)
    show cond b₁ 1 (-1) ≠ cond b₂ 1 (-1)
    cases b₁ <;> cases b₂
    · exact absurd rfl hb
    · decide
    · decide
    · exact absurd rfl hb

end ComplementaryLemmas.Cap

end
