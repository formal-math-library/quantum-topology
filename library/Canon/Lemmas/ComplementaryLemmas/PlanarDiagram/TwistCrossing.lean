import Canon.Geometry.Manifold.Bordism.PlanarDiagram.Twist
import Canon.Lemmas.ComplementaryLemmas.PlanarDiagram.Cap
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Twist graphics with a crossing point and with turns

Two twist graphics in the square: a parabola that touches a fold line in one crossing point, and a
circle with a twist birth at the bottom and a twist death at the top.

## Main definitions

* `ComplementaryLemmas.TwistCrossing.parabola`: the parabola beside the fold line.
* `ComplementaryLemmas.TwistCrossing.closedCurve`: the circle in the square without a graphic.
-/

open Set Filter GenericMap
open scoped ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.TwistCrossing

/-- A point whose coordinates are strictly between `0` and `1` is in the interior of the square. -/
theorem mem_interior_square {y : Fin 2 → ℝ} (h0 : y 0 ∈ Ioo (0 : ℝ) 1) (h1 : y 1 ∈ Ioo (0 : ℝ) 1) :
    y ∈ interior (Icc (0 : Fin 2 → ℝ) 1) := by
  refine mem_interior.2 ⟨{z | z 0 ∈ Ioo (0 : ℝ) 1 ∧ z 1 ∈ Ioo (0 : ℝ) 1}, fun z hz => ?_,
    (isOpen_Ioo.preimage (continuous_apply 0)).inter (isOpen_Ioo.preimage (continuous_apply 1)),
    h0, h1⟩
  exact Cap.mem_square.2 ⟨⟨hz.1.1.le, hz.1.2.le⟩, hz.2.1.le, hz.2.2.le⟩

/-- The image of a connected set of heights under a graph over the height is connected. -/
theorem isConnected_graph {g : ℝ → ℝ} {s : Set ℝ} (hs : IsConnected s) (hg : ContinuousOn g s) :
    IsConnected {y : Fin 2 → ℝ | y 0 = g (y 1) ∧ y 1 ∈ s} := by
  have h : {y : Fin 2 → ℝ | y 0 = g (y 1) ∧ y 1 ∈ s} = (fun t => ![g t, t]) '' s := by
    ext y
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨y 1, h1, funext fun i => ?_⟩
      fin_cases i
      exacts [h0.symm, rfl]
    · rintro ⟨t, ht, rfl⟩
      exact ⟨rfl, ht⟩
  rw [h]
  refine hs.image _ (continuousOn_pi.2 fun i => ?_)
  fin_cases i
  exacts [hg, continuousOn_id]

/-- A twist graphic with two arcs has no triple points. -/
theorem not_forall_mem {A : Bool → Set (Fin 2 → ℝ)} (a : Fin 3 ↪ Bool) (p : Fin 2 → ℝ) :
    ¬ ∀ i, p ∈ A (a i) := fun _ =>
  absurd (Fintype.card_le_of_embedding a) (by decide)

/-! ### A crossing point -/

/-- The parabola as a function of the height. -/
def para (t : ℝ) : ℝ := 1 / 2 + (t - 1 / 2) ^ 2

/-- The heights of the two arcs of the parabola: below and above the crossing point. -/
def heights (b : Bool) : Set ℝ := if b then Ioc (1 / 2) 1 else Ico 0 (1 / 2)

/-- The heights of the two arcs are the heights of the square other than `1/2`. -/
theorem exists_mem_heights_iff {t : ℝ} :
    (∃ b, t ∈ heights b) ↔ t ∈ Icc (0 : ℝ) 1 ∧ t ≠ 1 / 2 := by
  simp only [heights, Bool.exists_bool, Bool.false_eq_true, if_false, if_true, mem_Ico, mem_Ioc,
    mem_Icc]
  constructor
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    exacts [⟨⟨h, by linarith⟩, h'.ne⟩, ⟨⟨by linarith, h'⟩, h.ne'⟩]
  · rintro ⟨⟨h, h'⟩, hne⟩
    exact (lt_or_gt_of_ne hne).imp (fun h1 => ⟨h, h1⟩) fun h1 => ⟨h1, h'⟩

/-- An arc of the parabola. -/
def paraArc (b : Bool) : Set (Fin 2 → ℝ) := {y | y 0 = para (y 1) ∧ y 1 ∈ heights b}

/-- The crossing point. -/
def mid : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- The parabola lies in the square. -/
theorem para_mem_square {y : Fin 2 → ℝ} (h0 : y 0 = para (y 1)) (h1 : y 1 ∈ Icc (0 : ℝ) 1) :
    y ∈ Icc (0 : Fin 2 → ℝ) 1 := by
  rw [Cap.mem_square, h0, para]
  exact ⟨⟨by positivity, by nlinarith [h1.1, h1.2]⟩, h1⟩

/-- The parabola is on the right of the fold line except in the crossing point. -/
theorem half_lt_of_mem {b : Bool} {y : Fin 2 → ℝ} (hy : y ∈ paraArc b) : 1 / 2 < y 0 := by
  have h := (exists_mem_heights_iff.1 ⟨b, hy.2⟩).2
  rw [hy.1, para]
  have : 0 < (y 1 - 1 / 2) ^ 2 := by
    have := sub_ne_zero.2 h
    positivity
  linarith

/-- A point of the parabola at the height `1/2` is the crossing point. -/
theorem eq_mid {y : Fin 2 → ℝ} (h0 : y 0 = para (y 1)) (h1 : y 1 = 1 / 2) : y = mid := by
  funext i
  fin_cases i
  · show y 0 = 1 / 2
    rw [h0, para, h1]
    norm_num
  · exact h1

/-- The derivative of the parabola. -/
theorem deriv_para : deriv para = fun t => 2 * (t - 1 / 2) := by
  funext t
  refine ((((hasDerivAt_id t).sub_const (1 / 2)).pow 2).const_add (1 / 2) |>.deriv).trans ?_
  simp

/-- The twist graphic with one crossing point, in which a parabola touches the fold line. -/
def parabola : TwistGraphic FoldLine.graphic where
  Arc := Bool
  arc := paraArc
  turn := ∅
  crossing := {mid}
  arc_subset := fun b y hy => para_mem_square hy.1 (exists_mem_heights_iff.1 ⟨b, hy.2⟩).1
  point_subset := by
    rw [Finset.coe_empty, empty_union, Finset.coe_singleton, singleton_subset_iff]
    exact mem_interior_square (by norm_num [mid]) (by norm_num [mid])
  isConnected := fun b => isConnected_graph (by
    cases b
    exacts [isConnected_Ico (by norm_num), isConnected_Ioc (by norm_num)]) (by
      unfold para
      fun_prop)
  isLocalGraph := fun b p hp => by
    refine ⟨para, by unfold para; fun_prop, {q | if b then 1 / 2 < q 1 else q 1 < 1 / 2}, ?_, ?_⟩
    · have h := hp.2
      cases b
      · exact (isOpen_lt (continuous_apply 1) continuous_const).mem_nhds h.2
      · exact (isOpen_lt continuous_const (continuous_apply 1)).mem_nhds h.1
    · ext q
      constructor
      · rintro ⟨h, hU⟩
        exact ⟨⟨h.1, hU⟩, para_mem_square h.1 (exists_mem_heights_iff.1 ⟨b, h.2⟩).1⟩
      · rintro ⟨⟨h, hU⟩, hs⟩
        have hs1 := (Cap.mem_square.1 hs).2
        refine ⟨⟨h, ?_⟩, hU⟩
        cases b
        exacts [⟨hs1.1, hU⟩, ⟨hU, hs1.2⟩]
  closure_subset := fun b y hy => by
    have hc : closure (paraArc b) ⊆ {y | y 0 = para (y 1)} :=
      closure_minimal (fun _ h => h.1) (isClosed_eq (continuous_apply 0) (by unfold para; fun_prop))
    have hh : closure (paraArc b) ⊆ {y | if b then 1 / 2 ≤ y 1 else y 1 ≤ 1 / 2} := by
      refine closure_minimal (fun y h => ?_) ?_
      · have := h.2
        cases b
        exacts [this.2.le, this.1.le]
      · cases b
        exacts [isClosed_le (continuous_apply 1) continuous_const,
          isClosed_le continuous_const (continuous_apply 1)]
    have hs1 := (Cap.mem_square.1 hy.2).2
    by_cases h1 : y 1 = 1 / 2
    · exact Or.inl (Or.inr (Finset.mem_coe.2 (Finset.mem_singleton.2 (eq_mid (hc hy.1) h1))))
    · refine Or.inl (Or.inl (Or.inl ⟨hc hy.1, ?_⟩))
      have := hh hy.1
      cases b
      exacts [⟨hs1.1, lt_of_le_of_ne this h1⟩, ⟨lt_of_le_of_ne this (Ne.symm h1), hs1.2⟩]
  disjoint_point := fun b => by
    refine disjoint_right.2 fun y hy h => (exists_mem_heights_iff.1 ⟨b, h.2⟩).2 ?_
    rcases hy with ((hy | hy) | hy) | hy
    · exact (Finset.notMem_empty y hy).elim
    · rw [Finset.mem_singleton.1 hy]
      rfl
    · exact (Finset.notMem_empty y hy).elim
    · exact (Finset.notMem_empty y hy).elim
  disjoint_foldCrossing := fun _ c c' h => (h (Subsingleton.elim (α := Unit) c c')).elim
  transverse_fold := fun b _ p hp => ((half_lt_of_mem hp.1).ne' hp.2.1).elim
  transverse_arc := fun a b hab p hp => by
    have ha := hp.1.2
    have hb := hp.2.2
    cases a <;> cases b
    · exact (hab rfl).elim
    · exact (lt_asymm ha.2 hb.1).elim
    · exact (lt_asymm ha.1 hb.2).elim
    · exact (hab rfl).elim
  no_triple := not_forall_mem
  turn_model := by simp
  crossing_model := fun p hp => by
    obtain rfl : p = mid := Finset.mem_singleton.1 hp
    refine ⟨(), ?_, fun _ => 1 / 2, para, contDiffAt_const, by unfold para; fun_prop, ?_, ?_,
      {z | z 0 ∈ Ioo (0 : ℝ) 1 ∧ z 1 ∈ Ioo (0 : ℝ) 1}, ?_, ?_, ?_⟩
    · exact (FoldLine.graphic_smoothFold _).symm.subset
        ⟨rfl, Cap.mem_square.2 (by norm_num [mid])⟩
    · rw [deriv_para, deriv_const]
      norm_num [mid]
    · have h : deriv (fun t : ℝ => 2 * (t - 1 / 2)) (mid 1) = 2 := by simp
      rw [deriv_para, h]
      simp [FoldLine.graphic]
    · exact ((isOpen_Ioo.preimage (continuous_apply 0)).inter
        (isOpen_Ioo.preimage (continuous_apply 1))).mem_nhds (by norm_num [mid])
    · ext y
      constructor
      · rintro ⟨h, hU⟩
        exact ⟨h.1, hU⟩
      · rintro ⟨h, hU⟩
        exact ⟨⟨h, interior_subset (mem_interior_square hU.1 hU.2)⟩, hU⟩
    · ext y
      constructor
      · rintro ⟨(h | h) | h, hU⟩
        · exact ⟨(mem_iUnion.1 h).choose_spec.1, hU⟩
        · exact (Finset.notMem_empty y h).elim
        · rw [Finset.mem_singleton.1 h]
          exact ⟨by norm_num [mid, para], by norm_num [mid]⟩
      · rintro ⟨h, hU⟩
        refine ⟨?_, hU⟩
        by_cases h1 : y 1 = 1 / 2
        · exact Or.inr (Finset.mem_coe.2 (Finset.mem_singleton.2 (eq_mid h h1)))
        · obtain ⟨b, hb⟩ := exists_mem_heights_iff.2 ⟨Ioo_subset_Icc_self hU.2, h1⟩
          exact Or.inl (Or.inl (mem_iUnion.2 ⟨b, h, hb⟩))
  existsUnique_morse := fun p hp => (Finset.notMem_empty p hp).elim
  morse_side := fun p => (Finset.notMem_empty _ p.2).elim

/-- The twist graphic with one crossing point is the parabola. -/
theorem parabola_locus : parabola.locus = {y | y 0 = para (y 1) ∧ y 1 ∈ Icc (0 : ℝ) 1} := by
  ext y
  constructor
  · rintro ((h | h) | h)
    · obtain ⟨b, h⟩ := mem_iUnion.1 h
      exact ⟨h.1, (exists_mem_heights_iff.1 ⟨b, h.2⟩).1⟩
    · exact (Finset.notMem_empty y h).elim
    · rw [Finset.mem_singleton.1 h]
      norm_num [mid, para]
  · rintro ⟨h, h1⟩
    by_cases hm : y 1 = 1 / 2
    · exact Or.inr (Finset.mem_coe.2 (Finset.mem_singleton.2 (eq_mid h hm)))
    · obtain ⟨b, hb⟩ := exists_mem_heights_iff.2 ⟨h1, hm⟩
      exact Or.inl (Or.inl (mem_iUnion.2 ⟨b, h, hb⟩))

/-! ### A closed curve with two turns -/

/-- The sign of the right half (`true`) and of the left half (`false`) of the circle. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- The square of a sign is `1`. -/
theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> norm_num [sgn]

/-- Half the width of the circle at a height. -/
def width (t : ℝ) : ℝ := √(1 / 16 - (t - 1 / 2) ^ 2)

/-- A half of the circle as a function of the height. -/
def half (b : Bool) (t : ℝ) : ℝ := 1 / 2 + sgn b * width t

/-- A half of the circle by its equation and its side. -/
theorem eq_half_iff {b : Bool} {s t : ℝ} (ht : t ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    s = half b t ↔ (s - 1 / 2) ^ 2 + (t - 1 / 2) ^ 2 = 1 / 16 ∧ 0 ≤ sgn b * (s - 1 / 2) := by
  have h0 : 0 ≤ 1 / 16 - (t - 1 / 2) ^ 2 := by nlinarith [ht.1, ht.2]
  constructor
  · rintro rfl
    have hw : width t ^ 2 = 1 / 16 - (t - 1 / 2) ^ 2 := Real.sq_sqrt h0
    have h1 : half b t - 1 / 2 = sgn b * width t := by rw [half, add_sub_cancel_left]
    rw [h1]
    refine ⟨?_, ?_⟩
    · linear_combination hw + width t ^ 2 * sgn_mul_self b
    · rw [← mul_assoc, sgn_mul_self, one_mul]
      exact Real.sqrt_nonneg _
  · rintro ⟨h, hs⟩
    have hw : width t = sgn b * (s - 1 / 2) := by
      rw [width, show 1 / 16 - (t - 1 / 2) ^ 2 = (sgn b * (s - 1 / 2)) ^ 2 by
        linear_combination -h - (s - 1 / 2) ^ 2 * sgn_mul_self b]
      exact Real.sqrt_sq hs
    rw [half, hw, ← mul_assoc, sgn_mul_self]
    ring

/-- The halves of the circle are smooth away from its lowest and its highest point. -/
theorem contDiffAt_half (b : Bool) {t : ℝ} (ht : t ∈ Ioo (1 / 4 : ℝ) (3 / 4)) :
    ContDiffAt ℝ ∞ (half b) t := by
  have h0 : 1 / 16 - (t - 1 / 2) ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
  exact contDiffAt_const.add (contDiffAt_const.mul (ContDiffAt.sqrt (by fun_prop) h0))

/-- The derivatives of the halves of the circle. -/
theorem deriv_half (b : Bool) {t : ℝ} (ht : t ∈ Ioo (1 / 4 : ℝ) (3 / 4)) :
    deriv (half b) t = (t - 1 / 2) * (-sgn b / width t) := by
  have h0 : 1 / 16 - (t - 1 / 2) ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
  have h := ((((((hasDerivAt_id t).sub_const (1 / 2)).pow 2).const_sub (1 / 16)).sqrt h0).const_mul
    (sgn b)).const_add (1 / 2) |>.deriv
  refine h.trans ?_
  show sgn b * (-(_ * _ * 1) / (2 * width t)) = _
  have hw : width t ≠ 0 := (Real.sqrt_ne_zero (by nlinarith [ht.1, ht.2])).2 h0
  field_simp
  simp
  ring

/-- The height of the circle over its lowest and its highest point is nondegenerate. -/
theorem deriv_deriv_half (b : Bool) : deriv (deriv (half b)) (1 / 2) ≠ 0 := by
  have hI : Ioo (1 / 4 : ℝ) (3 / 4) ∈ 𝓝 (1 / 2 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have h : deriv (half b) =ᶠ[𝓝 (1 / 2)] fun t => (t - 1 / 2) * (-sgn b / width t) := by
    filter_upwards [hI] with t ht using deriv_half b ht
  have hw : width (1 / 2) ≠ 0 := (Real.sqrt_ne_zero (by norm_num)).2 (by norm_num)
  have hd : DifferentiableAt ℝ (fun t => -sgn b / width t) (1 / 2) :=
    DifferentiableAt.div (by fun_prop) (DifferentiableAt.sqrt (by fun_prop) (by norm_num)) hw
  have h' := (((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2)).mul hd.hasDerivAt).deriv
  rw [h.deriv_eq]
  refine ne_of_eq_of_ne h' ?_
  rw [id, sub_self, zero_mul, add_zero, one_mul]
  exact div_ne_zero (neg_ne_zero.2 (by cases b <;> norm_num [sgn])) hw

/-- A half of the circle, without its ends. -/
def circArc (b : Bool) : Set (Fin 2 → ℝ) := {y | y 0 = half b (y 1) ∧ y 1 ∈ Ioo (1 / 4 : ℝ) (3 / 4)}

/-- The lowest (`false`) and the highest point (`true`) of the circle. -/
def pole (b : Bool) : Fin 2 → ℝ := ![1 / 2, 1 / 2 + sgn b / 4]

/-- The circle. -/
def circle : Set (Fin 2 → ℝ) := {y | (y 0 - 1 / 2) ^ 2 + (y 1 - 1 / 2) ^ 2 = 1 / 16}

/-- The coordinates of the points of the circle. -/
theorem mem_Icc_of_mem_circle {y : Fin 2 → ℝ} (hy : y ∈ circle) (i : Fin 2) :
    y i ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
  have h : (y 0 - 1 / 2) ^ 2 + (y 1 - 1 / 2) ^ 2 = 1 / 16 := hy
  fin_cases i
  · show y 0 ∈ _
    constructor <;> nlinarith [sq_nonneg (y 1 - 1 / 2)]
  · show y 1 ∈ _
    constructor <;> nlinarith [sq_nonneg (y 0 - 1 / 2)]

/-- The circle lies in the interior of the square. -/
theorem circle_subset : circle ⊆ interior (Icc (0 : Fin 2 → ℝ) 1) := fun y hy => by
  have h (i) : y i ∈ Ioo (0 : ℝ) 1 := by
    have := mem_Icc_of_mem_circle hy i
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  exact mem_interior_square (h 0) (h 1)

/-- The halves lie on the circle. -/
theorem mem_circArc_iff {b : Bool} {y : Fin 2 → ℝ} :
    y ∈ circArc b ↔ y ∈ circle ∧ 0 < sgn b * (y 0 - 1 / 2) := by
  have hs : sgn b ≠ 0 := by cases b <;> norm_num [sgn]
  constructor
  · rintro ⟨h, ht⟩
    obtain ⟨h1, h2⟩ := (eq_half_iff (Ioo_subset_Icc_self ht)).1 h
    refine ⟨h1, lt_of_le_of_ne h2 fun h0 => ?_⟩
    have h3 : y 0 - 1 / 2 = 0 := (mul_eq_zero.1 h0.symm).resolve_left hs
    rw [h3] at h1
    nlinarith [ht.1, ht.2]
  · rintro ⟨h, h0⟩
    have ht := mem_Icc_of_mem_circle h 1
    have hpos : 0 < (y 0 - 1 / 2) ^ 2 := by
      have : y 0 - 1 / 2 ≠ 0 := fun h1 => by
        rw [h1, mul_zero] at h0
        exact lt_irrefl _ h0
      positivity
    have h' : (y 0 - 1 / 2) ^ 2 + (y 1 - 1 / 2) ^ 2 = 1 / 16 := h
    exact ⟨(eq_half_iff ht).2 ⟨h, h0.le⟩, by nlinarith, by nlinarith⟩

/-- A point of the circle over the middle is a pole. -/
theorem exists_eq_pole {y : Fin 2 → ℝ} (hy : y ∈ circle) (h0 : y 0 = 1 / 2) : ∃ b, y = pole b := by
  have h : (y 0 - 1 / 2) ^ 2 + (y 1 - 1 / 2) ^ 2 = 1 / 16 := hy
  have h1 : (y 1 - 1 / 2 - 1 / 4) * (y 1 - 1 / 2 + 1 / 4) = 0 := by
    rw [h0] at h
    linear_combination h
  have key : ∀ b, y 1 = 1 / 2 + sgn b / 4 → y = pole b := fun b hb => funext fun i => by
    fin_cases i
    exacts [h0, hb]
  rcases mul_eq_zero.1 h1 with h1 | h1
  · exact ⟨true, key _ (by simp only [sgn, if_true]; linarith)⟩
  · exact ⟨false, key _ (by simp only [sgn, Bool.false_eq_true, if_false]; linarith)⟩

/-- The circle is composed of its two halves and its poles. -/
theorem iUnion_circArc : (⋃ b, circArc b) ∪ range pole = circle := by
  ext y
  constructor
  · rintro (h | ⟨b, rfl⟩)
    · obtain ⟨b, h⟩ := mem_iUnion.1 h
      exact (mem_circArc_iff.1 h).1
    · show (1 / 2 - 1 / 2) ^ 2 + (1 / 2 + sgn b / 4 - 1 / 2) ^ 2 = (1 / 16 : ℝ)
      linear_combination sgn_mul_self b / 16
  · intro h
    rcases lt_trichotomy (y 0) (1 / 2) with h0 | h0 | h0
    · exact Or.inl (mem_iUnion.2 ⟨false, mem_circArc_iff.2 ⟨h, by norm_num [sgn]; linarith⟩⟩)
    · obtain ⟨b, rfl⟩ := exists_eq_pole h h0
      exact Or.inr ⟨b, rfl⟩
    · exact Or.inl (mem_iUnion.2 ⟨true, mem_circArc_iff.2 ⟨h, by norm_num [sgn]; linarith⟩⟩)

/-- The twist graphic with one twist birth and one twist death, whose two arcs form a circle. -/
def closedCurve : TwistGraphic SwapCharts.graphic where
  Arc := Bool
  arc := circArc
  turn := Finset.univ.image pole
  crossing := ∅
  arc_subset := fun _ _ hy => interior_subset (circle_subset (mem_circArc_iff.1 hy).1)
  point_subset := by
    rw [Finset.coe_empty, union_empty, Finset.coe_image, Finset.coe_univ, image_univ]
    exact (subset_union_right.trans iUnion_circArc.subset).trans circle_subset
  isConnected := fun b => isConnected_graph (isConnected_Ioo (by norm_num)) fun t ht =>
    (contDiffAt_half b ht).continuousAt.continuousWithinAt
  isLocalGraph := fun b p hp => by
    refine ⟨half b, contDiffAt_half b hp.2, {q | q 1 ∈ Ioo (1 / 4 : ℝ) (3 / 4)},
      (isOpen_Ioo.preimage (continuous_apply 1)).mem_nhds hp.2, ?_⟩
    ext q
    constructor
    · rintro ⟨h, hU⟩
      exact ⟨⟨h.1, hU⟩, interior_subset (circle_subset (mem_circArc_iff.1 h).1)⟩
    · rintro ⟨⟨h, hU⟩, -⟩
      exact ⟨⟨h, hU⟩, hU⟩
  closure_subset := fun b y hy => by
    have hc : closure (circArc b) ⊆ circle ∩ {y | 0 ≤ sgn b * (y 0 - 1 / 2)} := by
      refine closure_minimal (fun y h => ?_) (IsClosed.inter ?_ ?_)
      · exact ⟨(mem_circArc_iff.1 h).1, (mem_circArc_iff.1 h).2.le⟩
      · exact isClosed_eq (by fun_prop) continuous_const
      · exact isClosed_le continuous_const (by fun_prop)
    obtain ⟨h, h0⟩ := hc hy.1
    have h0' : 0 ≤ sgn b * (y 0 - 1 / 2) := h0
    rcases h0'.eq_or_lt with h1 | h1
    · have hs : sgn b ≠ 0 := by cases b <;> norm_num [sgn]
      obtain ⟨c, rfl⟩ := exists_eq_pole h
        (sub_eq_zero.1 ((mul_eq_zero.1 h1.symm).resolve_left hs))
      exact Or.inl (Or.inl (Or.inr (Finset.mem_coe.2
        (Finset.mem_image_of_mem _ (Finset.mem_univ c)))))
    · exact Or.inl (Or.inl (Or.inl (mem_circArc_iff.2 ⟨h, h1⟩)))
  disjoint_point := fun b => by
    refine disjoint_right.2 fun y hy h => ?_
    rcases hy with ((hy | hy) | hy) | hy
    · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hy
      have := (mem_circArc_iff.1 h).2
      norm_num [pole] at this
    · exact (Finset.notMem_empty y hy).elim
    · exact (Finset.notMem_empty y hy).elim
    · exact (Finset.notMem_empty y hy).elim
  disjoint_foldCrossing := fun _ c => c.elim
  transverse_fold := fun _ c => c.elim
  transverse_arc := fun a b hab p hp => by
    have ha := (mem_circArc_iff.1 hp.1).2
    have hb := (mem_circArc_iff.1 hp.2).2
    cases a <;> cases b
    · exact (hab rfl).elim
    · norm_num [sgn] at ha hb
      linarith
    · norm_num [sgn] at ha hb
      linarith
    · exact (hab rfl).elim
  no_triple := not_forall_mem
  turn_model := fun p hp => by
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hp
    have h0 : pole b 0 = 1 / 2 := rfl
    have h1 : pole b 1 = 1 / 2 + sgn b / 4 := rfl
    refine ⟨by rw [SwapCharts.graphic_locus]; exact notMem_empty _, half b,
      contDiffAt_half b (by norm_num [h0]), ?_, ?_,
      {q | q 0 ∈ Ioo (1 / 4 : ℝ) (3 / 4) ∧ 0 < sgn b * (q 1 - 1 / 2)}, ?_, ?_⟩
    · rw [h0, deriv_half b (by norm_num), sub_self, zero_mul]
    · rw [h0]
      exact deriv_deriv_half b
    · have ho : IsOpen {q : Fin 2 → ℝ | 0 < sgn b * (q 1 - 1 / 2)} :=
        isOpen_lt continuous_const (by fun_prop)
      refine ((isOpen_Ioo.preimage (continuous_apply 0)).inter ho).mem_nhds ⟨?_, ?_⟩
      · norm_num [h0]
      · show 0 < sgn b * (pole b 1 - 1 / 2)
        rw [h1]
        linarith [sgn_mul_self b]
    · rw [Finset.coe_empty, union_empty, Finset.coe_image, Finset.coe_univ, image_univ,
        iUnion_circArc]
      ext q
      refine and_congr_left fun hU => ?_
      rw [mem_ofPred_eq, eq_half_iff (Ioo_subset_Icc_self hU.1), and_iff_left hU.2.le, add_comm]
      rfl
  crossing_model := by simp
  existsUnique_morse := fun p hp => (Finset.notMem_empty p hp).elim
  morse_side := fun p => (Finset.notMem_empty _ p.2).elim

/-- The closed twist graphic is the circle. -/
theorem closedCurve_locus : closedCurve.locus = circle := by
  rw [← iUnion_circArc]
  show (⋃ b, circArc b) ∪ ↑(Finset.univ.image pole) ∪ ↑(∅ : Finset (Fin 2 → ℝ)) = _
  rw [Finset.coe_empty, union_empty, Finset.coe_image, Finset.coe_univ, image_univ]

end ComplementaryLemmas.TwistCrossing

end
