/-
The square of the torus with its boundary word.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.IntervalCases
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# The torus square

The flat torus `ℝ²/ℤ²` with its standard cell structure `TorusSquare.cwT`: one vertex, the two
edges `a`, `b` and one square, whose chart is the product of two arcs of the circle. The loop
around the boundary of the square `[-1, 1]²` reads the word `b a⁻¹ b⁻¹ a`
(`TorusSquare.torus_boundaryWord`); it meets the vertex exactly at the four corners
(`TorusSquare.c2_squareLoop_eq_vertex_iff`), so that a word read around the square has one letter
for each quarter turn (`TorusSquare.torus_word_length`). The file imports no definition of the
library, so that the torus serves as an example next to any notion about 2-cells of cell
decompositions and next to changed copies of such notions.
-/

open Set Metric Topology Topology.CWComplex Filter Real

noncomputable section

namespace TorusSquare

/-- The circle `ℝ/ℤ`. -/
abbrev Circ := AddCircle (1 : ℝ)

/-- The flat torus `ℝ²/ℤ²`. -/
abbrev Tor := Circ × Circ

/-- The lift of a point of `ℝ/ℤ` to `[0, 1)`. -/
def lift (x : Circ) : ℝ := (AddCircle.equivIco 1 0 x : ℝ)

/-- The lift of a point of `ℝ/ℤ` lies in `[0, 1)`. -/
lemma lift_mem (x : Circ) : lift x ∈ Ico (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := (AddCircle.equivIco 1 0 x).2
  refine ⟨h1, ?_⟩
  have h3 : (AddCircle.equivIco 1 0 x : ℝ) < 0 + 1 := h2
  simpa [lift] using h3

/-- The lift of a point `x` of `ℝ/ℤ` projects to `x`. -/
lemma coe_lift (x : Circ) : ((lift x : ℝ) : Circ) = x := AddCircle.coe_equivIco

/-- The lift of the class of a real number `r` of `[0, 1)` is `r`. -/
lemma lift_coe {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) : lift r = r :=
  AddCircle.equivIco_coe_of_mem (by simpa using hr)

/-- The lift of a nonzero point of `ℝ/ℤ` is positive. -/
lemma lift_pos {x : Circ} (hx : x ≠ 0) : 0 < lift x := by
  rcases (lift_mem x).1.lt_or_eq with h | h
  · exact h
  · exact absurd (by rw [← coe_lift x, ← h]; simp) hx

/-- The lift is continuous at every nonzero point of `ℝ/ℤ`. -/
lemma continuousAt_lift {x : Circ} (hx : x ≠ 0) : ContinuousAt lift x :=
  continuous_subtype_val.continuousAt.comp
    (AddCircle.continuousAt_equivIco 1 0 (by simpa using hx))

/-- The class in `ℝ/ℤ` of a real number strictly between `0` and `1` is not zero. -/
lemma coe_ne_zero {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : (s : Circ) ≠ 0 := by
  rw [Ne, AddCircle.coe_eq_zero_iff_of_mem_Ico ⟨hs.1.le, hs.2⟩]
  exact hs.1.ne'

/-- The arc `[-1, 1] → ℝ/ℤ`, `r ↦ (r + 1)/2 + θ`, closing up at `θ`. -/
def arc (θ : Circ) : PartialEquiv ℝ Circ where
  toFun r := (((r + 1) / 2 : ℝ) : Circ) + θ
  invFun x := 2 * lift (x - θ) - 1
  source := Ioo (-1) 1
  target := {θ}ᶜ
  map_source' r hr := by
    simp only [mem_compl_iff, mem_singleton_iff, add_eq_right]
    exact coe_ne_zero ⟨by linarith [hr.1], by linarith [hr.2]⟩
  map_target' x hx := by
    have h1 := lift_pos (sub_ne_zero.2 hx)
    have h2 := (lift_mem (x - θ)).2
    exact ⟨by linarith, by linarith⟩
  left_inv' r hr := by
    simp only [add_sub_cancel_right]
    rw [lift_coe ⟨by linarith [hr.1], by linarith [hr.2]⟩]
    ring
  right_inv' x hx := by
    show ((((2 * lift (x - θ) - 1 + 1) / 2 : ℝ)) : Circ) + θ = x
    rw [show (2 * lift (x - θ) - 1 + 1) / 2 = lift (x - θ) by ring, coe_lift]
    abel

/-- The arc closing up at `θ` takes `r` to the class of `(r + 1) / 2` plus `θ`. -/
lemma arc_apply (θ : Circ) (r : ℝ) : arc θ r = (((r + 1) / 2 : ℝ) : Circ) + θ := rfl

/-- The inverse of the arc closing up at `θ` takes `x` to `2 * lift (x - θ) - 1`. -/
lemma arc_symm_apply (θ : Circ) (x : Circ) : (arc θ).symm x = 2 * lift (x - θ) - 1 := rfl

/-- The arc closing up at `θ` takes `-1` to `θ`. -/
lemma arc_neg_one (θ : Circ) : arc θ (-1) = θ := by simp [arc_apply]

/-- The arc closing up at `θ` takes `1` to `θ`. -/
lemma arc_one (θ : Circ) : arc θ 1 = θ := by
  simp [arc_apply, AddCircle.coe_period]

/-- The arc closing up at `θ` is continuous. -/
lemma continuous_arc (θ : Circ) : Continuous (arc θ) :=
  ((AddCircle.continuous_mk' 1).comp (by fun_prop)).add continuous_const

/-- The inverse of the arc closing up at `θ` is continuous on the complement of `θ`. -/
lemma continuousOn_arc_symm (θ : Circ) : ContinuousOn (arc θ).symm {θ}ᶜ := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  have : ContinuousAt lift (x - θ) := continuousAt_lift (sub_ne_zero.2 hx)
  have h : ContinuousAt (fun y : Circ ↦ lift (y - θ)) x :=
    ContinuousAt.comp (f := fun y ↦ y - θ) this (continuous_sub_right θ).continuousAt
  exact (continuousAt_const.mul h).sub continuousAt_const

/-- For `r` in `[-1, 1]` the arc closing up at `θ` takes `r` to `θ` exactly when `r` is `-1` or `1`.
-/
lemma arc_mem_iff {θ : Circ} {r : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) :
    arc θ r = θ ↔ r = -1 ∨ r = 1 := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨lt_of_le_of_ne hr.1 (Ne.symm hne.1),
      lt_of_le_of_ne hr.2 hne.2⟩
    exact (arc θ).map_source hr' h
  · rintro (rfl | rfl)
    · exact arc_neg_one θ
    · exact arc_one θ

/-- The arc closing up at `θ` maps the open interval `(-1, 1)` onto the complement of `θ`. -/
lemma image_arc_Ioo (θ : Circ) : arc θ '' Ioo (-1) 1 = {θ}ᶜ :=
  (arc θ).image_source_eq_target

/-- The arc closing up at `θ` maps the closed interval `[-1, 1]` onto the whole circle. -/
lemma image_arc_Icc (θ : Circ) : arc θ '' Icc (-1) 1 = univ := by
  refine eq_univ_of_forall fun x ↦ ?_
  by_cases hx : x = θ
  · exact ⟨-1, ⟨le_rfl, by norm_num⟩, hx ▸ arc_neg_one θ⟩
  · have hx' : x ∈ ({θ}ᶜ : Set Circ) := hx
    rw [← image_arc_Ioo θ] at hx'
    obtain ⟨r, hr, h⟩ := hx'
    exact ⟨r, Ioo_subset_Icc_self hr, h⟩

/-- A point of `Fin 1 → ℝ` lies in the open unit ball exactly when its coordinate lies in `(-1, 1)`.
-/
lemma mem_ball_one {s : Fin 1 → ℝ} : s ∈ ball (0 : Fin 1 → ℝ) 1 ↔ s 0 ∈ Ioo (-1 : ℝ) 1 := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos, Fin.forall_fin_one, Real.norm_eq_abs, abs_lt]
  rfl

/-- A point of `Fin 1 → ℝ` lies in the closed unit ball exactly when its coordinate lies in `[-1,
1]`. -/
lemma mem_closedBall_one {s : Fin 1 → ℝ} :
    s ∈ closedBall (0 : Fin 1 → ℝ) 1 ↔ s 0 ∈ Icc (-1 : ℝ) 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one, Fin.forall_fin_one,
    Real.norm_eq_abs, abs_le]
  rfl

/-- A point of `Fin n → ℝ` lies on the unit sphere exactly when it lies in the closed unit ball and
not in the open unit ball. -/
lemma mem_sphere_iff' {n : ℕ} {s : Fin n → ℝ} :
    s ∈ sphere (0 : Fin n → ℝ) 1 ↔
      s ∈ closedBall (0 : Fin n → ℝ) 1 ∧ s ∉ ball (0 : Fin n → ℝ) 1 := by
  simp only [mem_sphere_zero_iff_norm, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt]
  exact ⟨fun h ↦ ⟨h.le, h.ge⟩, fun h ↦ le_antisymm h.1 h.2⟩

/-- A point of `Fin 1 → ℝ` lies on the unit sphere exactly when its coordinate is `-1` or `1`. -/
lemma mem_sphere_one {s : Fin 1 → ℝ} :
    s ∈ sphere (0 : Fin 1 → ℝ) 1 ↔ s 0 = -1 ∨ s 0 = 1 := by
  rw [mem_sphere_iff', mem_closedBall_one, mem_ball_one]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra h; push Not at h
    exact h2 ⟨lt_of_le_of_ne h1.1 (Ne.symm h.1), lt_of_le_of_ne h1.2 h.2⟩
  · rintro (h | h) <;> rw [h] <;> norm_num

/-- A point of `Fin 2 → ℝ` lies in the open unit ball exactly when both its coordinates lie in `(-1,
1)`. -/
lemma mem_ball_two {s : Fin 2 → ℝ} :
    s ∈ ball (0 : Fin 2 → ℝ) 1 ↔ s 0 ∈ Ioo (-1 : ℝ) 1 ∧ s 1 ∈ Ioo (-1 : ℝ) 1 := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos, Fin.forall_fin_two, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_lt, abs_lt]
  rfl

/-- A point of `Fin 2 → ℝ` lies in the closed unit ball exactly when both its coordinates lie in
`[-1, 1]`. -/
lemma mem_closedBall_two {s : Fin 2 → ℝ} :
    s ∈ closedBall (0 : Fin 2 → ℝ) 1 ↔ s 0 ∈ Icc (-1 : ℝ) 1 ∧ s 1 ∈ Icc (-1 : ℝ) 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one, Fin.forall_fin_two,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_le, abs_le]
  rfl

/-- The 0-cell `(θ, θ)`. -/
def c0 (θ : Circ) : PartialEquiv (Fin 0 → ℝ) Tor where
  toFun _ := (θ, θ)
  invFun _ := 0
  source := ball 0 1
  target := {(θ, θ)}
  map_source' _ _ := rfl
  map_target' _ _ := by simp
  left_inv' _ _ := Subsingleton.elim _ _
  right_inv' _ h := h.symm

/-- The horizontal 1-cell `{(x, θ)}`. -/
def cH (θ : Circ) : PartialEquiv (Fin 1 → ℝ) Tor where
  toFun s := (arc θ (s 0), θ)
  invFun p := fun _ ↦ (arc θ).symm p.1
  source := ball 0 1
  target := {p | p.1 ≠ θ ∧ p.2 = θ}
  map_source' s hs := ⟨(arc θ).map_source (mem_ball_one.1 hs), rfl⟩
  map_target' p hp := mem_ball_one.2 ((arc θ).map_target hp.1)
  left_inv' s hs := by
    funext i
    rw [Subsingleton.elim i 0]
    exact (arc θ).left_inv (mem_ball_one.1 hs)
  right_inv' p hp := Prod.ext ((arc θ).right_inv hp.1) hp.2.symm

/-- The vertical 1-cell `{(θ, y)}`. -/
def cV (θ : Circ) : PartialEquiv (Fin 1 → ℝ) Tor where
  toFun s := (θ, arc θ (s 0))
  invFun p := fun _ ↦ (arc θ).symm p.2
  source := ball 0 1
  target := {p | p.1 = θ ∧ p.2 ≠ θ}
  map_source' s hs := ⟨rfl, (arc θ).map_source (mem_ball_one.1 hs)⟩
  map_target' p hp := mem_ball_one.2 ((arc θ).map_target hp.2)
  left_inv' s hs := by
    funext i
    rw [Subsingleton.elim i 0]
    exact (arc θ).left_inv (mem_ball_one.1 hs)
  right_inv' p hp := Prod.ext hp.1.symm ((arc θ).right_inv hp.2)

/-- The 2-cell `{(x, y) | x ≠ θ, y ≠ θ}`. -/
def c2 (θ : Circ) : PartialEquiv (Fin 2 → ℝ) Tor where
  toFun s := (arc θ (s 0), arc θ (s 1))
  invFun p := ![(arc θ).symm p.1, (arc θ).symm p.2]
  source := ball 0 1
  target := {p | p.1 ≠ θ ∧ p.2 ≠ θ}
  map_source' s hs :=
    ⟨(arc θ).map_source (mem_ball_two.1 hs).1, (arc θ).map_source (mem_ball_two.1 hs).2⟩
  map_target' p hp := mem_ball_two.2 ⟨(arc θ).map_target hp.1, (arc θ).map_target hp.2⟩
  left_inv' s hs := by
    funext i
    fin_cases i
    · exact (arc θ).left_inv (mem_ball_two.1 hs).1
    · exact (arc θ).left_inv (mem_ball_two.1 hs).2
  right_inv' p hp := Prod.ext ((arc θ).right_inv hp.1) ((arc θ).right_inv hp.2)

/-- The chart of the 0-cell maps the open unit ball onto the point `(θ, θ)`. -/
lemma c0_ball (θ : Circ) : c0 θ '' ball 0 1 = {(θ, θ)} :=
  (Set.nonempty_of_mem (mem_ball_self one_pos)).image_const _

/-- The chart of the 0-cell maps the closed unit ball onto the point `(θ, θ)`. -/
lemma c0_closedBall (θ : Circ) : c0 θ '' closedBall 0 1 = {(θ, θ)} :=
  (Set.nonempty_of_mem (mem_closedBall_self zero_le_one)).image_const _

/-- The unit sphere of `Fin 0 → ℝ` is empty. -/
lemma sphere_zero_eq : sphere (0 : Fin 0 → ℝ) 1 = ∅ := by
  ext s
  simp only [mem_sphere_zero_iff_norm, mem_empty_iff_false, iff_false]
  rw [Subsingleton.elim s 0, norm_zero]
  norm_num

/-- The chart of the horizontal 1-cell maps the open unit ball onto the set of the points `(x, θ)`
with `x ≠ θ`. -/
lemma cH_ball (θ : Circ) : cH θ '' ball 0 1 = {p | p.1 ≠ θ ∧ p.2 = θ} :=
  (cH θ).image_source_eq_target

/-- The chart of the vertical 1-cell maps the open unit ball onto the set of the points `(θ, y)`
with `y ≠ θ`. -/
lemma cV_ball (θ : Circ) : cV θ '' ball 0 1 = {p | p.1 = θ ∧ p.2 ≠ θ} :=
  (cV θ).image_source_eq_target

/-- The chart of the 2-cell maps the open unit ball onto the set of the points `(x, y)` with `x ≠ θ`
and `y ≠ θ`. -/
lemma c2_ball (θ : Circ) : c2 θ '' ball 0 1 = {p | p.1 ≠ θ ∧ p.2 ≠ θ} :=
  (c2 θ).image_source_eq_target

/-- The chart of the horizontal 1-cell maps the closed unit ball onto the circle of the points `(x,
θ)`. -/
lemma cH_closedBall (θ : Circ) : cH θ '' closedBall 0 1 = {p | p.2 = θ} := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨s, -, h⟩
    exact (congrArg Prod.snd h).symm
  · intro hy
    rw [show y = θ from hy]
    obtain ⟨r, hr, rfl⟩ := (image_arc_Icc θ).symm ▸ mem_univ x
    exact ⟨fun _ ↦ r, mem_closedBall_one.2 hr, rfl⟩

/-- The chart of the vertical 1-cell maps the closed unit ball onto the circle of the points `(θ,
y)`. -/
lemma cV_closedBall (θ : Circ) : cV θ '' closedBall 0 1 = {p | p.1 = θ} := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨s, -, h⟩
    exact (congrArg Prod.fst h).symm
  · intro hx
    rw [show x = θ from hx]
    obtain ⟨r, hr, rfl⟩ := (image_arc_Icc θ).symm ▸ mem_univ y
    exact ⟨fun _ ↦ r, mem_closedBall_one.2 hr, rfl⟩

/-- The chart of the 2-cell maps the closed unit ball onto the whole torus. -/
lemma c2_closedBall (θ : Circ) : c2 θ '' closedBall 0 1 = univ := by
  refine eq_univ_of_forall fun ⟨x, y⟩ ↦ ?_
  obtain ⟨r, hr, rfl⟩ := (image_arc_Icc θ).symm ▸ mem_univ x
  obtain ⟨t, ht, rfl⟩ := (image_arc_Icc θ).symm ▸ mem_univ y
  exact ⟨![r, t], mem_closedBall_two.2 ⟨hr, ht⟩, rfl⟩

/-- The chart of the horizontal 1-cell maps the unit sphere onto the point `(θ, θ)`. -/
lemma cH_sphere (θ : Circ) : cH θ '' sphere 0 1 = {(θ, θ)} := by
  ext p
  constructor
  · rintro ⟨s, hs, rfl⟩
    rcases mem_sphere_one.1 hs with h | h <;>
      simp [cH, h, arc_neg_one, arc_one]
  · rintro rfl
    exact ⟨fun _ ↦ -1, mem_sphere_one.2 (Or.inl rfl), by simp [cH, arc_neg_one]⟩

/-- The chart of the vertical 1-cell maps the unit sphere onto the point `(θ, θ)`. -/
lemma cV_sphere (θ : Circ) : cV θ '' sphere 0 1 = {(θ, θ)} := by
  ext p
  constructor
  · rintro ⟨s, hs, rfl⟩
    rcases mem_sphere_one.1 hs with h | h <;>
      simp [cV, h, arc_neg_one, arc_one]
  · rintro rfl
    exact ⟨fun _ ↦ -1, mem_sphere_one.2 (Or.inl rfl), by simp [cV, arc_neg_one]⟩

/-- The chart of the 2-cell maps the unit sphere into the set of the points with a coordinate equal
to `θ`. -/
lemma c2_sphere (θ : Circ) : c2 θ '' sphere 0 1 ⊆ {p | p.1 = θ ∨ p.2 = θ} := by
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨h1, h2⟩ := mem_sphere_iff'.1 hs
  rw [mem_closedBall_two] at h1
  by_contra h
  simp only [mem_ofPred_eq, not_or] at h
  have a := (arc_mem_iff h1.1).not.1 h.1
  have b := (arc_mem_iff h1.2).not.1 h.2
  push Not at a b
  exact h2 (mem_ball_two.2 ⟨⟨lt_of_le_of_ne h1.1.1 (Ne.symm a.1), lt_of_le_of_ne h1.1.2 a.2⟩,
    ⟨lt_of_le_of_ne h1.2.1 (Ne.symm b.1), lt_of_le_of_ne h1.2.2 b.2⟩⟩)

/-- The chart of the horizontal 1-cell is continuous. -/
lemma continuous_cH (θ : Circ) : Continuous (cH θ) :=
  ((continuous_arc θ).comp (continuous_apply 0)).prodMk continuous_const

/-- The chart of the vertical 1-cell is continuous. -/
lemma continuous_cV (θ : Circ) : Continuous (cV θ) :=
  continuous_const.prodMk ((continuous_arc θ).comp (continuous_apply 0))

/-- The chart of the 2-cell is continuous. -/
lemma continuous_c2 (θ : Circ) : Continuous (c2 θ) :=
  ((continuous_arc θ).comp (continuous_apply 0)).prodMk
    ((continuous_arc θ).comp (continuous_apply 1))

/-- The inverse of the chart of the horizontal 1-cell is continuous on its target. -/
lemma continuousOn_cH_symm (θ : Circ) : ContinuousOn (cH θ).symm (cH θ).target :=
  continuousOn_pi.2 fun _ ↦ (continuousOn_arc_symm θ).comp continuous_fst.continuousOn
    fun _ hp ↦ hp.1

/-- The inverse of the chart of the vertical 1-cell is continuous on its target. -/
lemma continuousOn_cV_symm (θ : Circ) : ContinuousOn (cV θ).symm (cV θ).target :=
  continuousOn_pi.2 fun _ ↦ (continuousOn_arc_symm θ).comp continuous_snd.continuousOn
    fun _ hp ↦ hp.2

/-- The inverse of the chart of the 2-cell is continuous on its target. -/
lemma continuousOn_c2_symm (θ : Circ) : ContinuousOn (c2 θ).symm (c2 θ).target := by
  refine continuousOn_pi.2 fun i ↦ ?_
  fin_cases i
  · exact (continuousOn_arc_symm θ).comp continuous_fst.continuousOn fun _ hp ↦ hp.1
  · exact (continuousOn_arc_symm θ).comp continuous_snd.continuousOn fun _ hp ↦ hp.2

/-- Cells of `T`: one 0-cell, two 1-cells (`true` horizontal, `false` vertical), one 2-cell. -/
def TCell : ℕ → Type
  | 0 => Unit
  | 1 => Bool
  | 2 => Unit
  | _ + 3 => Empty

/-- Characteristic maps of the grid through `(θ, θ)`. -/
def TMap (θ : Circ) : (n : ℕ) → TCell n → PartialEquiv (Fin n → ℝ) Tor
  | 0, _ => c0 θ
  | 1, b => cond b (cH θ) (cV θ)
  | 2, _ => c2 θ
  | _ + 3, e => Empty.elim e

/-- Which coordinates of a point equal `θ`; this determines the open cell of the grid. -/
def code (θ : Circ) (p : Tor) : Prop × Prop := (p.1 = θ, p.2 = θ)

/-- The code of each cell. -/
def tcode : (Σ n, TCell n) → Prop × Prop
  | ⟨0, _⟩ => (True, True)
  | ⟨1, true⟩ => (False, True)
  | ⟨1, false⟩ => (True, False)
  | ⟨2, _⟩ => (False, False)
  | ⟨_ + 3, e⟩ => Empty.elim e

/-- Distinct cells have distinct codes. -/
lemma tcode_injective : Function.Injective tcode := by
  rintro ⟨n, i⟩ ⟨m, j⟩ h
  match n, i, m, j, h with
  | 0, (), 0, (), _ => rfl
  | 1, true, 1, true, _ => rfl
  | 1, false, 1, false, _ => rfl
  | 2, (), 2, (), _ => rfl
  | _ + 3, e, _, _, _ => exact e.elim
  | _, _, _ + 3, e, _ => exact e.elim
  | 0, (), 1, true, h => simp [tcode] at h
  | 0, (), 1, false, h => simp [tcode] at h
  | 0, (), 2, (), h => simp [tcode] at h
  | 1, true, 0, (), h => simp [tcode] at h
  | 1, true, 1, false, h => simp [tcode] at h
  | 1, true, 2, (), h => simp [tcode] at h
  | 1, false, 0, (), h => simp [tcode] at h
  | 1, false, 1, true, h => simp [tcode] at h
  | 1, false, 2, (), h => simp [tcode] at h
  | 2, (), 0, (), h => simp [tcode] at h
  | 2, (), 1, true, h => simp [tcode] at h
  | 2, (), 1, false, h => simp [tcode] at h

/-- Every point of an open cell of the grid through `(θ, θ)` has the code of that cell. -/
lemma code_eq (θ : Circ) : ∀ σ : Σ n, TCell n, ∀ p ∈ TMap θ σ.1 σ.2 '' ball 0 1,
    code θ p = tcode σ
  | ⟨0, ()⟩, p, hp => by
    rw [show TMap θ 0 () = c0 θ from rfl, c0_ball] at hp
    rw [hp]; simp [code, tcode]
  | ⟨1, true⟩, p, hp => by
    rw [show TMap θ 1 true = cH θ from rfl, cH_ball] at hp
    simp [code, tcode, hp.1, hp.2]
  | ⟨1, false⟩, p, hp => by
    rw [show TMap θ 1 false = cV θ from rfl, cV_ball] at hp
    simp [code, tcode, hp.1, hp.2]
  | ⟨2, ()⟩, p, hp => by
    rw [show TMap θ 2 () = c2 θ from rfl, c2_ball] at hp
    simp [code, tcode, hp.1, hp.2]
  | ⟨_ + 3, e⟩, _, _ => e.elim

/-- The open cells of the grid through `(θ, θ)` are pairwise disjoint. -/
lemma pairwiseDisjoint_T (θ : Circ) (cells : Set (Σ n, TCell n)) :
    cells.PairwiseDisjoint (fun ni ↦ TMap θ ni.1 ni.2 '' ball 0 1) := by
  intro σ _ τ _ hne
  exact Set.disjoint_left.2 fun p h1 h2 ↦
    hne (tcode_injective ((code_eq θ σ p h1).symm.trans (code_eq θ τ p h2)))

/-- The source of every characteristic map of the grid is the open unit ball. -/
lemma source_T (θ : Circ) : ∀ (n : ℕ) (i : TCell n), (TMap θ n i).source = ball 0 1
  | 0, _ => rfl
  | 1, true => rfl
  | 1, false => rfl
  | 2, _ => rfl
  | _ + 3, e => e.elim

/-- Every characteristic map of the grid is continuous on the closed unit ball. -/
lemma continuousOn_T (θ : Circ) :
    ∀ (n : ℕ) (i : TCell n), ContinuousOn (TMap θ n i) (closedBall 0 1)
  | 0, _ => continuousOn_const
  | 1, true => (continuous_cH θ).continuousOn
  | 1, false => (continuous_cV θ).continuousOn
  | 2, _ => (continuous_c2 θ).continuousOn
  | _ + 3, e => e.elim

/-- The inverse of every characteristic map of the grid is continuous on its target. -/
lemma continuousOn_symm_T (θ : Circ) :
    ∀ (n : ℕ) (i : TCell n), ContinuousOn (TMap θ n i).symm (TMap θ n i).target
  | 0, _ => continuousOn_const
  | 1, true => continuousOn_cH_symm θ
  | 1, false => continuousOn_cV_symm θ
  | 2, _ => continuousOn_c2_symm θ
  | _ + 3, e => e.elim

/-- The grid has finitely many cells in each dimension. -/
lemma finite_T : ∀ n : ℕ, Finite (TCell n)
  | 0 => inferInstanceAs (Finite Unit)
  | 1 => inferInstanceAs (Finite Bool)
  | 2 => inferInstanceAs (Finite Unit)
  | _ + 3 => inferInstanceAs (Finite Empty)

/-- The point `(θ, θ)` lies in the union of the closed cells of dimension less than `1`. -/
lemma mem_vertex (θ : Circ) : (θ, θ) ∈ ⋃ (m : ℕ) (_ : m < 1) (j : TCell m),
    TMap θ m j '' closedBall 0 1 :=
  mem_iUnion₂.2 ⟨0, one_pos, mem_iUnion.2 ⟨(), by
    rw [show TMap θ 0 () = c0 θ from rfl, c0_closedBall θ]; rfl⟩⟩

/-- Every characteristic map of the grid maps the unit sphere into the union of the closed cells of
smaller dimension. -/
lemma mapsTo_T (θ : Circ) : ∀ (n : ℕ) (i : TCell n), MapsTo (TMap θ n i) (sphere 0 1)
    (⋃ (m : ℕ) (_ : m < n) (j : TCell m), TMap θ m j '' closedBall 0 1)
  | 0, _ => by rw [sphere_zero_eq]; exact mapsTo_empty _ _
  | 1, true => fun s hs ↦ by
    have h := (cH_sphere θ).subset (mem_image_of_mem _ hs)
    rw [mem_singleton_iff] at h
    exact h ▸ mem_vertex θ
  | 1, false => fun s hs ↦ by
    have h := (cV_sphere θ).subset (mem_image_of_mem _ hs)
    rw [mem_singleton_iff] at h
    exact h ▸ mem_vertex θ
  | 2, _ => fun s hs ↦ by
    rcases c2_sphere θ (mem_image_of_mem _ hs) with h | h
    · refine mem_iUnion₂.2 ⟨1, one_lt_two, mem_iUnion.2 ⟨false, ?_⟩⟩
      rw [show TMap θ 1 false = cV θ from rfl, cV_closedBall]; exact h
    · refine mem_iUnion₂.2 ⟨1, one_lt_two, mem_iUnion.2 ⟨true, ?_⟩⟩
      rw [show TMap θ 1 true = cH θ from rfl, cH_closedBall]; exact h
  | _ + 3, e => e.elim

/-- The torus grid through `(0, 0)`: the cell structure of the torus with one vertex, the two
edges `a` (horizontal, `true`) and `b` (vertical, `false`), and one square. -/
@[reducible] def cwT : CWComplex (univ : Set Tor) :=
  CWComplex.mkFinite univ TCell (TMap 0)
    (Filter.eventually_atTop.2 ⟨3, fun n hn ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [add_comm]; exact inferInstanceAs (IsEmpty Empty)⟩)
    finite_T (source_T 0) (continuousOn_T 0) (continuousOn_symm_T 0)
    (pairwiseDisjoint_T 0 _) (mapsTo_T 0)
    (eq_univ_of_forall fun p ↦ mem_iUnion₂.2 ⟨2, (), by
      rw [show TMap 0 2 () = c2 0 from rfl, c2_closedBall]; trivial⟩)

/-- The point of the boundary of the square on its `j`-th side (`0` right, `1` top,
`2` left, `3` bottom, counterclockwise), at the position `x ∈ [-1, 1]` along the side. -/
def sideVec : Fin 4 → ℝ → Fin 2 → ℝ
  | 0, x => ![1, x]
  | 1, x => ![-x, 1]
  | 2, x => ![-1, -x]
  | 3, x => ![x, -1]

/-- A vector `(x, y)` with `|x| ≤ 1` and `|y| ≤ 1`, one of the two being an equality, has norm `1`
in `Fin 2 → ℝ`. -/
lemma norm_pair_eq_one {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (h : |x| = 1 ∨ |y| = 1) :
    ‖(![x, y] : Fin 2 → ℝ)‖ = 1 := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_) ?_
  · fin_cases i <;> simpa [Real.norm_eq_abs]
  · rcases h with h | h
    · have := norm_le_pi_norm (![x, y] : Fin 2 → ℝ) 0
      simp only [Matrix.cons_val_zero, Real.norm_eq_abs, h] at this
      exact this
    · have := norm_le_pi_norm (![x, y] : Fin 2 → ℝ) 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Real.norm_eq_abs, h] at this
      exact this

/-- The point at a position `x` with `|x| ≤ 1` along a side of the square has norm `1`. -/
lemma norm_sideVec (j : Fin 4) {x : ℝ} (hx : |x| ≤ 1) : ‖sideVec j x‖ = 1 := by
  fin_cases j <;> simp only [sideVec] <;>
    exact norm_pair_eq_one (by simp [hx]) (by simp [hx]) (by simp)

/-- The point in direction `t` of the boundary of the square `[-1, 1]²`, run counterclockwise. -/
def squareLoop (t : ℝ) : Fin 2 → ℝ :=
  ‖![cos (((1 : ℤˣ) : ℤ) * t), sin (((1 : ℤˣ) : ℤ) * t)]‖⁻¹ •
    ![cos (((1 : ℤˣ) : ℤ) * t), sin (((1 : ℤˣ) : ℤ) * t)]

/-- If the direction `(cos t, sin t)` is a positive multiple of a vector `u` of norm `1`, then the
point of the square loop in direction `t` is `u`. -/
lemma squareLoop_one_eq {t c : ℝ} (hc : 0 < c) {u : Fin 2 → ℝ} (hu : ‖u‖ = 1)
    (h : (![cos t, sin t] : Fin 2 → ℝ) = c • u) :
    squareLoop t = u := by
  simp only [squareLoop, Units.val_one, Int.cast_one, one_mul,
    h, norm_smul, Real.norm_of_nonneg hc.le, hu, mul_one, smul_smul, inv_mul_cancel₀ hc.ne',
    one_smul]

/-- The tangent has absolute value at most `1` on `[-π/4, π/4]`. -/
lemma abs_tan_le {s : ℝ} (hs : s ∈ Icc (-(π / 4)) (π / 4)) : |tan s| ≤ 1 := by
  have hmem : ∀ r ∈ Icc (-(π / 4)) (π / 4), r ∈ Ioo (-(π / 2)) (π / 2) := fun r hr =>
    ⟨by linarith [hr.1, pi_pos], by linarith [hr.2, pi_pos]⟩
  have h1 := Real.strictMonoOn_tan.monotoneOn (hmem _ hs) (hmem (π / 4) ⟨by linarith [pi_pos],
    le_rfl⟩) hs.2
  have h2 := Real.strictMonoOn_tan.monotoneOn (hmem (-(π / 4)) ⟨le_rfl, by linarith [pi_pos]⟩)
    (hmem _ hs) hs.1
  rw [Real.tan_pi_div_four] at h1
  rw [Real.tan_neg, Real.tan_pi_div_four] at h2
  exact abs_le.2 ⟨h2, h1⟩

/-- The cosine is positive on `[-π/4, π/4]`. -/
lemma cos_pos_of_mem {s : ℝ} (hs : s ∈ Icc (-(π / 4)) (π / 4)) : 0 < cos s :=
  cos_pos_of_mem_Ioo ⟨by linarith [hs.1, pi_pos], by linarith [hs.2, pi_pos]⟩

/-- The chart loop of the square, run counterclockwise, on its `j`-th side. -/
lemma squareLoop_side (j : Fin 4) {s : ℝ} (hs : s ∈ Icc (-(π / 4)) (π / 4)) :
    squareLoop (s + (j : ℕ) * (π / 2)) =
      sideVec j (tan s) := by
  have hc := cos_pos_of_mem hs
  refine squareLoop_one_eq hc (norm_sideVec j (abs_tan_le hs)) ?_
  have ht : sin s = cos s * tan s := by rw [tan_eq_sin_div_cos]; field_simp
  have e1 : s + (1 : ℕ) * (π / 2) = s + π / 2 := by push_cast; ring
  have e2 : s + (2 : ℕ) * (π / 2) = s + π := by push_cast; ring
  have e3 : s + (3 : ℕ) * (π / 2) = s + π / 2 + π := by push_cast; ring
  fin_cases j
  · ext i; fin_cases i <;> simp [sideVec, ht]
  · simp only [Fin.mk_one, Fin.isValue, e1, cos_add_pi_div_two,
      sin_add_pi_div_two]
    ext i; fin_cases i <;> simp [sideVec, ht]
  · show ![cos (s + (2 : ℕ) * (π / 2)), sin (s + (2 : ℕ) * (π / 2))] = _
    rw [e2, cos_add_pi, sin_add_pi]
    ext i; fin_cases i <;> simp [sideVec, ht]
  · show ![cos (s + (3 : ℕ) * (π / 2)), sin (s + (3 : ℕ) * (π / 2))] = _
    rw [e3, cos_add_pi, sin_add_pi, cos_add_pi_div_two, sin_add_pi_div_two]
    ext i; fin_cases i <;> simp [sideVec, ht]

/-- The function `t ↦ tan (t - c)` maps the open interval `(c - π/4, c + π/4)` onto `(-1, 1)`. -/
lemma image_tan_sub (c : ℝ) :
    (fun t => tan (t - c)) '' Ioo (-(π / 4) + c) (π / 4 + c) = Ioo (-1) 1 := by
  have hmem : ∀ r ∈ Icc (-(π / 4)) (π / 4), r ∈ Ioo (-(π / 2)) (π / 2) := fun r hr =>
    ⟨by linarith [hr.1, pi_pos], by linarith [hr.2, pi_pos]⟩
  ext r
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hs : t - c ∈ Ioo (-(π / 4)) (π / 4) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1 := Real.strictMonoOn_tan (hmem _ (Ioo_subset_Icc_self hs))
      (hmem (π / 4) ⟨by linarith [pi_pos], le_rfl⟩) hs.2
    have h2 := Real.strictMonoOn_tan (hmem (-(π / 4)) ⟨le_rfl, by linarith [pi_pos]⟩)
      (hmem _ (Ioo_subset_Icc_self hs)) hs.1
    rw [Real.tan_pi_div_four] at h1
    rw [Real.tan_neg, Real.tan_pi_div_four] at h2
    exact ⟨h2, h1⟩
  · intro hr
    have h1 : arctan r < π / 4 := by
      rw [← Real.arctan_one]; exact Real.arctan_strictMono hr.2
    have h2 : -(π / 4) < arctan r := by
      rw [← Real.arctan_one, ← Real.arctan_neg]; exact Real.arctan_strictMono hr.1
    exact ⟨arctan r + c, ⟨by linarith, by linarith⟩, by simp [Real.tan_arctan]⟩

/-- The function `t ↦ tan (t - c)` is monotone on the open interval `(c - π/4, c + π/4)`. -/
lemma monotoneOn_tan_sub (c : ℝ) :
    MonotoneOn (fun t => tan (t - c)) (Ioo (-(π / 4) + c) (π / 4 + c)) := by
  intro a ha b hb hab
  exact Real.strictMonoOn_tan.monotoneOn ⟨by linarith [ha.1, pi_pos], by linarith [ha.2, pi_pos]⟩
    ⟨by linarith [hb.1, pi_pos], by linarith [hb.2, pi_pos]⟩ (by linarith)

/-- The boundary word `b a⁻¹ b⁻¹ a` of the torus square with sign `+1`, read counterclockwise
from the corner at angle `-π/4` (`true` is the horizontal edge `a`, `false` the vertical edge
`b`; the second component is `true` along the chart orientation of the edge). -/
def torusWord : List (@CWComplex.cell Tor _ univ cwT 1 × Bool) :=
  [(false, true), (true, false), (false, false), (true, true)]

/-- The chart of the 2-cell at `θ = 0` is the product of two arcs closing up at `0`. -/
lemma c2_apply (y : Fin 2 → ℝ) : c2 0 y = (arc 0 (y 0), arc 0 (y 1)) := rfl

/-- The chart of the 2-cell at `θ = 0` takes the point at position `-1` of each side of the square
to the vertex `(0, 0)`. -/
lemma c2_sideVec_neg_one (j : Fin 4) : c2 0 (sideVec j (-1)) = (0, 0) := by
  fin_cases j <;> simp [c2_apply, sideVec, arc_one, arc_neg_one]

/-- Along the `j`-th side of the square the chart of the 2-cell at `θ = 0` is the characteristic map
of the edge named by the `j`-th letter of the boundary word, run forwards or backwards as the sign
of that letter says. -/
lemma c2_sideVec (j : ℕ) (hj : j < 4) (x : ℝ) :
    c2 0 (sideVec ⟨j, hj⟩ x) = @CWComplex.map Tor _ univ cwT 1 (torusWord.get ⟨j, hj⟩).1
      (fun _ => if (torusWord.get ⟨j, hj⟩).2 then x else -x) := by
  interval_cases j
  · show c2 0 _ = (0, arc 0 x)
    simp [c2_apply, sideVec, arc_one]
  · show c2 0 _ = (arc 0 (-x), 0)
    simp [c2_apply, sideVec, arc_one]
  · show c2 0 _ = (0, arc 0 (-x))
    simp [c2_apply, sideVec, arc_neg_one]
  · show c2 0 _ = (arc 0 x, 0)
    simp [c2_apply, sideVec, arc_neg_one]

/-- The boundary of the torus square reads `b a⁻¹ b⁻¹ a`: the loop around the boundary of the
square `[-1, 1]²`, run counterclockwise and cut at its four corners (one-point gaps at the
vertex), runs along the four sides, each side the arc `tan` of an edge. The statement is the
condition on a boundary word of a 2-cell, written out for the square of the torus. -/
theorem torus_boundaryWord (c : @CWComplex.cell Tor _ univ cwT 2) :
    let γ : ℝ → Tor := fun θ => @CWComplex.map Tor _ univ cwT 2 c
      (‖![cos (((1 : ℤˣ) : ℤ) * θ), sin (((1 : ℤˣ) : ℤ) * θ)]‖⁻¹ •
        ![cos (((1 : ℤˣ) : ℤ) * θ), sin (((1 : ℤˣ) : ℤ) * θ)])
    (torusWord = [] ∧ ∃ v, ∀ θ, γ θ = @CWComplex.map Tor _ univ cwT 0 v 0) ∨
    ∃ θ : Fin (torusWord.length + 1) → ℝ, ∃ θ' : Fin torusWord.length → ℝ,
      θ (Fin.last _) = θ 0 + 2 * π ∧
      ∀ j : Fin torusWord.length, θ j.castSucc ≤ θ' j ∧ θ' j < θ j.succ ∧
        (∃ v, ∀ t ∈ Icc (θ j.castSucc) (θ' j), γ t = @CWComplex.map Tor _ univ cwT 0 v 0) ∧
        ∃ g : ℝ → ℝ, MonotoneOn g (Ioo (θ' j) (θ j.succ)) ∧
          g '' Ioo (θ' j) (θ j.succ) = Ioo (-1) 1 ∧
          ∀ t ∈ Ioo (θ' j) (θ j.succ),
            γ t = @CWComplex.map Tor _ univ cwT 1 (torusWord.get j).1 fun _ =>
              if (torusWord.get j).2 then g t else -g t := by
  refine Or.inr ⟨fun j => -(π / 4) + ((j : ℕ) : ℝ) * (π / 2),
    fun j => -(π / 4) + ((j : ℕ) : ℝ) * (π / 2), ?_, fun j => ?_⟩
  · show -(π / 4) + ((4 : ℕ) : ℝ) * (π / 2) = -(π / 4) + ((0 : ℕ) : ℝ) * (π / 2) + 2 * π
    push_cast; ring
  obtain ⟨j, hj⟩ := j
  have hj4 : j < 4 := hj
  have hγ : ∀ t, @CWComplex.map Tor _ univ cwT 2 c
      (‖![cos (((1 : ℤˣ) : ℤ) * t), sin (((1 : ℤˣ) : ℤ) * t)]‖⁻¹ •
        ![cos (((1 : ℤˣ) : ℤ) * t), sin (((1 : ℤˣ) : ℤ) * t)]) =
      c2 0 (squareLoop t) := fun t => rfl
  set a : ℝ := -(π / 4) + (j : ℝ) * (π / 2) with ha
  have hsucc : -(π / 4) + (((⟨j, hj⟩ : Fin torusWord.length).succ : ℕ) : ℝ) * (π / 2) =
      π / 4 + (j : ℝ) * (π / 2) := by
    simp only [Fin.val_succ]; push_cast; ring
  refine ⟨le_rfl, ?_, ⟨(), fun t ht => ?_⟩, fun t => tan (t - (j : ℝ) * (π / 2)), ?_, ?_,
    fun t ht => ?_⟩
  · beta_reduce; rw [hsucc]; show a < _; linarith [pi_pos]
  · beta_reduce at ht ⊢
    obtain rfl : t = a := le_antisymm ht.2 ht.1
    rw [hγ, show a = -(π / 4) + ((⟨j, hj4⟩ : Fin 4) : ℕ) * (π / 2) from rfl,
      squareLoop_side ⟨j, hj4⟩ ⟨le_rfl, by linarith [pi_pos]⟩, Real.tan_neg,
      Real.tan_pi_div_four, c2_sideVec_neg_one]
    rfl
  · beta_reduce; rw [hsucc]; exact monotoneOn_tan_sub _
  · beta_reduce; rw [hsucc]; exact image_tan_sub _
  · beta_reduce at ht ⊢
    rw [hsucc] at ht
    have hs : t - (j : ℝ) * (π / 2) ∈ Icc (-(π / 4)) (π / 4) :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [hγ, show t = (t - (j : ℝ) * (π / 2)) + ((⟨j, hj4⟩ : Fin 4) : ℕ) * (π / 2) by
      simp, squareLoop_side ⟨j, hj4⟩ hs, c2_sideVec j hj4]
    simp

/-- Adding an integer multiple of `2π` to the direction does not change the point of the square
loop. -/
lemma squareLoop_add_int_mul_two_pi (t : ℝ) (k : ℤ) :
    squareLoop (t + k * (2 * π)) = squareLoop t := by
  simp only [squareLoop, Units.val_one, Int.cast_one, one_mul, Real.cos_add_int_mul_two_pi,
    Real.sin_add_int_mul_two_pi]

/-- The chart loop of the square on the side reached after `m` quarter turns. -/
lemma squareLoop_side_int (m : ℤ) {s : ℝ} (hs : s ∈ Icc (-(π / 4)) (π / 4)) :
    squareLoop (s + m * (π / 2)) =
      sideVec ⟨(m % 4).toNat, by omega⟩ (tan s) := by
  have h4 : m = (m % 4).toNat + 4 * (m / 4) := by omega
  have e : s + (m : ℝ) * (π / 2) =
      s + ((m % 4).toNat : ℕ) * (π / 2) + ((m / 4 : ℤ) : ℝ) * (2 * π) := by
    have : (m : ℝ) = (((m % 4).toNat : ℕ) : ℝ) + 4 * ((m / 4 : ℤ) : ℝ) := by
      exact_mod_cast congrArg (Int.cast (R := ℝ)) h4
    rw [this]; ring
  rw [e, squareLoop_add_int_mul_two_pi]
  exact squareLoop_side ⟨(m % 4).toNat, by omega⟩ hs

/-- For `x` in `[-1, 1]` the chart of the 2-cell at `θ = 0` takes the point at position `x` of a
side of the square to the vertex `(0, 0)` exactly when `x` is `-1` or `1`. -/
lemma c2_sideVec_eq_vertex_iff (j : Fin 4) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    c2 0 (sideVec j x) = (0, 0) ↔ x = -1 ∨ x = 1 := by
  have hx' : -x ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hneg : (x = 1 ∨ -x = 1) ↔ (x = -1 ∨ x = 1) := by
    constructor <;> rintro (h | h) <;> first | (left; linarith) | (right; linarith)
  fin_cases j
  · simp [c2_apply, sideVec, arc_one, arc_mem_iff hx]
  · simp [c2_apply, sideVec, arc_one, arc_mem_iff hx', hneg]
  · simp [c2_apply, sideVec, arc_neg_one, arc_mem_iff hx', hneg]
  · simp [c2_apply, sideVec, arc_neg_one, arc_mem_iff hx]

/-- The chart loop of the torus square meets the vertex exactly at the corners of the square, the
angles `π/4 + m π/2`. -/
theorem c2_squareLoop_eq_vertex_iff (t : ℝ) :
    c2 0 (squareLoop t) = (0, 0) ↔ ∃ m : ℤ, t = π / 4 + m * (π / 2) := by
  have hpi := pi_pos
  constructor
  · intro h
    set m : ℤ := ⌊(t + π / 4) / (π / 2)⌋ with hm
    have h1 : (m : ℝ) ≤ (t + π / 4) / (π / 2) := Int.floor_le _
    have h2 : (t + π / 4) / (π / 2) < m + 1 := Int.lt_floor_add_one _
    rw [le_div_iff₀ (by positivity)] at h1
    rw [div_lt_iff₀ (by positivity)] at h2
    have hs : t - m * (π / 2) ∈ Icc (-(π / 4)) (π / 4) := ⟨by linarith, by linarith⟩
    have hs2 : t - m * (π / 2) < π / 4 := by linarith
    have e : t = (t - m * (π / 2)) + m * (π / 2) := by ring
    rw [e, squareLoop_side_int m hs, c2_sideVec_eq_vertex_iff _ (abs_le.1 (abs_tan_le hs))] at h
    have hmem : ∀ r ∈ Icc (-(π / 4)) (π / 4), r ∈ Ioo (-(π / 2)) (π / 2) := fun r hr =>
      ⟨by linarith [hr.1], by linarith [hr.2]⟩
    rcases h with h | h
    · have h3 : t - m * (π / 2) = -(π / 4) := by
        refine Real.injOn_tan (hmem _ hs) (hmem _ ⟨le_rfl, by linarith⟩) ?_
        rw [h, Real.tan_neg, Real.tan_pi_div_four]
      exact ⟨m - 1, by push_cast; linarith⟩
    · have h3 := Real.strictMonoOn_tan (hmem _ hs) (hmem (π / 4) ⟨by linarith, le_rfl⟩) hs2
      rw [h, Real.tan_pi_div_four] at h3
      exact absurd h3 (lt_irrefl _)
  · rintro ⟨m, rfl⟩
    have hs : -(π / 4) ∈ Icc (-(π / 4)) (π / 4) := ⟨le_rfl, by linarith⟩
    have e : π / 4 + (m : ℝ) * (π / 2) = -(π / 4) + ((m + 1 : ℤ) : ℝ) * (π / 2) := by
      push_cast; ring
    rw [e, squareLoop_side_int (m + 1) hs, Real.tan_neg, Real.tan_pi_div_four, c2_sideVec_neg_one]

/-- Cutting the chart loop of the torus square into closed gaps at the vertex and open arcs off
the vertex: every gap is a corner of the square and every arc is a side, a quarter turn. -/
theorem torus_cut_step {n : ℕ} {θ : Fin (n + 1) → ℝ} {θ' : Fin n → ℝ}
    (hend : c2 0 (squareLoop (θ (Fin.last n))) = (0, 0))
    (h : ∀ j : Fin n, θ j.castSucc ≤ θ' j ∧ θ' j < θ j.succ ∧
      (∀ t ∈ Icc (θ j.castSucc) (θ' j), c2 0 (squareLoop t) = (0, 0)) ∧
      ∀ t ∈ Ioo (θ' j) (θ j.succ), c2 0 (squareLoop t) ≠ (0, 0)) (j : Fin n) :
    θ' j = θ j.castSucc ∧ θ j.succ = θ j.castSucc + π / 2 := by
  have hpi := pi_pos
  obtain ⟨h1, h2, h3, h4⟩ := h j
  obtain ⟨m, hm⟩ := (c2_squareLoop_eq_vertex_iff _).1 (h3 _ ⟨le_rfl, h1⟩)
  have hgap : θ' j = θ j.castSucc := by
    by_contra hne
    have hlt : θ j.castSucc < θ' j := lt_of_le_of_ne h1 (Ne.symm hne)
    obtain ⟨m', hm'⟩ := (c2_squareLoop_eq_vertex_iff (min (θ' j) (θ j.castSucc + π / 4))).1
      (h3 _ ⟨le_min h1 (by linarith), min_le_left _ _⟩)
    have ha : θ j.castSucc < min (θ' j) (θ j.castSucc + π / 4) := lt_min hlt (by linarith)
    have hb : min (θ' j) (θ j.castSucc + π / 4) ≤ θ j.castSucc + π / 4 := min_le_right _ _
    rw [hm', hm] at ha
    rw [hm', hm] at hb
    have h5 : (m : ℝ) < m' := by nlinarith
    have h6 : (m' : ℝ) < m + 1 := by nlinarith
    have h7 : m < m' := by exact_mod_cast h5
    have h8 : m' < m + 1 := by exact_mod_cast h6
    omega
  have hsucc : c2 0 (squareLoop (θ j.succ)) = (0, 0) := by
    by_cases hj : (j : ℕ) + 1 < n
    · have e : j.succ = (⟨(j : ℕ) + 1, hj⟩ : Fin n).castSucc := Fin.ext rfl
      rw [e]
      exact (h ⟨(j : ℕ) + 1, hj⟩).2.2.1 _ ⟨le_rfl, (h ⟨(j : ℕ) + 1, hj⟩).1⟩
    · have e : j.succ = Fin.last n := Fin.ext (by simp; omega)
      rw [e]; exact hend
  obtain ⟨m'', hm''⟩ := (c2_squareLoop_eq_vertex_iff _).1 hsucc
  refine ⟨hgap, ?_⟩
  rw [hgap] at h2 h4
  have h5 : (m : ℝ) < m'' := by rw [hm, hm''] at h2; nlinarith
  have h6 : m < m'' := by exact_mod_cast h5
  have h7 : m'' ≤ m + 1 := by
    by_contra hgt
    have h8 : m + 2 ≤ m'' := by omega
    have h9 : ((m + 2 : ℤ) : ℝ) ≤ m'' := by exact_mod_cast h8
    push_cast at h9
    refine h4 (π / 4 + ((m + 1 : ℤ) : ℝ) * (π / 2)) ⟨?_, ?_⟩
      ((c2_squareLoop_eq_vertex_iff _).2 ⟨m + 1, rfl⟩)
    · rw [hm]; push_cast; nlinarith
    · rw [hm'']; push_cast; nlinarith
  have h8 : m'' = m + 1 := by omega
  rw [hm'', hm, h8]; push_cast; ring

/-- The number of sides: if the chart loop of the torus square is cut into `n` closed gaps at
the vertex and `n` open arcs off the vertex, over `k` quarter turns in all, then `n = k`. -/
theorem torus_cut_card {n : ℕ} {θ : Fin (n + 1) → ℝ} {θ' : Fin n → ℝ} {k : ℤ}
    (hlast : θ (Fin.last n) = θ 0 + k * (π / 2))
    (h : ∀ j : Fin n, θ j.castSucc ≤ θ' j ∧ θ' j < θ j.succ ∧
      (∀ t ∈ Icc (θ j.castSucc) (θ' j), c2 0 (squareLoop t) = (0, 0)) ∧
      ∀ t ∈ Ioo (θ' j) (θ j.succ), c2 0 (squareLoop t) ≠ (0, 0)) :
    (n : ℤ) = k := by
  have hpi := pi_pos
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : θ (Fin.last 0) = θ 0 := rfl
    have hk : (k : ℝ) * (π / 2) = 0 := by linarith
    have hk' : (k : ℝ) = 0 := by nlinarith
    exact_mod_cast hk'.symm
  have hend : c2 0 (squareLoop (θ (Fin.last n))) = (0, 0) := by
    obtain ⟨m, hm⟩ := (c2_squareLoop_eq_vertex_iff _).1
      ((h ⟨0, hn⟩).2.2.1 _ ⟨le_rfl, (h ⟨0, hn⟩).1⟩)
    have e : (⟨0, hn⟩ : Fin n).castSucc = 0 := Fin.ext rfl
    rw [e] at hm
    refine (c2_squareLoop_eq_vertex_iff _).2 ⟨m + k, ?_⟩
    rw [hlast, hm]; push_cast; ring
  have hstep := torus_cut_step hend h
  have key : ∀ j : Fin (n + 1), θ j = θ 0 + ((j : ℕ) : ℝ) * (π / 2) := by
    intro j
    induction j using Fin.induction with
    | zero => simp
    | succ i ih => rw [(hstep i).2, ih]; simp only [Fin.val_succ, Fin.val_castSucc]; push_cast; ring
  have h1 := key (Fin.last n)
  rw [hlast, Fin.val_last] at h1
  have h2 : (k : ℝ) = n := by nlinarith
  exact_mod_cast h2.symm

/-- The open edges of the torus grid miss the vertex. -/
lemma edge_ne_vertex (e : @CWComplex.cell Tor _ univ cwT 1) {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    @CWComplex.map Tor _ univ cwT 1 e (fun _ => r) ≠ (0, 0) := by
  have h0 : arc 0 r ≠ 0 := (arc 0).map_source hr
  cases e
  · show ((0 : Circ), arc 0 r) ≠ (0, 0)
    exact fun h => h0 (congrArg Prod.snd h)
  · show (arc 0 r, (0 : Circ)) ≠ (0, 0)
    exact fun h => h0 (congrArg Prod.fst h)

/-- The chart loop of the torus square along its `s`-th side, the arc `tan` of an edge. -/
lemma torus_side_arc (c : @CWComplex.cell Tor _ univ cwT 2) (s : ℕ) (hs : s < 4) :
    MonotoneOn (fun t => tan (t - (s : ℝ) * (π / 2)))
        (Ioo (-(π / 4) + (s : ℝ) * (π / 2)) (π / 4 + (s : ℝ) * (π / 2))) ∧
      (fun t => tan (t - (s : ℝ) * (π / 2))) ''
          Ioo (-(π / 4) + (s : ℝ) * (π / 2)) (π / 4 + (s : ℝ) * (π / 2)) = Ioo (-1) 1 ∧
      ∀ t ∈ Ioo (-(π / 4) + (s : ℝ) * (π / 2)) (π / 4 + (s : ℝ) * (π / 2)),
        @CWComplex.map Tor _ univ cwT 2 c
            (‖![cos (((1 : ℤˣ) : ℤ) * t), sin (((1 : ℤˣ) : ℤ) * t)]‖⁻¹ •
              ![cos (((1 : ℤˣ) : ℤ) * t), sin (((1 : ℤˣ) : ℤ) * t)]) =
          @CWComplex.map Tor _ univ cwT 1 (torusWord.get ⟨s, hs⟩).1 fun _ =>
            if (torusWord.get ⟨s, hs⟩).2 then tan (t - (s : ℝ) * (π / 2))
            else -tan (t - (s : ℝ) * (π / 2)) := by
  refine ⟨monotoneOn_tan_sub _, image_tan_sub _, fun t ht => ?_⟩
  have hs' : t - (s : ℝ) * (π / 2) ∈ Icc (-(π / 4)) (π / 4) :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  show c2 0 (squareLoop t) = _
  rw [show t = (t - (s : ℝ) * (π / 2)) + ((⟨s, hs⟩ : Fin 4) : ℕ) * (π / 2) by simp,
    squareLoop_side ⟨s, hs⟩ hs', c2_sideVec s hs]
  simp

/-- The number of letters of a word read around the torus square over `k` quarter turns: if the
chart loop, run counterclockwise over the angle `k π/2`, alternates closed gaps at a vertex and
open arcs traversing the open edges of the word `w`, then `w` has `k` letters. The hypothesis is
the condition on a boundary word of a 2-cell, written out for the square of the torus, with
`k π/2` in place of the full turn. -/
theorem torus_word_length (c : @CWComplex.cell Tor _ univ cwT 2)
    (w : List (@CWComplex.cell Tor _ univ cwT 1 × Bool)) (k : ℤ)
    (h : ∃ θ : Fin (w.length + 1) → ℝ, ∃ θ' : Fin w.length → ℝ,
      θ (Fin.last _) = θ 0 + k * (π / 2) ∧
      ∀ j : Fin w.length, θ j.castSucc ≤ θ' j ∧ θ' j < θ j.succ ∧
        (∃ v, ∀ t ∈ Icc (θ j.castSucc) (θ' j), @CWComplex.map Tor _ univ cwT 2 c
            (‖![cos (((1 : ℤˣ) : ℤ) * t), sin (((1 : ℤˣ) : ℤ) * t)]‖⁻¹ •
              ![cos (((1 : ℤˣ) : ℤ) * t), sin (((1 : ℤˣ) : ℤ) * t)]) =
          @CWComplex.map Tor _ univ cwT 0 v 0) ∧
        ∃ g : ℝ → ℝ, MonotoneOn g (Ioo (θ' j) (θ j.succ)) ∧
          g '' Ioo (θ' j) (θ j.succ) = Ioo (-1) 1 ∧
          ∀ t ∈ Ioo (θ' j) (θ j.succ), @CWComplex.map Tor _ univ cwT 2 c
              (‖![cos (((1 : ℤˣ) : ℤ) * t), sin (((1 : ℤˣ) : ℤ) * t)]‖⁻¹ •
                ![cos (((1 : ℤˣ) : ℤ) * t), sin (((1 : ℤˣ) : ℤ) * t)]) =
            @CWComplex.map Tor _ univ cwT 1 (w.get j).1 fun _ =>
              if (w.get j).2 then g t else -g t) :
    (w.length : ℤ) = k := by
  obtain ⟨θ, θ', hlast, h⟩ := h
  refine torus_cut_card hlast fun j => ⟨(h j).1, (h j).2.1, ?_, ?_⟩
  · obtain ⟨v, hv⟩ := (h j).2.2.1
    exact fun t ht => hv t ht
  · obtain ⟨g, -, himg, hg⟩ := (h j).2.2.2
    intro t ht
    have hgt : g t ∈ Ioo (-1 : ℝ) 1 := himg ▸ mem_image_of_mem g ht
    have h1 : c2 0 (squareLoop t) = _ := hg t ht
    rw [h1]
    refine edge_ne_vertex _ ?_
    split_ifs
    · exact hgt
    · exact ⟨by linarith [hgt.2], by linarith [hgt.1]⟩

end TorusSquare
