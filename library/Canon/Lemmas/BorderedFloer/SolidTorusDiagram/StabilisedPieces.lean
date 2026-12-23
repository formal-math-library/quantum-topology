/-
The solid torus with a square cross-section and a tunnel through it.
-/
import Canon.Lemmas.BorderedFloer.SolidTorus

/-!
# The drilled solid torus

The disc is carried radially onto the square, so a point of the solid torus has two coordinates in
a square and an angle.  The inner solid torus becomes the product of an annulus and an interval.
Without a vertical tunnel it is a handlebody of genus two, and the collar together with the tunnel
is what is left of the solid torus.

## Main definitions

* `BorderedFloer.BorderedDiagramTest.ringCoord`, `BorderedFloer.BorderedDiagramTest.ringPoint`: the
  annulus under the inner solid torus.
* `BorderedFloer.BorderedDiagramTest.drilledCore`, `BorderedFloer.BorderedDiagramTest.joinedCollar`:
  the two pieces.

## Main results

* `BorderedFloer.BorderedDiagramTest.exists_homeomorph_drilled`: a handlebody of genus two.
-/

open Set Topology Metric

namespace BorderedFloer.BorderedDiagramTest

open SolidTorus

noncomputable section

/-- The larger of the absolute values of the two coordinates. -/
def supNorm : Seminorm ℝ ℂ :=
  (normSeminorm ℝ (ℝ × ℝ)).comp Complex.equivRealProdLm.toLinearMap

theorem supNorm_apply (z : ℂ) : supNorm z = max |z.re| |z.im| := rfl

/-- The homeomorphism of the plane that carries each disc about the origin radially onto the
square around it. -/
def toSquare : ℂ ≃ₜ ℂ :=
  gaugeRescaleHomeomorph (ball 0 1) (supNorm.ball 0 1) (convex_ball 0 1) (ball_mem_nhds 0 one_pos)
    (NormedSpace.isVonNBounded_iff ℝ |>.2 isBounded_ball) (supNorm.convex_ball 0 1)
    (Filter.mem_of_superset (ball_mem_nhds 0 one_pos) fun z hz => by
      rw [mem_ball_zero_iff] at hz
      rw [Seminorm.mem_ball_zero, supNorm_apply]
      exact max_lt ((Complex.abs_re_le_norm z).trans_lt hz)
        ((Complex.abs_im_le_norm z).trans_lt hz))
    (NormedSpace.isVonNBounded_iff ℝ |>.2 <| (isBounded_ball (x := (0 : ℂ)) (r := 2)).subset
      fun z hz => by
        rw [Seminorm.mem_ball_zero, supNorm_apply, max_lt_iff] at hz
        rw [mem_ball_zero_iff]
        exact (Complex.norm_le_abs_re_add_abs_im z).trans_lt (by linarith))

theorem toSquare_apply (z : ℂ) : toSquare z = (‖z‖ / supNorm z) • z := by
  change gaugeRescale _ _ z = _
  rw [gaugeRescale_def, Seminorm.gauge_ball, gauge_unit_ball]

theorem supNorm_toSquare (z : ℂ) : supNorm (toSquare z) = ‖z‖ := by
  rw [toSquare_apply, map_smul_eq_mul, Real.norm_of_nonneg (by positivity)]
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · refine div_mul_cancel₀ _ fun h => hz ?_
    rw [supNorm_apply] at h
    have h1 := le_max_left |z.re| |z.im|
    have h2 := le_max_right |z.re| |z.im|
    rw [h] at h1 h2
    exact Complex.ext (abs_nonpos_iff.1 h1) (abs_nonpos_iff.1 h2)

/-! ### Coordinates of the solid torus -/

/-- The abscissa of a point of the solid torus in the square. -/
def abscissa (p : Space) : ℝ := (toSquare p.1).re

/-- The ordinate of a point of the solid torus in the square. -/
def ordinate (p : Space) : ℝ := (toSquare p.1).im

theorem continuous_abscissa : Continuous abscissa :=
  Complex.continuous_re.comp (toSquare.continuous.comp (by fun_prop))

theorem continuous_ordinate : Continuous ordinate :=
  Complex.continuous_im.comp (toSquare.continuous.comp (by fun_prop))

theorem norm_eq_max (p : Space) : ‖(p.1 : ℂ)‖ = max |abscissa p| |ordinate p| :=
  (supNorm_toSquare _).symm.trans (supNorm_apply _)

/-- Points of nonnegative real part have nonnegative abscissa. -/
theorem abscissa_nonneg {p : Space} (h : 0 ≤ (p.1 : ℂ).re) : 0 ≤ abscissa p := by
  rw [abscissa, toSquare_apply, Complex.smul_re]
  exact mul_nonneg (by positivity) h

/-- A number moved into the interval `[-2, 2]`. -/
def cut (x : ℝ) : ℝ := max (-2) (min 2 x)

theorem abs_cut (x : ℝ) : |cut x| ≤ 2 :=
  abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem cut_eq {x : ℝ} (hx : |x| ≤ 2) : cut x = x := by
  rw [abs_le] at hx
  rw [cut, min_eq_right hx.2, max_eq_right hx.1]

/-- The point of the solid torus with given coordinates in the square, cut off at the sides. -/
def boxPoint (x y : ℝ) (v : Circle) : Space :=
  (⟨toSquare.symm ⟨cut x, cut y⟩, by
    rw [mem_closedBall_zero_iff, ← supNorm_toSquare, toSquare.apply_symm_apply]
    exact max_le (abs_cut x) (abs_cut y)⟩, v)

theorem continuous_boxPoint : Continuous fun q : ℝ × ℝ × Circle => boxPoint q.1 q.2.1 q.2.2 := by
  have h : Continuous fun q : ℝ × ℝ × Circle => (⟨cut q.1, cut q.2.1⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp
      (show Continuous fun q : ℝ × ℝ × Circle => (cut q.1, cut q.2.1) by unfold cut; fun_prop)
  exact ((toSquare.symm.continuous.comp h).subtype_mk _).prodMk (by fun_prop)

theorem coords_boxPoint {x y : ℝ} (hx : |x| ≤ 2) (hy : |y| ≤ 2) (v : Circle) :
    abscissa (boxPoint x y v) = x ∧ ordinate (boxPoint x y v) = y := by
  have h : toSquare ((boxPoint x y v).1 : ℂ) = ⟨cut x, cut y⟩ := toSquare.apply_symm_apply _
  rw [abscissa, ordinate, h, cut_eq hx, cut_eq hy]
  exact ⟨rfl, rfl⟩

theorem boxPoint_coords (p : Space) : boxPoint (abscissa p) (ordinate p) p.2 = p := by
  have h := norm_eq_max p ▸ mem_closedBall_zero_iff.1 p.1.2
  rw [max_le_iff] at h
  refine Prod.ext (Subtype.ext ?_) rfl
  change toSquare.symm ⟨cut (abscissa p), cut (ordinate p)⟩ = _
  rw [cut_eq h.1, cut_eq h.2]
  exact toSquare.symm_apply_apply _

/-! ### The annulus times an interval -/

/-- The distance from the origin, in the annulus of radii `1 / 4` and `3`, of the points of given
abscissa. -/
def ringRadius (x : ℝ) : ℝ := max (1 / 4) ((13 + 11 * x) / 8)

theorem ringRadius_eq {x : ℝ} (hx : -1 ≤ x) : ringRadius x = (13 + 11 * x) / 8 :=
  max_eq_right (by linarith)

theorem ringRadius_pos (x : ℝ) : 0 < ringRadius x :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

/-- The point of the annulus under a point of the solid torus. -/
def ringCoord (p : Space) : ℂ := ringRadius (abscissa p) * p.2

theorem continuous_ringCoord : Continuous ringCoord := by
  have := continuous_abscissa
  unfold ringCoord ringRadius
  fun_prop

theorem norm_ringCoord (p : Space) : ‖ringCoord p‖ = ringRadius (abscissa p) := by
  rw [ringCoord, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (ringRadius_pos _).le]

/-- The point over a point of the annulus at a given height. -/
def ringPoint (q : ℂ) (y : ℝ) : Space :=
  boxPoint ((8 * ‖q‖ - 13) / 11) y (Circle.exp q.arg)

theorem ringPoint_ringCoord {p : Space} (h : -1 ≤ abscissa p) :
    ringPoint (ringCoord p) (ordinate p) = p := by
  have h1 : Circle.exp (ringCoord p).arg = p.2 := by
    rw [ringCoord, Complex.arg_real_mul _ (ringRadius_pos _), Circle.exp_arg]
  rw [ringPoint, h1, norm_ringCoord, ringRadius_eq h]
  convert boxPoint_coords p using 2
  ring

theorem abscissa_ringPoint {q : ℂ} {y : ℝ} (h1 : 1 / 4 ≤ ‖q‖) (h3 : ‖q‖ ≤ 3) (hy : |y| ≤ 2) :
    abscissa (ringPoint q y) = (8 * ‖q‖ - 13) / 11 ∧ ordinate (ringPoint q y) = y :=
  coords_boxPoint (abs_le.2 ⟨by linarith, by linarith⟩) hy _

theorem ringCoord_ringPoint {q : ℂ} {y : ℝ} (h1 : 1 / 4 ≤ ‖q‖) (h3 : ‖q‖ ≤ 3) (hy : |y| ≤ 2) :
    ringCoord (ringPoint q y) = q := by
  rw [ringCoord, (abscissa_ringPoint h1 h3 hy).1, ringRadius_eq (by linarith),
    show (13 + 11 * ((8 * ‖q‖ - 13) / 11)) / 8 = ‖q‖ by ring]
  change (‖q‖ : ℂ) * (Circle.exp q.arg : ℂ) = q
  rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]

/-! ### The pieces -/

/-- The inner solid torus without an open vertical tunnel. -/
def drilledCore : Set Space := {p | p ∈ core ∧ 1 / 4 ≤ ‖ringCoord p - 1‖}

/-- The collar with the closed tunnel. -/
def joinedCollar : Set Space := {p | p ∈ collar ∨ ‖ringCoord p - 1‖ ≤ 1 / 4}

theorem isClosed_drilledCore : IsClosed drilledCore :=
  (isClosed_le (by fun_prop) continuous_const).inter
    (isClosed_le continuous_const (continuous_ringCoord.sub continuous_const).norm)

/-- The collar with the tunnel is closed and covers the solid torus with the drilled inner one,
which misses the boundary. -/
theorem stabilisedPieces_spec : IsClosed joinedCollar ∧ joinedCollar ∪ drilledCore = univ ∧
    Disjoint drilledCore edge := by
  refine ⟨(isClosed_le continuous_const (by fun_prop)).union
    (isClosed_le (continuous_ringCoord.sub continuous_const).norm continuous_const),
    eq_univ_of_forall fun p => ?_, disjoint_left.2 fun p h h' => ?_⟩
  · simp only [joinedCollar, drilledCore, collar, core, mem_union, mem_ofPred_eq]
    have := le_total 1 ‖(p.1 : ℂ)‖
    have := le_total ‖ringCoord p - 1‖ (1 / 4)
    tauto
  · have h1 := h.1
    simp only [core, edge, mem_ofPred_eq] at h1 h'
    linarith

/-- A point of the inner solid torus has its coordinates in the unit square, one of them at an end
exactly on the boundary. -/
theorem mem_core_iff (p : Space) : (p ∈ core ↔ |abscissa p| ≤ 1 ∧ |ordinate p| ≤ 1) ∧
    (p ∈ collar ↔ 1 ≤ |abscissa p| ∨ 1 ≤ |ordinate p|) := by
  simp only [core, collar, mem_ofPred_eq, norm_eq_max, max_le_iff, le_max_iff, and_self]

theorem exists_homeomorph_drilled : ∃ e : drilledCore ≃ₜ Manifold3.handlebody (1 + 1),
    ∀ x : drilledCore, (x : Space) ∈ joinedCollar ↔
      (e x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody (1 + 1)) := by
  have hdisc : ∀ z : ℂ, z ∈ Manifold3.discWithHoles (1 + 1) ↔
      ‖z‖ ≤ 3 ∧ 1 / 4 ≤ ‖z‖ ∧ 1 / 4 ≤ ‖z - 1‖ := fun z => by
    simp only [Manifold3.discWithHoles, mem_ofPred_eq]
    norm_num [Nat.le_one_iff_eq_zero_or_eq_one]
  have hmem : ∀ p : drilledCore, (ringCoord p, (ordinate p + 1) / 2) ∈
      Manifold3.handlebody (1 + 1) := fun p => by
    obtain ⟨hx, hy⟩ := (mem_core_iff p).1.1 p.2.1
    rw [abs_le] at hx hy
    refine ⟨(hdisc _).2 ⟨?_, ?_, p.2.2⟩, ?_, ?_⟩ <;>
      simp only [norm_ringCoord, ringRadius_eq hx.1] <;> linarith
  let f : drilledCore → Manifold3.handlebody (1 + 1) := fun p => ⟨_, hmem p⟩
  have hf : Continuous f := ((continuous_ringCoord.comp continuous_subtype_val).prodMk
    (((continuous_ordinate.comp continuous_subtype_val).add
      continuous_const).div_const 2)).subtype_mk _
  have hb : Function.Bijective f := by
    refine ⟨fun p p' e => ?_, fun ⟨⟨q, t⟩, hq, ht⟩ => ?_⟩
    · have e1 : ringCoord p = ringCoord p' := congrArg Prod.fst (congrArg Subtype.val e)
      have e2 : (ordinate p + 1) / 2 = (ordinate p' + 1) / 2 :=
        congrArg Prod.snd (congrArg Subtype.val e)
      have hx := (abs_le.1 ((mem_core_iff p).1.1 p.2.1).1).1
      have hx' := (abs_le.1 ((mem_core_iff p').1.1 p'.2.1).1).1
      refine Subtype.ext ?_
      rw [← ringPoint_ringCoord hx, ← ringPoint_ringCoord hx', e1,
        show ordinate p = ordinate p' by linarith]
    · obtain ⟨h3, h1, h2⟩ := (hdisc q).1 hq
      have hy : |2 * t - 1| ≤ 1 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hy2 : |2 * t - 1| ≤ 2 := hy.trans one_le_two
      obtain ⟨e1, e2⟩ := abscissa_ringPoint h1 h3 hy2
      have e3 := ringCoord_ringPoint h1 h3 hy2
      refine ⟨⟨ringPoint q (2 * t - 1), (mem_core_iff _).1.2 ⟨?_, ?_⟩, ?_⟩,
        Subtype.ext (Prod.ext e3 ?_)⟩
      · rw [e1, abs_le]
        constructor <;> linarith
      · rwa [e2]
      · rwa [e3]
      · change (ordinate (ringPoint q (2 * t - 1)) + 1) / 2 = t
        rw [e2]; ring
  have : CompactSpace drilledCore := isCompact_iff_compactSpace.1 isClosed_drilledCore.isCompact
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb) hf, fun p => ?_⟩
  change _ ↔ ((ringCoord p, (ordinate p + 1) / 2) : ℂ × ℝ) ∈ _
  obtain ⟨hx, hy⟩ := (mem_core_iff p).1.1 p.2.1
  have hd := (hmem p).1
  have ht := (hmem p).2
  have hr := ringRadius_eq (abs_le.1 hx).1
  have h2 := p.2.2
  rw [Manifold3.frontier_handlebody, Manifold3.frontier_discWithHoles]
  simp only [mem_union, mem_prod, hd, ht, true_and, and_true, mem_insert_iff, mem_singleton_iff,
    mem_ofPred_eq, norm_ringCoord, hr, joinedCollar, (mem_core_iff _).2]
  have hk : (∃ k < 1 + 1, ‖ringCoord p - (k : ℕ)‖ = 1 / 4) ↔
      (13 + 11 * abscissa p) / 8 = 1 / 4 ∨ ‖ringCoord p - 1‖ = 1 / 4 := by
    rw [← hr, ← norm_ringCoord]
    constructor
    · rintro ⟨k, hk, h⟩
      interval_cases k
      · exact Or.inl (by simpa using h)
      · exact Or.inr (by simpa using h)
    · rintro (h | h)
      · exact ⟨0, by norm_num, by simpa using h⟩
      · exact ⟨1, by norm_num, by simpa using h⟩
  rw [hk, le_abs, le_abs]
  rw [abs_le] at hx hy
  push_cast
  constructor
  · rintro (((h | h) | h | h) | h)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inl (Or.inr (by linarith))
    · exact Or.inl (Or.inl (by linarith))
    · exact Or.inr (Or.inr (Or.inr (le_antisymm h h2)))
  · rintro ((h | h) | h | h | h)
    · exact Or.inl (Or.inr (Or.inr (by linarith)))
    · exact Or.inl (Or.inr (Or.inl (by linarith)))
    · exact Or.inl (Or.inl (Or.inl (by linarith)))
    · exact Or.inl (Or.inl (Or.inr (by linarith)))
    · exact Or.inr h.le

end

end BorderedFloer.BorderedDiagramTest
