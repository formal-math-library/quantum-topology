import Canon.Bordism.Higher.FoldedStrip
import Mathlib.Topology.Connected.Basic

/-!
# Squares of framed surfaces for the noncompact part

Framed surfaces over a square of cuts that meet or miss their lower cuts: quadrics that descend
to every lower height, a cup, a cap with a cup above it, and a torus.

## Main definitions

* `CobordismProgram.cupSquare`: the disc from the empty 1-manifold to the circle, with its
  target `CobordismProgram.circleArrow`.
* `CobordismProgram.discsSquare`: two discs, one below the middle height and one above it.
* `CobordismProgram.torusSquare`: a torus that meets no cut.

## Main results

* `CobordismProgram.mem_support_levelSurface`: the points of a surface cut out by one equation.
* `CobordismProgram.exists_descending_set`: descending along a quadric.
-/

open CategoryTheory Opposite Simplicial HigherCat HigherBord Bundle

open scoped ContDiff

noncomputable section

namespace CobordismProgram

/-- The vertices of the level `(1, 1)` of the framed bordisms. -/
abbrev FramedSquare : Type :=
  StableStrTuple (EuclideanSpace ℝ (Fin 2)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2)))
    2 2 1 (fun i => ((![⦋1⦌, ⦋1⦌] : Fin 2 → SimplexCategory) i).len) 0

/-- The points under the graph of a surface cut out by one equation. -/
theorem mem_support_levelSurface {k : Fin 2 → ℕ} {I : ∀ i, IntSimplex (k i) 0}
    {G : (Fin 1 → ℝ) × (Fin 2 → ℝ) → ℝ} (h : CutsOutSurface I G)
    (L : levelSurface I G → ((Fin 1 → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hL : ∀ (x : levelSurface I G) u, fderiv ℝ G (x.1.1, x.1.2.1) u = 0 → L x u = 0 → u = 0)
    (hc : Continuous fun p : levelSurface I G × ((Fin 1 → ℝ) × (Fin 2 → ℝ)) => L p.1 p.2)
    (y : TotalInf 2 0) :
    y ∈ GraphInf.support _ _ (StrSimplex.levelSurface I G h L hL hc).graphInf ↔
      (∃ v, extendZero 1 v = y.1 ∧ G (v, y.2.1) = 0) ∧ y.2 ∈ boxFamily I := by
  change y ∈ (fun z : GraphInf _ _ 2 0 => z.1.1) '' _ ↔ _
  rw [StrSimplex.image_graphInf]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x.1, rfl, hx.1⟩, hx.2⟩
  · rintro ⟨⟨v, hv, hG⟩, hb⟩
    exact ⟨(v, y.2), ⟨hG, hb⟩, Prod.ext hv rfl⟩

/-- On the surface `a H² + b X² = Y` with `a < 0`, a point above the height `c` is joined, at a
constant `X` and between the two heights, to a point of height `c`. -/
theorem exists_descending_set {a b c : ℝ} (ha : a < 0) (v : Fin 1 → ℝ) (t : Fin 2 → ℝ)
    (hG : foldQuadric a b 0 1 (v, t) = 0) (hct : c < t 1) :
    ∃ S : Set ((ℕ → ℝ) × (Fin 2 → ℝ)), _root_.IsPreconnected S ∧ (extendZero 1 v, t) ∈ S ∧
      (∃ q ∈ S, q.2 1 ≤ c) ∧
      ∀ q ∈ S, (∃ w, extendZero 1 w = q.1 ∧ foldQuadric a b 0 1 (w, q.2) = 0) ∧
        q.2 0 = t 0 ∧ c ≤ q.2 1 ∧ q.2 1 ≤ t 1 := by
  simp only [foldQuadric, zero_mul, sub_zero, one_mul] at hG
  set H := v 0 - 1 / 2 with hH
  set X := t 0 - 1 / 2 with hX
  set Q := (c - 1 / 2 - b * X ^ 2) / a with hQ
  have haQ : a * Q = c - 1 / 2 - b * X ^ 2 := mul_div_cancel₀ _ ha.ne
  have hQH : H ^ 2 ≤ Q := by
    by_contra hlt
    push Not at hlt
    nlinarith
  let r := Real.sqrt Q
  have hr2 : r ^ 2 = Q := Real.sq_sqrt ((sq_nonneg H).trans hQH)
  have hHr : |H| ≤ r := Real.abs_le_sqrt hQH
  let σ : ℝ := if 0 ≤ H then 1 else -1
  have hσ : σ * |H| = H ∧ σ ^ 2 = 1 := by
    by_cases h0 : 0 ≤ H
    · simp [σ, h0, abs_of_nonneg h0]
    · simp [σ, h0, abs_of_neg (not_le.1 h0)]
  let path : ℝ → (ℕ → ℝ) × (Fin 2 → ℝ) := fun u =>
    (extendZero 1 (fun _ => 1 / 2 + σ * u), ![t 0, 1 / 2 + a * u ^ 2 + b * X ^ 2])
  have hpath : Continuous path := by
    refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun i => ?_)
    · by_cases hi : i < 1
      · simp only [extendZero, hi, dite_true]
        fun_prop
      · simp only [extendZero, hi, dite_false]
        fun_prop
    · fin_cases i <;> simp <;> fun_prop
  have hstart : path |H| = (extendZero 1 v, t) := by
    refine Prod.ext ?_ (funext (Fin.forall_fin_two.2 ⟨rfl, ?_⟩))
    · show extendZero 1 (fun _ => 1 / 2 + σ * |H|) = extendZero 1 v
      refine congrArg (extendZero 1) (funext fun i => ?_)
      rw [Fin.fin_one_eq_zero i, hσ.1, hH]
      ring
    · show 1 / 2 + a * |H| ^ 2 + b * X ^ 2 = t 1
      rw [sq_abs]
      linarith
  refine ⟨path '' Set.Icc |H| r, isPreconnected_Icc.image path hpath.continuousOn,
    ⟨|H|, ⟨le_rfl, hHr⟩, hstart⟩, ⟨path r, ⟨r, ⟨hHr, le_rfl⟩, rfl⟩, ?_⟩, ?_⟩
  · show 1 / 2 + a * r ^ 2 + b * X ^ 2 ≤ c
    rw [hr2, haQ]
    linarith
  rintro q ⟨u, hu, rfl⟩
  have h1 : H ^ 2 ≤ u ^ 2 := by
    rw [← sq_abs H]
    exact pow_le_pow_left₀ (abs_nonneg H) hu.1 2
  have h2 : u ^ 2 ≤ Q := hr2 ▸ pow_le_pow_left₀ ((abs_nonneg H).trans hu.1) hu.2 2
  refine ⟨⟨fun _ => 1 / 2 + σ * u, rfl, ?_⟩, rfl, ?_, ?_⟩
  · show foldQuadric a b 0 1 (fun _ => 1 / 2 + σ * u, (path u).2) = 0
    simp only [foldQuadric, path, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination a * u ^ 2 * hσ.2
  · show c ≤ 1 / 2 + a * u ^ 2 + b * X ^ 2
    nlinarith
  · show 1 / 2 + a * u ^ 2 + b * X ^ 2 ≤ t 1
    nlinarith

/-- The quadric `2 H² + 18 X² = Y` is a cup. -/
theorem isCutSurface_cup : CutsOutSurface squareIntervals (foldQuadric 2 18 0 1) := by
  refine isCutSurface_square (by norm_num) (by norm_num) (fun x hx => ?_) fun x hx hx0 hH => ?_
  · obtain ⟨h0, hb⟩ := hx
    obtain ⟨-, hy0, hy1⟩ := (mem_boxFamily_squareIntervals x.2).1 hb
    simp only [foldQuadric] at h0
    rw [abs_le]
    constructor <;> nlinarith
  · obtain ⟨h0, hb⟩ := hx
    obtain ⟨-, hy0, hy1⟩ := (mem_boxFamily_squareIntervals x.2).1 hb
    simp only [foldQuadric, hH] at h0
    rcases hx0 with h | h <;> nlinarith

/-- The cap turned upside down: the disc from the empty 1-manifold to the circle. -/
def cupSquare : FramedSquare :=
  ⟨(squareIntervals, fun _ =>
      (StrSimplex.levelSurface squareIntervals (foldQuadric 2 18 0 1) isCutSurface_cup
        (fun _ => flatForm) (fun _ _ hu hL => flatForm_eq_zero hu hL)
        continuous_flatForm).graphInf),
    ⟨1, fun _ => ⟨_, rfl, rfl⟩⟩, Subsingleton.pairwise⟩

/-- The cuts of the upper side of a square: both cuts of the direction `0` and the last one of
the direction `1`. -/
def upperCuts : ∀ i, Fin (((![⦋1⦌, ⦋0⦌] : Fin 2 → SimplexCategory) i).len + 1) →o
    Fin (((![⦋1⦌, ⦋1⦌] : Fin 2 → SimplexCategory) i).len + 1)
  | 0 => OrderHom.id
  | 1 => OrderHom.const _ (Fin.last _)

/-- The target of the cup: the circle as a 1-morphism from the empty 0-manifold to itself. -/
def circleArrow :
    StableStrTuple (EuclideanSpace ℝ (Fin 2)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2)))
      2 2 1 (fun i => ((![⦋1⦌, ⦋0⦌] : Fin 2 → SimplexCategory) i).len) 0 :=
  cupSquare.reindex upperCuts

/-- The equation `H² + 4 X² + 1/64 = Y²` of a cap below and a cup above. -/
def twoDiscs (p : (Fin 1 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  (p.1 0 - 1 / 2) ^ 2 + 4 * (p.2 0 - 1 / 2) ^ 2 + 1 / 64 - (p.2 1 - 1 / 2) ^ 2

/-- The derivative of the equation of the two discs. -/
theorem fderiv_twoDiscs (p u : (Fin 1 → ℝ) × (Fin 2 → ℝ)) :
    fderiv ℝ twoDiscs p u = 2 * (p.1 0 - 1 / 2) * u.1 0 + 8 * (p.2 0 - 1 / 2) * u.2 0 -
      2 * (p.2 1 - 1 / 2) * u.2 1 := by
  have hd : ContDiff ℝ ∞ twoDiscs := by
    unfold twoDiscs
    fun_prop
  refine fderiv_apply_eq_of_hasDerivAt_line (hd.differentiable (by simp) p) ?_
  have h : ∀ c v : ℝ, HasDerivAt (fun s : ℝ => c + s * v - 1 / 2) v 0 := fun c v => by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v).const_add c).sub_const (1 / 2)
  have hd := ((((h (p.1 0) (u.1 0)).pow 2).add
    (((h (p.2 0) (u.2 0)).pow 2).const_mul 4)).add_const (1 / 64)).sub
    ((h (p.2 1) (u.2 1)).pow 2)
  exact hd.congr_deriv (by norm_num; ring)

/-- The two discs are a surface over the square. -/
theorem isCutSurface_twoDiscs : CutsOutSurface squareIntervals twoDiscs := by
  have hY : ∀ x ∈ levelSurface squareIntervals twoDiscs,
      x.2.1 1 ≠ 1 / 2 ∧ 1 / 4 < x.2.1 0 ∧ x.2.1 0 < 3 / 4 ∧ |x.1 0| ≤ 2 := by
    rintro x ⟨h0, hb⟩
    obtain ⟨-, hy0, hy1⟩ := (mem_boxFamily_squareIntervals x.2).1 hb
    simp only [twoDiscs] at h0
    refine ⟨fun h => ?_, ?_, ?_, abs_le.2 ⟨?_, ?_⟩⟩
    · rw [h] at h0
      nlinarith [sq_nonneg (x.1 0 - 1 / 2), sq_nonneg (x.2.1 0 - 1 / 2)]
    all_goals nlinarith [sq_nonneg (x.1 0 - 1 / 2), sq_nonneg (x.2.1 0 - 1 / 2)]
  refine ⟨by unfold twoDiscs; fun_prop, ⟨2, fun x hx => (hY x hx).2.2.2⟩, fun x hx => ?_,
    fun i j x hx h1 h2 w => ?_⟩
  · refine ⟨((0 : Fin 1 → ℝ), ![0, 1]), ?_⟩
    rw [fderiv_twoDiscs]
    simpa [sub_eq_zero] using (hY x hx).1
  obtain ⟨hne, hl, hr, -⟩ := hY x hx
  obtain rfl | rfl := Fin.exists_fin_two.1 ⟨i, rfl⟩
  · rcases le_or_le_of_mem_pair j h1 h2 with h | h <;> linarith
  have hy : x.2.1 1 ≤ 1 / 4 ∨ 3 / 4 ≤ x.2.1 1 := le_or_le_of_mem_pair j h1 h2
  have h0 : twoDiscs (x.1, x.2.1) = 0 := hx.1
  simp only [twoDiscs] at h0
  set H := x.1 0 - 1 / 2 with hH
  set X := x.2.1 0 - 1 / 2 with hX
  set Y := x.2.1 1 - 1 / 2 with hY'
  have hpos : H ^ 2 + X ^ 2 ≠ 0 := fun h => by
    have h' : H ^ 2 = 0 ∧ X ^ 2 = 0 := (add_eq_zero_iff_of_nonneg (sq_nonneg H) (sq_nonneg X)).1 h
    rcases hy with h'' | h'' <;> nlinarith [h'.1, h'.2]
  refine ⟨((fun _ => Y * w 1 * H / (H ^ 2 + X ^ 2)), ![Y * w 1 * X / (4 * (H ^ 2 + X ^ 2)), w 1]),
    ?_, fun m hm => ?_⟩
  · rw [fderiv_twoDiscs]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← hH, ← hX, ← hY']
    field_simp
    ring
  · obtain rfl : m = 1 := le_antisymm (Fin.le_last m) hm
    rfl

/-- The coordinates `(dx, dh)` frame the two discs. -/
theorem flatForm_twoDiscs (x : levelSurface squareIntervals twoDiscs)
    (u : (Fin 1 → ℝ) × (Fin 2 → ℝ)) (hu : fderiv ℝ twoDiscs (x.1.1, x.1.2.1) u = 0)
    (h : flatForm u = 0) : u = 0 := by
  have h0 : u.2 0 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have h1 : u.1 0 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  rw [fderiv_twoDiscs, h0, h1] at hu
  have hy : x.1.2.1 1 ≠ 1 / 2 := fun he => by
    have := x.2.1
    simp only [twoDiscs, he] at this
    nlinarith [sq_nonneg (x.1.1 0 - 1 / 2), sq_nonneg (x.1.2.1 0 - 1 / 2)]
  have h2 : (x.1.2.1 1 - 1 / 2) * u.2 1 = 0 := by linarith
  exact eq_zero_of_coords h1 h0 ((mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hy))

/-- A cap and, above it, a cup: a 2-morphism from a circle to a circle with two components. -/
def discsSquare : FramedSquare :=
  ⟨(squareIntervals, fun _ =>
      (StrSimplex.levelSurface squareIntervals twoDiscs isCutSurface_twoDiscs
        (fun _ => flatForm) flatForm_twoDiscs continuous_flatForm).graphInf),
    ⟨1, fun _ => ⟨_, rfl, rfl⟩⟩, Subsingleton.pairwise⟩

/-- The equation `(X² + Y² - 1/32)² + H² = 1/4096` of a torus in the middle of the square. -/
def torusEquation (p : (Fin 1 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  ((p.2 0 - 1 / 2) ^ 2 + (p.2 1 - 1 / 2) ^ 2 - 1 / 32) ^ 2 + (p.1 0 - 1 / 2) ^ 2 - 1 / 4096

/-- The derivative of the equation of the torus. -/
theorem fderiv_torusEquation (p u : (Fin 1 → ℝ) × (Fin 2 → ℝ)) :
    fderiv ℝ torusEquation p u =
      2 * ((p.2 0 - 1 / 2) ^ 2 + (p.2 1 - 1 / 2) ^ 2 - 1 / 32) *
          (2 * (p.2 0 - 1 / 2) * u.2 0 + 2 * (p.2 1 - 1 / 2) * u.2 1) +
        2 * (p.1 0 - 1 / 2) * u.1 0 := by
  have hd : ContDiff ℝ ∞ torusEquation := by
    unfold torusEquation
    fun_prop
  refine fderiv_apply_eq_of_hasDerivAt_line (hd.differentiable (by simp) p) ?_
  have h : ∀ c v : ℝ, HasDerivAt (fun s : ℝ => c + s * v - 1 / 2) v 0 := fun c v => by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v).const_add c).sub_const (1 / 2)
  have hd := ((((((h (p.2 0) (u.2 0)).pow 2).add ((h (p.2 1) (u.2 1)).pow 2)).sub_const
    (1 / 32)).pow 2).add ((h (p.1 0) (u.1 0)).pow 2)).sub_const (1 / 4096)
  exact hd.congr_deriv (by simp)

/-- The torus lies strictly between the cuts of both directions. -/
theorem abs_lt_of_torusEquation {p : (Fin 1 → ℝ) × (Fin 2 → ℝ)} (h : torusEquation p = 0) :
    |p.1 0 - 1 / 2| ≤ 1 / 64 ∧ |p.2 0 - 1 / 2| < 1 / 4 ∧ |p.2 1 - 1 / 2| < 1 / 4 := by
  simp only [torusEquation] at h
  set H := p.1 0 - 1 / 2
  set X := p.2 0 - 1 / 2
  set Y := p.2 1 - 1 / 2
  have hq : |X ^ 2 + Y ^ 2 - 1 / 32| ≤ 1 / 64 :=
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg H]) (by norm_num)
  rw [abs_le] at hq
  exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (X ^ 2 + Y ^ 2 - 1 / 32)]) (by norm_num),
    abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg Y]) (by norm_num),
    abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg X]) (by norm_num)⟩

/-- The torus is a surface over the square. -/
theorem isCutSurface_torus : CutsOutSurface squareIntervals torusEquation := by
  refine ⟨by unfold torusEquation; fun_prop, ⟨2, fun x hx => ?_⟩, fun x hx => ?_,
    fun i j x hx h1 h2 w => ?_⟩
  · have := abs_le.1 (abs_lt_of_torusEquation hx.1).1
    exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
  · have h0 : torusEquation (x.1, x.2.1) = 0 := hx.1
    simp only [torusEquation] at h0
    set q := (x.2.1 0 - 1 / 2) ^ 2 + (x.2.1 1 - 1 / 2) ^ 2 - 1 / 32 with hq
    refine ⟨((fun _ => x.1 0 - 1 / 2), ![q * (x.2.1 0 - 1 / 2), q * (x.2.1 1 - 1 / 2)]), ?_⟩
    rw [fderiv_torusEquation]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ne_of_gt ?_
    have hq' : q ^ 2 ≤ 1 / 4096 := by nlinarith [sq_nonneg (x.1 0 - 1 / 2)]
    have hr : 0 < q + 1 / 32 := by nlinarith
    rw [← hq]
    nlinarith [mul_nonneg (sq_nonneg q) hr.le]
  · obtain ⟨-, h0, h1'⟩ := abs_lt_of_torusEquation (hx.1 : torusEquation (x.1, x.2.1) = 0)
    rw [abs_lt] at h0 h1'
    obtain rfl | rfl := Fin.exists_fin_two.1 ⟨i, rfl⟩ <;>
      rcases le_or_le_of_mem_pair j h1 h2 with h | h <;> linarith

/-- The coordinates along the two circles of the torus at the point `p`. -/
def torusForm (p : (Fin 1 → ℝ) × (Fin 2 → ℝ)) :
    ((Fin 1 → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun u := WithLp.toLp 2 ![(p.2 0 - 1 / 2) * u.2 1 - (p.2 1 - 1 / 2) * u.2 0,
    ((p.2 0 - 1 / 2) ^ 2 + (p.2 1 - 1 / 2) ^ 2 - 1 / 32) * u.1 0 -
      (p.1 0 - 1 / 2) * (2 * (p.2 0 - 1 / 2) * u.2 0 + 2 * (p.2 1 - 1 / 2) * u.2 1)]
  map_add' u v := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c u := by
    ext i
    fin_cases i <;> simp <;> ring

/-- These coordinates frame the torus. -/
theorem torusForm_eq_zero (x : levelSurface squareIntervals torusEquation)
    (u : (Fin 1 → ℝ) × (Fin 2 → ℝ)) (hu : fderiv ℝ torusEquation (x.1.1, x.1.2.1) u = 0)
    (h : torusForm (x.1.1, x.1.2.1) u = 0) : u = 0 := by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  have hx : torusEquation (x.1.1, x.1.2.1) = 0 := x.2.1
  simp [torusForm] at h0 h1
  rw [fderiv_torusEquation] at hu
  simp only [torusEquation] at hx
  set H := x.1.1 0 - 1 / 2 with hH
  set X := x.1.2.1 0 - 1 / 2 with hX
  set Y := x.1.2.1 1 - 1 / 2 with hY
  set q := X ^ 2 + Y ^ 2 - 1 / 32 with hq
  set d := 2 * X * u.2 0 + 2 * Y * u.2 1 with hd
  have e0 : X * u.2 1 - Y * u.2 0 = 0 := by rw [hX, hY]; linear_combination h0
  have e1 : q * u.1 0 - H * d = 0 := by rw [hd, hq, hX, hY, hH]; linear_combination h1
  have hd0 : d = 0 := by linear_combination (2048 * q) * hu + (-4096 * H) * e1 - (4096 * d) * hx
  have hh0 : u.1 0 = 0 := by
    linear_combination (4096 * q) * e1 + (2048 * H) * hu - (4096 * u.1 0) * hx
  have hr : X ^ 2 + Y ^ 2 ≠ 0 := fun e => by nlinarith [sq_nonneg H]
  refine eq_zero_of_coords hh0 ((mul_eq_zero.1 ?_).resolve_left hr)
    ((mul_eq_zero.1 ?_).resolve_left hr)
  · linear_combination (X / 2) * hd0 - Y * e0
  · linear_combination (Y / 2) * hd0 + X * e0

/-- They depend continuously on the point and the vector. -/
theorem continuous_torusForm :
    Continuous fun p : levelSurface squareIntervals torusEquation ×
        ((Fin 1 → ℝ) × (Fin 2 → ℝ)) => torusForm (p.1.1.1, p.1.1.2.1) p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- A framed torus in the middle of the square: a closed surface as a 2-morphism from the empty
1-manifold to itself. -/
def torusSquare : FramedSquare :=
  ⟨(squareIntervals, fun _ =>
      (StrSimplex.levelSurface squareIntervals torusEquation isCutSurface_torus
        (fun x => torusForm (x.1.1, x.1.2.1)) torusForm_eq_zero continuous_torusForm).graphInf),
    ⟨1, fun _ => ⟨_, rfl, rfl⟩⟩, Subsingleton.pairwise⟩

end CobordismProgram
