import Canon.Lemmas.CobordismProgram.NoncompactModels
import Mathlib.Analysis.Convex.Topology

/-!
# A dented cap

A disc from the circle to the empty 1-manifold whose height has a local minimum at the centre and
a circle of maxima around it: a connected surface that reaches its source although a circle is
born in it.

## Main definitions

* `CobordismProgram.dentSquare`: the dented cap as a framed surface over the square of cuts.

## Main results

* `CobordismProgram.exists_preconnected_dent`: each point above the height `1/4` is joined within
  the surface to a point below it.
-/

open CategoryTheory Opposite Simplicial HigherCat HigherBord Bundle

open scoped ContDiff

noncomputable section

namespace CobordismProgram

/-- The equation `Y = 3/5 - 500 (H² + X² - 1/50)²` of the dented cap, with `H` and `X` counted
from the middle: its height is `2/5` at the centre and `3/5` on the rim of the dent. -/
def dentEquation (p : (Fin 1 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  3 / 5 - 500 * ((p.1 0 - 1 / 2) ^ 2 + (p.2 0 - 1 / 2) ^ 2 - 1 / 50) ^ 2 - p.2 1

/-- The derivative of the equation of the dented cap. -/
theorem fderiv_dentEquation (p u : (Fin 1 → ℝ) × (Fin 2 → ℝ)) :
    fderiv ℝ dentEquation p u =
      -1000 * ((p.1 0 - 1 / 2) ^ 2 + (p.2 0 - 1 / 2) ^ 2 - 1 / 50) *
          (2 * (p.1 0 - 1 / 2) * u.1 0 + 2 * (p.2 0 - 1 / 2) * u.2 0) - u.2 1 := by
  have hd : ContDiff ℝ ∞ dentEquation := by
    unfold dentEquation
    fun_prop
  refine fderiv_apply_eq_of_hasDerivAt_line (hd.differentiable (by simp) p) ?_
  have h : ∀ c v : ℝ, HasDerivAt (fun s : ℝ => c + s * v - 1 / 2) v 0 := fun c v => by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v).const_add c).sub_const (1 / 2)
  have hy : HasDerivAt (fun s : ℝ => p.2 1 + s * u.2 1) (u.2 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u.2 1)).const_add (p.2 1)
  have hd := (((((h (p.1 0) (u.1 0)).pow 2).add ((h (p.2 0) (u.2 0)).pow 2)).sub_const
    (1 / 50)).pow 2).const_mul 500 |>.const_sub (3 / 5) |>.sub hy
  exact hd.congr_deriv (by simp; ring)

/-- The dented cap lies strictly between the cuts of the first direction and below the height
`3/5`, and within `1/4` of the middle in the direction of the height. -/
theorem abs_lt_of_dentEquation {p : (Fin 1 → ℝ) × (Fin 2 → ℝ)} (h : dentEquation p = 0)
    (hy : 0 < p.2 1) :
    |p.1 0 - 1 / 2| < 1 / 4 ∧ |p.2 0 - 1 / 2| < 1 / 4 ∧ p.2 1 ≤ 3 / 5 := by
  simp only [dentEquation] at h
  set H := p.1 0 - 1 / 2
  set X := p.2 0 - 1 / 2
  have hq : H ^ 2 + X ^ 2 - 1 / 50 ≤ 1 / 25 :=
    (abs_le.1 (abs_le_of_sq_le_sq (by nlinarith) (by norm_num))).2
  exact ⟨abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg X]) (by norm_num),
    abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg H]) (by norm_num),
    by nlinarith [sq_nonneg (H ^ 2 + X ^ 2 - 1 / 50)]⟩

/-- The dented cap is a surface over the square. -/
theorem isCutSurface_dent : CutsOutSurface squareIntervals dentEquation := by
  have hb : ∀ x ∈ levelSurface squareIntervals dentEquation,
      |x.1 0 - 1 / 2| < 1 / 4 ∧ |x.2.1 0 - 1 / 2| < 1 / 4 ∧ x.2.1 1 ≤ 3 / 5 := fun x hx =>
    abs_lt_of_dentEquation (p := (x.1, x.2.1)) hx.1
      ((mem_boxFamily_squareIntervals x.2).1 hx.2).2.1
  refine ⟨by unfold dentEquation; fun_prop, ⟨2, fun x hx => ?_⟩, fun x _ => ?_,
    fun i j x hx h1 h2 w => ?_⟩
  · have := abs_lt.1 (hb x hx).1
    exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
  · refine ⟨((0 : Fin 1 → ℝ), ![0, 1]), ?_⟩
    rw [fderiv_dentEquation]
    simp
  obtain ⟨-, hx0, hx1⟩ := hb x hx
  rw [abs_lt] at hx0
  obtain rfl | rfl := Fin.exists_fin_two.1 ⟨i, rfl⟩
  · rcases le_or_le_of_mem_pair j h1 h2 with h | h <;> linarith
  have hy : x.2.1 1 ≤ 1 / 4 ∨ 3 / 4 ≤ x.2.1 1 := le_or_le_of_mem_pair j h1 h2
  have h0 : dentEquation (x.1, x.2.1) = 0 := hx.1
  simp only [dentEquation] at h0
  set H := x.1 0 - 1 / 2 with hH
  set X := x.2.1 0 - 1 / 2 with hX
  have hρ : H ^ 2 + X ^ 2 ≠ 0 := fun e => by
    rw [e] at h0
    rcases hy with h | h <;> linarith
  have hq : H ^ 2 + X ^ 2 - 1 / 50 ≠ 0 := fun e => by
    rw [e] at h0
    rcases hy with h | h <;> linarith
  set c := -w 1 / (2000 * (H ^ 2 + X ^ 2 - 1 / 50) * (H ^ 2 + X ^ 2)) with hc
  have hcq : c * (2000 * (H ^ 2 + X ^ 2 - 1 / 50) * (H ^ 2 + X ^ 2)) = -w 1 :=
    div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero (by norm_num) hq) hρ)
  refine ⟨((fun _ => c * H), ![c * X, w 1]), ?_, fun m hm => ?_⟩
  · rw [fderiv_dentEquation]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← hH, ← hX]
    linear_combination -hcq
  · obtain rfl : m = 1 := le_antisymm (Fin.le_last m) hm
    rfl

/-- The coordinates `(dx, dh)` frame the dented cap. -/
theorem flatForm_dent (x : levelSurface squareIntervals dentEquation)
    (u : (Fin 1 → ℝ) × (Fin 2 → ℝ)) (hu : fderiv ℝ dentEquation (x.1.1, x.1.2.1) u = 0)
    (h : flatForm u = 0) : u = 0 := by
  have h0 : u.2 0 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have h1 : u.1 0 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  rw [fderiv_dentEquation, h0, h1] at hu
  exact eq_zero_of_coords h1 h0 (by linarith)

/-- The dented cap: a 2-morphism from the circle to the empty 1-manifold whose height has a local
minimum. -/
def dentSquare : FramedSquare :=
  ⟨(squareIntervals, fun _ =>
      (StrSimplex.levelSurface squareIntervals dentEquation isCutSurface_dent
        (fun _ => flatForm) flatForm_dent continuous_flatForm).graphInf),
    ⟨1, fun _ => ⟨_, rfl, rfl⟩⟩, Subsingleton.pairwise⟩

/-- A point of the dented cap above the height `1/4` lies in a connected set of the surface that
has a point below this height and stays between the cuts of the first direction and at positive
height. -/
theorem exists_preconnected_dent (v : Fin 1 → ℝ) (t : Fin 2 → ℝ)
    (hG : dentEquation (v, t) = 0) (ht : 1 / 4 < t 1) :
    ∃ S : Set ((ℕ → ℝ) × (Fin 2 → ℝ)), _root_.IsPreconnected S ∧ (extendZero 1 v, t) ∈ S ∧
      (∃ q ∈ S, q.2 1 ≤ 1 / 4) ∧
      ∀ q ∈ S, (∃ w, extendZero 1 w = q.1 ∧ dentEquation (w, q.2) = 0) ∧
        (1 / 4 < q.2 0 ∧ q.2 0 < 3 / 4) ∧ 0 < q.2 1 ∧ q.2 1 ≤ 3 / 5 := by
  let D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 (Real.sqrt (1 / 20))
  let graph : EuclideanSpace ℝ (Fin 2) → (ℕ → ℝ) × (Fin 2 → ℝ) := fun z =>
    (extendZero 1 (fun _ => 1 / 2 + z 0),
      ![1 / 2 + z 1, 3 / 5 - 500 * (z 0 ^ 2 + z 1 ^ 2 - 1 / 50) ^ 2])
  have hgraph : Continuous graph := by
    refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun i => ?_)
    · by_cases hi : i < 1
      · simp only [extendZero, hi, dite_true]
        fun_prop
      · simp only [extendZero, hi, dite_false]
        fun_prop
    · fin_cases i <;> simp <;> fun_prop
  have hD : ∀ z : EuclideanSpace ℝ (Fin 2), z ∈ D ↔ z 0 ^ 2 + z 1 ^ 2 ≤ 1 / 20 := fun z => by
    rw [mem_closedBall_zero_iff, Real.le_sqrt (norm_nonneg _) (by norm_num),
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [dentEquation] at hG
  refine ⟨graph '' D, (convex_closedBall _ _).isPreconnected.image graph hgraph.continuousOn,
    ⟨WithLp.toLp 2 ![v 0 - 1 / 2, t 0 - 1 / 2], (hD _).2 ?_, ?_⟩,
    ⟨_, ⟨WithLp.toLp 2 ![1 / 5, 1 / 10], (hD _).2 (by norm_num), rfl⟩, by norm_num [graph]⟩, ?_⟩
  · have := (abs_le.1 (abs_le_of_sq_le_sq (a := (v 0 - 1 / 2) ^ 2 + (t 0 - 1 / 2) ^ 2 - 1 / 50)
      (b := 3 / 100) (by nlinarith) (by norm_num))).2
    simpa using (by linarith : (v 0 - 1 / 2) ^ 2 + (t 0 - 1 / 2) ^ 2 ≤ 1 / 20)
  · refine Prod.ext ?_ (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
    · show extendZero 1 (fun _ => 1 / 2 + _) = extendZero 1 v
      refine congrArg (extendZero 1) (funext fun i => ?_)
      simp [Fin.fin_one_eq_zero i]
    · simp [graph]
    · simp only [graph, Matrix.cons_val_one, Matrix.cons_val_zero]
      linarith
  rintro q ⟨z, hz, rfl⟩
  rw [hD] at hz
  refine ⟨⟨fun _ => 1 / 2 + z 0, rfl, by simp [dentEquation, graph]⟩, ?_, ?_, ?_⟩
  · have h := abs_lt.1 (abs_lt_of_sq_lt_sq (a := z 1) (b := 1 / 4)
      (by nlinarith [sq_nonneg (z 0)]) (by norm_num))
    constructor <;> simp [graph] <;> linarith
  · have h : (z 0 ^ 2 + z 1 ^ 2 - 1 / 50) ^ 2 ≤ (3 / 100) ^ 2 :=
      sq_le_sq' (by nlinarith) (by linarith)
    simp [graph]
    linarith
  · simp [graph]
    linarith [sq_nonneg (z 0 ^ 2 + z 1 ^ 2 - 1 / 50)]

end CobordismProgram

end
