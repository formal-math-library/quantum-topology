import Canon.FactorizationHomology.FramedOperad
import Canon.Lemmas.FactorizationHomology.FramedEmbedding
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Embeddings of cubes in cubes near the centres

A framed embedding of cubes in cubes is given on each cube by a smooth coordinate map whose
differential is the end of the path of matrices.  The average of these matrices along a segment
from the centre writes the coordinate map as a linear map applied to the point.

## Main definitions and results

* `FactorizationHomology.CubeDeformation.centre`, `target`: where the centre of a cube goes.
* `FactorizationHomology.CubeDeformation.bound`: a bound for the matrices near the centre.
* `FactorizationHomology.CubeDeformation.slope`: the averaged matrix.
* `FactorizationHomology.CubeDeformation.smul_slope_apply`: the coordinate map through it.
-/

open Topology Set Metric MeasureTheory
open scoped ContDiff unitInterval

noncomputable section

namespace FactorizationHomology

variable {n k l : ℕ}

/-- The open cube is convex. -/
theorem convex_cube (n : ℕ) : Convex ℝ (Cube n) := by
  have h : Cube n = Set.univ.pi fun _ : Fin n => Set.Ioo (-1 : ℝ) 1 := by
    ext x
    simp [Cube, abs_lt]
  exact h ▸ convex_pi fun _ _ => convex_Ioo _ _

/-- A point of norm less than one lies in the cube. -/
theorem mem_cube_of_norm_lt {x : Fin n → ℝ} (h : ‖x‖ < 1) : x ∈ Cube n := fun i =>
  ((Real.norm_eq_abs (x i)).symm.le.trans (norm_le_pi_norm x i)).trans_lt h

namespace CubeDeformation

/-- The space of framed embeddings of `k` cubes in `l` cubes. -/
abbrev CubeEmb (n k l : ℕ) : Type := Emb1 (Sum.inl k : Piece n) (Sum.inl l)

/-- The centre of the cube. -/
def origin : Cube n := ⟨0, mem_cube_of_norm_lt (by simp)⟩

/-- The cube that receives the centre of the cube `c`. -/
def target (e : CubeEmb n k l) (c : Fin k) : Fin l := (e.map (c, origin)).1

/-- The image of the centre of the cube `c`. -/
def centre (e : CubeEmb n k l) (c : Fin k) : Fin n → ℝ := (e.map (c, origin)).2.1

/-- The retraction of space onto the closed cube of half the size. -/
def half (x : Fin n → ℝ) : Cube n :=
  ⟨fun i => max (-(1 / 2)) (min (x i) (1 / 2)), fun i => abs_lt.2
    ⟨lt_max_of_lt_left (by norm_num),
      max_lt (by norm_num) ((min_le_right _ _).trans_lt (by norm_num))⟩⟩

/-- The retraction onto the half cube is continuous. -/
theorem continuous_half : Continuous (half : (Fin n → ℝ) → Cube n) :=
  Continuous.subtype_mk (continuous_pi fun i =>
    continuous_const.max ((continuous_apply i).min continuous_const)) _

/-- The retraction fixes the points of norm at most one half. -/
theorem half_of_norm_le {x : Fin n → ℝ} (h : ‖x‖ ≤ 1 / 2) : (half x).1 = x := funext fun i => by
  have hi := abs_le.1 (((Real.norm_eq_abs (x i)).symm.le.trans (norm_le_pi_norm x i)).trans h)
  show max (-(1 / 2)) (min (x i) (1 / 2)) = x i
  rw [min_eq_left hi.2, max_eq_right hi.1]

/-- The retraction has values of norm at most one half. -/
theorem norm_half_le (x : Fin n → ℝ) : ‖(half x).1‖ ≤ 1 / 2 :=
  (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun _ => abs_le.2
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

/-- The retraction is idempotent. -/
theorem half_half (x : Fin n → ℝ) : half (half x).1 = half x :=
  Subtype.ext (half_of_norm_le (norm_half_le x))

/-- The retraction fixes the centre. -/
theorem half_zero : half (0 : Fin n → ℝ) = origin :=
  Subtype.ext (half_of_norm_le (by norm_num))

/-- The matrix of an embedding over the point `x` of the half cube at the time `b`. -/
def matrixAt (e : CubeEmb n k l) (c : Fin k) (x : Fin n → ℝ) (b : I) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  (e.path ((c, half x), b) : GLn n)

/-- The matrices depend continuously on the embedding, the point and the time. -/
theorem continuous_matrixAt (c : Fin k) :
    Continuous fun q : CubeEmb n k l × ((Fin n → ℝ) × I) => matrixAt q.1 c q.2.1 q.2.2 :=
  Units.continuous_val.comp (continuous_eval.comp
    (((Emb1.continuous_path _ _).comp continuous_fst).prodMk
      ((continuous_const.prodMk (continuous_half.comp (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd))))

/-- The matrices start at the identity. -/
theorem matrixAt_zero (e : CubeEmb n k l) (c : Fin k) (x : Fin n → ℝ) :
    matrixAt e c x 0 = 1 := by
  rw [matrixAt, Emb1.path_zero]
  rfl

/-- The norms of the matrices over the half cube. -/
def nearNorms (e : CubeEmb n k l) (c : Fin k) : Set ℝ :=
  (fun q : (Fin n → ℝ) × I => ‖matrixAt e c q.1 q.2‖) '' closedBall 0 (1 / 2) ×ˢ univ

/-- The largest norm of the matrices over the half cube. -/
def bound (e : CubeEmb n k l) (c : Fin k) : ℝ := sSup (nearNorms e c)

/-- The bound is continuous in the embedding. -/
theorem continuous_bound (c : Fin k) : Continuous fun e : CubeEmb n k l => bound e c :=
  ((isCompact_closedBall 0 (1 / 2)).prod isCompact_univ).continuous_sSup
    (f := fun (e : CubeEmb n k l) (q : (Fin n → ℝ) × I) => ‖matrixAt e c q.1 q.2‖)
    (continuous_matrixAt c).norm

/-- The matrices over the half cube are at most the bound in norm. -/
theorem norm_matrixAt_le (e : CubeEmb n k l) (c : Fin k) (x : Fin n → ℝ) (b : I) :
    ‖matrixAt e c x b‖ ≤ bound e c := by
  refine le_csSup ?_ ⟨((half x).1, b), ⟨mem_closedBall_zero_iff.2 (norm_half_le x), mem_univ _⟩, ?_⟩
  · exact ((isCompact_closedBall 0 (1 / 2)).prod isCompact_univ).bddAbove_image
      ((continuous_matrixAt c).comp (Continuous.prodMk_right e)).norm.continuousOn
  · simp [matrixAt, half_half]

/-- The bound is not negative. -/
theorem bound_nonneg (e : CubeEmb n k l) (c : Fin k) : 0 ≤ bound e c :=
  (norm_nonneg _).trans (norm_matrixAt_le e c 0 0)

/-- The target is continuous in the embedding. -/
theorem continuous_target (c : Fin k) : Continuous fun e : CubeEmb n k l => target e c :=
  continuous_fst.comp (continuous_eval.comp
    ((Emb1.continuous_map _ _).prodMk continuous_const))

/-- The centre is continuous in the embedding. -/
theorem continuous_centre (c : Fin k) : Continuous fun e : CubeEmb n k l => centre e c :=
  continuous_subtype_val.comp (continuous_snd.comp (continuous_eval.comp
    ((Emb1.continuous_map _ _).prodMk continuous_const)))

/-- A cube goes into one cube. -/
theorem fst_map_eq_target (e : CubeEmb n k l) (c : Fin k) (y : Cube n) :
    (e.map (c, y)).1 = target e c := by
  have : PreconnectedSpace (Cube n) :=
    Subtype.preconnectedSpace (convex_cube n).isPreconnected
  exact PreconnectedSpace.constant inferInstance
    (continuous_fst.comp (e.map.continuous.comp (continuous_const.prodMk continuous_id)))

/-- The coordinate map of an embedding on a cube. -/
theorem exists_coord (e : CubeEmb n k l) (c : Fin k) :
    ∃ g : (Fin n → ℝ) → Fin n → ℝ, ContDiffOn ℝ ∞ g (Cube n) ∧ ∀ y : Cube n,
      (e.map (c, y)).2.1 = g y.1 ∧
        HasFDerivAt g ((e.path ((c, y), 1) : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) y.1 := by
  obtain ⟨r, f, hf, hF⟩ := (isEmb1_inl_iff.1 e.2).2.2 c
  have hg : ContDiffOn ℝ ∞ (fun x => (f x).2) (Cube n) := hf.snd
  have hm : ∀ y : Cube n, (e.map (c, y)).2.1 = (f y.1).2 := fun y =>
    congrArg Prod.snd (hF y).1
  refine ⟨fun x => (f x).2, hg, fun y => ⟨hm y, ?_⟩⟩
  have hd := ((hg.differentiableOn (by simp)).differentiableAt
    ((RectMap.isOpen_cube n).mem_nhds y.2)).hasFDerivAt
  exact hd.congr_fderiv (ContinuousLinearMap.ext fun v =>
    (Emb1.path_one_apply_of_hasFDerivAt e c y hd hm v).symm)

/-- Times of the two deformations at the centres: the point moves to the centre while the time of
the matrices is one, and then the time runs back. -/
abbrev Stage : Type := {p : I × I // p.2 = 1 ∨ p.1 = 0}

/-- The matrices averaged along the segment from the centre to `a • x`. -/
def slope (e : CubeEmb n k l) (c : Fin k) (p : Stage) (x : Fin n → ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ∫ u in (0 : ℝ)..1, matrixAt e c (u • (p.1.1 : ℝ) • x) p.1.2

/-- The averaged matrices are continuous in all data. -/
theorem continuous_slope (c : Fin k) : Continuous fun q : CubeEmb n k l × (Stage × (Fin n → ℝ)) =>
    slope q.1 c q.2.1 q.2.2 :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (q : CubeEmb n k l × (Stage × (Fin n → ℝ))) (u : ℝ) =>
      matrixAt q.1 c (u • (q.2.1.1.1 : ℝ) • q.2.2) q.2.1.1.2)
    ((continuous_matrixAt c).comp ((continuous_fst.comp continuous_fst).prodMk
      ((show Continuous fun z : (CubeEmb n k l × (Stage × (Fin n → ℝ))) × ℝ =>
          z.2 • (z.1.2.1.1.1 : ℝ) • z.1.2.2 by fun_prop).prodMk
        (show Continuous fun z : (CubeEmb n k l × (Stage × (Fin n → ℝ))) × ℝ =>
          z.1.2.1.1.2 by fun_prop)))) _ _

/-- The averaged matrices are at most the bound in norm. -/
theorem norm_slope_le (e : CubeEmb n k l) (c : Fin k) (p : Stage) (x : Fin n → ℝ) :
    ‖slope e c p x‖ ≤ bound e c := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    fun u _ => norm_matrixAt_le e c (u • (p.1.1 : ℝ) • x) p.1.2
  simpa [slope] using h

/-- At the centre the average is the matrix there. -/
theorem slope_of_eq_zero (e : CubeEmb n k l) (c : Fin k) {p : Stage} (h : p.1.1 = 0)
    (x : Fin n → ℝ) : slope e c p x = matrixAt e c 0 p.1.2 := by
  simp [slope, h]

/-- At the time one the average writes the coordinate map. -/
theorem slope_apply_smul (e : CubeEmb n k l) (c : Fin k) {p : Stage} (h : p.1.2 = 1)
    {g : (Fin n → ℝ) → Fin n → ℝ}
    (hg : ∀ y : Cube n, HasFDerivAt g
      ((e.path ((c, y), 1) : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) y.1)
    {x : Fin n → ℝ} (hx : ‖x‖ ≤ 1 / 2) :
    slope e c p x ((p.1.1 : ℝ) • x) = g ((p.1.1 : ℝ) • x) - g 0 := by
  set w := (p.1.1 : ℝ) • x with hw
  have hwn : ‖w‖ ≤ 1 / 2 := by
    rw [hw, norm_smul, Real.norm_of_nonneg p.1.1.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg x) p.1.1.2.2).trans hx
  have hc : Continuous fun u : ℝ => matrixAt e c (u • w) 1 :=
    (continuous_matrixAt c).comp (continuous_const.prodMk
      ((continuous_id.smul continuous_const).prodMk continuous_const))
  have hd : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun v : ℝ => g (v • w)) (matrixAt e c (u • w) 1 w) u := by
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    have hn : ‖u • w‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg hu.1]
      exact (mul_le_of_le_one_left (norm_nonneg w) hu.2).trans hwn
    have h1 := hg (half (u • w))
    rw [half_of_norm_le hn] at h1
    exact h1.comp_hasDerivAt u (by simpa using (hasDerivAt_id u).smul_const w)
  rw [slope, h, ← hw, ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((hc.clm_apply continuous_const).intervalIntegrable _ _), one_smul, zero_smul]

/-- The scaled form of `slope_apply_smul`. -/
theorem smul_slope_apply (e : CubeEmb n k l) (c : Fin k) {p : Stage} (h : p.1.2 = 1)
    {g : (Fin n → ℝ) → Fin n → ℝ}
    (hg : ∀ y : Cube n, (e.map (c, y)).2.1 = g y.1 ∧ HasFDerivAt g
      ((e.path ((c, y), 1) : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) y.1)
    {x : Fin n → ℝ} (hx : ‖x‖ ≤ 1 / 2) :
    (p.1.1 : ℝ) • slope e c p x x = g ((p.1.1 : ℝ) • x) - centre e c := by
  rw [← map_smul, slope_apply_smul e c h (fun y => (hg y).2) hx]
  exact congrArg (g ((p.1.1 : ℝ) • x) - ·) (hg origin).1.symm

end CubeDeformation

end FactorizationHomology
