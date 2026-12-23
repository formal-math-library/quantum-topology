/-
Curves that meet at points, pulled apart onto small squares.
-/
import Canon.Lemmas.Manifold.CurveSmoothing
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Manifold.Orientation.Euclidean
import Canon.RibbonGraph.Boundary
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Pulling curves apart at their common ends

Finitely many embedded smooth curves in a surface meet at their ends only, at the centres of
disjoint charts, each leaving upwards or arriving from below, and of two that leave or two that
arrive at one centre one is on each side.  A small square is put at every centre and the curves
are bent near their ends, so that they end upright on the bases of the squares, in the order of
the sides, and are otherwise disjoint from each other and from the squares.

## Main definitions

* `FieldTheoryResults.RTDefect.CurveNet`: such curves with their charts.
* `FieldTheoryResults.RTDefect.CurveNet.square`: the squares of a given size.

## Main results

* `FieldTheoryResults.RTDefect.CurveNet.exists_ports`: the bent curves and the squares.
-/

open Set Filter Topology
open scoped Manifold ContDiff
open RibbonGraphB (level outward unitSquare)

noncomputable section

namespace FieldTheoryResults.RTDefect

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M]

/-- Curves `curve e` between centres of disjoint charts: they meet only at these ends, the height
of the chart grows along every curve at both ends, and a curve with a side leaves or arrives on
that side, two that leave or arrive at one centre having opposite sides. -/
structure CurveNet (o : Manifold.Orientation (𝓡 2) M) (E N : Type*) where
  /-- The curves. -/
  curve : E → ℝ → M
  /-- The charts of the centres. -/
  chart : N → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2))
  /-- The centre of an end. -/
  node : E → Bool → N
  /-- The side of an end: `-1` left, `1` right, `0` none. -/
  side : E → Bool → ℝ
  contMDiff_curve : ∀ e, ContMDiff 𝓘(ℝ) (𝓡 2) ∞ (curve e)
  regular_curve : ∀ e, ∀ s ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ) (𝓡 2) (curve e) s (1 : ℝ) ≠ 0
  zero_mem_target : ∀ t, (0 : EuclideanSpace ℝ (Fin 2)) ∈ (chart t).target
  contMDiffOn_chart : ∀ t, ContMDiffOn (𝓡 2) (𝓡 2) ∞ (chart t) (chart t).source
  contMDiffOn_symm : ∀ t, ContMDiffOn (𝓡 2) (𝓡 2) ∞ (chart t).symm (chart t).target
  preservesAt_symm : ∀ t, ∀ y ∈ (chart t).target,
    (Manifold.Orientation.euclidean 2).PreservesAt o (chart t).symm y
  disjoint_source : ∀ t t', t ≠ t' → Disjoint (chart t).source (chart t').source
  curve_level : ∀ e b, curve e (level b) = (chart (node e b)).symm 0
  eq_level_of_centre : ∀ e t, ∀ s ∈ Icc (0 : ℝ) 1, curve e s = (chart t).symm 0 →
    ∃ b, s = level b ∧ node e b = t
  eq_or_level : ∀ e e', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, curve e s = curve e' s' →
    e = e' ∧ s = s' ∨ (∃ b, s = level b) ∧ ∃ b', s' = level b'
  height_pos : ∀ e b, 0 < deriv (fun u => chart (node e b) (curve e (level b + u)) 1) 0
  side_mem : ∀ e b, side e b ∈ Icc (-1 : ℝ) 1
  side_velocity : ∀ e b, side e b ≠ 0 →
    0 < side e b * -outward b * deriv (fun u => chart (node e b) (curve e (level b + u)) 0) 0
  side_mul : ∀ e e' b, e ≠ e' → node e b = node e' b → side e b * side e' b = -1

/-- A bounded increasing function which takes the values `-1` and `1` at `0` and `1`. -/
def spread (t : ℝ) : ℝ := Real.arctan (2 * t - 1) / (Real.pi / 4)

/-- The spreading function is smooth with positive derivative and stays between `-2` and `2`. -/
theorem spread_spec : ContDiff ℝ ∞ spread ∧ (∀ t, 0 < deriv spread t) ∧ (∀ t, |spread t| < 2) ∧
    spread 0 = -1 ∧ spread 1 = 1 ∧ StrictMono spread := by
  have hpi := Real.pi_pos
  have hd : ∀ t, HasDerivAt spread
      (1 / (1 + (2 * t - 1) ^ 2) * 2 / (Real.pi / 4)) t := fun t => by
    change HasDerivAt (fun t => Real.arctan (2 * t - 1) / (Real.pi / 4)) _ t
    simpa using ((Real.hasDerivAt_arctan _).comp t
      (((hasDerivAt_id t).const_mul 2).sub_const 1)).div_const (Real.pi / 4)
  refine ⟨?_, fun t => ?_, fun t => ?_, ?_, ?_, ?_⟩
  · exact (Real.contDiff_arctan.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).div_const _
  · rw [(hd t).deriv]
    positivity
  · rw [spread, abs_div, abs_of_pos (show 0 < Real.pi / 4 by positivity),
      div_lt_iff₀ (by positivity), abs_lt]
    constructor <;> linarith [Real.neg_pi_div_two_lt_arctan (2 * t - 1),
      Real.arctan_lt_pi_div_two (2 * t - 1)]
  · rw [spread, mul_zero, zero_sub, Real.arctan_neg, Real.arctan_one, neg_div, div_self]
    positivity
  · rw [spread, show (2 : ℝ) * 1 - 1 = 1 by norm_num, Real.arctan_one, div_self]
    positivity
  · exact strictMono_of_deriv_pos fun t => by rw [(hd t).deriv]; positivity

/-- A value strictly between `-1` and `1` is taken inside the unit interval. -/
theorem exists_spread_eq {v : ℝ} (hv : v ∈ Ioo (-1 : ℝ) 1) :
    ∃ x ∈ Ioo (0 : ℝ) 1, spread x = v := by
  have h := intermediate_value_Ioo (zero_le_one' ℝ) spread_spec.1.continuous.continuousOn
  rw [spread_spec.2.2.2.1, spread_spec.2.2.2.2.1] at h
  exact h hv

/-- The standard orientation of the plane of pairs is carried to that of Euclidean space by a map
with triangular positive differential. -/
theorem preservesAt_euclidean_of_diag {g : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {q : ℝ × ℝ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hg : HasFDerivAt g
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (b • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) q)
    (h : 2 = Module.finrank ℝ (ℝ × ℝ)) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ)
      ((Module.Basis.finTwoProd ℝ).reindex (finCongr h)).orientation).PreservesAt
      (Manifold.Orientation.euclidean 2) g q := by
  refine Manifold.Orientation.preservesAt_of_basis_det_pos h.symm finrank_euclideanSpace_fin
    (Module.Basis.finTwoProd ℝ) (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis rfl ?_ ?_
  · exact (Module.Basis.orientation_reindex _ _).symm
  · rw [mfderiv_eq_fderiv, hg.fderiv]
    have : 0 < (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det fun i =>
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (b • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
          (Module.Basis.finTwoProd ℝ i) := by
      rw [Module.Basis.det_apply, Matrix.det_fin_two]
      simp [Module.Basis.toMatrix_apply]
      positivity
    exact this

namespace CurveNet

variable {o : Manifold.Orientation (𝓡 2) M} {E N : Type*} (net : CurveNet o E N)

/-- The coordinates of a point of the square of size `η`. -/
def squareCoord (η : ℝ) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[η * spread q.1, η * spread q.2]

/-- The square of size `η` at a centre. -/
def square (η : ℝ) (t : N) (q : ℝ × ℝ) : M := (net.chart t).symm (squareCoord η q)

/-- The displacement of an end. -/
def shift (e : E) (b : Bool) : EuclideanSpace ℝ (Fin 2) := !₂[net.side e b / 2, -outward b]

/-- The chart of an end along its curve. -/
def coord (e : E) (b : Bool) (u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  net.chart (net.node e b) (net.curve e (level b + u))

/-- The displaced chart of an end along its curve. -/
def moved (f : ℝ → ℝ) (η : ℝ) (e : E) (b : Bool) (u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  net.coord e b u + (η * f u) • net.shift e b

open Classical in
/-- The bent curve. -/
def bent (δ : ℝ) (f : ℝ → ℝ) (η : ℝ) (e : E) (s : ℝ) : M :=
  if |s| < δ then (net.chart (net.node e false)).symm (net.moved f η e false s)
  else if |s - 1| < δ then (net.chart (net.node e true)).symm (net.moved f η e true (s - 1))
  else net.curve e s

/-- The sign of an end is one in absolute value. -/
theorem outward_mul_self (b : Bool) : outward b * outward b = 1 := by
  cases b <;> simp [outward]

/-- The first coordinate of a square point. -/
theorem squareCoord_zero (η : ℝ) (q : ℝ × ℝ) : squareCoord η q 0 = η * spread q.1 := by
  simp [squareCoord]

/-- The second coordinate of a square point. -/
theorem squareCoord_one (η : ℝ) (q : ℝ × ℝ) : squareCoord η q 1 = η * spread q.2 := by
  simp [squareCoord]

/-- The coordinates of a square shrink with its size. -/
theorem norm_squareCoord_le {η : ℝ} (q : ℝ × ℝ) : ‖squareCoord η q‖ ≤ 4 * |η| := by
  have h := spread_spec.2.2.1
  have h1 : |η * spread q.1| ≤ 2 * |η| := by
    rw [abs_mul, mul_comm 2]; exact mul_le_mul_of_nonneg_left (h _).le (abs_nonneg _)
  have h2 : |η * spread q.2| ≤ 2 * |η| := by
    rw [abs_mul, mul_comm 2]; exact mul_le_mul_of_nonneg_left (h _).le (abs_nonneg _)
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity), Fin.sum_univ_two,
    squareCoord_zero, squareCoord_one, Real.norm_eq_abs, Real.norm_eq_abs]
  nlinarith [abs_nonneg η, abs_nonneg (η * spread q.1), abs_nonneg (η * spread q.2)]

/-- The square coordinates are differentiable, with diagonal differential. -/
theorem hasFDerivAt_squareCoord (η : ℝ) (q : ℝ × ℝ) :
    HasFDerivAt (squareCoord η)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
          ((η * deriv spread q.1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          ((η * deriv spread q.2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) q := by
  have hd : ∀ t, HasDerivAt spread (deriv spread t) t := fun t =>
    ((spread_spec.1.differentiable (by simp)) t).hasDerivAt
  have e : squareCoord η = fun q => (η * spread q.1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (η * spread q.2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := funext fun q => by
    refine PiLp.ext fun l => ?_
    fin_cases l <;> simp [squareCoord]
  rw [e]
  refine HasFDerivAt.add ?_ ?_
  · convert (((hd q.1).const_mul η).comp_hasFDerivAt q
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))).smul_const
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) using 1
    · rfl
    · refine ContinuousLinearMap.ext fun v => ?_
      simp [smul_smul, mul_comm, mul_left_comm]
  · convert (((hd q.2).const_mul η).comp_hasFDerivAt q
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))).smul_const
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) using 1
    · rfl
    · refine ContinuousLinearMap.ext fun v => ?_
      simp [smul_smul, mul_comm, mul_left_comm]

/-- The coordinates along an end are smooth where the curve is in the chart. -/
theorem contDiffAt_coord {e : E} {b : Bool} {u : ℝ}
    (h : net.curve e (level b + u) ∈ (net.chart (net.node e b)).source) :
    ContDiffAt ℝ ∞ (net.coord e b) u := by
  refine contMDiffAt_iff_contDiffAt.1 ?_
  exact ((net.contMDiffOn_chart _).contMDiffAt
    ((net.chart _).open_source.mem_nhds h)).comp u ((net.contMDiff_curve e).contMDiffAt.comp u
      (contDiff_const.add contDiff_id).contMDiff.contMDiffAt)

/-- A centre lies in its chart. -/
theorem centre_mem (t : N) : (net.chart t).symm 0 ∈ (net.chart t).source :=
  (net.chart t).map_target (net.zero_mem_target t)

/-- The coordinates vanish at an end. -/
theorem coord_zero (e : E) (b : Bool) : net.coord e b 0 = 0 := by
  rw [coord, add_zero, net.curve_level, (net.chart _).right_inv (net.zero_mem_target _)]

/-- The velocity of a smooth curve depends continuously on the time. -/
theorem continuousAt_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℝ → F}
    {u : ℝ} (h : ContDiffAt ℝ ∞ g u) : ContinuousAt (deriv g) u :=
  (h.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const

/-- Two ends at one centre have one node. -/
theorem node_eq {e e' : E} {b b' : Bool} (h : net.curve e (level b) = net.curve e' (level b')) :
    net.node e b = net.node e' b' := by
  by_contra hne
  refine disjoint_left.1 (net.disjoint_source _ _ hne) (net.centre_mem _) ?_
  rw [← net.curve_level, h, net.curve_level]
  exact net.centre_mem _

/-- The windows of the ends: a length within which the curves stay in the charts of their ends,
rise there, and move to their sides. -/
theorem exists_window [Finite E] :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ ∀ (e : E) (b : Bool), ∀ u ∈ Icc (-δ) δ,
      net.curve e (level b + u) ∈ (net.chart (net.node e b)).source ∧
      0 < deriv (net.coord e b) u 1 ∧
      (net.side e b ≠ 0 → 0 < net.side e b * -outward b * deriv (net.coord e b) u 0) := by
  have key : ∀ p : E × Bool, ∀ᶠ u in 𝓝 (0 : ℝ),
      net.curve p.1 (level p.2 + u) ∈ (net.chart (net.node p.1 p.2)).source ∧
      0 < deriv (net.coord p.1 p.2) u 1 ∧
      (net.side p.1 p.2 ≠ 0 →
        0 < net.side p.1 p.2 * -outward p.2 * deriv (net.coord p.1 p.2) u 0) := by
    rintro ⟨e, b⟩
    have hmem : ∀ᶠ u in 𝓝 (0 : ℝ),
        net.curve e (level b + u) ∈ (net.chart (net.node e b)).source := by
      refine ((net.contMDiff_curve e).continuous.comp
        (continuous_const.add continuous_id)).continuousAt.preimage_mem_nhds ?_
      refine (net.chart _).open_source.mem_nhds ?_
      simpa [net.curve_level] using net.centre_mem (net.node e b)
    have hC : ContDiffAt ℝ ∞ (net.coord e b) 0 := net.contDiffAt_coord hmem.self_of_nhds
    have hcd : ContinuousAt (deriv (net.coord e b)) 0 := continuousAt_deriv hC
    have hcomp : ∀ l : Fin 2, deriv (net.coord e b) 0 l =
        deriv (fun u => net.coord e b u l) 0 := fun l =>
      (((PiLp.proj 2 (fun _ : Fin 2 => ℝ) l :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0
          (hC.differentiableAt (by simp)).hasDerivAt).deriv).symm
    have hl : ∀ l : Fin 2, ContinuousAt (fun u => deriv (net.coord e b) u l) 0 := fun l =>
      (PiLp.continuous_apply 2 _ l).continuousAt.comp hcd
    have h1 : (0 : ℝ) < deriv (net.coord e b) 0 1 := by
      rw [hcomp]
      exact net.height_pos e b
    have hy := (hl 1).eventually_const_lt h1
    refine hmem.and (hy.and ?_)
    by_cases hs : net.side e b = 0
    · exact Eventually.of_forall fun u h => absurd hs h
    · have h0 : 0 < net.side e b * -outward b * deriv (net.coord e b) 0 0 := by
        rw [hcomp]
        exact net.side_velocity e b hs
      exact ((continuousAt_const.mul (hl 0)).eventually_const_lt h0).mono fun u hu _ => hu
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 key)
  refine ⟨min (r / 2) (1 / 4), lt_min (half_pos hr) (by norm_num),
    lt_of_le_of_lt (min_le_right _ _) (by norm_num), fun e b u hu => ?_⟩
  refine hball ?_ (e, b)
  rw [Real.dist_eq, sub_zero, abs_lt]
  have := min_le_left (r / 2) (1 / 4 : ℝ)
  constructor <;> linarith [hu.1, hu.2]

/-- **The ports**: bent curves and squares. -/
theorem exists_ports [T2Space M] [Finite E] [Finite N] :
    ∃ (core : E → ℝ → M) (sq : N → ℝ × ℝ → M) (port : E → Bool → ℝ),
      (∀ e, ContMDiff 𝓘(ℝ) (𝓡 2) ∞ (core e) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ) (𝓡 2) (core e) s (1 : ℝ) ≠ 0) ∧
      (∀ e e', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, core e s = core e' s' →
        e = e' ∧ s = s') ∧
      (∀ e, core e (1 / 2) = net.curve e (1 / 2)) ∧
      (∀ e, ∀ s ∈ Icc (0 : ℝ) 1, core e s = net.curve e s ∨
        s ≠ 1 / 2 ∧ ∃ b, core e s ∈ (net.chart (net.node e b)).source ∧
          net.curve e s ∈ (net.chart (net.node e b)).source) ∧
      (∀ e t, ∀ s ∈ Icc (0 : ℝ) 1, core e s ∈ sq t '' unitSquare →
        ∃ b, s = level b ∧ net.node e b = t) ∧
      (∀ t, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (sq t) ∧ InjOn (sq t) unitSquare ∧
        sq t '' unitSquare ⊆ (net.chart t).source ∧
        ∀ q (h : 2 = Module.finrank ℝ (ℝ × ℝ)), (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ)
          ((Module.Basis.finTwoProd ℝ).reindex (finCongr h)).orientation).PreservesAt o (sq t) q) ∧
      (∀ e b, port e b ∈ Ioo (0 : ℝ) 1) ∧
      (∀ e e' b b', net.side e b < net.side e' b' → port e b < port e' b') ∧
      ∀ e b, core e (level b) = sq (net.node e b) (port e b, level (!b)) ∧
        ∃ a : ℝ, ∃ β > (0 : ℝ), mfderiv 𝓘(ℝ) (𝓡 2) (core e) (level b) (1 : ℝ) =
          a • mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (sq (net.node e b)) (port e b, level (!b)) (1, 0) +
            β • mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (sq (net.node e b)) (port e b, level (!b)) (0, 1) := by
  obtain ⟨δ, hδ, hδ2, hwin⟩ := net.exists_window
  let χ : ContDiffBump (0 : ℝ) := ⟨δ / 3, δ / 2, by linarith, by linarith⟩
  set f : ℝ → ℝ := fun u => χ u with hf
  have hfs : ContDiff ℝ ∞ f := χ.contDiff
  have hf0 : f 0 = 1 := χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le)
  have hfnn : ∀ u, 0 ≤ f u := fun u => χ.nonneg
  have hfz : ∀ u, δ / 2 ≤ |u| → f u = 0 := fun u hu =>
    χ.zero_of_le_dist (by rwa [Real.dist_eq, sub_zero])
  have hfne : ∀ u ∈ Icc (-δ) δ, f u ≤ 1 := fun u _ => χ.le_one
  -- facts about the displaced coordinates
  have hcd : ∀ (e : E) (b : Bool), ∀ u ∈ Icc (-δ) δ, ∀ η : ℝ,
      ContDiffAt ℝ ∞ (net.moved f η e b) u := fun e b u hu η =>
    (net.contDiffAt_coord (hwin e b u hu).1).add
      ((contDiffAt_const.mul hfs.contDiffAt).smul contDiffAt_const)
  have hderiv : ∀ (e : E) (b : Bool), ∀ u ∈ Icc (-δ) δ, ∀ η : ℝ,
      HasDerivAt (net.moved f η e b)
        (deriv (net.coord e b) u + (η * deriv f u) • net.shift e b) u := fun e b u hu η =>
    ((net.contDiffAt_coord (hwin e b u hu).1).differentiableAt (by simp)).hasDerivAt.add
      (((hfs.differentiable (by simp) u).hasDerivAt.const_mul η).smul_const _)
  -- for small sizes everything is in the charts and the heights rise
  have hgood : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ (e : E) (b : Bool), ∀ u ∈ Icc (-δ) δ,
      net.moved f η e b u ∈ (net.chart (net.node e b)).target ∧
        0 < deriv (net.coord e b) u 1 + η * deriv f u * -outward b := by
    have h1 : ∀ p : E × Bool, ∀ᶠ η in 𝓝 (0 : ℝ), ∀ u ∈ Icc (-δ) δ,
        net.moved f η p.1 p.2 u ∈ (net.chart (net.node p.1 p.2)).target ∧
          0 < deriv (net.coord p.1 p.2) u 1 + η * deriv f u * -outward p.2 := by
      rintro ⟨e, b⟩
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun u hu => ?_
      have hc : ContinuousAt (fun z : ℝ × ℝ => net.moved f z.1 e b z.2) (0, u) :=
        (ContinuousAt.comp' (f := Prod.snd) (x := ((0 : ℝ), u))
          (net.contDiffAt_coord (hwin e b u hu).1).continuousAt continuousAt_snd).add
          ((continuousAt_fst.mul ((hfs.continuous.comp continuous_snd).continuousAt)).smul
            continuousAt_const)
      have hm : net.moved f 0 e b u ∈ (net.chart (net.node e b)).target := by
        simpa [moved, coord] using (net.chart _).map_source (hwin e b u hu).1
      have hC := net.contDiffAt_coord (hwin e b u hu).1
      have hcd' : ContinuousAt (deriv (net.coord e b)) u := continuousAt_deriv hC
      have hy : ContinuousAt (fun z : ℝ × ℝ =>
          deriv (net.coord e b) z.2 1 + z.1 * deriv f z.2 * -outward b) (0, u) :=
        (ContinuousAt.comp' (g := fun u => deriv (net.coord e b) u 1) (f := Prod.snd)
          (x := ((0 : ℝ), u)) ((PiLp.continuous_apply 2 _ 1).continuousAt.comp hcd')
          continuousAt_snd).add
          ((continuousAt_fst.mul (((hfs.continuous_deriv (by simp)).comp
            continuous_snd).continuousAt)).mul continuousAt_const)
      filter_upwards [hc.preimage_mem_nhds ((net.chart _).open_target.mem_nhds hm),
        hy.eventually_const_lt (show (0 : ℝ) < _ by simpa using (hwin e b u hu).2.1)]
        with z hz hz' using ⟨hz, hz'⟩
    exact (eventually_all.2 h1).mono fun η h e b => h (e, b)
  have hsqmem : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ (t : N) (q : ℝ × ℝ),
      squareCoord η q ∈ (net.chart t).target := by
    refine (eventually_all.2 fun t => ?_)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (net.chart t).open_target 0
      (net.zero_mem_target t)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < r / 4 by positivity)] with η hη q
    refine hball (mem_ball_zero_iff.2 (lt_of_le_of_lt (norm_squareCoord_le q) ?_))
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hη
    linarith
  -- heights and sides
  have hmono : ∀ η (e : E) (b : Bool), (∀ u ∈ Icc (-δ) δ,
      0 < deriv (net.coord e b) u 1 + η * deriv f u * -outward b) →
      StrictMonoOn (fun u => net.moved f η e b u 1) (Icc (-δ) δ) := fun η e b h => by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun u hu => ?_) fun u hu => ?_
    · exact ((PiLp.continuous_apply 2 _ 1).continuousAt.comp
        (hcd e b u hu η).continuousAt).continuousWithinAt
    · have hu' := interior_subset hu
      have hd : HasDerivAt (fun u => net.moved f η e b u 1) _ u :=
        (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt u (hderiv e b u hu' η)
      rw [hd.deriv]
      simpa [shift] using h u hu'
  have hxmono : ∀ (e : E) (b : Bool), net.side e b ≠ 0 →
      StrictMonoOn (fun u => net.side e b * -outward b * net.coord e b u 0) (Icc (-δ) δ) :=
    fun e b hs => by
    have hC : ∀ u ∈ Icc (-δ) δ, HasDerivAt (fun u => net.side e b * -outward b * net.coord e b u 0)
        (net.side e b * -outward b * deriv (net.coord e b) u 0) u := fun u hu =>
      ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt u
          ((net.contDiffAt_coord (hwin e b u hu).1).differentiableAt
            (by simp)).hasDerivAt).const_mul _
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun u hu => (hC u hu).continuousAt.continuousWithinAt) fun u hu => ?_
    rw [(hC u (interior_subset hu)).deriv]
    exact (hwin e b u (interior_subset hu)).2.2 hs
  -- along an end inside the interval the height passes the square, on the side
  have hpast : ∀ η, 0 < η → ∀ (e : E) (b : Bool), (∀ u ∈ Icc (-δ) δ,
      0 < deriv (net.coord e b) u 1 + η * deriv f u * -outward b) →
      ∀ u ∈ Icc (-δ) δ, 0 ≤ -outward b * u →
        η ≤ -outward b * net.moved f η e b u 1 ∧
        (u ≠ 0 → η < -outward b * net.moved f η e b u 1) ∧
        (net.side e b ≠ 0 → 0 < net.side e b * net.moved f η e b u 0) := by
    intro η hη e b h u hu hside
    have h0 : net.moved f η e b 0 = η • net.shift e b := by
      simp [moved, coord_zero, hf0]
    have hz : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ.le⟩
    have hy0 : -outward b * net.moved f η e b 0 1 = η := by
      rw [h0]
      cases b <;> simp [shift, outward]
    have hstrict : u ≠ 0 → η < -outward b * net.moved f η e b u 1 := fun hne => by
      refine hy0.symm.trans_lt ?_
      cases b
      · have := hmono η e false h hz hu
          (lt_of_le_of_ne (by simpa [outward] using hside) (Ne.symm hne))
        simpa [outward] using this
      · have := hmono η e true h hu hz (lt_of_le_of_ne (by simpa [outward] using hside) hne)
        simpa [outward] using this
    refine ⟨?_, hstrict, fun hs => ?_⟩
    · rcases eq_or_ne u 0 with rfl | hne
      · exact hy0.ge
      · exact (hstrict hne).le
    · have hx : net.side e b * net.moved f η e b u 0 =
          net.side e b * net.coord e b u 0 + η * f u * (net.side e b ^ 2 / 2) := by
        simp [moved, shift]
        ring
      rw [hx]
      rcases eq_or_ne u 0 with rfl | hne
      · rw [coord_zero, hf0]
        simp
        positivity
      · refine add_pos_of_pos_of_nonneg ?_
          (mul_nonneg (mul_nonneg hη.le (hfnn u)) (by positivity))
        have hm := hxmono e b hs
        cases b
        · have := hm hz hu (lt_of_le_of_ne (by simpa [outward] using hside) (Ne.symm hne))
          simpa [coord_zero, outward] using this
        · have := hm hu hz (lt_of_le_of_ne (by simpa [outward] using hside) hne)
          simpa [coord_zero, outward] using this
  -- the bent curves near each parameter
  set core : ℝ → E → ℝ → M := fun η => net.bent δ f η with hcore
  have hwindow : ∀ η e b s, |s - level b| < δ →
      core η e s = (net.chart (net.node e b)).symm (net.moved f η e b (s - level b)) := by
    intro η e b s hs
    cases b
    · simp only [level, Bool.false_eq_true, if_false, sub_zero] at hs ⊢
      simp [hcore, bent, hs]
    · simp only [level, if_true] at hs ⊢
      have h' : ¬ |s| < δ := fun h => by
        rw [abs_lt] at h hs
        linarith [h.2, hs.1]
      simp [hcore, bent, hs, h']
  have houtside : ∀ η e s, δ / 2 ≤ |s| → δ / 2 ≤ |s - 1| → core η e s = net.curve e s := by
    intro η e s h1 h2
    have key : ∀ b, |s - level b| < δ → δ / 2 ≤ |s - level b| →
        core η e s = net.curve e s := fun b hb hb' => by
      have hm := hwin e b (s - level b) ⟨(abs_lt.1 hb).1.le, (abs_lt.1 hb).2.le⟩
      rw [hwindow η e b s hb, moved, hfz _ hb', mul_zero, zero_smul, add_zero, coord,
        (net.chart _).left_inv hm.1, add_sub_cancel]
    by_cases ha : |s| < δ
    · exact key false (by simpa [level] using ha) (by simpa [level] using h1)
    · by_cases hb : |s - 1| < δ
      · exact key true (by simpa [level] using hb) (by simpa [level] using h2)
      · simp [hcore, bent, ha, hb]
  have hcases : ∀ s : ℝ, (∃ b, |s - level b| < δ) ∨ (δ / 2 < |s| ∧ δ / 2 < |s - 1|) := by
    intro s
    by_cases ha : |s| < δ
    · exact Or.inl ⟨false, by simpa [level] using ha⟩
    by_cases hb : |s - 1| < δ
    · exact Or.inl ⟨true, by simpa [level] using hb⟩
    exact Or.inr ⟨by linarith [not_lt.1 ha], by linarith [not_lt.1 hb]⟩
  have hzero : ∀ e s, core 0 e s = net.curve e s := fun e s => by
    rcases hcases s with ⟨b, hb⟩ | ⟨h1, h2⟩
    · rw [hwindow 0 e b s hb, moved, zero_mul, zero_smul, add_zero, coord,
        (net.chart _).left_inv (hwin e b _ ⟨(abs_lt.1 hb).1.le, (abs_lt.1 hb).2.le⟩).1,
        add_sub_cancel]
    · exact houtside 0 e s h1.le h2.le
  have hopenw : ∀ b (s₀ : ℝ), |s₀ - level b| < δ → ∀ᶠ s in 𝓝 s₀, |s - level b| < δ :=
    fun b s₀ h => ((continuous_id.sub continuous_const).abs.tendsto s₀).eventually_lt_const h
  have hlim : ∀ e s₀, Tendsto (fun z : ℝ × ℝ => core z.1 e z.2) (𝓝 (0, s₀))
      (𝓝 (net.curve e s₀)) := fun e s₀ => by
    rcases hcases s₀ with ⟨b, hb⟩ | ⟨h1, h2⟩
    · have hu : s₀ - level b ∈ Icc (-δ) δ := ⟨(abs_lt.1 hb).1.le, (abs_lt.1 hb).2.le⟩
      have hc : ContinuousAt (fun z : ℝ × ℝ => (net.chart (net.node e b)).symm
          (net.moved f z.1 e b (z.2 - level b))) (0, s₀) := by
        refine ((net.chart _).continuousAt_symm ?_).comp ?_
        · simpa [moved, coord] using (net.chart _).map_source (hwin e b _ hu).1
        · exact (ContinuousAt.comp' (f := fun z : ℝ × ℝ => z.2 - level b) (x := ((0 : ℝ), s₀))
            (net.contDiffAt_coord (hwin e b _ hu).1).continuousAt
            (continuousAt_snd.sub continuousAt_const)).add
            ((continuousAt_fst.mul ((hfs.continuous.comp
              (continuous_snd.sub continuous_const)).continuousAt)).smul continuousAt_const)
      have hev : (fun z : ℝ × ℝ => (net.chart (net.node e b)).symm
          (net.moved f z.1 e b (z.2 - level b))) =ᶠ[𝓝 (0, s₀)] fun z => core z.1 e z.2 := by
        filter_upwards [(continuousAt_snd (p := ((0 : ℝ), s₀))).eventually (hopenw b s₀ hb)]
          with z hz using (hwindow z.1 e b z.2 hz).symm
      have := hc.congr hev
      rwa [ContinuousAt, hzero] at this
    · have hev : (fun z : ℝ × ℝ => net.curve e z.2) =ᶠ[𝓝 (0, s₀)] fun z => core z.1 e z.2 := by
        filter_upwards [(continuousAt_snd (p := ((0 : ℝ), s₀))).eventually
          (((continuous_abs.tendsto s₀).eventually_const_lt h1).and
            (((continuous_id.sub continuous_const).abs.tendsto s₀).eventually_const_lt h2))]
          with z hz using (houtside z.1 e z.2 hz.1.le hz.2.le).symm
      have := ((((net.contMDiff_curve e).continuous.comp
        continuous_snd).continuousAt (x := ((0 : ℝ), s₀)))).congr hev
      rwa [ContinuousAt, hzero] at this
  have hlim' : ∀ e s₀, Tendsto (fun z : ℝ × ℝ => core z.1 e z.2) (𝓝[>] 0 ×ˢ 𝓝 s₀)
      (𝓝 (net.curve e s₀)) := fun e s₀ =>
    (hlim e s₀).mono_left (by rw [nhds_prod_eq]; exact prod_mono nhdsWithin_le_nhds le_rfl)
  have hposη : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η := self_mem_nhdsWithin
  have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), (0 < η) ∧ (∀ (e : E) (b : Bool), ∀ u ∈ Icc (-δ) δ,
      net.moved f η e b u ∈ (net.chart (net.node e b)).target ∧
        0 < deriv (net.coord e b) u 1 + η * deriv f u * -outward b) ∧
      ∀ (t : N) (q : ℝ × ℝ), squareCoord η q ∈ (net.chart t).target :=
    hposη.and ((hgood.filter_mono nhdsWithin_le_nhds).and
      (hsqmem.filter_mono nhdsWithin_le_nhds))
  -- an end seen from inside the interval
  have hin : ∀ b (s : ℝ), s ∈ Icc (0 : ℝ) 1 → |s - level b| < δ →
      s - level b ∈ Icc (-δ) δ ∧ 0 ≤ -outward b * (s - level b) := by
    intro b s hs hb
    refine ⟨⟨(abs_lt.1 hb).1.le, (abs_lt.1 hb).2.le⟩, ?_⟩
    cases b
    · simpa [level, outward] using hs.1
    · simpa [level, outward] using hs.2
  have hlevel : ∀ b, level b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [level]
  have hwinat : ∀ b (s₀ : ℝ), |s₀ - level b| < δ → ∀ e,
      ∀ᶠ z : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝 s₀, |z.2 - level b| < δ ∧ core z.1 e z.2 =
        (net.chart (net.node e b)).symm (net.moved f z.1 e b (z.2 - level b)) :=
    fun b s₀ hb e => ((hopenw b s₀ hb).prod_inr _).mono fun z hz =>
      ⟨hz, hwindow z.1 e b z.2 hz⟩
  -- pairs
  have hpairs : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ p : E × E, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      core η p.1 z.1 = core η p.2 z.2 → p.1 = p.2 ∧ z.1 = z.2 := by
    refine eventually_all.2 ?_
    rintro ⟨e, e'⟩
    have key : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        (z.1 ∈ Icc (0 : ℝ) 1 → z.2 ∈ Icc (0 : ℝ) 1 → core η e z.1 = core η e' z.2 →
          e = e' ∧ z.1 = z.2) := by
      refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_prod
        (P := fun η (z : ℝ × ℝ) => z.1 ∈ Icc (0 : ℝ) 1 → z.2 ∈ Icc (0 : ℝ) 1 →
          core η e z.1 = core η e' z.2 → e = e' ∧ z.1 = z.2) ?_
      rintro ⟨s₀, t₀⟩ ⟨hs₀, ht₀⟩
      have hp1 : Tendsto (fun w : ℝ × ℝ × ℝ => (w.1, w.2.1)) (𝓝[>] 0 ×ˢ 𝓝 (s₀, t₀))
          (𝓝[>] 0 ×ˢ 𝓝 s₀) :=
        tendsto_fst.prodMk ((continuous_fst.tendsto (s₀, t₀)).comp tendsto_snd)
      have hp2 : Tendsto (fun w : ℝ × ℝ × ℝ => (w.1, w.2.2)) (𝓝[>] 0 ×ˢ 𝓝 (s₀, t₀))
          (𝓝[>] 0 ×ˢ 𝓝 t₀) :=
        tendsto_fst.prodMk ((continuous_snd.tendsto (s₀, t₀)).comp tendsto_snd)
      by_cases hne : net.curve e s₀ = net.curve e' t₀
      swap
      · exact ((((hlim' e s₀).comp hp1).prodMk_nhds ((hlim' e' t₀).comp hp2)).eventually
          (isClosed_diagonal.isOpen_compl.mem_nhds
            (show (net.curve e s₀, net.curve e' t₀) ∈ (diagonal M)ᶜ from hne))).mono
          fun w hw _ _ he => absurd he hw
      have hη := hev.prod_inl (𝓝 (s₀, t₀))
      rcases net.eq_or_level e e' s₀ hs₀ t₀ ht₀ hne with ⟨rfl, rfl⟩ | ⟨⟨b, rfl⟩, b', rfl⟩
      · rcases hcases s₀ with ⟨b, hb⟩ | ⟨h1, h2⟩
        · filter_upwards [hη, hp1.eventually (hwinat b s₀ hb e),
            hp2.eventually (hwinat b s₀ hb e)] with w hw hw1 hw2 hs hs' he
          obtain ⟨hu, -⟩ := hin b _ hs hw1.1
          obtain ⟨hu', -⟩ := hin b _ hs' hw2.1
          rw [hw1.2, hw2.2] at he
          have h' := (net.chart _).symm.injOn (hw.2.1 e b _ hu).1 (hw.2.1 e b _ hu').1 he
          have h3 : w.2.1 - level b = w.2.2 - level b :=
            (hmono w.1 e b fun u hu => (hw.2.1 e b u hu).2).injOn hu hu'
              (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h')
          exact ⟨rfl, sub_left_inj.1 h3⟩
        · have hfar : ∀ᶠ s in 𝓝 s₀, δ / 2 < |s| ∧ δ / 2 < |s - 1| :=
            ((continuous_abs.tendsto s₀).eventually_const_lt h1).and
              (((continuous_id.sub continuous_const).abs.tendsto s₀).eventually_const_lt h2)
          filter_upwards [hp1.eventually (hfar.prod_inr _), hp2.eventually (hfar.prod_inr _)]
            with w hw1 hw2 hs hs' he
          rw [houtside _ e _ hw1.1.le hw1.2.le, houtside _ e _ hw2.1.le hw2.2.le] at he
          rcases net.eq_or_level e e _ hs _ hs' he with h | ⟨⟨c, hc⟩, -⟩
          · exact h
          · exfalso
            cases c <;> simp [level] at hc <;> rw [hc] at hw1 <;> simp at hw1 <;> linarith
      · have hnode := net.node_eq hne
        filter_upwards [hη, hp1.eventually (hwinat b _ (by simpa using hδ) e),
          hp2.eventually (hwinat b' _ (by simpa using hδ) e')] with w hw hw1 hw2 hs hs' he
        obtain ⟨hu, hside⟩ := hin b _ hs hw1.1
        obtain ⟨hu', hside'⟩ := hin b' _ hs' hw2.1
        rw [hw1.2, hw2.2, hnode] at he
        have h' := (net.chart _).symm.injOn (hnode ▸ (hw.2.1 e b _ hu).1)
          (hw.2.1 e' b' _ hu').1 he
        have P := hpast w.1 hw.1 e b (fun u hu => (hw.2.1 e b u hu).2) _ hu hside
        have P' := hpast w.1 hw.1 e' b' (fun u hu => (hw.2.1 e' b' u hu).2) _ hu' hside'
        rw [h'] at P
        by_cases hbb : b = b'
        swap
        · exfalso
          have := P.1
          have := P'.1
          have := hw.1
          cases b <;> cases b' <;> first | exact hbb rfl | (simp [outward] at * ; linarith)
        subst hbb
        by_cases hee : e = e'
        · subst hee
          refine ⟨rfl, sub_left_inj.1 ((hmono w.1 e b fun u hu => (hw.2.1 e b u hu).2).injOn
            hu hu' (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h'))⟩
        · exfalso
          have hm := net.side_mul e e' b hee hnode
          have h1 : net.side e b ≠ 0 := fun h0 => by simp [h0] at hm
          have h2 : net.side e' b ≠ 0 := fun h0 => by simp [h0] at hm
          have := mul_pos (P.2.2 h1) (P'.2.2 h2)
          nlinarith [mul_self_nonneg (net.moved f w.1 e' b (w.2.2 - level b) 0)]
    exact key.mono fun η h z hz he => h z hz hz.1 hz.2 he
  -- the bent curves keep off the squares
  have hoff : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ p : E × N, ∀ s ∈ Icc (0 : ℝ) 1,
      core η p.1 s ∈ square net η p.2 '' unitSquare → ∃ b, s = level b ∧ net.node p.1 b = p.2 := by
    refine eventually_all.2 ?_
    rintro ⟨e, t⟩
    have key : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, s ∈ Icc (0 : ℝ) 1 →
        core η e s ∈ square net η t '' unitSquare → ∃ b, s = level b ∧ net.node e b = t := by
      refine isCompact_Icc.eventually_forall_of_forall_prod (P := fun η s => s ∈ Icc (0 : ℝ) 1 →
        core η e s ∈ square net η t '' unitSquare → ∃ b, s = level b ∧ net.node e b = t) ?_
      intro s₀ hs₀
      by_cases hc : net.curve e s₀ = (net.chart t).symm 0
      · obtain ⟨b, rfl, rfl⟩ := net.eq_level_of_centre e t s₀ hs₀ hc
        filter_upwards [hev.prod_inl _, hwinat b _ (by simpa using hδ) e] with w hw hw1 hs hq
        obtain ⟨hu, hside⟩ := hin b _ hs hw1.1
        obtain ⟨q, hq, hqe⟩ := hq
        rw [hw1.2] at hqe
        have h' := (net.chart _).symm.injOn (hw.2.2 _ q) (hw.2.1 e b _ hu).1 hqe
        refine ⟨b, ?_, rfl⟩
        by_contra hne
        have h2 := (hpast w.1 hw.1 e b (fun u hu => (hw.2.1 e b u hu).2) _ hu hside).2.1
          (sub_ne_zero.2 hne)
        rw [← h', squareCoord_one] at h2
        have hm := spread_spec.2.2.2.2.2.monotone
        have hl : -1 ≤ spread q.2 := spread_spec.2.2.2.1 ▸ hm hq.2.1
        have hr : spread q.2 ≤ 1 := spread_spec.2.2.2.2.1 ▸ hm hq.2.2
        cases b <;> simp [outward] at h2 <;> nlinarith [hw.1]
      · obtain ⟨V, V', hV, hV', hxV, htV', hd⟩ := t2_separation hc
        obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
          (((net.chart t).continuousAt_symm (net.zero_mem_target t)).preimage_mem_nhds
            (hV'.mem_nhds htV'))
        have hsmall : ∀ᶠ η in 𝓝[>] (0 : ℝ), 4 * |η| < r :=
          (((continuous_const.mul continuous_abs).tendsto (0 : ℝ)).eventually_lt_const
            (by simpa using hr)).filter_mono nhdsWithin_le_nhds
        filter_upwards [(hlim' e s₀).eventually (hV.mem_nhds hxV), hsmall.prod_inl _]
          with w hw hw1 _ hq
        obtain ⟨q, -, hqe⟩ := hq
        refine absurd ?_ (disjoint_left.1 hd hw)
        rw [← hqe]
        exact hball (mem_ball_zero_iff.2 ((norm_squareCoord_le q).trans_lt hw1))
    exact key.mono fun η h s hs => h s hs hs
  obtain ⟨η, ⟨hη, hmov, hsq⟩, hP, hO⟩ := (hev.and (hpairs.and hoff)).exists
  have hport : ∀ e b, ∃ x ∈ Ioo (0 : ℝ) 1, spread x = net.side e b / 2 := fun e b =>
    exists_spread_eq ⟨by linarith [(net.side_mem e b).1], by linarith [(net.side_mem e b).2]⟩
  choose port hport hspread using hport
  have hsm : ∀ e, ContMDiff 𝓘(ℝ) (𝓡 2) ∞ (core η e) := fun e s => by
    rcases hcases s with ⟨b, hb⟩ | ⟨h1, h2⟩
    · have hu : s - level b ∈ Icc (-δ) δ := ⟨(abs_lt.1 hb).1.le, (abs_lt.1 hb).2.le⟩
      refine (((net.contMDiffOn_symm _).contMDiffAt ((net.chart _).open_target.mem_nhds
        (hmov e b _ hu).1)).comp s ((hcd e b _ hu η).comp s
          (contDiffAt_id.sub contDiffAt_const)).contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [hopenw b s hb] with x hx using hwindow η e b x hx
    · refine ((net.contMDiff_curve e) s).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_abs.tendsto s).eventually_const_lt h1,
        ((continuous_id.sub continuous_const).abs.tendsto s).eventually_const_lt h2]
        with x hx hx' using houtside η e x hx.le hx'.le
  have hvel : ∀ e b (s : ℝ), |s - level b| < δ →
      mfderiv 𝓘(ℝ) (𝓡 2) (core η e) s (1 : ℝ) =
        mfderiv (𝓡 2) (𝓡 2) (net.chart (net.node e b)).symm (net.moved f η e b (s - level b))
          (deriv (net.coord e b) (s - level b) + (η * deriv f (s - level b)) • net.shift e b) := by
    intro e b s hb
    have hu : s - level b ∈ Icc (-δ) δ := ⟨(abs_lt.1 hb).1.le, (abs_lt.1 hb).2.le⟩
    have he : core η e =ᶠ[𝓝 s] fun x => (net.chart (net.node e b)).symm
        (net.moved f η e b (x - level b)) := by
      filter_upwards [hopenw b s hb] with x hx using hwindow η e b x hx
    have hg : HasDerivAt (fun x => net.moved f η e b (x - level b))
        (deriv (net.coord e b) (s - level b) + (η * deriv f (s - level b)) • net.shift e b) s :=
      (hderiv e b _ hu η).comp_sub_const s (level b)
    rw [he.mfderiv_eq]
    have hcomp := mfderiv_comp (I := 𝓘(ℝ)) (I' := 𝓡 2) (I'' := 𝓡 2) s
      (g := (net.chart (net.node e b)).symm) (f := fun x => net.moved f η e b (x - level b))
      (((net.contMDiffOn_symm _).contMDiffAt ((net.chart _).open_target.mem_nhds
        (hmov e b _ hu).1)).mdifferentiableAt (by simp)) hg.differentiableAt.mdifferentiableAt
    refine (DFunLike.congr_fun hcomp (1 : ℝ)).trans ?_
    refine congrArg (mfderiv (𝓡 2) (𝓡 2) (net.chart (net.node e b)).symm
      (net.moved f η e b (s - level b))) ?_
    have h1 := hg.hasFDerivAt.fderiv
    rw [← mfderiv_eq_fderiv] at h1
    exact (DFunLike.congr_fun h1 (1 : ℝ)).trans
      ((ContinuousLinearMap.toSpanSingleton_apply _ _ _).trans (one_smul _ _))
  have hinjd : ∀ t, ∀ y ∈ (net.chart t).target,
      Function.Injective (mfderiv (𝓡 2) (𝓡 2) (net.chart t).symm y) := fun t y hy => by
    obtain ⟨A, hA, -⟩ := net.preservesAt_symm t y hy
    exact fun v w h => A.injective ((hA v).trans (h.trans (hA w).symm))
  refine ⟨core η, square net η, port, fun e => ⟨hsm e, fun s hs => ?_⟩,
    fun e e' s hs s' hs' => hP (e, e') (s, s') ⟨hs, hs'⟩, fun e => ?_, fun e s hs => ?_,
    fun e t => hO (e, t), fun t => ⟨?_, ?_, ?_, ?_⟩, hport, fun e e' b b' h => ?_, fun e b => ?_⟩
  · rcases hcases s with ⟨b, hb⟩ | ⟨h1, h2⟩
    · rw [hvel e b s hb]
      obtain ⟨hu, -⟩ := hin b s hs hb
      intro hz
      have h0 : (deriv (net.coord e b) (s - level b) +
          (η * deriv f (s - level b)) • net.shift e b : EuclideanSpace ℝ (Fin 2)) = 0 :=
        hinjd _ _ (hmov e b _ hu).1 (hz.trans (map_zero _).symm)
      have h1 : deriv (net.coord e b) (s - level b) 1 +
          η * deriv f (s - level b) * -outward b = 0 := by
        simpa [shift] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h0
      linarith [(hmov e b _ hu).2]
    · have he : core η e =ᶠ[𝓝 s] net.curve e := by
        filter_upwards [(continuous_abs.tendsto s).eventually_const_lt h1,
          ((continuous_id.sub continuous_const).abs.tendsto s).eventually_const_lt h2]
          with x hx hx' using houtside η e x hx.le hx'.le
      rw [he.mfderiv_eq]
      exact net.regular_curve e s hs
  · refine houtside η e _ ?_ ?_
    · rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
    · rw [show |(1 / 2 : ℝ) - 1| = 1 / 2 by norm_num]; linarith
  · rcases hcases s with ⟨b, hb⟩ | ⟨h1, h2⟩
    · obtain ⟨hu, -⟩ := hin b s hs hb
      refine Or.inr ⟨?_, b, ?_, ?_⟩
      · rintro rfl
        cases b <;> norm_num [level] at hb <;> linarith
      · rw [hwindow η e b s hb]
        exact (net.chart _).map_target (hmov e b _ hu).1
      · simpa using (hwin e b _ hu).1
    · exact Or.inl (houtside η e s h1.le h2.le)
  · exact (net.contMDiffOn_symm t).comp_contMDiff
      (contMDiff_iff_contDiff.2 (contDiff_euclidean.2 fun l => by
        fin_cases l <;> simp only [squareCoord] <;>
          first
          | exact contDiff_const.mul (spread_spec.1.comp contDiff_fst)
          | exact contDiff_const.mul (spread_spec.1.comp contDiff_snd)))
      fun q => hsq t q
  · intro q _ q' _ h
    have h' := (net.chart t).symm.injOn (hsq t q) (hsq t q') h
    have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h'
    have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h'
    simp only [squareCoord_zero, squareCoord_one] at e0 e1
    exact Prod.ext (spread_spec.2.2.2.2.2.injective (mul_left_cancel₀ hη.ne' e0))
      (spread_spec.2.2.2.2.2.injective (mul_left_cancel₀ hη.ne' e1))
  · rintro _ ⟨q, -, rfl⟩
    exact (net.chart t).map_target (hsq t q)
  · intro q h
    exact (net.preservesAt_symm t _ (hsq t q)).comp
      (preservesAt_euclidean_of_diag (mul_pos hη (spread_spec.2.1 _))
        (mul_pos hη (spread_spec.2.1 _)) (hasFDerivAt_squareCoord η q) h)
      (((net.contMDiffOn_symm _).contMDiffAt ((net.chart _).open_target.mem_nhds
        (hsq t q))).mdifferentiableAt (by simp))
      (hasFDerivAt_squareCoord η q).differentiableAt.mdifferentiableAt
  · refine spread_spec.2.2.2.2.2.lt_iff_lt.1 ?_
    rw [hspread, hspread]
    linarith
  · have hb : |level b - level b| < δ := by simpa using hδ
    have hu : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ.le⟩
    have hl : spread (level (!b)) = -outward b := by
      cases b <;> simp [level, outward, spread_spec.2.2.2.1, spread_spec.2.2.2.2.1]
    have hpt : net.moved f η e b 0 = squareCoord η (port e b, level (!b)) := by
      refine PiLp.ext fun l => ?_
      fin_cases l <;> simp [moved, coord_zero, hf0, shift, squareCoord, hspread, hl]
    refine ⟨?_, ?_⟩
    · rw [hwindow η e b _ hb, sub_self, hpt]
      rfl
    · set q := (port e b, level (!b))
      set V := deriv (net.coord e b) 0 + (η * deriv f 0) • net.shift e b with hV
      have hVy : 0 < V 1 := by
        simpa [hV, shift] using (hmov e b 0 hu).2
      have d1 : 0 < η * deriv spread q.1 := mul_pos hη (spread_spec.2.1 _)
      have d2 : 0 < η * deriv spread q.2 := mul_pos hη (spread_spec.2.1 _)
      refine ⟨V 0 / (η * deriv spread q.1), V 1 / (η * deriv spread q.2), div_pos hVy d2, ?_⟩
      have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓡 2) (I'' := 𝓡 2) q
        (g := (net.chart (net.node e b)).symm) (f := squareCoord η)
        (((net.contMDiffOn_symm _).contMDiffAt ((net.chart _).open_target.mem_nhds
          (hsq _ q))).mdifferentiableAt (by simp))
        (hasFDerivAt_squareCoord η q).differentiableAt.mdifferentiableAt
      have hdq : ∀ v : ℝ × ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (square net η (net.node e b)) q v =
          mfderiv (𝓡 2) (𝓡 2) (net.chart (net.node e b)).symm (squareCoord η q)
            ((v.1 * (η * deriv spread q.1)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
              (v.2 * (η * deriv spread q.2)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
        intro v
        refine (DFunLike.congr_fun hcomp v).trans ?_
        refine congrArg (mfderiv (𝓡 2) (𝓡 2) (net.chart (net.node e b)).symm
          (squareCoord η q)) ?_
        have h1 := (hasFDerivAt_squareCoord η q).fderiv
        rw [← mfderiv_eq_fderiv] at h1
        exact (DFunLike.congr_fun h1 v).trans (by simp [smul_smul])
      rw [hvel e b _ hb, sub_self, hpt]
      rw [← hV]
      rw [hdq, hdq]
      have key : ∀ (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (a β : ℝ)
          (x y : EuclideanSpace ℝ (Fin 2)), V = a • x + β • y → L V = a • L x + β • L y := by
        intro L a β x y h
        rw [h]
        simp
      refine key (mfderiv (𝓡 2) (𝓡 2) (net.chart (net.node e b)).symm (squareCoord η q)) _ _ _ _
        (PiLp.ext fun l => ?_)
      fin_cases l <;> simp [div_mul_cancel₀ _ d1.ne', div_mul_cancel₀ _ d2.ne']

end CurveNet

end FieldTheoryResults.RTDefect

end
