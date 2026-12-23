/-
The smooth holed torus and the twist along its boundary.
-/
import Canon.Lemmas.HomologyCylinder.DiscModel
import Canon.Lemmas.FiniteTypeFoundations.MoritaDecomposition.TripleReading
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Manifold.Subdomain
import Canon.Lemmas.Surface.OneBoundaryType
import Canon.Lemmas.Surface.PointPush.Centre
import Canon.Lemmas.Topology.TorusChain.Genus
import Canon.Surface.JohnsonFiltration
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The twist along the boundary of a smooth holed torus

The flat torus without a small open disc is a smooth surface of genus one with one boundary
circle.  Turning a collar of that circle once round is a diffeomorphism fixing the boundary; it
acts on the fundamental group by conjugation with the class of the circle, a commutator of two
free generators, and so lies in the Johnson kernel.

## Main results

* `FiniteTypeFoundations.HoledFlatTorus.isOfType_holed`: the genus and the boundary.
* `FiniteTypeFoundations.HoledFlatTorus.mapOfEq_boundaryTwist`: the action of the twist.
* `FiniteTypeFoundations.HoledFlatTorus.twistClass_mem`: it lies in the Johnson kernel.
* `FiniteTypeFoundations.HoledFlatTorus.exists_mk_commutator_ne`: its displacement is not an
  element of order two modulo the fourth term of the lower central series.
-/

open Set Filter Topology Metric Manifold
open scoped Manifold ContDiff commutatorElement Real

noncomputable section

namespace FiniteTypeFoundations.HoledFlatTorus

open Manifold.FlatTorus (proj proj_eq_proj_iff)
open HomologyCylinder.Disc (rotVec rotVec_zero rotVec_rotVec norm_rotVec continuous_rotVec)

/-- The plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The radius of the removed disc. -/
def radius : ℝ := (4 * π)⁻¹

/-- The radius is positive. -/
theorem radius_pos : 0 < radius := inv_pos.2 (by positivity)

/-- Twice the radius stays below the radius of injectivity. -/
theorem two_mul_radius_lt : 2 * radius < 1 / 2 := by
  have h : radius < (4 * 3 : ℝ)⁻¹ :=
    inv_strictAnti₀ (by norm_num) (by linarith [Real.pi_gt_three])
  norm_num at h
  linarith

/-- The projection is injective on the disc of radius one half. -/
theorem injOn_proj : InjOn (proj : Plane → FlatTorus 2) (ball 0 (1 / 2)) := by
  intro v hv w hw h
  refine PiLp.ext fun i => ?_
  obtain ⟨n, hn⟩ := proj_eq_proj_iff.1 h i
  have h1 : |v i| < 1 / 2 := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le v i).trans_lt (mem_ball_zero_iff.1 hv)
  have h2 : |w i| < 1 / 2 := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le w i).trans_lt (mem_ball_zero_iff.1 hw)
  rw [abs_lt] at h1 h2
  have h3 : n = 0 := by
    have ha : (n : ℝ) < 1 := by linarith
    have hb : -1 < (n : ℝ) := by linarith
    norm_cast at ha hb
    omega
  rw [h3, Int.cast_zero] at hn
  linarith

/-- The projection, as a chart of the torus on the disc of radius one half. -/
def chart : OpenPartialHomeomorph Plane (FlatTorus 2) :=
  OpenPartialHomeomorph.ofContinuousOpen (injOn_proj.toPartialEquiv proj (ball 0 (1 / 2)))
    FlatTorus.continuous_proj.continuousOn FlatTorus.isOpenMap_proj isOpen_ball

/-- The chart is the projection. -/
theorem chart_apply (v : Plane) : chart v = proj v := rfl

/-- The domain of the chart. -/
theorem chart_source : chart.source = ball 0 (1 / 2) := rfl

/-- The chart undoes the projection. -/
theorem chart_symm_proj {v : Plane} (hv : ‖v‖ < 1 / 2) : chart.symm (proj v) = v :=
  chart.left_inv (show v ∈ chart.source from mem_ball_zero_iff.2 hv)

/-- The inverse of the chart is smooth. -/
theorem contMDiffOn_chart_symm : ContMDiffOn (𝓡 2) (𝓡 2) ∞ chart.symm chart.target := by
  intro q hq
  refine ContMDiffAt.contMDiffWithinAt ?_
  have hv : chart.symm q ∈ chart.source := chart.map_target hq
  obtain ⟨Φ, hΦ, hΦe⟩ := FlatTorus.isLocalDiffeomorph_proj ∞ (chart.symm q)
  have hq' : proj (chart.symm q) = q := chart.right_inv hq
  have hqΦ : q ∈ Φ.target := by
    rw [← hq', hΦe hΦ]
    exact Φ.map_source hΦ
  refine (Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds hqΦ)).congr_of_eventuallyEq ?_
  have hΦq : Φ.symm q = chart.symm q := by
    conv_lhs => rw [← hq', hΦe hΦ]
    exact Φ.left_inv hΦ
  have hc : ContinuousAt Φ.symm q :=
    (Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds hqΦ)).continuousAt
  filter_upwards [Φ.open_target.mem_nhds hqΦ, chart.open_target.mem_nhds hq,
    hc (chart.open_source.mem_nhds (show Φ.symm q ∈ chart.source by rw [hΦq]; exact hv))]
    with y hy hy' hy''
  refine chart.injOn (chart.map_target hy') hy'' ?_
  rw [chart.right_inv hy', chart_apply, hΦe (Φ.symm.map_source hy)]
  exact (Φ.right_inv hy).symm

/-- The torus without the open disc. -/
def holed : Set (FlatTorus 2) := (proj '' ball 0 radius)ᶜ

/-- In the chart the holed torus is the outside of the disc. -/
theorem proj_mem_holed_iff {v : Plane} (hv : ‖v‖ < 1 / 2) :
    proj v ∈ holed ↔ radius ≤ ‖v‖ := by
  refine ⟨fun h => not_lt.1 fun hl => h ⟨v, mem_ball_zero_iff.2 hl, rfl⟩, ?_⟩
  rintro h ⟨w, hw, e⟩
  rw [mem_ball_zero_iff] at hw
  obtain rfl : w = v := injOn_proj
    (mem_ball_zero_iff.2 (by linarith [two_mul_radius_lt, radius_pos])) (mem_ball_zero_iff.2 hv) e
  linarith

/-- Off the closed disc the holed torus is a neighbourhood. -/
theorem mem_interior_holed {q : FlatTorus 2} (h : q ∉ proj '' closedBall 0 radius) :
    q ∈ interior holed :=
  interior_maximal (show (proj '' closedBall (0 : Plane) radius)ᶜ ⊆ holed from
    compl_subset_compl.2 (image_mono ball_subset_closedBall))
    ((isCompact_closedBall (0 : Plane) radius).image
      FlatTorus.continuous_proj).isClosed.isOpen_compl h

/-- A point of the holed torus outside its interior is on the rim. -/
theorem exists_of_notMem_interior {q : FlatTorus 2} (hq : q ∈ holed)
    (hi : q ∉ interior holed) : ∃ v : Plane, ‖v‖ = radius ∧ proj v = q := by
  by_contra h
  push Not at h
  refine hi (mem_interior_holed ?_)
  rintro ⟨v, hv, rfl⟩
  have hv' : ‖v‖ < radius :=
    lt_of_le_of_ne (mem_closedBall_zero_iff.1 hv) fun e => h v e rfl
  exact hq ⟨v, mem_ball_zero_iff.2 hv', rfl⟩

/-- The square of the norm in the plane. -/
theorem norm_sq_plane (v : Plane) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- At a point of the rim the coordinates `‖v‖² - r²` and the one along the rim flatten the
holed torus. -/
theorem exists_subdomainChart_of_rim {w : Plane} (hw : ‖w‖ = radius) :
    ∃ c : SubdomainChart 2 holed, proj w ∈ c.toFlat.source ∧ c.toFlat (proj w) 0 = 0 := by
  set a : ℝ := w 0 / radius
  set b : ℝ := w 1 / radius
  have hr : radius ≠ 0 := radius_pos.ne'
  have hab : a ^ 2 + b ^ 2 = 1 := by
    simp only [a, b, div_pow, ← add_div, ← norm_sq_plane, hw]
    exact div_self (pow_ne_zero 2 hr)
  let T : OpenPartialHomeomorph Plane Plane :=
    { toFun := fun v => !₂[v 0 ^ 2 + v 1 ^ 2 - radius ^ 2, -b * v 0 + a * v 1]
      invFun := fun z => !₂[a * Real.sqrt (z 0 + radius ^ 2 - z 1 ^ 2) - b * z 1,
        b * Real.sqrt (z 0 + radius ^ 2 - z 1 ^ 2) + a * z 1]
      source := {v | 0 < a * v 0 + b * v 1}
      target := {z | 0 < z 0 + radius ^ 2 - z 1 ^ 2}
      map_source' := fun v (hv : 0 < a * v 0 + b * v 1) => by
        show 0 < (v 0 ^ 2 + v 1 ^ 2 - radius ^ 2) + radius ^ 2 - (-b * v 0 + a * v 1) ^ 2
        have : 0 < (a * v 0 + b * v 1) ^ 2 := pow_pos hv 2
        linear_combination this + (v 0 ^ 2 + v 1 ^ 2) * hab
      map_target' := fun z (hz : 0 < z 0 + radius ^ 2 - z 1 ^ 2) => by
        set s := Real.sqrt (z 0 + radius ^ 2 - z 1 ^ 2)
        show 0 < a * (a * s - b * z 1) + b * (b * s + a * z 1)
        have : 0 < s := Real.sqrt_pos.2 hz
        linear_combination this + s * hab.symm
      left_inv' := fun v (hv : 0 < a * v 0 + b * v 1) => by
        have e : (v 0 ^ 2 + v 1 ^ 2 - radius ^ 2) + radius ^ 2 - (-b * v 0 + a * v 1) ^ 2 =
            (a * v 0 + b * v 1) ^ 2 := by linear_combination -(v 0 ^ 2 + v 1 ^ 2) * hab
        refine PiLp.ext fun i => ?_
        fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta,
            Fin.mk_one, Fin.isValue] <;> rw [e, Real.sqrt_sq hv.le] <;>
          first
            | linear_combination (v 0) * hab
            | linear_combination (v 1) * hab
      right_inv' := fun z (hz : 0 < z 0 + radius ^ 2 - z 1 ^ 2) => by
        have hs := Real.sq_sqrt hz.le
        refine PiLp.ext fun i => ?_
        fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta,
            Fin.mk_one, Fin.isValue]
        · linear_combination hs + (Real.sqrt (z 0 + radius ^ 2 - z 1 ^ 2) ^ 2 + z 1 ^ 2) * hab
        · linear_combination (z 1) * hab
      open_source := isOpen_lt continuous_const (by fun_prop)
      open_target := isOpen_lt continuous_const (by fun_prop)
      continuousOn_toFun := (Continuous.continuousOn (by fun_prop))
      continuousOn_invFun := (Continuous.continuousOn (by fun_prop)) }
  have hTs : ContDiffOn ℝ ∞ T T.source := by
    refine (contDiff_piLp' 2 fun i => ?_).contDiffOn
    fin_cases i <;> simp [T] <;> fun_prop
  have hTi : ContDiffOn ℝ ∞ T.symm T.target := by
    intro z hz
    have hne : z 0 + radius ^ 2 - z 1 ^ 2 ≠ 0 := ne_of_gt hz
    have hsq : ContDiffAt ℝ ∞ (fun y : Plane => Real.sqrt (y 0 + radius ^ 2 - y 1 ^ 2)) z :=
      ContDiffAt.sqrt (by fun_prop) hne
    refine ContDiffAt.contDiffWithinAt (contDiffAt_piLp' 2 fun i => ?_)
    fin_cases i <;> simp [T] <;> fun_prop
  refine ⟨⟨chart.symm.trans T, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · exact hTs.contMDiffOn.comp (contMDiffOn_chart_symm.mono inter_subset_left) fun y hy => hy.2
  · exact ((FlatTorus.contMDiff_proj ∞).comp_contMDiffOn hTi.contMDiffOn).mono fun z hz => hz.1
  · rintro y ⟨hy, -⟩
    obtain ⟨v, hv, rfl⟩ : ∃ v ∈ chart.source, chart v = y :=
      ⟨chart.symm y, chart.map_target hy, chart.right_inv hy⟩
    rw [chart_apply, proj_mem_holed_iff (mem_ball_zero_iff.1 hv)]
    change _ ↔ 0 ≤ T (chart.symm (proj v)) 0
    rw [chart_symm_proj (mem_ball_zero_iff.1 hv)]
    simp only [T, OpenPartialHomeomorph.coe_mk, Matrix.cons_val_zero]
    rw [← norm_sq_plane, sub_nonneg, sq_le_sq₀ radius_pos.le (norm_nonneg _)]
  · exact chart.map_source (mem_ball_zero_iff.2 (by linarith [two_mul_radius_lt, radius_pos]))
  · show chart.symm (proj w) ∈ T.source
    rw [chart_symm_proj (by linarith [two_mul_radius_lt, radius_pos])]
    show 0 < a * w 0 + b * w 1
    have : a * w 0 + b * w 1 = radius := by
      simp only [a, b, div_mul_eq_mul_div, ← pow_two, ← add_div, ← norm_sq_plane, hw]
      field_simp
    exact this ▸ radius_pos
  · change T (chart.symm (proj w)) 0 = 0
    rw [chart_symm_proj (by linarith [two_mul_radius_lt, radius_pos])]
    simp [T, ← norm_sq_plane, hw]

/-- The holed torus is flattened near each of its points. -/
theorem exists_subdomainChart (x : holed) :
    ∃ c : SubdomainChart 2 holed, (x : FlatTorus 2) ∈ c.toFlat.source := by
  by_cases hi : (x : FlatTorus 2) ∈ interior holed
  · exact SubdomainChart.exists_of_mem_interior hi
  · obtain ⟨v, hv, e⟩ := exists_of_notMem_interior x.2 hi
    exact (exists_subdomainChart_of_rim hv).imp fun c hc => e ▸ hc.1

instance : ChartedSpace (EuclideanHalfSpace 2) holed :=
  SubdomainChart.chartedSpace exists_subdomainChart

instance : IsManifold (𝓡∂ 2) ∞ holed :=
  SubdomainChart.isManifold exists_subdomainChart

/-- The inclusion is smooth. -/
theorem contMDiff_val : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ (Subtype.val : holed → FlatTorus 2) :=
  SubdomainChart.contMDiff_val exists_subdomainChart

/-- The orientation of the holed torus. -/
def orientation : Manifold.Orientation (𝓡∂ 2) holed :=
  (FlatTorus.orientation 2).comap Subtype.val (contMDiff_val.of_le (by simp))
    (SubdomainChart.bijective_mfderiv_val exists_subdomainChart)

/-- The holed torus is a surface of genus one with one boundary circle. -/
theorem isOfType_holed : Surface.IsOfType holed 1 1 0 := by
  let e : FlatTorus 2 ≃ₜ Circle × Circle :=
    (Homeomorph.piFinTwo fun _ => AddCircle (1 : ℝ)).trans
      ((AddCircle.homeomorphCircle one_ne_zero).prodCongr
        (AddCircle.homeomorphCircle one_ne_zero))
  have he : ∀ v : Plane, e (proj v) = (Circle.exp (2 * π * v 0), Circle.exp (2 * π * v 1)) :=
    fun v => by
      refine Prod.ext ?_ ?_
      · change AddCircle.homeomorphCircle one_ne_zero ((v 0 : ℝ) : AddCircle (1 : ℝ)) = _
        rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]
      · change AddCircle.homeomorphCircle one_ne_zero ((v 1 : ℝ) : AddCircle (1 : ℝ)) = _
        rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]
  have key : ∀ v : Plane, (∀ i, |v i| < 1 / 2) →
      (StandardSurface.TorusChain.Genus.distSqTo 1 (e (proj v)) < 1 / 4 ↔ ‖v‖ < radius) := by
    intro v hv
    have harg : ∀ i, Complex.arg ((Circle.exp (2 * π * v i) : Circle) : ℂ) = 2 * π * v i := by
      intro i
      have h1 := abs_lt.1 (hv i)
      refine Circle.arg_exp ?_ ?_ <;> nlinarith [Real.pi_pos]
    rw [StandardSurface.TorusChain.Genus.distSqTo_one, he,
      ← StandardSurface.TorusChain.Genus.norm_angles_sq, norm_sq_plane]
    simp only [StandardSurface.TorusChain.Genus.angles, Matrix.cons_val_zero, Matrix.cons_val_one,
      harg]
    rw [← sq_lt_sq₀ (norm_nonneg v) radius_pos.le, norm_sq_plane, radius, inv_pow,
      ← one_div ((4 * π) ^ 2), lt_div_iff₀ (by norm_num : (0 : ℝ) < 4),
      lt_div_iff₀ (by positivity : (0 : ℝ) < (4 * π) ^ 2)]
    exact iff_of_eq (congrArg (· < (1 : ℝ)) (by ring))
  refine (StandardSurface.TorusChain.Genus.isOfType_compl_discs ![1]
    Subsingleton.pairwise).of_homeomorph (e.symm.subtype fun p => ?_)
  obtain ⟨q, rfl⟩ := e.surjective p
  rw [e.symm_apply_apply]
  change (∀ j : Fin 1, (1 / 4 : ℝ) ≤ _) ↔ q ∉ proj '' ball 0 radius
  simp only [Fin.forall_fin_one, Matrix.cons_val_zero]
  constructor
  · rintro h ⟨v, hv, rfl⟩
    rw [mem_ball_zero_iff] at hv
    refine not_lt.2 h ((key v fun i => ?_).2 hv)
    rw [← Real.norm_eq_abs]
    linarith [PiLp.norm_apply_le v i, two_mul_radius_lt, radius_pos]
  · intro h
    by_contra hl
    rw [not_le] at hl
    set A := StandardSurface.TorusChain.Genus.angles (e q)
    have hA : ‖A‖ ^ 2 < 1 / 4 := by
      rwa [StandardSurface.TorusChain.Genus.norm_angles_sq,
        ← StandardSurface.TorusChain.Genus.distSqTo_one]
    have hv : ∀ i, |((2 * π)⁻¹ • A) i| < 1 / 2 := fun i => by
      have h1 : |A i| < 1 / 2 := by
        rw [← Real.norm_eq_abs]
        nlinarith [PiLp.norm_apply_le A i, norm_nonneg A]
      rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by positivity)]
      refine (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ ?_)).trans_lt h1
      linarith [Real.pi_gt_three]
    have hq : proj ((2 * π)⁻¹ • A) = q := e.injective (by
      rw [he]
      simp only [PiLp.smul_apply, smul_eq_mul, ← mul_assoc]
      rw [mul_inv_cancel₀ (by positivity), one_mul, one_mul]
      exact Prod.ext (Circle.exp_arg _) (Circle.exp_arg _))
    exact h ⟨_, mem_ball_zero_iff.2 ((key _ hv).1 (hq.symm ▸ hl)), hq⟩

/-- The angle of the turning of parameter `t`: a whole turn times `t` inside the removed disc,
none outside the disc of twice its radius. -/
def turnAngle (t : ℝ) (v : Plane) : ℝ :=
  2 * π * t * Real.smoothTransition ((4 * radius ^ 2 - ‖v‖ ^ 2) / (3 * radius ^ 2))

/-- The angle depends on the norm alone. -/
theorem turnAngle_rotVec (t θ : ℝ) (v : Plane) : turnAngle t (rotVec θ v) = turnAngle t v := by
  simp [turnAngle, norm_rotVec]

/-- Within the removed disc the angle is `2π t`. -/
theorem turnAngle_of_norm_le {t : ℝ} {v : Plane} (hv : ‖v‖ ≤ radius) :
    turnAngle t v = 2 * π * t := by
  have h : 1 ≤ (4 * radius ^ 2 - ‖v‖ ^ 2) / (3 * radius ^ 2) := by
    rw [le_div_iff₀ (by nlinarith [radius_pos])]
    nlinarith [norm_nonneg v]
  rw [turnAngle, Real.smoothTransition.one_of_one_le h, mul_one]

/-- Outside the disc of twice the radius the angle is zero. -/
theorem turnAngle_of_le_norm {t : ℝ} {v : Plane} (hv : 2 * radius ≤ ‖v‖) : turnAngle t v = 0 := by
  have h : (4 * radius ^ 2 - ‖v‖ ^ 2) / (3 * radius ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by nlinarith [radius_pos]) (by positivity)
  rw [turnAngle, Real.smoothTransition.zero_of_nonpos h, mul_zero]

open Classical in
/-- The turning of the torus. -/
def turn (t : ℝ) (q : FlatTorus 2) : FlatTorus 2 :=
  if q ∈ chart.target then proj (rotVec (turnAngle t (chart.symm q)) (chart.symm q)) else q

/-- The turning in the chart. -/
theorem turn_proj (t : ℝ) {v : Plane} (hv : ‖v‖ < 1 / 2) :
    turn t (proj v) = proj (rotVec (turnAngle t v) v) := by
  have h : proj v ∈ chart.target :=
    chart.map_source (show v ∈ chart.source from mem_ball_zero_iff.2 hv)
  rw [turn, if_pos h, chart_symm_proj hv]

/-- Outside the disc of twice the radius nothing moves. -/
theorem turn_of_notMem (t : ℝ) {q : FlatTorus 2} (hq : q ∉ proj '' closedBall 0 (2 * radius)) :
    turn t q = q := by
  by_cases h : q ∈ chart.target
  · have hv : 2 * radius ≤ ‖chart.symm q‖ := (not_le.1 fun hle =>
      hq ⟨chart.symm q, mem_closedBall_zero_iff.2 hle, chart.right_inv h⟩).le
    rw [turn, if_pos h, turnAngle_of_le_norm hv, rotVec_zero]
    exact chart.right_inv h
  · rw [turn, if_neg h]

/-- A point of the torus is in the chart or never moves. -/
theorem exists_eq_proj_or_turn_eq (q : FlatTorus 2) :
    (∃ v : Plane, ‖v‖ < 1 / 2 ∧ proj v = q) ∨ ∀ t, turn t q = q := by
  by_cases h : q ∈ chart.target
  · exact .inl ⟨chart.symm q, mem_ball_zero_iff.1 (chart.map_target h), chart.right_inv h⟩
  · exact .inr fun t => by rw [turn, if_neg h]

/-- Turnings add their parameters. -/
theorem turn_turn (s t : ℝ) (q : FlatTorus 2) : turn s (turn t q) = turn (s + t) q := by
  rcases exists_eq_proj_or_turn_eq q with ⟨v, hv, rfl⟩ | h
  · rw [turn_proj t hv, turn_proj s (by rwa [norm_rotVec]), turn_proj (s + t) hv,
      turnAngle_rotVec, rotVec_rotVec]
    congr 2
    simp only [turnAngle]
    ring
  · rw [h, h, h]

/-- The turning of parameter zero is the identity. -/
theorem turn_zero (q : FlatTorus 2) : turn 0 q = q := by
  rcases exists_eq_proj_or_turn_eq q with ⟨v, hv, rfl⟩ | h
  · rw [turn_proj 0 hv]
    simp [turnAngle, rotVec_zero]
  · exact h 0

/-- The complement of the disc of twice the radius is open. -/
theorem isOpen_compl_disc : IsOpen (proj '' closedBall (0 : Plane) (2 * radius))ᶜ :=
  ((isCompact_closedBall _ _).image FlatTorus.continuous_proj).isClosed.isOpen_compl

/-- The disc of twice the radius lies in the chart. -/
theorem disc_subset_target : proj '' closedBall (0 : Plane) (2 * radius) ⊆ chart.target := by
  rintro _ ⟨v, hv, rfl⟩
  exact chart.map_source (show v ∈ chart.source from
    mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hv).trans_lt two_mul_radius_lt))

/-- The turnings are smooth. -/
theorem contMDiff_turn (t : ℝ) : ContMDiff (𝓡 2) (𝓡 2) ∞ (turn t) := by
  intro q
  by_cases hq : q ∈ proj '' closedBall 0 (2 * radius)
  · have hn : ContDiff ℝ ∞ fun v : Plane => turnAngle t v :=
      contDiff_const.mul (Real.smoothTransition.contDiff.comp
        ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _))
    have hf : ContDiff ℝ ∞ fun v : Plane => rotVec (turnAngle t v) v := by
      refine contDiff_piLp' 2 fun i => ?_
      fin_cases i <;> simp [rotVec] <;> fun_prop
    refine ContMDiffAt.congr_of_eventuallyEq ?_ (eventually_of_mem
      (chart.open_target.mem_nhds (disc_subset_target hq)) fun p hp => by rw [turn, if_pos hp])
    exact ((FlatTorus.contMDiff_proj ∞).comp hf.contMDiff).contMDiffAt.comp q
      (contMDiffOn_chart_symm.contMDiffAt (chart.open_target.mem_nhds (disc_subset_target hq)))
  · exact contMDiffAt_id.congr_of_eventuallyEq (eventually_of_mem
      (isOpen_compl_disc.mem_nhds hq) fun p hp => turn_of_notMem t hp)

/-- The turning read in the chart is continuous in the parameter and the point. -/
theorem continuous_proj_rotVec :
    Continuous fun p : ℝ × Plane => proj (rotVec (turnAngle p.1 p.2) p.2) := by
  have hn : Continuous fun p : ℝ × Plane => turnAngle p.1 p.2 := by
    unfold turnAngle
    exact (continuous_const.mul continuous_fst).mul
      (Real.smoothTransition.continuous.comp (by fun_prop))
  have hr := continuous_rotVec
  have hp : Continuous (proj : Plane → FlatTorus 2) := FlatTorus.continuous_proj
  generalize hA : turnAngle = A at hn ⊢
  generalize hR : rotVec = R at hr ⊢
  generalize hP : (proj : Plane → FlatTorus 2) = P at hp ⊢
  exact hp.comp (hr.comp (hn.prodMk continuous_snd))

/-- The turnings form a continuous family. -/
theorem continuous_turn : Continuous fun p : ℝ × FlatTorus 2 => turn p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, q⟩
  by_cases hq : q ∈ proj '' closedBall 0 (2 * radius)
  · have hg := continuous_proj_rotVec
    generalize hA : (fun p : ℝ × Plane => proj (rotVec (turnAngle p.1 p.2) p.2)) = A at hg
    have hs : ContinuousAt (fun p : ℝ × FlatTorus 2 => (p.1, chart.symm p.2)) (t, q) :=
      continuousAt_fst.prodMk (ContinuousAt.comp (g := chart.symm) (f := Prod.snd) (x := (t, q))
        (chart.continuousAt_symm (disc_subset_target hq)) continuousAt_snd)
    refine (hg.continuousAt.comp hs).congr ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds
      (chart.open_target.mem_nhds (disc_subset_target hq))] with p hp
    rw [← hA, Function.comp_apply, turn, if_pos (show p.2 ∈ chart.target from hp)]
  · exact continuousAt_snd.congr (eventually_of_mem
      (continuous_snd.continuousAt.preimage_mem_nhds (isOpen_compl_disc.mem_nhds hq))
      fun p hp => (turn_of_notMem p.1 hp).symm)

/-- The turnings keep the holed torus. -/
theorem turn_mem (t : ℝ) {q : FlatTorus 2} (hq : q ∈ holed) : turn t q ∈ holed := by
  rcases exists_eq_proj_or_turn_eq q with ⟨v, hv, rfl⟩ | h
  · rw [turn_proj t hv, proj_mem_holed_iff (by rwa [norm_rotVec]), norm_rotVec,
      ← proj_mem_holed_iff hv]
    exact hq
  · rwa [h]

/-- The turning of the holed torus. -/
def collarTurn (t : ℝ) : holed ≃ₜ holed where
  toFun q := ⟨turn t q, turn_mem t q.2⟩
  invFun q := ⟨turn (-t) q, turn_mem (-t) q.2⟩
  left_inv q := Subtype.ext (by simp [turn_turn, turn_zero])
  right_inv q := Subtype.ext (by simp [turn_turn, turn_zero])
  continuous_toFun :=
    (continuous_turn.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _
  continuous_invFun :=
    (continuous_turn.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _

/-- The turnings of the holed torus are smooth. -/
theorem contMDiff_collarTurn (t : ℝ) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (collarTurn t) ∧
      ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (collarTurn t).symm :=
  ⟨fun x => SubdomainChart.contMDiffWithinAt_of_comp_val exists_subdomainChart
      ((contMDiff_turn t).comp contMDiff_val x),
    fun x => SubdomainChart.contMDiffWithinAt_of_comp_val exists_subdomainChart
      ((contMDiff_turn (-t)).comp contMDiff_val x)⟩

/-- The whole turn fixes the boundary. -/
theorem collarTurn_one_mem_fixing :
    collarTurn 1 ∈ Homeomorph.fixing ((𝓡∂ 2).boundary holed) := by
  intro x hx
  have hi : (x : FlatTorus 2) ∉ interior holed := fun h =>
    ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x).1
      (SubdomainChart.isInteriorPoint_of_mem_interior exists_subdomainChart h) hx
  obtain ⟨v, hv, e⟩ := exists_of_notMem_interior x.2 hi
  refine Subtype.ext ?_
  change turn 1 x = x
  rw [← e, turn_proj 1 (by linarith [two_mul_radius_lt, radius_pos]),
    turnAngle_of_norm_le hv.le]
  congr 1
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [rotVec]

/-- The turning by a whole turn keeps the orientation. -/
theorem preserves_collarTurn_one : orientation.Preserves orientation (collarTurn 1) := by
  intro x
  let D : Diffeomorph (𝓡∂ 2) (𝓡∂ 2) holed holed ∞ :=
    { toEquiv := (collarTurn 1).toEquiv
      contMDiff_toFun := (contMDiff_collarTurn 1).1
      contMDiff_invFun := (contMDiff_collarTurn 1).2 }
  set c : Plane := EuclideanSpace.single 0 (1 / 2)
  have hc : proj c ∉ proj '' closedBall (0 : Plane) (2 * radius) := by
    rintro ⟨v, hv, e⟩
    obtain ⟨n, hn⟩ := proj_eq_proj_iff.1 e 0
    have h1 : |v 0| < 1 / 2 := by
      rw [← Real.norm_eq_abs]
      exact ((PiLp.norm_apply_le v 0).trans (mem_closedBall_zero_iff.1 hv)).trans_lt
        two_mul_radius_lt
    rw [abs_lt] at h1
    simp only [c, PiLp.single_apply, if_pos] at hn
    have ha : (n : ℝ) < 1 := by linarith
    have hb : 0 < (n : ℝ) := by linarith
    norm_cast at ha hb
    omega
  have hc' : proj c ∈ holed := fun h => hc (image_mono (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (by linarith [radius_pos]))) h)
  have h₁ : orientation.PreservesAt orientation (collarTurn 1) ⟨proj c, hc'⟩ := by
    refine (orientation.preservesAt_id _).congr_of_eventuallyEq (eventually_of_mem
      ((isOpen_compl_disc.preimage continuous_subtype_val).mem_nhds hc) fun p hp => ?_)
    exact Subtype.ext (turn_of_notMem 1 hp).symm
  have := isOfType_holed.connectedSpace
  exact h₁.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) isPreconnected_univ
    (fun y _ => D.isLocalDiffeomorph y) (mem_univ _) (mem_univ x)

/-- The twist along the boundary. -/
def boundaryTwist : Surface.diffeoGroup orientation (∅ : Set holed) :=
  ⟨collarTurn 1, ⟨⟨(contMDiff_collarTurn 1).1, (contMDiff_collarTurn 1).2,
    preserves_collarTurn_one⟩, collarTurn_one_mem_fixing⟩, image_empty _⟩

/-- The boundary circle, run anticlockwise in the chart. -/
def rimLoop : C(Circle, holed) :=
  ⟨fun z => ⟨proj (radius • Surface.circlePlane z), (proj_mem_holed_iff (by
      rw [norm_smul, Surface.norm_circlePlane, mul_one, Real.norm_of_nonneg radius_pos.le]
      linarith [two_mul_radius_lt, radius_pos])).2 (by
      rw [norm_smul, Surface.norm_circlePlane, mul_one, Real.norm_of_nonneg radius_pos.le])⟩,
    (FlatTorus.continuous_proj.comp
      (Surface.continuous_circlePlane.const_smul radius)).subtype_mk _⟩

/-- The norm of a point of the rim in the chart. -/
theorem norm_rim (z : Circle) : ‖radius • Surface.circlePlane z‖ = radius := by
  rw [norm_smul, Surface.norm_circlePlane, mul_one, Real.norm_of_nonneg radius_pos.le]

/-- The base point lies on the boundary. -/
theorem base_mem : rimLoop 1 ∈ (𝓡∂ 2).boundary holed := by
  obtain ⟨c, h1, h2⟩ := exists_subdomainChart_of_rim (norm_rim 1)
  exact (SubdomainChart.isBoundaryPoint_iff exists_subdomainChart c (rimLoop 1) h1).2 h2

/-- The turnings carry the base point round the circle. -/
theorem collarTurn_rimLoop (t : ℝ) :
    collarTurn t (rimLoop 1) = rimLoop (Circle.exp (2 * π * t)) := by
  refine Subtype.ext ?_
  change turn t (proj (radius • Surface.circlePlane 1)) = proj _
  rw [turn_proj t (by rw [norm_rim]; linarith [two_mul_radius_lt, radius_pos]),
    turnAngle_of_norm_le (norm_rim 1).le]
  congr 1
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [rotVec, Surface.circlePlane, Complex.exp_re,
    Complex.exp_im] <;> ring_nf

/-- The class of the boundary circle. -/
def boundaryClass : FundamentalGroup holed (rimLoop 1) := FundamentalGroup.circleClass rimLoop

/-- **The twist conjugates by the class of the boundary.** -/
theorem mapOfEq_boundaryTwist (x : FundamentalGroup holed (rimLoop 1)) :
    FundamentalGroup.mapOfEq ((boundaryTwist : holed ≃ₜ holed) : C(holed, holed))
        (boundaryTwist.2.1.2 _ base_mem) x = boundaryClass * x * boundaryClass⁻¹ :=
  Surface.PointPush.mapOfEq_eq_conj_of_isotopy (F := collarTurn)
    ((continuous_turn.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _)
    (Homeomorph.ext fun q => Subtype.ext (turn_zero q))
    (p := FundamentalGroup.circleLoop rimLoop)
    (fun t => (collarTurn_rimLoop t).symm) _ x

/-- Two free generators with the boundary class as their commutator. -/
theorem exists_mulEquiv_boundaryClass :
    ∃ e : FundamentalGroup holed (rimLoop 1) ≃* FreeGroup (Fin 1 ⊕ Fin 1),
      e boundaryClass =
        ⁅(FreeGroup.of (Sum.inl 0) : FreeGroup (Fin 1 ⊕ Fin 1)), FreeGroup.of (Sum.inr 0)⁆ := by
  have hinj : Function.Injective rimLoop := fun z w h => Surface.injective_circlePlane
    (smul_right_injective _ radius_pos.ne' (injOn_proj
      (mem_ball_zero_iff.2 (by rw [norm_rim]; linarith [two_mul_radius_lt, radius_pos]))
      (mem_ball_zero_iff.2 (by rw [norm_rim]; linarith [two_mul_radius_lt, radius_pos]))
      (congrArg Subtype.val h)))
  have hb : ∀ z, ¬ Surface.IsPlanarAt (rimLoop z) := fun z => by
    refine Surface.not_isPlanarAt_of_mem_closure_compl (rimLoop z).2
      ⟨chartAt Plane (rimLoop z : FlatTorus 2), mem_chart_source _ _⟩ ?_
    refine closure_mono (show proj '' ball (0 : Plane) radius ⊆ holedᶜ by
      rw [holed, compl_compl]) ?_
    refine image_closure_subset_closure_image FlatTorus.continuous_proj
      ⟨radius • Surface.circlePlane z, ?_, rfl⟩
    rw [closure_ball _ radius_pos.ne', mem_closedBall_zero_iff, norm_rim]
  obtain ⟨e, he⟩ := isOfType_holed.exists_mulEquiv_circleClass rimLoop hinj hb
  refine ⟨e, he.trans ?_⟩
  simp [Surface.surfaceRelator, commutatorElement_def]

/-- The boundary class is a product of commutators. -/
theorem boundaryClass_mem :
    boundaryClass ∈ (⊤ : Subgroup (FundamentalGroup holed (rimLoop 1))).lowerCentralSeries 1 := by
  obtain ⟨e, he⟩ := exists_mulEquiv_boundaryClass
  rw [← e.symm_apply_apply boundaryClass, he, map_commutatorElement]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- **The twist lies in the Johnson kernel.** -/
theorem twistClass_mem :
    (QuotientGroup.mk boundaryTwist : Surface.Mod orientation (∅ : Set holed)) ∈
      Surface.johnsonFiltration orientation (rimLoop 1) base_mem 2 := by
  refine ⟨boundaryTwist, rfl, QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun x => ?_)⟩
  refine QuotientGroup.eq_iff_div_mem.2 ?_
  rw [mapOfEq_boundaryTwist, div_eq_mul_inv, ← commutatorElement_def]
  exact Subgroup.commutator_mem_commutator boundaryClass_mem (Subgroup.mem_top x)

/-- **The displacement is not of order two**: some class is moved by a commutator with the
boundary class that differs from its inverse modulo the fourth term. -/
theorem exists_mk_commutator_ne :
    ∃ x : FundamentalGroup holed (rimLoop 1),
      (QuotientGroup.mk ⁅boundaryClass, x⁆ : FundamentalGroup holed (rimLoop 1) ⧸
          (⊤ : Subgroup (FundamentalGroup holed (rimLoop 1))).lowerCentralSeries 3) ≠
        QuotientGroup.mk ⁅x, boundaryClass⁆ := by
  obtain ⟨e, he⟩ := exists_mulEquiv_boundaryClass
  refine ⟨e.symm (FreeGroup.of (Sum.inl 0)), fun h => ?_⟩
  have h' := Group.lowerCentralSeries_le_comap e.toMonoidHom 3 (QuotientGroup.eq.1 h)
  set x₀ : FreeGroup (Fin 1 ⊕ Fin 1) := FreeGroup.of (Sum.inl 0)
  set y₀ : FreeGroup (Fin 1 ⊕ Fin 1) := FreeGroup.of (Sum.inr 0)
  have h3 : ⁅x₀, ⁅x₀, y₀⁆⁆ * ⁅x₀, ⁅x₀, y₀⁆⁆ ∈
      (⊤ : Subgroup (FreeGroup (Fin 1 ⊕ Fin 1))).lowerCentralSeries 3 := by
    rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, map_mul, map_inv, map_commutatorElement,
      map_commutatorElement, e.apply_symm_apply, he, commutatorElement_inv] at h'
    exact h'
  have h4 := tripleReading_f_eq_zero (R := ℤ) (Sum.elim 1 0) (Sum.elim 0 1) (Sum.elim 1 0) h3
  simp [x₀, y₀, map_commutatorElement, Unitriangular.mul_eq, tripleReading,
    Unitriangular.commutator_eq] at h4

end FiniteTypeFoundations.HoledFlatTorus

end
