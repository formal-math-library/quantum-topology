/-
Tests for the auxiliary data of the instanton homology of a web.
-/
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic
import Mathlib.Topology.Homotopy.Lifting
import Canon.InstantonFloer.Webs.SharpWeb
import Canon.InstantonFloer.Webs.Web.Sanity
import Canon.Lemmas.GaugeAnalysis.ConvexCharts
import Canon.Lemmas.GaugeAnalysis.EmptyWebFlat
import Canon.Lemmas.GaugeAnalysis.EmptyWebValue.Homology
import Canon.Lemmas.GaugeAnalysis.EmptyWebValue.LineBundle
import Canon.Lemmas.GaugeAnalysis.SharpBridge
import Canon.Lemmas.GaugeAnalysis.WebCritical
import Canon.Lemmas.GaugeAnalysis.WebAtlas.SharpAtlas
import Canon.Lemmas.InstantonFloer.Webs.CircleWeb
import Canon.Lemmas.InstantonFloer.Webs.FlatModel
import Canon.Lemmas.InstantonFloer.Webs.SphereModel
import Canon.Lemmas.StatementNotions.ConicalBifold.Growth

/-!
# Tests for `J♯` data

The 3-sphere with the two stereographic charts is a positively oriented bifold without singular
points, and its mirror is not. The two charts overlap by the inversion, so the ball at infinity of
sharp data has radius less than the inverse of the norm of every point of the web: the round unit
circle allows exactly the radii less than one. Away from the ball the singular set is the web. The
standard Hopf link lies in the ball, each circle meets the disc spanned by the other once, and the
segment meets the link in its two ends only. The link has two components, joined by the segment, and
a circle of it does not contract in the complement of the other. Every chart of sharp data has a
contractible image, as the coordinate systems of the standard atlas do, and grows at least like the
square of the distance from a point of the singular set. The singular sphere has positive atlases.
For the empty web there is a flat marked connection, critical without perturbation, and the dumbbell
has sharp data with no critical class and zero homology. The empty web has sharp data with exactly
one critical class and a homology of dimension one; with `w₂ = 0` the same metric has a degenerate
flat connection.
-/

noncomputable section

namespace InstantonWeb

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Set Metric Asymptotics

namespace SharpWebSanity

open FlatModel SphereModel

/-! ### The two coordinate systems -/

/-- The inversion, reflected so as to preserve orientation. -/
def invert (x : Space) : Space :=
  pt (x 0 / ‖x‖ ^ 2) (x 1 / ‖x‖ ^ 2) (-(x 2 / ‖x‖ ^ 2))

/-- The inversion turns the norm into its inverse. -/
theorem norm_invert {x : Space} (hx : x ≠ 0) : ‖invert x‖ = ‖x‖⁻¹ := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have h : ‖invert x‖ ^ 2 = ‖x‖⁻¹ ^ 2 := by
    rw [norm_sq_space]
    simp only [invert, pt_zero, pt_one, pt_two]
    have := norm_sq_space x
    field_simp
    linear_combination -this
  rwa [sq_eq_sq₀ (norm_nonneg _) (by positivity)] at h

/-- Coordinates at infinity and coordinates of space differ by the inversion. -/
theorem toSphere_eq_fromInfinity {x : Space} (hx : x ≠ 0) :
    toSphere x = fromInfinity (invert x) := by
  have hn : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hx)
  refine sphere_ext fun k => ?_
  fin_cases k <;> simp [toSphere, fromInfinity, norm_invert hx, inv_pow] <;>
    (try simp [invert]) <;> field_simp

/-- The origin of space and the point at infinity are opposite poles. -/
theorem poles : (fromInfinity 0 : Four) = EuclideanSpace.single 3 1 ∧
    (toSphere 0 : Four) = -EuclideanSpace.single 3 1 := by
  refine ⟨four_ext fun k => ?_, four_ext fun k => ?_⟩ <;>
    fin_cases k <;> simp [toSphere, fromInfinity]

/-- No point of space is the point at infinity. -/
theorem toSphere_ne_infinity (x : Space) : toSphere x ≠ fromInfinity 0 := fun h => by
  have := congrArg (fun p : ThreeSphere => (p : Four) 3) h
  simp [toSphere, fromInfinity] at this
  rw [div_eq_one_iff_eq (by positivity)] at this
  linarith

theorem toSphere_injective : Function.Injective toSphere := fun x y h => by
  have h3 := congrArg (fun p : ThreeSphere => (p : Four) 3) h
  simp [toSphere] at h3
  rw [div_eq_div_iff (by positivity) (by positivity)] at h3
  have e : ‖x‖ ^ 2 = ‖y‖ ^ 2 := by linarith
  have key : ∀ k : Fin 4, (![2 * x 0, 2 * x 1, 2 * x 2, ‖x‖ ^ 2 - 1] k) =
      ![2 * y 0, 2 * y 1, 2 * y 2, ‖y‖ ^ 2 - 1] k := fun k => by
    have hk := congrArg (fun p : ThreeSphere => (p : Four) k) h
    simp [toSphere, e] at hk
    rw [div_left_inj' (by positivity)] at hk
    rw [e]
    exact hk
  refine coord_ext fun k => ?_
  fin_cases k
  · simpa using key 0
  · simpa using key 1
  · simpa using key 2

theorem invert_invert {x : Space} (hx : x ≠ 0) : invert (invert x) = x := by
  refine coord_ext fun k => ?_
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  fin_cases k <;> simp [invert] <;>
    simp only [show ‖pt (x 0 / ‖x‖ ^ 2) (x 1 / ‖x‖ ^ 2) (-(x 2 / ‖x‖ ^ 2))‖ = ‖x‖⁻¹ from
      norm_invert hx] <;> field_simp

/-- The point `(1, 2, 3)` of space in the coordinates at infinity: the third sign is reversed. -/
theorem toSphere_one_two_three :
    toSphere (pt 1 2 3) = fromInfinity (pt (1 / 14) (2 / 14) (-(3 / 14))) := by
  have h : ‖pt 1 2 3‖ ^ 2 = 14 := by rw [norm_sq_space]; norm_num
  have h0 : (pt 1 2 3 : Space) ≠ 0 := fun e => by rw [e] at h; norm_num at h
  rw [toSphere_eq_fromInfinity h0]
  simp [invert, h]

/-! ### The oriented atlas of the 3-sphere -/

theorem standard_false : signedPoint (standardSigns false) = fromInfinity := by
  funext x
  refine sphere_ext fun k => ?_
  rw [signedPoint_apply]
  fin_cases k <;> simp [standardSigns, fromInfinity] <;> ring

theorem standard_true : signedPoint (standardSigns true) = toSphere := by
  funext x
  refine sphere_ext fun k => ?_
  simp [signedPoint, standardSigns, toSphere]

theorem fromInfinity_injective : Function.Injective fromInfinity := fun x y h => by
  rw [← standard_false] at h
  simpa [coords_signedPoint] using
    congrArg (fun p : ThreeSphere => coords (standardSigns false) p) h

/-- The 3-sphere with the coordinates of space and those at infinity is positively oriented. -/
theorem isPositiveAtlas_standard : IsPositiveAtlas (sphereAtlas standardSigns (by decide)) := by
  intro b x _ _
  erw [det_signedPoint]
  refine mul_pos ?_ (by positivity)
  cases b <;> simp [standardSigns, Fin.prod_univ_four]

/-- The mirrored 3-sphere is not positively oriented. -/
theorem not_isPositiveAtlas_mirror :
    ¬ IsPositiveAtlas (sphereAtlas mirrorSigns (by decide)) := by
  intro h
  have h0 := h true (0 : Space) (mem_univ _) (isFree_empty _)
  change 0 < (Matrix.of _).det at h0
  erw [det_signedPoint] at h0
  simp [mirrorSigns, Fin.prod_univ_four] at h0
  linarith

/-- The coordinates of space and those at infinity have convex domains, as sharp data ask. -/
theorem convex_domain_standard (b : Bool) :
    Convex ℝ ((sphereAtlas standardSigns (by decide)).domain b) :=
  convex_univ

/-- A chart of sharp data covers only a contractible piece of the 3-sphere, so none covers a
neighbourhood of a closed surface that retracts to it. -/
theorem contractibleSpace_chart_image {K : Web} (a : SharpData K) (i : a.data.atlas.Index)
    (hne : (a.data.atlas.domain i).Nonempty) :
    ContractibleSpace (a.data.atlas.chart i '' a.data.atlas.domain i) :=
  GaugeAnalysis.ConvexCharts.contractibleSpace_image (a.data.convex_domain i) hne

/-! ### The Hopf link, the ball and the arc -/

/-- The link meets the disc spanned by one of its circles in one point: the circles are linked. -/
theorem hopfLink_inter_openDisc {r : ℝ} (hr : 0 < r) :
    hopfLink r ∩ {x | x 2 = 0 ∧ (x 0 + r / 8) ^ 2 + x 1 ^ 2 < (r / 4) ^ 2} =
      {pt (-(r / 8)) 0 0} := by
  refine Subset.antisymm ?_ ?_
  · rintro x ⟨⟨-, h⟩ | ⟨h1, h⟩, h2, hlt⟩
    · linarith
    · rw [h2] at h
      rw [h1] at hlt
      have : (x 0 - 3 * (r / 8)) * (x 0 + r / 8) = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with e | e
      · rw [show x 0 = 3 * (r / 8) by linarith] at hlt
        nlinarith
      · refine coord_ext fun k => ?_
        fin_cases k <;> simp [h1, h2]
        linarith
  · rintro x rfl
    refine ⟨Or.inr ⟨by simp, by simp; ring⟩, by simp, ?_⟩
    simp
    positivity

/-- The link lies well inside the ball. -/
theorem norm_le_of_mem_hopfLink {r : ℝ} (hr : 0 < r) {x : Space} (h : x ∈ hopfLink r) :
    ‖x‖ ≤ 3 * r / 8 := by
  have h2 : ‖x‖ ^ 2 ≤ (3 * r / 8) ^ 2 := by
    rw [norm_sq_space]
    rcases h with ⟨e, q⟩ | ⟨e, q⟩ <;> rw [e]
    · have b : -(3 * r / 8) ≤ x 0 := by nlinarith [sq_nonneg (x 1)]
      nlinarith
    · have b : x 0 ≤ 3 * r / 8 := by nlinarith [sq_nonneg (x 2)]
      nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2

/-- The segment meets the link in its two ends only. -/
theorem hopfSegment_inter_hopfLink {r : ℝ} (hr : 0 < r) :
    hopfSegment r ∩ hopfLink r =
      {pt (-(3 * r / 8)) 0 0, pt (-(r / 8)) 0 0} := by
  refine Subset.antisymm ?_ ?_
  · rintro x ⟨⟨h1, h2, hl, hu⟩, ⟨-, h⟩ | ⟨-, h⟩⟩
    · left
      rw [h1] at h
      have e : (x 0 - r / 8) * (x 0 + 3 * r / 8) = 0 := by linear_combination h
      refine coord_ext fun k => ?_
      rcases mul_eq_zero.1 e with e | e <;> fin_cases k <;> simp [h1, h2] <;> linarith
    · right
      rw [h2] at h
      have e : (x 0 - 3 * (r / 8)) * (x 0 + r / 8) = 0 := by linear_combination h
      refine coord_ext fun k => ?_
      rcases mul_eq_zero.1 e with e | e <;> fin_cases k <;> simp [h1, h2] <;> linarith
  · rintro x (rfl | rfl)
    · exact ⟨⟨by simp, by simp, by simp, by simp; linarith⟩, Or.inl ⟨by simp, by simp; ring⟩⟩
    · exact ⟨⟨by simp, by simp, by simp; linarith, by simp⟩, Or.inr ⟨by simp, by simp; ring⟩⟩

theorem norm_le_of_mem_hopfSegment {r : ℝ} (hr : 0 < r) {x : Space} (h : x ∈ hopfSegment r) :
    ‖x‖ ≤ 3 * r / 8 := by
  obtain ⟨h1, h2, hl, hu⟩ := h
  have h3 : ‖x‖ ^ 2 ≤ (3 * r / 8) ^ 2 := by
    rw [norm_sq_space, h1, h2]
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h3

/-- The link and the dual arc at infinity lie in the marked ball. -/
theorem marked {r : ℝ} (hr : 0 < r) :
    sharpSet Web.empty r ⊆ markedBall r ∧ hopfArc r ⊆ markedBall r := by
  constructor
  · rintro p (⟨x, hx, -⟩ | ⟨x, hx, rfl⟩)
    · exact hx.elim
    · exact ⟨x, by
        rw [mem_ball_zero_iff]
        linarith [norm_le_of_mem_hopfLink hr hx], rfl⟩
  · rintro p ⟨x, hx, rfl⟩
    exact ⟨x, by
      rw [mem_ball_zero_iff]
      linarith [norm_le_of_mem_hopfSegment hr hx], rfl⟩

/-- The empty web gives the Hopf link at infinity, which is not empty. -/
theorem sharpSet_empty {r : ℝ} :
    sharpSet Web.empty r = fromInfinity '' hopfLink r ∧ (sharpSet Web.empty r).Nonempty := by
  have e : sharpSet Web.empty r = fromInfinity '' hopfLink r := by
    simp [sharpSet, Web.empty]
  refine ⟨e, e ▸ ⟨_, mem_image_of_mem _ (Or.inl ⟨?_, ?_⟩ : pt (r / 8) 0 0 ∈ hopfLink r)⟩⟩
  · simp
  · simp
    ring

theorem isClosed_hopfLink (r : ℝ) : IsClosed (hopfLink r) := by
  have c : ∀ k : Fin 3, Continuous fun x : Space => x k := fun k => PiLp.continuous_apply 2 _ k
  exact ((isClosed_eq (c 2) continuous_const).inter
    (isClosed_eq (((c 0).add continuous_const).pow 2 |>.add ((c 1).pow 2)) continuous_const)).union
    ((isClosed_eq (c 1) continuous_const).inter
      (isClosed_eq (((c 0).sub continuous_const).pow 2 |>.add ((c 2).pow 2)) continuous_const))

/-- Away from the ball at infinity the singular set is the web: no point of the web is lost and
the Hopf link adds none. -/
theorem toSphere_mem_sharpSet_iff (K : Web) {r : ℝ} (hr : 0 < r) {x : Space}
    (hx : r * ‖x‖ ≤ 1) : toSphere x ∈ sharpSet K r ↔ x ∈ K.carrier := by
  refine ⟨?_, fun h => Or.inl ⟨x, h, rfl⟩⟩
  rintro (⟨z, hz, e⟩ | ⟨y, hy, e⟩)
  · rwa [← toSphere_injective e]
  · have hy' := norm_le_of_mem_hopfLink hr hy
    rcases eq_or_ne x 0 with rfl | h0
    · have h3 := congrArg (fun p : ThreeSphere => (p : Four) 3) e
      simp [toSphere, fromInfinity] at h3
      rw [div_eq_iff (by positivity)] at h3
      linarith
    · rw [toSphere_eq_fromInfinity h0] at e
      have hn := congrArg norm (fromInfinity_injective e)
      rw [norm_invert h0] at hn
      have : ‖y‖ * ‖x‖ = 1 := by
        rw [hn, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
      nlinarith [mul_le_mul_of_nonneg_right hy' (norm_nonneg x)]

/-- The ball is closed and has to miss the web: the round unit circle allows exactly the radii
less than one. -/
theorem isBallRadius_circle_iff (r : ℝ) :
    IsBallRadius CircleWeb.circle r ↔ 0 < r ∧ r < 1 := by
  refine and_congr_right fun hr => ⟨fun h => lt_of_not_ge fun h1 => ?_, fun h1 => ?_⟩
  · have e : ‖pt 1 0 0‖ = 1 := by
      rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, norm_sq_space]
      simp
    have h0 : pt 1 0 0 ≠ 0 := fun e0 => by simp [e0] at e
    have hc : pt 1 0 0 ∈ CircleWeb.circle.carrier := ⟨by simp, by simp⟩
    refine disjoint_left.1 h (mem_image_of_mem _ hc)
      ⟨invert (pt 1 0 0), ?_, (toSphere_eq_fromInfinity h0).symm⟩
    rw [mem_closedBall_zero_iff, norm_invert h0, e, inv_one]
    exact h1
  · rw [disjoint_left]
    rintro _ ⟨x, ⟨h2, hc⟩, rfl⟩ ⟨y, hy, e⟩
    have hx : ‖x‖ = 1 := by
      rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, norm_sq_space, h2]
      simpa using hc
    have h0 : x ≠ 0 := fun e0 => by simp [e0] at hx
    rw [toSphere_eq_fromInfinity h0] at e
    have hn := congrArg norm (fromInfinity_injective e)
    rw [norm_invert h0, hx, inv_one] at hn
    rw [mem_closedBall_zero_iff] at hy
    linarith

/-- The singular set is compact. -/
theorem isCompact_sharpSet (K : Web) {r : ℝ} (hr : 0 < r) : IsCompact (sharpSet K r) := by
  refine (K.isCompact_carrier.image (standard_true ▸ continuous_signedPoint _)).union
    (((isCompact_closedBall (0 : Space) r).of_isClosed_subset (isClosed_hopfLink r) fun x hx => ?_
      ).image (standard_false ▸ continuous_signedPoint _))
  rw [mem_closedBall_zero_iff]
  linarith [norm_le_of_mem_hopfLink hr hx]

/-- The 3-sphere has a positive atlas singular along the Hopf link at infinity: the orientation is
asked at free points only. -/
theorem exists_isPositiveAtlas_empty {r : ℝ} (hr : 0 < r) :
    ∃ A : BifoldAtlas 3 (𝓡 3) ThreeSphere (sharpSet Web.empty r), IsPositiveAtlas A := by
  have h : IsBallRadius Web.empty r := ⟨hr, by simp [Web.empty]⟩
  obtain ⟨A, -, hA, -⟩ := GaugeAnalysis.WebAtlas.exists_sharpAtlas h
  exact ⟨A, hA⟩

/-- The dumbbell has sharp data without generators: the group formed with them is zero. -/
theorem exists_sharpData_dumbbell :
    ∃ a : SharpData WebSanity.dumbbell, IsEmpty a.data.CriticalClass ∧ Subsingleton a.homology :=
  (GaugeAnalysis.SharpBridge.exists_sharpData (K := WebSanity.dumbbell) rfl).imp fun _ h => h.2

/-- In the unit ball the dumbbell is a straight segment. -/
theorem mem_dumbbell_iff {x : Space} (hx : ‖x‖ ≤ 1) :
    x ∈ WebSanity.dumbbell.carrier ↔ x 1 = 0 ∧ x 2 = 0 := by
  have h0 := abs_le.1 ((PiLp.norm_apply_le x 0).trans hx)
  refine ⟨?_, fun h => Or.inl (Or.inl ⟨h.1, h.2, h0.1, h0.2⟩)⟩
  rintro ((h | h) | h)
  · exact ⟨h.1, h.2.1⟩
  · have h1 := (WebSanity.one_le_of_mem_loop h).1
    exact ⟨pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [h.2, h0.2]), h.1⟩
  · have h1 := (WebSanity.one_le_of_mem_loop h).2
    exact ⟨pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [h.2, h0.1]), h.1⟩

/-- Normal coordinates enter by squares.  From a point of the web or of the link the distance in
the 3-sphere is, in every chart of sharp data, at most a multiple of the distance and at least a
multiple of its square.  Some web that is a straight segment in the unit ball has such data, without
perturbation and critical class. -/
theorem isBigO_chart_of_sharpData :
    (∃ K : Web, (∀ x : Space, ‖x‖ ≤ 1 → (x ∈ K.carrier ↔ x 1 = 0 ∧ x 2 = 0)) ∧
      ∃ a : SharpData K, a.data.perturbation = [] ∧ IsEmpty a.data.CriticalClass) ∧
    ∀ (K : Web) (a : SharpData K) (i : a.data.atlas.Index), ∀ x ∈ a.data.atlas.domain i,
      a.data.atlas.chart i x ∈ sharpSet K a.radius →
        ((fun y => ‖y - x‖ ^ 2) =O[𝓝 x]
          fun y => dist (a.data.atlas.chart i y) (a.data.atlas.chart i x)) ∧
        (fun y => dist (a.data.atlas.chart i y) (a.data.atlas.chart i x)) =O[𝓝 x]
          fun y => y - x :=
  ⟨⟨WebSanity.dumbbell, fun _ => mem_dumbbell_iff,
    (GaugeAnalysis.SharpBridge.exists_sharpData (K := WebSanity.dumbbell) rfl).imp fun _ h =>
      ⟨h.1, h.2.1⟩⟩, fun _ a _ _ hx hS =>
        StatementNotions.ConicalBifold.isBigO_chart (a.orientedData.2.2 _ hS) hx rfl⟩

/-- The link at infinity alone carries, for some positive atlas with convex domains and some metric,
a connection marked by the ball and the arc that is critical without perturbation (goodness is not
asserted), while there are data for the dumbbell with no critical class at all. -/
theorem exists_generator_empty :
    (∀ r : ℝ, 0 < r → ∃ (A : BifoldAtlas 3 (𝓡 3) ThreeSphere (sharpSet Web.empty r))
      (g : BifoldMetric A) (c : MarkedConnection A (markedBall r) (hopfArc r)),
        IsPositiveAtlas A ∧ (∀ i, Convex ℝ (A.domain i)) ∧
          c.form ∈ criticalForms g ([] : Perturbation A (markedBall r) (hopfArc r)) c.spin) ∧
      ∃ a : SharpData WebSanity.dumbbell, IsEmpty a.data.CriticalClass ∧ Subsingleton a.homology :=
  ⟨fun _ hr =>
    let ⟨A, g, c, hA, _, hconv, hcrit⟩ := GaugeAnalysis.EmptyWebFlat.exists_criticalPoint hr
    ⟨A, g, c, hA, hconv, hcrit⟩, exists_sharpData_dumbbell⟩

/-! ### Linking -/

/-- The round circle in the plane `x 2 = 0`. -/
def firstCircle (r θ : ℝ) : Space :=
  pt (-(r / 8) + r / 4 * Real.cos θ) (r / 4 * Real.sin θ) 0

/-- The round circle in the plane `x 1 = 0`. -/
def secondCircle (r θ : ℝ) : Space :=
  pt (r / 8 + r / 4 * Real.cos θ) 0 (r / 4 * Real.sin θ)

theorem exists_angle {R a b : ℝ} (hR : 0 < R) (h : a ^ 2 + b ^ 2 = R ^ 2) :
    ∃ θ, a = R * Real.cos θ ∧ b = R * Real.sin θ := by
  have hn : ‖(⟨a, b⟩ : ℂ)‖ = R := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hR.le, Complex.sq_norm]
    simp [Complex.normSq_apply]
    linarith
  have hne : (⟨a, b⟩ : ℂ) ≠ 0 := fun e => hR.ne' (by rw [← hn, e, norm_zero])
  refine ⟨(⟨a, b⟩ : ℂ).arg, ?_, ?_⟩
  · rw [Complex.cos_arg hne, hn]
    field_simp
  · rw [Complex.sin_arg, hn]
    field_simp

/-- The link consists of two round circles in perpendicular planes. -/
theorem hopfLink_eq {r : ℝ} (hr : 0 < r) :
    hopfLink r = range (firstCircle r) ∪ range (secondCircle r) := by
  refine Subset.antisymm ?_ ?_
  · rintro x (⟨e, h⟩ | ⟨e, h⟩)
    · obtain ⟨θ, hc, hs⟩ := exists_angle (by positivity : 0 < r / 4) h
      refine Or.inl ⟨θ, coord_ext fun k => ?_⟩
      fin_cases k <;> simp [firstCircle, e] <;> linarith
    · obtain ⟨θ, hc, hs⟩ := exists_angle (by positivity : 0 < r / 4) h
      refine Or.inr ⟨θ, coord_ext fun k => ?_⟩
      fin_cases k <;> simp [secondCircle, e] <;> linarith
  · rintro x (⟨θ, rfl⟩ | ⟨θ, rfl⟩)
    · exact Or.inl ⟨by simp [firstCircle], by
        simp [firstCircle]; linear_combination (r / 4) ^ 2 * Real.sin_sq_add_cos_sq θ⟩
    · exact Or.inr ⟨by simp [secondCircle], by
        simp [secondCircle]; linear_combination (r / 4) ^ 2 * Real.sin_sq_add_cos_sq θ⟩

/-- The two circles are disjoint. -/
theorem disjoint_circles {r : ℝ} (hr : 0 < r) :
    Disjoint (range (firstCircle r)) (range (secondCircle r)) := by
  rw [disjoint_left]
  rintro x ⟨θ, rfl⟩ ⟨φ, h⟩
  have h0 := congrArg (fun y : Space => y 0) h
  have h1 := congrArg (fun y : Space => y 1) h
  have h2 := congrArg (fun y : Space => y 2) h
  simp [firstCircle, secondCircle, hr.ne'] at h0 h1 h2
  have hθ := Real.sin_sq_add_cos_sq θ
  have hφ := Real.sin_sq_add_cos_sq φ
  rw [h1] at hθ
  rw [h2] at hφ
  rcases (sq_eq_one_iff.1 (by linarith : Real.cos θ ^ 2 = 1)) with a | a <;>
    rcases (sq_eq_one_iff.1 (by linarith : Real.cos φ ^ 2 = 1)) with b | b <;>
      rw [a, b] at h0 <;> linarith

/-- The segment is connected and runs from the one circle to the other, meeting each once. -/
theorem hopfSegment_joins {r : ℝ} (hr : 0 < r) :
    IsPreconnected (hopfSegment r) ∧
      hopfSegment r ∩ range (firstCircle r) = {pt (-(3 * r / 8)) 0 0} ∧
      hopfSegment r ∩ range (secondCircle r) = {pt (-(r / 8)) 0 0} := by
  have ha : pt (-(3 * r / 8)) 0 0 = firstCircle r Real.pi := by
    refine coord_ext fun k => ?_
    fin_cases k <;> simp [firstCircle]
    ring
  have hb : pt (-(r / 8)) 0 0 = secondCircle r Real.pi := by
    refine coord_ext fun k => ?_
    fin_cases k <;> simp [secondCircle]
    ring
  refine ⟨?_, ?_, ?_⟩
  · refine Convex.isPreconnected ?_
    rintro x ⟨a1, a2, a3, a4⟩ y ⟨b1, b2, b3, b4⟩ a b ha hb hab
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [a1, a2, b1, b2]
    · nlinarith
    · nlinarith
  all_goals
    have hi := hopfSegment_inter_hopfLink hr
    rw [hopfLink_eq hr] at hi
    refine Subset.antisymm (fun x hx => ?_) ?_
  · rcases hi.subset ⟨hx.1, Or.inl hx.2⟩ with e | e
    · exact e
    · exact absurd ⟨Real.pi, hb.symm.trans e.symm⟩ (disjoint_left.1 (disjoint_circles hr) hx.2)
  · rintro x rfl
    exact ⟨(hi.symm.subset (Or.inl rfl)).1, Real.pi, ha.symm⟩
  · rcases hi.subset ⟨hx.1, Or.inr hx.2⟩ with e | e
    · exact absurd hx.2 (disjoint_left.1 (disjoint_circles hr) ⟨Real.pi, ha.symm.trans e.symm⟩)
    · exact e
  · rintro x rfl
    exact ⟨(hi.symm.subset (Or.inr rfl)).1, Real.pi, hb.symm⟩

/-- The second circle as a loop. -/
def secondLoop {r : ℝ} (hr : 0 < r) : C(unitInterval, ↥(range (firstCircle r))ᶜ) where
  toFun t := ⟨secondCircle r (2 * Real.pi * t),
    disjoint_right.1 (disjoint_circles hr) ⟨_, rfl⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
    fin_cases k <;> simp <;> fun_prop

/-- Coordinates of a point across the first circle: signed distance from the circle in the plane
through the axis, and height. -/
def meridian {r : ℝ} (hr : 0 < r) : C(↥(range (firstCircle r))ᶜ, {z : ℂ // z ≠ 0}) where
  toFun x := ⟨⟨Real.sqrt ((x.1 0 + r / 8) ^ 2 + x.1 1 ^ 2) - r / 4, x.1 2⟩, fun h => x.2 (by
    rw [Complex.ext_iff] at h
    simp [sub_eq_zero] at h
    have h' : (x.1 0 + r / 8) ^ 2 + x.1 1 ^ 2 = (r / 4) ^ 2 := by
      rw [← h.1, Real.sq_sqrt (by positivity)]
    have := (hopfLink_eq hr).subset (Or.inl ⟨h.2, h'⟩ : x.1 ∈ hopfLink r)
    rcases this with e | ⟨φ, e⟩
    · exact e
    · exfalso
      have h1 := congrArg (fun y : Space => y 1) e
      have h2 := congrArg (fun y : Space => y 2) e
      have h0 := congrArg (fun y : Space => y 0) e
      simp [secondCircle] at h0 h1 h2
      have hs : Real.sin φ = 0 := by
        rw [h.2] at h2
        exact (mul_eq_zero.1 h2).resolve_left (by positivity)
      have hc := Real.sin_sq_add_cos_sq φ
      rw [hs] at hc
      rw [← h0, ← h1] at h'
      rcases (sq_eq_one_iff.1 (by linarith : Real.cos φ ^ 2 = 1)) with a | a <;>
        rw [a] at h' <;> nlinarith)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have : Continuous fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.continuous
    exact this.comp (Continuous.prodMk (by fun_prop) (by fun_prop))

/-- The circles are linked: one of them, as a loop in the complement of the other, is not
homotopic to the constant loop. -/
theorem hopfLink_linked {r : ℝ} (hr : 0 < r) :
    ¬ (secondLoop hr).HomotopicRel (ContinuousMap.const unitInterval (secondLoop hr 0)) {0, 1} :=
  fun h => by
    let p : C(ℂ, {z : ℂ // z ≠ 0}) :=
      ⟨fun z => ⟨_, z.exp_ne_zero⟩, Complex.continuous_exp.subtype_mk _⟩
    let Γ : C(unitInterval, ℂ) :=
      ⟨fun t => Real.log (r / 4) + (2 * Real.pi * t : ℝ) * Complex.I, by fun_prop⟩
    have hΓ : ∀ t, meridian hr (secondLoop hr t) = p (Γ t) := fun t => by
      refine Subtype.ext ?_
      have hexp : (p (Γ t)).1 =
          ((r / 4 : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) := by
        show Complex.exp _ = _
        simp only [Γ, ContinuousMap.coe_mk, Complex.exp_add, ← Complex.ofReal_exp,
          Real.exp_log (by positivity : 0 < r / 4)]
      rw [hexp]
      have key : ∀ θ : ℝ, Real.sqrt ((r / 8 + r / 4 * Real.cos θ + r / 8) ^ 2 + 0 ^ 2) - r / 4 =
          r / 4 * Real.cos θ := fun θ => by
        rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq]
        · ring
        · nlinarith [Real.neg_one_le_cos θ]
      refine Complex.ext ?_ ?_
      · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
        simpa [meridian, secondLoop, secondCircle] using key (2 * Real.pi * t)
      · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
        simp [meridian, secondLoop, secondCircle]
    obtain ⟨F⟩ := h
    have hF : ((meridian hr).comp (secondLoop hr)).HomotopicRel
        (ContinuousMap.const unitInterval (p (Γ 0))) {0, 1} := by
      have := F.compContinuousMap (meridian hr)
      refine ⟨this.cast rfl (ContinuousMap.ext fun t => ?_)⟩
      simp [hΓ 0]
    have e := Complex.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel hF (Γ 0)
      (hΓ 0) rfl
    have hlift : Γ = Complex.isCoveringMap_exp.liftPath ((meridian hr).comp (secondLoop hr))
        (Γ 0) (hΓ 0) :=
      (Complex.isCoveringMap_exp.eq_liftPath_iff' (hΓ 0)).2 ⟨funext fun t => (hΓ t).symm, rfl⟩
    rw [← hlift] at e
    have e' : Γ 1 = Γ 0 :=
      e.trans (congrArg (fun γ : C(unitInterval, ℂ) => γ 1)
        (Complex.isCoveringMap_exp.liftPath_const (e := Γ 0) rfl))
    simp [Γ, Complex.ext_iff] at e'

/-- Changing the radius rescales the link about the point at infinity. -/
theorem hopfLink_mul {c r : ℝ} (hc : 0 < c) (x : Space) :
    x ∈ hopfLink (c * r) ↔ c⁻¹ • x ∈ hopfLink r := by
  simp only [hopfLink, mem_union, mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul]
  refine or_congr (and_congr ?_ ?_) (and_congr ?_ ?_) <;> field_simp <;>
    constructor <;> intro h <;> linear_combination h

/-! ### The marked ball -/

/-- A point of space lies in the marked ball exactly if it is further from the origin than the
inverse of the radius: the marking is not on the whole 3-sphere. -/
theorem toSphere_mem_markedBall {r : ℝ} (hr : 0 < r) (x : Space) :
    toSphere x ∈ markedBall r ↔ r⁻¹ < ‖x‖ := by
  constructor
  · rintro ⟨y, hy, e⟩
    rw [mem_ball_zero_iff] at hy
    have hy0 : y ≠ 0 := fun h => toSphere_ne_infinity x (by rw [← e, h])
    have hy1 : invert y ≠ 0 := fun h => by
      have := norm_invert hy0
      rw [h, norm_zero] at this
      exact inv_ne_zero (norm_ne_zero_iff.2 hy0) this.symm
    have : x = invert y := by
      refine toSphere_injective ?_
      rw [← e, toSphere_eq_fromInfinity hy1, invert_invert hy0]
    rw [this, norm_invert hy0]
    exact inv_strictAnti₀ (norm_pos_iff.2 hy0) hy
  · intro h
    have hx : 0 < ‖x‖ := lt_trans (inv_pos.2 hr) h
    have h0 : x ≠ 0 := norm_pos_iff.1 hx
    refine ⟨invert x, ?_, (toSphere_eq_fromInfinity h0).symm⟩
    rw [mem_ball_zero_iff, norm_invert h0]
    exact inv_lt_of_inv_lt₀ hr h

/-- The framed base point is marked and is on neither the web nor the link. -/
theorem infinity_marked (K : Web) {r : ℝ} (hr : 0 < r) :
    fromInfinity 0 ∈ markedBall r ∧ fromInfinity 0 ∉ sharpSet K r := by
  refine ⟨⟨0, mem_ball_self hr, rfl⟩, ?_⟩
  rintro (⟨x, -, e⟩ | ⟨y, hy, e⟩)
  · exact toSphere_ne_infinity x e
  · have hy0 : y = 0 := by
      by_contra hne
      have hi : invert y ≠ 0 := fun h => by
        have := norm_invert hne
        rw [h, norm_zero] at this
        exact inv_ne_zero (norm_ne_zero_iff.2 hne) this.symm
      exact toSphere_ne_infinity (invert y)
        (by rw [toSphere_eq_fromInfinity hi, invert_invert hne, e])
    subst hy0
    rcases hy with ⟨-, h⟩ | ⟨-, h⟩ <;> simp at h <;> nlinarith

/-! ### Auxiliary data -/

variable {K : Web}

/-- For the empty web every positive number is the radius of a ball at infinity, and no other. -/
theorem isBallRadius_empty (r : ℝ) : IsBallRadius Web.empty r ↔ 0 < r := by
  simp [IsBallRadius, Web.empty]

/-- The ball at infinity stops short of the web: its radius times the norm of a point of the web
is less than one. -/
theorem radius_mul_norm_lt (a : SharpData K) {x : Space} (hx : x ∈ K.carrier) :
    a.radius * ‖x‖ < 1 := by
  by_contra h
  have h0 : x ≠ 0 := fun e => by simp [e] at h
  have hn : 0 < ‖x‖ := norm_pos_iff.2 h0
  refine disjoint_left.1 a.ball.2.2 (mem_image_of_mem _ hx)
    ⟨invert x, ?_, (toSphere_eq_fromInfinity h0).symm⟩
  rw [mem_closedBall_zero_iff, norm_invert h0, inv_le_iff_one_le_mul₀ hn]
  linarith [not_lt.1 h]

/-- In the marked ball the singular set of sharp data is the Hopf link alone. -/
theorem sharpSet_inter_markedBall (a : SharpData K) :
    sharpSet K a.radius ∩ markedBall a.radius = fromInfinity '' hopfLink a.radius := by
  refine Subset.antisymm ?_ fun p hp => ⟨Or.inr hp, ?_⟩
  · rintro p ⟨h | h, x, hx, rfl⟩
    · exact absurd ⟨x, ball_subset_closedBall hx, rfl⟩ (disjoint_left.1 a.ball.2.2 h)
    · exact h
  · obtain ⟨x, hx, rfl⟩ := hp
    refine ⟨x, ?_, rfl⟩
    rw [mem_ball_zero_iff]
    linarith [norm_le_of_mem_hopfLink a.ball.2.1 hx, a.ball.2.1]

/-! ### The same facts read on sharp data -/

/-- In sharp data the link consists of two disjoint round circles, linked, and inside the marked
ball. -/
theorem link_of_sharpData (a : SharpData K) :
    hopfLink a.radius = range (firstCircle a.radius) ∪ range (secondCircle a.radius) ∧
      Disjoint (range (firstCircle a.radius)) (range (secondCircle a.radius)) ∧
      fromInfinity '' hopfLink a.radius ⊆ markedBall a.radius ∧
      ¬ (secondLoop (r := a.radius) a.ball.2.1).HomotopicRel
        (ContinuousMap.const unitInterval (secondLoop (r := a.radius) a.ball.2.1 0)) {0, 1} :=
  ⟨hopfLink_eq a.ball.2.1, disjoint_circles a.ball.2.1,
    (sharpSet_inter_markedBall a).symm.subset.trans inter_subset_right,
    hopfLink_linked a.ball.2.1⟩

/-- The arc dual to `w₂` in sharp data is in the marked ball, is connected and has one end on
each circle. -/
theorem arc_of_sharpData (a : SharpData K) :
    hopfArc a.radius ⊆ markedBall a.radius ∧ IsPreconnected (hopfSegment a.radius) ∧
      hopfSegment a.radius ∩ range (firstCircle a.radius) =
        {pt (-(3 * a.radius / 8)) 0 0} ∧
      hopfSegment a.radius ∩ range (secondCircle a.radius) = {pt (-(a.radius / 8)) 0 0} :=
  ⟨(marked a.ball.2.1).2, hopfSegment_joins a.ball.2.1⟩

/-- The marking of sharp data is on the points of space beyond the inverse of the radius and at
the point at infinity, the base point, which is off the web and the link. -/
theorem marking_of_sharpData (a : SharpData K) :
    (∀ x : Space, toSphere x ∈ markedBall a.radius ↔ a.radius⁻¹ < ‖x‖) ∧
      fromInfinity 0 ∈ markedBall a.radius ∧ fromInfinity 0 ∉ sharpSet K a.radius :=
  ⟨toSphere_mem_markedBall a.ball.2.1, infinity_marked K a.ball.2.1⟩

/-- Away from the ball of sharp data the singular set is the web. -/
theorem singularSet_of_sharpData (a : SharpData K) {x : Space} (hx : a.radius * ‖x‖ ≤ 1) :
    toSphere x ∈ sharpSet K a.radius ↔ x ∈ K.carrier :=
  toSphere_mem_sharpSet_iff K a.ball.2.1 hx

/-- Sharp data of the round circle have a ball of radius less than one. -/
theorem radius_lt_one_of_circle (a : SharpData CircleWeb.circle) : a.radius < 1 :=
  ((isBallRadius_circle_iff a.radius).1 a.ball.2).2

/-- No chart of sharp data agrees near a free point with the mirrored coordinates of space. -/
theorem chart_ne_mirror (a : SharpData K) (i : a.data.atlas.Index) {x : Space}
    (hx : x ∈ a.data.atlas.domain i) (hfree : IsFree (a.data.atlas.axes i) x) :
    ¬ a.data.atlas.chart i =ᶠ[nhds x] signedPoint (mirrorSigns true) := fun h => by
  have h0 := a.orientedData.2.1 i x hx hfree
  have hd : fderiv ℝ (fun y => (a.data.atlas.chart i y : Four)) x =
      fderiv ℝ (fun y => (signedPoint (mirrorSigns true) y : Four)) x :=
    Filter.EventuallyEq.fderiv_eq (h.fun_comp Subtype.val)
  have hv : (a.data.atlas.chart i x : Four) = (signedPoint (mirrorSigns true) x : Four) :=
    congrArg Subtype.val h.eq_of_nhds
  rw [hd, hv] at h0
  erw [det_signedPoint] at h0
  simp [mirrorSigns, Fin.prod_univ_four] at h0
  have : (0 : ℝ) < 8 / (‖x‖ ^ 2 + 1) ^ 3 := by positivity
  linarith

/-- The representation picture: for sharp data without perturbation the generators come from the
flat connections marked on the ball with monodromy `-1` round the arc. -/
theorem generator_iff_flat (a : SharpData K) (h : a.data.perturbation = [])
    (c : MarkedConnection a.data.atlas (markedBall a.radius) (hopfArc a.radius)) :
    c.form ∈ criticalForms a.data.metric a.data.perturbation c.spin ↔
      ∀ i, ∀ x ∈ a.data.atlas.domain i, ∀ μ ν, curvature c.form i x μ ν = 0 := by
  rw [h, GaugeAnalysis.mem_criticalSet_nil_iff]
  exact and_iff_right c.isConnection

/-- The homology is spanned by classes of chains on the critical classes: where there is no
critical class it vanishes. -/
theorem subsingleton_homology (a : SharpData K) [IsEmpty a.data.CriticalClass] :
    Subsingleton a.homology := by
  unfold SharpData.homology FloerData.homology
  infer_instance

/-- Without trajectories modulo two the homology has one dimension for each critical class; in
particular one class gives a one-dimensional space, as for the empty web. -/
theorem finrank_homology_of_differential_eq_zero (a : SharpData K) [Fintype a.data.CriticalClass]
    (h : a.data.differential = 0) :
    Module.finrank (ZMod 2) a.homology = Fintype.card a.data.CriticalClass := by
  have hc : a.data.cycles = ⊤ := by simp [FloerData.cycles, h]
  have hb : a.data.boundaries = ⊥ := by
    simp [FloerData.boundaries, h, Submodule.comap_bot]
  show Module.finrank (ZMod 2) (a.data.cycles ⧸ a.data.boundaries) = _
  rw [(Submodule.quotEquivOfEqBot _ hb).finrank_eq, hc, finrank_top]
  exact Module.finrank_finsupp_self _

/-- Two classes that the differential joins cancel: the homology vanishes, as it does for a web
with a bridge. -/
theorem subsingleton_homology_of_cancelling (a : SharpData K) (x y : a.data.CriticalClass)
    (hall : ∀ z, z = x ∨ z = y) (hx : a.data.differential (Finsupp.single x 1) = Finsupp.single y 1)
    (hy : a.data.differential (Finsupp.single y 1) = 0) : Subsingleton a.homology := by
  refine (Submodule.Quotient.subsingleton_iff (p := a.data.boundaries)).2 ?_
  refine eq_top_iff.2 fun z _ => ?_
  have hxy : x ≠ y := fun e => by
    rw [e, hy] at hx
    exact Finsupp.single_ne_zero.2 one_ne_zero hx.symm
  have hz : (z : a.data.Chain) =
      Finsupp.single x (z.1 x) + Finsupp.single y (z.1 y) := by
    refine Finsupp.ext fun w => ?_
    rcases hall w with rfl | rfl
    · simp [hxy.symm]
    · simp [hxy]
  have h0 : z.1 x = 0 := by
    have hd : a.data.differential z.1 = 0 := z.2
    rw [hz, map_add, ← mul_one (z.1 x), ← mul_one (z.1 y), ← Finsupp.smul_single',
      ← Finsupp.smul_single', map_smul, map_smul, hx, hy, smul_zero, add_zero,
      Finsupp.smul_single', mul_one] at hd
    exact Finsupp.single_eq_zero.1 hd
  refine ⟨Finsupp.single x (z.1 y), ?_⟩
  rw [← mul_one (z.1 y), ← Finsupp.smul_single', map_smul, hx, Finsupp.smul_single', mul_one]
  show _ = (z : a.data.Chain)
  conv_rhs => rw [hz, h0, Finsupp.single_zero, zero_add]

/-! ### The empty web -/

/-- The arc dual to `w₂` meets the singular set in its two ends, one on each circle of the link. -/
theorem hopfArc_inter_sharpSet {r : ℝ} (h : IsBallRadius K r) :
    hopfArc r ∩ sharpSet K r =
      {fromInfinity (pt (-(3 * r / 8)) 0 0), fromInfinity (pt (-(r / 8)) 0 0)} := by
  have e := congrArg (fromInfinity '' ·) (hopfSegment_inter_hopfLink h.1)
  simp only [image_inter fromInfinity_injective, image_pair] at e
  refine (Subset.antisymm ?_ (inter_subset_inter_right _ subset_union_right)).trans e
  rintro p ⟨hp, hK | hL⟩
  · obtain ⟨x, hx, rfl⟩ := hp
    refine absurd ⟨x, ?_, rfl⟩ (disjoint_left.1 h.2 hK)
    rw [mem_closedBall_zero_iff]
    linarith [norm_le_of_mem_hopfSegment h.1 hx, h.1]
  · exact ⟨hp, hL⟩

/-- The empty web has, for each radius, sharp data without perturbation and with exactly one
critical class, which is non-degenerate.  This is due to `w₂`: for the same metric and a marking
with `w₂ = 0` of any open set, the empty one included, some flat connection is degenerate. -/
theorem exists_sharpData_empty {r : ℝ} (hr : 0 < r) :
    ∃ a : SharpData Web.empty, a.radius = r ∧ a.data.perturbation = [] ∧
      Nonempty (Unique a.data.CriticalClass) ∧
      (∀ c : a.data.CriticalPoint,
        IsNondegenerate a.data.metric a.data.perturbation c.1.spin c.1.form) ∧
      ∀ U : Set ThreeSphere, IsOpen U → ∃ c : MarkedConnection a.data.atlas U ∅,
        c.form ∈ criticalForms a.data.metric ([] : Perturbation a.data.atlas U ∅) c.spin ∧
          ¬ IsNondegenerate a.data.metric ([] : Perturbation a.data.atlas U ∅) c.spin c.form :=
  ⟨GaugeAnalysis.EmptyWebValue.roundSharpData hr, rfl, rfl, ⟨inferInstance⟩,
    fun c => (Supplements.isGoodOver (FloerData.isGood _) c.1 c.2).1, fun _ hU =>
    ⟨GaugeAnalysis.EmptyWebValue.linePoint hr hU,
      GaugeAnalysis.EmptyWebValue.mem_criticalSet_linePoint hr hU _,
      GaugeAnalysis.EmptyWebValue.not_isNondegenerate_linePoint hr hU _⟩⟩

/-- The group `J♯` of the empty web is one-dimensional, for each radius of the ball. -/
theorem exists_finrank_homology_empty {r : ℝ} (hr : 0 < r) :
    ∃ a : SharpData Web.empty, a.radius = r ∧ Module.finrank (ZMod 2) a.homology = 1 :=
  ⟨GaugeAnalysis.EmptyWebValue.roundSharpData hr, rfl,
    let ⟨e⟩ := GaugeAnalysis.EmptyWebValue.nonempty_homology_equiv hr
    e.finrank_eq.trans (Module.finrank_self _)⟩

end SharpWebSanity

end InstantonWeb

end
