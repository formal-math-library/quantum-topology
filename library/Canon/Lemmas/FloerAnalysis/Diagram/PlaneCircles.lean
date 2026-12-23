/-
Round circles and a pair of pants in the finite part of the Riemann sphere.
-/
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface
import Canon.Lemmas.HeegaardFloer.SmoothCircle
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding
import Canon.Lemmas.Manifold3.HandleslideDegree
import Canon.Lemmas.RiemannSurface.SphereCharts
import Canon.Lemmas.RiemannSurface.SphereGenus

/-!
# Round circles on the Riemann sphere

The circle of centre `c` and radius `r` of the plane is a smooth simple closed curve of the
Riemann sphere `OnePoint ℂ` with a nowhere zero velocity.  The disc of radius `3` about `0`
without the discs of radius `1 / 4` about `0` and `1` is a pair of pants in the sphere between
three such circles.  The direction seen from a point `a` is a map to the circle which is
continuous off `a` and `∞`, and which tells circles about `a` from circles that do not go round
`a`.

## Main definitions and results

* `FloerAnalysis.PlaneCircles.planeCircle c r`: the circle, with its range, injectivity,
  smoothness and velocity.
* `FloerAnalysis.PlaneCircles.spherePants`: the pair of pants and its three boundary circles.
* `FloerAnalysis.PlaneCircles.false_of_family`: no moving circle that stays off a point `a` and
  off `∞` joins a circle about `a` to a circle not going round `a`.
-/

open Set Metric Topology
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

namespace PlaneCircles

/-- The circle of centre `c` and radius `r` of the plane, as a curve of the Riemann sphere. -/
def planeCircle (c : ℂ) (r : ℝ) (u : Circle) : OnePoint ℂ := ((c + r * u : ℂ) : OnePoint ℂ)

/-- The value of a round circle at a parameter. -/
theorem planeCircle_apply (c : ℂ) (r : ℝ) (u : Circle) :
    planeCircle c r u = ((c + r * u : ℂ) : OnePoint ℂ) := rfl

/-- A round circle is continuous. -/
theorem continuous_planeCircle (c : ℂ) (r : ℝ) : Continuous (planeCircle c r) :=
  OnePoint.continuous_coe.comp (by fun_prop)

/-- A round circle of non-zero radius is a simple closed curve. -/
theorem isEmbedding_planeCircle (c : ℂ) {r : ℝ} (hr : r ≠ 0) :
    IsEmbedding (planeCircle c r) :=
  ((continuous_planeCircle c r).isClosedEmbedding fun _ _ h =>
    Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr)
      (add_left_cancel (OnePoint.coe_injective h)))).isEmbedding

/-- The points of the circle are the points at distance `r` from `c`. -/
theorem coe_mem_range_planeCircle {c : ℂ} {r : ℝ} (hr : 0 < r) {z : ℂ} :
    (z : OnePoint ℂ) ∈ range (planeCircle c r) ↔ ‖z - c‖ = r := by
  constructor
  · rintro ⟨u, hu⟩
    rw [← OnePoint.coe_injective hu]
    simp [abs_of_pos hr, Circle.norm_coe]
  · intro h
    have h0 : z - c ≠ 0 := norm_ne_zero_iff.1 (h ▸ hr.ne')
    refine ⟨Circle.direction (z - c) h0, ?_⟩
    rw [planeCircle_apply, Circle.coe_direction, h,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hr.ne')]
    simp

/-- The circle misses `∞`. -/
theorem infty_notMem_range_planeCircle (c : ℂ) (r : ℝ) :
    (OnePoint.infty : OnePoint ℂ) ∉ range (planeCircle c r) :=
  fun ⟨_, hu⟩ => OnePoint.coe_ne_infty _ hu

/-- Two round circles are disjoint when no point has both distances. -/
theorem disjoint_range_planeCircle {c c' : ℂ} {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (h : ∀ z : ℂ, ‖z - c‖ = r → ‖z - c'‖ ≠ r') :
    Disjoint (range (planeCircle c r)) (range (planeCircle c' r')) := by
  rw [disjoint_left]
  rintro x hx hx'
  induction x using OnePoint.rec with
  | infty => exact infty_notMem_range_planeCircle c r hx
  | coe z => exact h z ((coe_mem_range_planeCircle hr).1 hx) ((coe_mem_range_planeCircle hr').1 hx')

/-- The inclusion of the plane in the sphere is holomorphic, hence smooth. -/
theorem contMDiff_coe : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ((↑) : ℂ → OnePoint ℂ) := by
  intro z
  rw [contMDiffAt_iff]
  refine ⟨OnePoint.continuous_coe.continuousAt, ?_⟩
  refine (contDiffWithinAt_id (n := ∞)).congr (fun w _ => ?_) ?_
  · change chartZero ((w : ℂ) : OnePoint ℂ) = w
    rw [chartZero_coe]
  · change chartZero ((z : ℂ) : OnePoint ℂ) = z
    rw [chartZero_coe]

/-- A moving round circle, with smoothly varying centre and radius, is smooth. -/
theorem contMDiff_movingCircle {c : ℝ → ℂ} {r : ℝ → ℝ} (hc : ContDiff ℝ ∞ c)
    (hr : ContDiff ℝ ∞ r) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      fun p : ℝ × Circle => planeCircle (c p.1) (r p.1) p.2 := by
  refine contMDiff_coe.comp ?_
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × Circle => c p.1 :=
    hc.contMDiff.comp contMDiff_fst
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × Circle => (r p.1 : ℂ) :=
    (Complex.ofRealCLM.contDiff.comp hr).contMDiff.comp contMDiff_fst
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact
  have h3 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × Circle => (p.2 : ℂ) :=
    (contMDiff_coe_sphere (n := 1)).comp contMDiff_snd
  have h4 : ContDiff ℝ ∞ fun q : ℂ × ℂ => q.1 * q.2 := contDiff_fst.mul contDiff_snd
  exact h1.add (h4.contMDiff.comp (h2.prodMk_space h3))

/-- A round circle is smooth. -/
theorem contMDiff_planeCircle (c : ℂ) (r : ℝ) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (planeCircle c r) :=
  (contMDiff_movingCircle (c := fun _ => c) (r := fun _ => r) contDiff_const contDiff_const).comp
    ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)

/-- The velocity of a round circle is `i r u`. -/
theorem velocity_planeCircle (c : ℂ) (r : ℝ) (u : Circle) :
    HeegaardFloer.velocity (planeCircle c r) u = r * u * Complex.I := by
  have he : (fun θ : ℝ => chartAt ℂ (planeCircle c r u) (planeCircle c r (u * Circle.exp θ))) =
      fun θ : ℝ => c + r * u * Complex.exp (θ * Complex.I) := by
    funext θ
    change chartZero (planeCircle c r (u * Circle.exp θ)) = _
    rw [planeCircle_apply, chartZero_coe, Circle.coe_mul, Circle.coe_exp]
    ring
  have h1 : HasDerivAt (fun θ : ℝ => c + r * u * Complex.exp (θ * Complex.I))
      (r * u * (Complex.exp (((0 : ℝ) : ℂ) * Complex.I) * (1 * Complex.I))) 0 :=
    ((HasDerivAt.cexp ((HasDerivAt.ofReal_comp (hasDerivAt_id 0)).mul_const Complex.I)).const_mul
      _).const_add c
  rw [HeegaardFloer.velocity, he, h1.deriv]
  simp

/-- A round circle of non-zero radius has a nowhere zero velocity. -/
theorem velocity_planeCircle_ne_zero (c : ℂ) {r : ℝ} (hr : r ≠ 0) (u : Circle) :
    HeegaardFloer.velocity (planeCircle c r) u ≠ 0 := by
  rw [velocity_planeCircle]
  simp [hr]

/-- The disc of radius `3` with two holes as a pair of pants in the sphere. -/
def spherePants : C(Manifold3.discWithHoles 2, OnePoint ℂ) :=
  ⟨fun z => ((z : ℂ) : OnePoint ℂ), OnePoint.continuous_coe.comp continuous_subtype_val⟩

/-- The pair of pants is embedded. -/
theorem isEmbedding_spherePants : IsEmbedding spherePants :=
  OnePoint.isOpenEmbedding_coe.isEmbedding.comp IsEmbedding.subtypeVal

/-- A finite point is in the pair of pants exactly when it is in the disc with two holes. -/
theorem coe_mem_range_spherePants {z : ℂ} :
    (z : OnePoint ℂ) ∈ range spherePants ↔ ‖z‖ ≤ 3 ∧ 1 / 4 ≤ ‖z‖ ∧ 1 / 4 ≤ ‖z - 1‖ := by
  rw [← Manifold3.mem_discWithHoles_two_iff]
  constructor
  · rintro ⟨w, hw⟩
    exact OnePoint.coe_injective hw ▸ w.2
  · exact fun h => ⟨⟨z, h⟩, rfl⟩

/-- The pair of pants misses `∞`. -/
theorem infty_notMem_range_spherePants : (OnePoint.infty : OnePoint ℂ) ∉ range spherePants :=
  fun ⟨_, hw⟩ => OnePoint.coe_ne_infty _ hw

/-- A level circle of the pair of pants is a round circle, if all its points lie in the pants. -/
theorem spherePants_image {c : ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∀ z : ℂ, ‖z - c‖ = r → z ∈ Manifold3.discWithHoles 2) :
    spherePants '' {z | ‖(z : ℂ) - c‖ = r} = range (planeCircle c r) := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (coe_mem_range_planeCircle hr).2 hz
  · intro hx
    induction x using OnePoint.rec with
    | infty => exact absurd hx (infty_notMem_range_planeCircle c r)
    | coe z =>
      have hz := (coe_mem_range_planeCircle hr).1 hx
      exact ⟨⟨z, h z hz⟩, hz, rfl⟩

/-- The outer boundary of the pair of pants is the circle of radius `3` about `0`. -/
theorem spherePants_image_outer :
    spherePants '' {z | ‖(z : ℂ)‖ = 3} = range (planeCircle 0 3) := by
  have h := spherePants_image (c := 0) (r := 3) (by norm_num) fun z hz => by
    rw [sub_zero] at hz
    refine Manifold3.mem_discWithHoles_two_iff.2 ⟨hz.le, by linarith, ?_⟩
    have := norm_sub_norm_le z 1
    rw [norm_one] at this
    linarith
  simpa using h

/-- The boundary of the hole about `0` is the circle of radius `1 / 4` about `0`. -/
theorem spherePants_image_zero :
    spherePants '' {z | ‖(z : ℂ)‖ = 1 / 4} = range (planeCircle 0 (1 / 4)) := by
  have h := spherePants_image (c := 0) (r := 1 / 4) (by norm_num) fun z hz => by
    rw [sub_zero] at hz
    refine Manifold3.mem_discWithHoles_two_iff.2 ⟨by linarith, hz.ge, ?_⟩
    have := norm_sub_norm_le (1 : ℂ) z
    rw [norm_one, norm_sub_rev] at this
    linarith
  simpa using h

/-- The boundary of the hole about `1` is the circle of radius `1 / 4` about `1`. -/
theorem spherePants_image_one :
    spherePants '' {z | ‖(z : ℂ) - 1‖ = 1 / 4} = range (planeCircle 1 (1 / 4)) :=
  spherePants_image (by norm_num) fun z hz => by
    have h1 := norm_sub_norm_le z 1
    have h2 := norm_sub_norm_le (1 : ℂ) z
    rw [norm_one] at h1 h2
    rw [norm_sub_rev] at h2
    exact Manifold3.mem_discWithHoles_two_iff.2 ⟨by linarith, by linarith, hz.ge⟩

/-- The finite coordinate of a point of the sphere, with the value `0` at `∞`. -/
def finiteValue (x : OnePoint ℂ) : ℂ := x.elim 0 id

/-- The direction seen from the point `a` of the plane, with the value `1` at `a` and at `∞`. -/
def sphereDirection (a : ℂ) (x : OnePoint ℂ) : Circle :=
  if h : finiteValue x - a = 0 then 1 else Circle.direction (finiteValue x - a) h

/-- Off `a` and `∞` the direction from `a` is continuous. -/
theorem continuousOn_sphereDirection (a : ℂ) :
    ContinuousOn (sphereDirection a) {(a : OnePoint ℂ), OnePoint.infty}ᶜ := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hmem : ∀ x : ({(a : OnePoint ℂ), OnePoint.infty}ᶜ : Set (OnePoint ℂ)),
      ((x : OnePoint ℂ) ≠ OnePoint.infty) ∧ finiteValue x - a ≠ 0 := by
    rintro ⟨x, hx⟩
    induction x using OnePoint.rec with
    | infty => simp at hx
    | coe z =>
      refine ⟨OnePoint.coe_ne_infty z, fun h => hx (Or.inl ?_)⟩
      have : z = a := sub_eq_zero.1 h
      rw [this]
  have hc : Continuous fun x : ({(a : OnePoint ℂ), OnePoint.infty}ᶜ : Set (OnePoint ℂ)) =>
      finiteValue x := by
    rw [OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff]
    refine continuous_subtype_val.congr fun x => ?_
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (hmem x).1
    simp only [Function.comp_apply]
    rw [← hz]
    rfl
  refine (Circle.continuous_direction (hc.sub continuous_const) fun x => (hmem x).2).congr
    fun x => ?_
  exact (dif_neg (hmem x).2).symm

/-- Along a circle about `a` the direction from `a` is the parameter, of degree one. -/
theorem sphereDirection_planeCircle_self (a : ℂ) {r : ℝ} (hr : 0 < r) (u : Circle) :
    sphereDirection a (planeCircle a r u) = u := by
  have h : finiteValue (planeCircle a r u) - a = r * u := add_sub_cancel_left a _
  have h0 : finiteValue (planeCircle a r u) - a ≠ 0 := by
    rw [h]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero u)
  exact (dif_neg h0).trans (Circle.direction_eq_of_eq_mul h0 hr h)

/-- Along a circle that does not go round `a` the direction from `a` has degree zero. -/
theorem exists_degree_sphereDirection {a c : ℂ} {r : ℝ} (hr : 0 < r) (hout : r < ‖c - a‖) :
    ∃ D : C(Circle, Circle), (∀ u, D u = sphereDirection a (planeCircle c r u)) ∧
      Circle.degree D = 0 := by
  let G : unitInterval × Circle → ℂ := fun p => c - a + ((p.1 : ℝ) : ℂ) * (r * p.2)
  have hG : Continuous G := by fun_prop
  have h0 : ∀ p, G p ≠ 0 := fun p h' => by
    have he : ((p.1 : ℝ) : ℂ) * (r * p.2) = -(c - a) := by linear_combination h'
    have hn := congrArg norm he
    rw [norm_mul, norm_mul, Circle.norm_coe, mul_one, norm_neg, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg p.1.2.1, Real.norm_of_nonneg hr.le] at hn
    nlinarith [p.1.2.1, p.1.2.2]
  have hg : Continuous fun u : Circle => c + r * u - a := by fun_prop
  have hc1 : ∀ u : Circle, c + r * u - a = G (1, u) := fun u => by
    change c + r * u - a = c - a + ((1 : ℝ) : ℂ) * (r * u)
    push_cast
    ring
  have hne : ∀ u : Circle, c + r * u - a ≠ 0 := fun u => hc1 u ▸ h0 (1, u)
  refine ⟨⟨fun u => Circle.direction (c + r * u - a) (hne u), Circle.continuous_direction hg hne⟩,
    fun u => ?_, ?_⟩
  · have h' : ¬ finiteValue (planeCircle c r u) - a = 0 := hne u
    rw [sphereDirection, dif_neg h']
    rfl
  · have hca : c - a ≠ 0 := norm_ne_zero_iff.1 (hr.trans hout).ne'
    refine Eq.trans ?_ ((Circle.degree_direction_eq_of_homotopy hG h0).symm.trans ?_)
    · congr 1
      ext u
      exact congrArg Subtype.val (Circle.direction_congr (hne u) (h0 (1, u)) (hc1 u))
    · refine Eq.trans ?_ (Circle.degree_const (Circle.direction (c - a) hca))
      congr 1
      ext u
      exact congrArg Subtype.val
        (Circle.direction_congr (h0 (0, u)) hca (by simp [G]))

/-- Along a circle about `a` the direction from `a` has degree one. -/
theorem exists_degree_sphereDirection_self (a : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ D : C(Circle, Circle), (∀ u, D u = sphereDirection a (planeCircle a r u)) ∧
      Circle.degree D = 1 :=
  ⟨ContinuousMap.id Circle, fun u => (sphereDirection_planeCircle_self a hr u).symm,
    Circle.degree_id⟩

/-- Along a circle with `a` inside the direction from `a` has degree one. -/
theorem exists_degree_sphereDirection_inside {a c : ℂ} {r : ℝ} (h : ‖a - c‖ < r) :
    ∃ D : C(Circle, Circle), (∀ u, D u = sphereDirection a (planeCircle c r u)) ∧
      Circle.degree D = 1 := by
  have hr : 0 < r := (norm_nonneg _).trans_lt h
  let G : unitInterval × Circle → ℂ := fun p => ((p.1 : ℝ) : ℂ) * (c - a) + r * p.2
  have hG : Continuous G := by fun_prop
  have h0 : ∀ p, G p ≠ 0 := fun p h' => by
    have he : ((p.1 : ℝ) : ℂ) * (a - c) = r * p.2 := by linear_combination (-1 : ℂ) * h'
    have hn := congrArg norm he
    rw [norm_mul, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg p.1.2.1, Real.norm_of_nonneg hr.le] at hn
    nlinarith [p.1.2.1, p.1.2.2, norm_nonneg (a - c)]
  have hc1 : ∀ u : Circle, c + r * u - a = G (1, u) := fun u => by
    change c + r * u - a = ((1 : ℝ) : ℂ) * (c - a) + r * u
    push_cast
    ring
  have hg : Continuous fun u : Circle => c + r * u - a := by fun_prop
  have hne : ∀ u : Circle, c + r * u - a ≠ 0 := fun u => hc1 u ▸ h0 (1, u)
  refine ⟨⟨fun u => Circle.direction (c + r * u - a) (hne u), Circle.continuous_direction hg hne⟩,
    fun u => ?_, ?_⟩
  · have h' : ¬ finiteValue (planeCircle c r u) - a = 0 := hne u
    rw [sphereDirection, dif_neg h']
    rfl
  · refine Eq.trans ?_ ((Circle.degree_direction_eq_of_homotopy hG h0).symm.trans ?_)
    · congr 1
      ext u
      exact congrArg Subtype.val (Circle.direction_congr (hne u) (h0 (1, u)) (hc1 u))
    · refine Eq.trans ?_ Circle.degree_id
      congr 1
      ext u
      exact congrArg Subtype.val (Circle.direction_eq_of_eq_mul (h0 (0, u)) hr (by simp [G]))

/-- Smoothly moving closed curves off `a` and `∞` do not join a circle with `a` outside to a
circle with `a` inside. -/
theorem false_of_family {a c c' : ℂ} {r R : ℝ} (hr : 0 < r) (hout : r < ‖c - a‖)
    (hin : ‖a - c'‖ < R) {F : unitInterval × Circle → OnePoint ℂ} (hF : Continuous F)
    (hoff : ∀ p, F p ∈ ({(a : OnePoint ℂ), OnePoint.infty}ᶜ : Set (OnePoint ℂ)))
    (h0 : range (fun u => F (0, u)) = range (planeCircle c r)) (he0 : IsEmbedding fun u => F (0, u))
    (h1 : range (fun u => F (1, u)) = range (planeCircle c' R))
    (he1 : IsEmbedding fun u => F (1, u)) : False := by
  have hR : 0 < R := (norm_nonneg _).trans_lt hin
  have hc : Continuous fun p => sphereDirection a (F p) :=
    (continuousOn_sphereDirection a).comp_continuous hF hoff
  let γ : unitInterval → C(Circle, Circle) := fun t =>
    ⟨fun u => sphereDirection a (F (t, u)), hc.comp (Continuous.prodMk_right t)⟩
  have hhom : Circle.degree (γ 0) = Circle.degree (γ 1) :=
    Circle.degree_eq_of_homotopic ⟨⟨⟨fun p => sphereDirection a (F p), hc⟩, fun _ => rfl,
      fun _ => rfl⟩⟩
  obtain ⟨D0, hD0, hd0⟩ := exists_degree_sphereDirection hr hout
  obtain ⟨D1, hD1, hd1⟩ := exists_degree_sphereDirection_inside hin
  obtain ⟨ε0, e0⟩ := Manifold3.exists_unit_degree_of_range_eq he0
    (isEmbedding_planeCircle c hr.ne') h0 (φ := sphereDirection a) (a := γ 0) (fun _ => rfl) hD0
  obtain ⟨ε1, e1⟩ := Manifold3.exists_unit_degree_of_range_eq he1
    (isEmbedding_planeCircle c' hR.ne') h1 (φ := sphereDirection a) (a := γ 1) (fun _ => rfl) hD1
  rw [e0, hd0, e1, hd1, mul_zero, mul_one] at hhom
  exact Units.ne_zero ε1 hhom.symm

/-- A round circle of non-zero radius is a smoothly embedded circle of the sphere. -/
theorem isSmoothEmbedding_planeCircle (c : ℂ) {r : ℝ} (hr : r ≠ 0) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (planeCircle c r) :=
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ (OnePoint ℂ) := HeegaardFloer.SmoothEmbedding.isManifold_real _
  HeegaardFloer.SmoothEmbedding.isSmoothEmbedding_comp_circle (ι := id) contMDiff_id
    (fun x => by rw [mfderiv_id]; exact fun _ _ h => h) (fun _ => rfl)
    (isEmbedding_planeCircle c hr).injective
    ((contMDiff_planeCircle c r).comp contMDiff_circleExp)
    fun s => velocity_planeCircle_ne_zero c hr s

end PlaneCircles

end FloerAnalysis
