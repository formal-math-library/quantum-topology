/-
The coordinates at a saddle of a sheet flow carried along the branches into it.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.SheetOrbits
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.LinearBox
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Coordinates carried along a branch

In the chart at a saddle of a sheet flow the orbits on the sheet are `(a e^t, b e^-t, 0)`.  The
map that sends `(u, v, w)` to the point at time `-log q` on the orbit of the chart point
`(u q, v / q, w)`, with `q` the square root of `1 + (v / r)²`, is defined for all `v`; on the plane
`w = 0` it carries the field `(u, -v, 0)` to the field.

## Main definitions

* `Canon.Sutured.SheetFlow.stretch`, `Canon.Sutured.SheetFlow.branchParam`

## Main results

* `Canon.Sutured.SheetFlow.flow_chart_symm`
* `Canon.Sutured.SheetFlow.flow_branchParam`
* `Canon.Sutured.SheetFlow.eventually_branchParam_orbit`
* `Canon.Sutured.SheetFlow.bijective_mfderiv_branchParam`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured.SheetFlow

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {h s : N → ℝ}
  {φ : N → ℂ} {θ : ℝ → N → N}

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The point with the given coordinates. -/
def point (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, c]

@[simp] theorem point_zero (a b c : ℝ) : point a b c 0 = a := rfl
@[simp] theorem point_one (a b c : ℝ) : point a b c 1 = b := rfl
@[simp] theorem point_two (a b c : ℝ) : point a b c 2 = c := rfl

/-- A point is given by its three coordinates. -/
theorem point_eta (p : EuclideanSpace ℝ (Fin 3)) : point (p 0) (p 1) (p 2) = p := by
  ext i; fin_cases i <;> rfl

/-- The point depends smoothly on its coordinates. -/
theorem contDiff_point {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g k : E → ℝ}
    {n : ℕ∞ω} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) (hk : ContDiff ℝ n k) :
    ContDiff ℝ n fun x => point (f x) (g x) (k x) :=
  (contDiff_piLp 2).2 fun i => by fin_cases i <;> [exact hf; exact hg; exact hk]

variable (G : SheetFlow o h s φ)

/-- The chart at a saddle is differentiable both ways. -/
theorem mdifferentiable_saddleChart (z : Fin G.size) :
    (G.chart z).MDifferentiable (𝓡 3) (𝓡 3) :=
  ⟨(contMDiffOn_of_mem_maximalAtlas (G.chart_mem z).1).mdifferentiableOn (by simp),
    (contMDiffOn_symm_of_mem_maximalAtlas (G.chart_mem z).1).mdifferentiableOn (by simp)⟩

/-- Inside a cube in the target the orbits on the sheet are linear. -/
theorem flow_chart_symm [T2Space N] (hθ : IsFlowOf θ G.field) (z : Fin G.size) {R : ℝ}
    (hR : coordBox R ⊆ (G.chart z).target) {a b t : ℝ} (ha : |a| ≤ R) (hb : |b| ≤ R)
    (hat : |a * Real.exp t| ≤ R) (hbt : |b * Real.exp (-t)| ≤ R) :
    θ t ((G.chart z).symm (point a b 0)) =
      (G.chart z).symm (point (a * Real.exp t) (b * Real.exp (-t)) 0) := by
  set e := G.chart z
  have he := (G.chart_mem z).1
  have hR0 : 0 ≤ R := (abs_nonneg a).trans ha
  let L : ℝ → E3 := fun u => point (a * Real.exp u) (b * Real.exp (-u)) 0
  have hLc : Continuous L :=
    ((contDiff_point (n := ∞) (by fun_prop) (by fun_prop) (by fun_prop))).continuous
  have hbox : ∀ u ∈ uIcc 0 t, L u ∈ coordBox R := fun u hu l => by
    have hmono : ∀ {c v : ℝ}, |c| ≤ R → |c * Real.exp (v * t)| ≤ R →
        |c * Real.exp (v * u)| ≤ R := fun {c v} h0 h1 => by
      rw [abs_mul, Real.abs_exp] at h1 ⊢
      have hm : Real.exp (v * u) ≤ max 1 (Real.exp (v * t)) := by
        rw [← Real.exp_zero, ← Real.exp_monotone.map_max]
        refine Real.exp_le_exp.2 ?_
        rcases mem_uIcc.1 hu with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rcases le_total 0 v with hv | hv
        · exact le_max_of_le_right (mul_le_mul_of_nonneg_left h3 hv)
        · exact le_max_of_le_left (mul_nonpos_of_nonpos_of_nonneg hv h2)
        · exact le_max_of_le_left (mul_nonpos_of_nonneg_of_nonpos hv h3)
        · exact le_max_of_le_right (mul_le_mul_of_nonpos_left h2 hv)
      refine (mul_le_mul_of_nonneg_left hm (abs_nonneg c)).trans ?_
      rw [mul_max_of_nonneg _ _ (abs_nonneg c), mul_one]
      exact max_le h0 h1
    fin_cases l
    · simpa [L] using hmono (c := a) (v := 1) ha (by simpa using hat)
    · simpa [L] using hmono (c := b) (v := -1) hb (by simpa using hbt)
    · simpa [L] using hR0
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_uIcc (a := (0 : ℝ)) (b := t)).exists_thickening_subset_open
    (e.open_target.preimage hLc) fun u hu => hR (hbox u hu)
  have hIoo : Ioo (min 0 t - δ) (max 0 t + δ) ⊆ L ⁻¹' e.target := fun u hu => by
    refine hsub (Metric.mem_thickening_iff.2
      ⟨max (min 0 t) (min u (max 0 t)), ⟨le_max_left _ _, ?_⟩, ?_⟩)
    · exact max_le min_le_max (min_le_right _ _)
    · rw [Real.dist_eq, abs_lt]
      rcases le_total u (max 0 t) with hle | hle
      · rw [min_eq_left hle]
        rcases le_total (min 0 t) u with h' | h'
        · rw [max_eq_right h']; constructor <;> linarith
        · rw [max_eq_left h']; constructor <;> linarith [hu.1]
      · rw [min_eq_right hle, max_eq_right min_le_max]
        constructor <;> linarith [hu.2]
  have h0mem : (0 : ℝ) ∈ Ioo (min 0 t - δ) (max 0 t + δ) :=
    ⟨by linarith [min_le_left (0 : ℝ) t], by linarith [le_max_left (0 : ℝ) t]⟩
  have hcurve : IsMIntegralCurveOn (I := 𝓡 3) (fun u => e.symm (L u)) (fun y => G.field y)
      (Ioo (min 0 t - δ) (max 0 t + δ)) := fun u hu => by
    have hu' : L u ∈ e.target := hIoo hu
    have hd : HasDerivAt L (point (a * Real.exp u) (-(b * Real.exp (-u))) 0) u := by
      have hpi : HasDerivAt (fun r => ![a * Real.exp r, b * Real.exp (-r), 0])
          ![a * Real.exp u, -(b * Real.exp (-u)), 0] u := hasDerivAt_pi.2 fun i => by
        fin_cases i
        · exact (Real.hasDerivAt_exp u).const_mul a
        · exact ((hasDerivAt_neg u).exp.const_mul b).congr_deriv (by simp)
        · exact hasDerivAt_const u 0
      exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt u hpi
    have hm : e.MDifferentiable (𝓡 3) (𝓡 3) := G.mdifferentiable_saddleChart z
    have hx : e.symm (L u) ∈ e.source := e.map_target hu'
    have h1 : φ (e.symm (L u)) = 1 :=
      ((G.chart_sheet z _ hx).2.1).2 (by rw [e.right_inv hu']; rfl)
    have hf : mfderiv (𝓡 3) (𝓡 3) e (e.symm (L u)) (G.field (e.symm (L u))) =
        point (a * Real.exp u) (-(b * Real.exp (-u))) 0 := by
      rw [G.chart_field z _ hx h1, e.right_inv hu']
      rfl
    have h2 := DFunLike.congr_fun (hm.symm_comp_deriv hx) (G.field (e.symm (L u)))
    rw [e.right_inv hu'] at h2
    have h3 : mfderiv (𝓡 3) (𝓡 3) e.symm (L u)
        (point (a * Real.exp u) (-(b * Real.exp (-u))) 0) = G.field (e.symm (L u)) :=
      (congrArg (mfderiv (𝓡 3) (𝓡 3) e.symm (L u)) hf.symm).trans h2
    refine HasMFDerivAt.hasMFDerivWithinAt (((hm.mdifferentiableAt_symm hu').hasMFDerivAt.comp u
      hd.hasFDerivAt.hasMFDerivAt).congr_mfderiv (ContinuousLinearMap.ext fun r : ℝ => ?_))
    show mfderiv (𝓡 3) (𝓡 3) e.symm (L u)
      (r • point (a * Real.exp u) (-(b * Real.exp (-u))) 0) = r • G.field (e.symm (L u))
    rw [← h3]
    exact map_smul _ r _
  have hEq := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless h0mem
    (G.contMDiff_field.of_le (by simp)) ((hθ.isIntegralCurve _).isMIntegralCurveOn _) hcurve
    (show θ 0 (e.symm (L 0)) = e.symm (L 0) from hθ.map_zero _)
  have h := hEq (show t ∈ Ioo (min 0 t - δ) (max 0 t + δ) from
    ⟨by linarith [min_le_right (0 : ℝ) t], by linarith [le_max_right (0 : ℝ) t]⟩)
  simpa [L] using h

/-- The factor `√(1 + (v / r)²)`. -/
def stretch (r v : ℝ) : ℝ := Real.sqrt (1 + (v / r) ^ 2)

/-- The factor is at least one. -/
theorem one_le_stretch (r v : ℝ) : 1 ≤ stretch r v :=
  Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg _))

/-- The factor is positive. -/
theorem stretch_pos (r v : ℝ) : 0 < stretch r v := one_pos.trans_le (one_le_stretch r v)

/-- The factor is smooth. -/
theorem contDiff_stretch (r : ℝ) : ContDiff ℝ ∞ (stretch r) :=
  ContDiff.sqrt (by fun_prop) fun v => (by positivity : (1 : ℝ) + (v / r) ^ 2 ≠ 0)

/-- Divided by the factor a coordinate is below `r`. -/
theorem abs_div_stretch_lt {r : ℝ} (hr : 0 < r) (v : ℝ) : |v / stretch r v| < r := by
  rw [abs_div, abs_of_pos (stretch_pos r v), div_lt_iff₀ (stretch_pos r v), stretch]
  refine abs_lt_of_sq_lt_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_add, mul_one, div_pow,
    mul_div_cancel₀ _ (pow_ne_zero 2 hr.ne')]
  exact lt_add_of_pos_left _ (pow_pos hr 2)

/-- The point of the chart at the saddle from which the parameters are carried. -/
def stretchPoint (r : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  point (p 0 * stretch r (p 1)) (p 1 / stretch r (p 1)) (p 2)

/-- The parameters carried along the orbits. -/
def branchParam (θ : ℝ → N → N) (z : Fin G.size) (r : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : N :=
  θ (-Real.log (stretch r (p 1))) ((G.chart z).symm (stretchPoint r p))

/-- The parameters whose chart point is in the cube of radius `R`. -/
def branchDomain (R r : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | |p 0 * stretch r (p 1)| < R ∧ |p 2| < R}

/-- The domain is open. -/
theorem isOpen_branchDomain (R r : ℝ) : IsOpen (branchDomain R r) :=
  (isOpen_lt (((PiLp.continuous_apply 2 _ 0).mul
      ((contDiff_stretch r).continuous.comp (PiLp.continuous_apply 2 _ 1))).abs)
    continuous_const).inter (isOpen_lt (PiLp.continuous_apply 2 _ 2).abs continuous_const)

/-- The axis is in the domain. -/
theorem point_mem_branchDomain {R r : ℝ} (hR : 0 < R) (v : ℝ) :
    point 0 v 0 ∈ branchDomain R r := by
  simp [branchDomain, hR]

/-- The chart point of a parameter of the domain is in the cube. -/
theorem stretchPoint_mem {R r : ℝ} (hr : 0 < r) (hrR : r ≤ R) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ branchDomain R r) : stretchPoint r p ∈ coordBox R := fun l => by
  fin_cases l
  · exact hp.1.le
  · exact (abs_div_stretch_lt hr _).le.trans hrR
  · exact hp.2.le

/-- On the domain the parametrisation is smooth. -/
theorem contMDiffOn_branchParam (hθ : IsFlowOf θ G.field) (z : Fin G.size) {R r : ℝ} (hr : 0 < r)
    (hrR : r ≤ R) (hR : coordBox R ⊆ (G.chart z).target) :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ (G.branchParam θ z r) (branchDomain R r) := by
  have hst : ContDiff ℝ ∞ fun p : E3 => stretch r (p 1) :=
    (contDiff_stretch r).comp ((contDiff_piLp 2).1 contDiff_id 1)
  have hS : ContMDiff (𝓡 3) (𝓡 3) ∞ (stretchPoint r) :=
    (contDiff_point (((contDiff_piLp 2).1 contDiff_id 0).mul hst)
      (((contDiff_piLp 2).1 contDiff_id 1).div hst fun p => (stretch_pos r (p 1)).ne')
      ((contDiff_piLp 2).1 contDiff_id 2)).contMDiff
  have hτ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun p : E3 => -Real.log (stretch r (p 1)) :=
    ((hst.log fun p => (stretch_pos r (p 1)).ne').neg).contMDiff
  exact hθ.contMDiff.comp_contMDiffOn (hτ.contMDiffOn.prodMk
    ((contMDiffOn_symm_of_mem_maximalAtlas (G.chart_mem z).1).comp hS.contMDiffOn fun p hp =>
      hR (stretchPoint_mem hr hrR hp)))

/-- Read from the chart at another factor, a parameter on the plane is scaled linearly. -/
theorem flow_branchParam [T2Space N] (hθ : IsFlowOf θ G.field) (z : Fin G.size) {R r : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hR : coordBox R ⊆ (G.chart z).target)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ branchDomain R r) (hp2 : p 2 = 0) {c : ℝ}
    (hc : 0 < c) (hc0 : |p 0 * c| ≤ R) (hc1 : |p 1 / c| ≤ R) :
    θ (Real.log c) (G.branchParam θ z r p) = (G.chart z).symm (point (p 0 * c) (p 1 / c) 0) := by
  have hq := stretch_pos r (p 1)
  set q := stretch r (p 1)
  have he : Real.exp (Real.log c + -Real.log q) = c / q := by
    rw [Real.exp_add, Real.exp_neg, Real.exp_log hc, Real.exp_log hq, div_eq_mul_inv]
  have hA : p 0 * q * Real.exp (Real.log c + -Real.log q) = p 0 * c := by
    rw [he]; field_simp
  have hB : p 1 / q * Real.exp (-(Real.log c + -Real.log q)) = p 1 / c := by
    rw [Real.exp_neg, he]; field_simp
  rw [branchParam, ← hθ.map_add, stretchPoint, hp2, G.flow_chart_symm hθ z hR hp.1.le
    ((abs_div_stretch_lt hr _).le.trans hrR) (by rwa [hA]) (by rwa [hB]), hA, hB]

/-- The linear orbit through a parameter on the plane goes to the orbit of its image. -/
theorem eventually_branchParam_orbit [T2Space N] (hθ : IsFlowOf θ G.field) (z : Fin G.size)
    {R r : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hR : coordBox R ⊆ (G.chart z).target)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ branchDomain R r) (hp2 : p 2 = 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      G.branchParam θ z r (point (p 0 * Real.exp t) (p 1 * Real.exp (-t)) 0) =
        θ t (G.branchParam θ z r p) := by
  set q := stretch r (p 1) with hq_def
  have hq := stretch_pos r (p 1)
  let Q : ℝ → E3 := fun t => point (p 0 * Real.exp t) (p 1 * Real.exp (-t)) 0
  have hQ : Continuous Q :=
    (contDiff_point (n := ∞) (by fun_prop) (by fun_prop) (by fun_prop)).continuous
  have hQ0 : Q 0 = p := by
    ext i; fin_cases i <;> simp [Q, hp2]
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), Q t ∈ branchDomain R r :=
    (hQ.tendsto' 0 p hQ0).eventually ((isOpen_branchDomain R r).mem_nhds hp)
  have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), |p 0 * Real.exp t * q| < R ∧ |p 1 * Real.exp (-t) / q| < R := by
    refine Filter.Eventually.and ?_ ?_
    · exact (Continuous.tendsto' (by fun_prop) 0 (|p 0 * q|) (by simp)).eventually
        (gt_mem_nhds hp.1)
    · exact (Continuous.tendsto' (by fun_prop) 0 (|p 1 / q|) (by simp)).eventually
        (gt_mem_nhds ((abs_div_stretch_lt hr _).trans_le hrR))
  filter_upwards [h1, h2] with t htD ⟨htx, hty⟩
  have hA : p 0 * (q * Real.exp t) = p 0 * Real.exp t * q := by ring
  have hB : p 1 / q * Real.exp (-t) = p 1 * Real.exp (-t) / q := by ring
  have e1 := G.flow_branchParam hθ z hr hrR hR htD rfl (c := q) hq
    (by simp only [Q, point_zero]; exact htx.le) (by simp only [Q, point_one]; exact hty.le)
  have e2 := G.flow_branchParam hθ z hr hrR hR hp hp2 (c := q) hq hp.1.le
    ((abs_div_stretch_lt hr _).le.trans hrR)
  have e3 := G.flow_chart_symm hθ z hR (a := p 0 * q) (b := p 1 / q) (t := t) hp.1.le
    ((abs_div_stretch_lt hr _).le.trans hrR) (by rw [mul_right_comm]; exact htx.le)
    (by rw [hB]; exact hty.le)
  rw [show p 0 * q * Real.exp t = p 0 * Real.exp t * q from by ring, hB, ← e2, ← hθ.map_add,
    add_comm, hθ.map_add] at e3
  simp only [Q, point_zero, point_one] at e1
  rw [← e3] at e1
  have := congrArg (θ (-Real.log q)) e1
  simpa [← hθ.map_add, hθ.map_zero] using this

/-- On the plane the parametrisation carries `(u, -v, 0)` to the field. -/
theorem mfderiv_branchParam_field [T2Space N] (hθ : IsFlowOf θ G.field) (z : Fin G.size) {R r : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hR : coordBox R ⊆ (G.chart z).target)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ branchDomain R r) (hp2 : p 2 = 0) :
    mfderiv (𝓡 3) (𝓡 3) (G.branchParam θ z r) p (point (p 0) (-(p 1)) 0) =
      G.field (G.branchParam θ z r p) := by
  let Q : ℝ → E3 := fun t => point (p 0 * Real.exp t) (p 1 * Real.exp (-t)) 0
  have hQ0 : Q 0 = p := by ext i; fin_cases i <;> simp [Q, hp2]
  have hQd : HasDerivAt Q (point (p 0) (-(p 1)) 0) 0 := by
    have hpi : HasDerivAt (fun t => ![p 0 * Real.exp t, p 1 * Real.exp (-t), 0])
        ![p 0, -(p 1), 0] 0 := hasDerivAt_pi.2 fun i => by
      fin_cases i
      · exact ((Real.hasDerivAt_exp 0).const_mul (p 0)).congr_deriv (by simp)
      · exact ((hasDerivAt_neg (0 : ℝ)).exp.const_mul (p 1)).congr_deriv (by simp)
      · exact hasDerivAt_const (0 : ℝ) 0
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt 0 hpi
  have hM : HasMFDerivAt (𝓡 3) (𝓡 3) (G.branchParam θ z r) (Q 0)
      (mfderiv (𝓡 3) (𝓡 3) (G.branchParam θ z r) p) := by
    rw [hQ0]
    exact (((G.contMDiffOn_branchParam hθ z hr hrR hR).contMDiffAt
      ((isOpen_branchDomain R r).mem_nhds hp)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h1 := (hM.comp (0 : ℝ) hQd.hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq
    ((G.eventually_branchParam_orbit hθ z hr hrR hR hp hp2).mono fun t ht => ht.symm)
  have h2 := DFunLike.congr_fun
    (hasMFDerivAt_unique h1 (hθ.isIntegralCurve (G.branchParam θ z r p) 0)) (1 : ℝ)
  simp only [hθ.map_zero] at h2
  change mfderiv (𝓡 3) (𝓡 3) (G.branchParam θ z r) p
      ((1 : ℝ) • point (p 0) (-(p 1)) 0) = (1 : ℝ) • G.field (G.branchParam θ z r p) at h2
  simpa using h2

/-- Along the axis the parametrisation is a local diffeomorphism; at the saddle its differential
is that of the inverse chart. -/
theorem bijective_mfderiv_branchParam [T2Space N] (hθ : IsFlowOf θ G.field) (z : Fin G.size)
    {R r : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hR : coordBox R ⊆ (G.chart z).target) (v : ℝ) :
    Bijective (mfderiv (𝓡 3) (𝓡 3) (G.branchParam θ z r) (point 0 v 0)) ∧
      mfderiv (𝓡 3) (𝓡 3) (G.branchParam θ z r) (point 0 0 0) =
        mfderiv (𝓡 3) (𝓡 3) (G.chart z).symm 0 := by
  have key : ∀ v : ℝ, ∃ D : E3 ≃L[ℝ] E3, (v = 0 → ∀ w, D w = w) ∧
      mfderiv (𝓡 3) (𝓡 3) (G.branchParam θ z r) (point 0 v 0) =
        (mfderiv (𝓡 3) (𝓡 3) (θ (-Real.log (stretch r v)))
          ((G.chart z).symm (stretchPoint r (point 0 v 0)))).comp
        ((mfderiv (𝓡 3) (𝓡 3) (G.chart z).symm (stretchPoint r (point 0 v 0))).comp
          (D : E3 →L[ℝ] E3)) := by
    intro v
    set e := G.chart z
    set p₀ : E3 := point 0 v 0
    have hR0 : 0 < R := hr.trans_le hrR
    have hp₀ : p₀ ∈ branchDomain R r := point_mem_branchDomain hR0 v
    set c := stretch r v
    have hc : 0 < c := stretch_pos r v
    let g : E3 → E3 := fun p => e (θ (Real.log c) (G.branchParam θ z r p))
    have hsp : stretchPoint r p₀ = point 0 (v / c) 0 := by simp [stretchPoint, p₀, c]
    have hq₀ : point 0 (v / c) 0 ∈ e.target := hsp ▸ hR (stretchPoint_mem hr hrR hp₀)
    have htime : θ (Real.log c) (G.branchParam θ z r p₀) = e.symm (point 0 (v / c) 0) := by
      have := G.flow_branchParam hθ z hr hrR hR hp₀ rfl hc (by simp [p₀, hR0.le])
        (by simpa [p₀] using (abs_div_stretch_lt hr v).le.trans hrR)
      simpa [p₀] using this
    have hθs : ∀ t, ContMDiff (𝓡 3) (𝓡 3) ∞ (θ t) := fun t =>
      hθ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
    have hB : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (G.branchParam θ z r) p₀ :=
      (G.contMDiffOn_branchParam hθ z hr hrR hR).contMDiffAt
        ((isOpen_branchDomain R r).mem_nhds hp₀)
    have hM : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun p => θ (Real.log c) (G.branchParam θ z r p)) p₀ :=
      (hθs _).contMDiffAt.comp p₀ hB
    have hsrc : ∀ᶠ p in 𝓝 p₀, θ (Real.log c) (G.branchParam θ z r p) ∈ e.source :=
      hM.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (by
        rw [htime]; exact e.map_target hq₀))
    have hgd : HasFDerivAt g (fderiv ℝ g p₀) p₀ :=
      ((mdifferentiableAt_iff_differentiableAt.1 ((((contMDiffAt_of_mem_maximalAtlas
        (G.chart_mem z).1 hsrc.self_of_nhds).mdifferentiableAt (by simp)).comp p₀
          (hM.mdifferentiableAt (by simp)))))).hasFDerivAt
    -- on the plane and on the vertical line the map is linear
    have hplane : ∀ a b : ℝ, fderiv ℝ g p₀ (point a b 0) = point (a * c) (b / c) 0 := fun a b => by
      let L : ℝ → E3 := fun t => point (a * t) (v + b * t) 0
      have hL : HasDerivAt L (point a b 0) 0 := by
        have hpi : HasDerivAt (fun t => ![a * t, v + b * t, 0]) ![a, b, 0] 0 :=
          hasDerivAt_pi.2 fun i => by
            fin_cases i
            · simpa using (hasDerivAt_id (0 : ℝ)).const_mul a
            · simpa using ((hasDerivAt_id (0 : ℝ)).const_mul b).const_add v
            · exact hasDerivAt_const (0 : ℝ) 0
        exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt 0 hpi
      have hL0 : L 0 = p₀ := by simp [L, p₀]
      have hev : g ∘ L =ᶠ[𝓝 0] fun t => point (a * c * t) (v / c + b / c * t) 0 := by
        have h1 : ∀ᶠ p in 𝓝 p₀, p ∈ branchDomain R r ∧ |p 0 * c| < R ∧ |p 1 / c| < R ∧
            point (p 0 * c) (p 1 / c) 0 ∈ e.target := by
          have hc1 : ContinuousAt (fun p : E3 => point (p 0 * c) (p 1 / c) 0) p₀ :=
            (contDiff_point (n := ∞) (((contDiff_piLp 2).1 contDiff_id 0).mul contDiff_const)
              (((contDiff_piLp 2).1 contDiff_id 1).div_const c) contDiff_const).continuous.continuousAt
          refine Filter.Eventually.and ((isOpen_branchDomain R r).mem_nhds hp₀)
            (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_))
          · exact (isOpen_lt ((PiLp.continuous_apply 2 _ 0).mul continuous_const).abs
              continuous_const).mem_nhds (by simp [p₀, hR0])
          · exact (isOpen_lt (f := fun p : E3 => |p 1 / c|) (g := fun _ => R)
              (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).div_const c).abs) continuous_const).mem_nhds
                (show |p₀ 1 / c| < R from (abs_div_stretch_lt hr v).trans_le hrR)
          · exact hc1.preimage_mem_nhds (e.open_target.mem_nhds (by simpa [p₀] using hq₀))
        filter_upwards [(hL.continuousAt.tendsto.congr (fun _ => rfl)).eventually
          (hL0.symm ▸ h1)] with t ⟨htD, ht0, ht1, htt⟩
        show e (θ (Real.log c) (G.branchParam θ z r (L t))) = _
        rw [G.flow_branchParam hθ z hr hrR hR htD rfl hc ht0.le ht1.le, e.right_inv htt]
        simp only [L, point_zero, point_one]
        ext l
        fin_cases l <;> simp <;> ring
      have h2 : HasDerivAt (fun t => point (a * c * t) (v / c + b / c * t) 0)
          (point (a * c) (b / c) 0) 0 := by
        have hpi : HasDerivAt (fun t => ![a * c * t, v / c + b / c * t, 0])
            ![a * c, b / c, 0] 0 := hasDerivAt_pi.2 fun i => by
          fin_cases i
          · simpa using (hasDerivAt_id (0 : ℝ)).const_mul (a * c)
          · simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (b / c)).const_add (v / c)
          · exact hasDerivAt_const (0 : ℝ) 0
        exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt 0 hpi
      exact ((hgd.comp_hasDerivAt_of_eq 0 hL hL0.symm).congr_of_eventuallyEq hev.symm).unique h2
    have hline : fderiv ℝ g p₀ (point 0 0 1) = point 0 0 1 := by
      let L : ℝ → E3 := fun t => point 0 v t
      have hd : ∀ b : ℝ, HasDerivAt (fun t => point 0 b t) (point 0 0 1) 0 := fun b => by
        have hpi : HasDerivAt (fun t => ![0, b, t]) ![(0 : ℝ), 0, 1] 0 :=
          hasDerivAt_pi.2 fun i => by
            fin_cases i
            · exact hasDerivAt_const (0 : ℝ) 0
            · exact hasDerivAt_const (0 : ℝ) b
            · exact hasDerivAt_id (0 : ℝ)
        exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt 0 hpi
      have hev : g ∘ L =ᶠ[𝓝 0] fun t => point 0 (v / c) t := by
        filter_upwards [((hd (v / c)).continuousAt.tendsto.eventually
          (e.open_target.mem_nhds hq₀))] with t ht
        show e (θ (Real.log c) (θ (-Real.log (stretch r v))
          (e.symm (stretchPoint r (point 0 v t))))) = _
        rw [← hθ.map_add, add_neg_cancel, hθ.map_zero,
          show stretchPoint r (point 0 v t) = point 0 (v / c) t by simp [stretchPoint, c],
          e.right_inv ht]
      exact ((hgd.comp_hasDerivAt_of_eq 0 (hd v) rfl).congr_of_eventuallyEq hev.symm).unique
        (hd (v / c))
    let D : E3 ≃L[ℝ] E3 := (EuclideanSpace.equiv (Fin 3) ℝ).trans
      ((ContinuousLinearEquiv.piCongrRight fun i : Fin 3 => ContinuousLinearEquiv.smulLeft
        (Units.mk0 ((![c, c⁻¹, 1] : Fin 3 → ℝ) i) (by fin_cases i <;> simp [hc.ne']))).trans
        (EuclideanSpace.equiv (Fin 3) ℝ).symm)
    have hDa : ∀ w, D w = point (c * w 0) (c⁻¹ * w 1) (w 2) := fun w => by
      ext i; fin_cases i <;> simp [D, Units.smul_def]
      rfl
    have hD : (D : E3 →L[ℝ] E3) = fderiv ℝ g p₀ := ContinuousLinearMap.ext fun w => by
      have hw : w = point (w 0) (w 1) 0 + w 2 • point 0 0 1 := by
        ext i; fin_cases i <;> simp
      show D w = _
      conv_rhs => rw [hw, map_add, map_smul, hplane, hline]
      rw [hDa]
      ext i; fin_cases i <;> simp <;> ring
    refine ⟨D, fun hv w => ?_, ?_⟩
    · rw [hDa, show c = 1 by simp [c, hv, stretch]]
      simp [point_eta]
    -- back through the chart and the flow
    have hev : G.branchParam θ z r =ᶠ[𝓝 p₀]
        θ (-Real.log (stretch r v)) ∘ e.symm ∘ g := by
      filter_upwards [hsrc] with p hp
      simp only [g, comp_apply]
      rw [e.left_inv hp, ← hθ.map_add, show -Real.log (stretch r v) + Real.log c = 0 from
        neg_add_cancel _, hθ.map_zero]
    have hgp : g p₀ = stretchPoint r p₀ := by
      rw [hsp]
      show e (θ _ _) = _
      rw [htime, e.right_inv hq₀]
    have he' : HasMFDerivAt (𝓡 3) (𝓡 3) e.symm (g p₀)
        (mfderiv (𝓡 3) (𝓡 3) e.symm (stretchPoint r p₀)) := by
      rw [hgp]
      exact ((G.mdifferentiable_saddleChart z).mdifferentiableAt_symm
        (hR (stretchPoint_mem hr hrR hp₀))).hasMFDerivAt
    have hθ' : HasMFDerivAt (𝓡 3) (𝓡 3) (θ (-Real.log (stretch r v))) ((e.symm ∘ g) p₀)
        (mfderiv (𝓡 3) (𝓡 3) (θ (-Real.log (stretch r v))) (e.symm (stretchPoint r p₀))) := by
      rw [comp_apply, hgp]
      exact (((hθs _) _).mdifferentiableAt (by simp)).hasMFDerivAt
    rw [hD]
    exact ((hθ'.comp p₀ (he'.comp p₀ hgd.hasMFDerivAt)).congr_of_eventuallyEq hev).mfderiv
  refine ⟨?_, ?_⟩
  · obtain ⟨D, -, hD⟩ := key v
    rw [hD]
    have hm := G.mdifferentiable_saddleChart z
    have h1 : Bijective (mfderiv (𝓡 3) (𝓡 3) (G.chart z).symm
        (stretchPoint r (point 0 v 0))) :=
      hm.symm.mfderiv_bijective (hR (stretchPoint_mem hr hrR
        (point_mem_branchDomain (hr.trans_le hrR) v)))
    have h2 : Bijective (mfderiv (𝓡 3) (𝓡 3) (θ (-Real.log (stretch r v)))
        ((G.chart z).symm (stretchPoint r (point 0 v 0)))) := by
      set t := -Real.log (stretch r v)
      set y := (G.chart z).symm (stretchPoint r (point 0 v 0))
      have hd : ∀ t', MDifferentiable (𝓡 3) (𝓡 3) (θ t') := fun t' =>
        (hθ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)
      have hi : ∀ (t' : ℝ) (y' : N),
          Injective (mfderiv (𝓡 3) (𝓡 3) (θ t') y') := fun t' y' => by
        have hc' := mfderiv_comp y' (hd (-t') _) (hd t' y')
        rw [show θ (-t') ∘ θ t' = id from funext fun w => by
          simp [← hθ.map_add, hθ.map_zero], mfderiv_id] at hc'
        exact fun a b hab => by
          simpa using (DFunLike.congr_fun hc' a).trans
            ((congrArg (mfderiv (𝓡 3) (𝓡 3) (θ (-t')) (θ t' y')) hab).trans
              (DFunLike.congr_fun hc' b).symm)
      exact ⟨hi t y, (LinearMap.injective_iff_surjective
        (f := (show E3 →L[ℝ] E3 from mfderiv (𝓡 3) (𝓡 3) (θ t) y).toLinearMap)).1 (hi t y)⟩
    exact h2.comp (h1.comp D.bijective)
  · obtain ⟨D, hD0, hD⟩ := key 0
    rw [hD]
    have hs0 : stretchPoint r (point 0 0 0) = 0 := by
      ext i; fin_cases i <;> simp [stretchPoint]
    rw [hs0, show -Real.log (stretch r 0) = 0 by simp [stretch], show θ 0 = id from
      funext hθ.map_zero, mfderiv_id]
    exact ContinuousLinearMap.ext fun w => congrArg _ (hD0 rfl w)

end Canon.Sutured.SheetFlow
